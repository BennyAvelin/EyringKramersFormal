/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Correctors.Analysis.CutoffExistence
import EyringKramer.Correctors.Analysis.ModelMeasure
import EyringKramer.Correctors.Analysis.PolynomialMoments
import EyringKramer.Correctors.Analysis.PolynomialTails
import EyringKramer.Correctors.Analysis.Taylor
import EyringKramer.Correctors.Analysis.WeightRemainder
import EyringKramer.Correctors.Analysis.GradientSplitting
import EyringKramer.Correctors.Analysis.Patch
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Compact
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.PolynomialMajorants

/-! # Energy of the main corrector field

The main field has energy at the saddle scale. Rescaling gives `scaledEnergy`, while the weight
remainder and Gaussian tails control the errors from Taylor truncation and the cutoffs.
-/

public noncomputable section

open MeasureTheory Set MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- A polynomial times the squared leading Gaussian bounds the squared gradient
uniformly for rescaling parameters in `[0,1]`. -/
private theorem exists_profileSum_gradient_majorant (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (hgrad : ∀ k ξ, HasGradientAt (correctorProfile D p k)
      (leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ) ξ) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : E[d],
      ‖gradient (profileSum D p M t) ξ‖ ^ 2 ≤
        leadingProfileDeriv D.lam ⟪D.e, ξ⟫ ^ 2 * |eval (WithLp.ofLp ξ) P| := by
  obtain ⟨P, hP⟩ := exists_sum_pow_smul_evalVec_sq_le (correctorField D p) M
  refine ⟨P, fun t ht ξ => ?_⟩
  rw [gradient_profileSum_eq D p M t ξ (fun k => hgrad k ξ), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (hP t ht ξ) (sq_nonneg _)

/-- Rescale the diagonal energy on the neck and factor out its volume and height terms. -/
private theorem mainField_energy_rescale (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r})
    (ς : ℝ) (hς : IsWellAOrientation V ς) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1) :
    energyForm V ε (mainField V r ς χs χy D p M ε) (mainField V r ς χs χy D p M ε) =
      (Real.sqrt (ε : ℝ)) ^ d * Real.exp (-V.U V.z / (ε : ℝ)) *
        ∫ ξ in {ξ : E[d] | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
          cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
            Real.exp (-modelPotential V ξ) * weight V (Real.sqrt (ε : ℝ)) ξ *
              ‖gradient (profileSum D p M (Real.sqrt (ε : ℝ))) ξ‖ ^ 2 := by
  let δ := Real.sqrt (ε : ℝ)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (noise_pos ε)
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt (noise_pos ε).le
  let g := mainField V r ς χs χy D p M ε
  let F := fun x => gibbsDensity V ε x * ⟪g x, g x⟫
  let A := {ξ : E[d] | V.z + δ • ξ ∈ neck V r}
  let G := fun ξ : E[d] =>
    cutoff V χs χy (V.z + δ • ξ) ^ 2 * Real.exp (-modelPotential V ξ) * weight V δ ξ *
      ‖gradient (profileSum D p M δ) ξ‖ ^ 2
  have hA : MeasurableSet A := (isOpen_neck V r).measurableSet.preimage (by fun_prop)
  have hrescale : (∫ x, F x) = δ ^ d * ∫ ξ, F (V.z + δ • ξ) := by
    let Fδ := fun ξ : E[d] => F (V.z + δ • ξ)
    calc
      _ = ∫ x, F (V.z + x) := (integral_add_left_eq_self F V.z).symm
      _ = ∫ x : E[d], Fδ (δ⁻¹ • x) := by
        congr 1 with x
        dsimp only [Fδ]
        rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      _ = _ := by
        rw [Measure.integral_comp_inv_smul_of_nonneg volume Fδ hδ.le,
          finrank_euclideanSpace_fin, smul_eq_mul]
  have hρ (ξ : E[d]) : gibbsDensity V ε (V.z + δ • ξ) =
      Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-modelPotential V ξ) * weight V δ ξ := by
    have h := (taylor_continuation V r).2.1 δ ξ
    have hU : V.U (V.z + δ • ξ) = V.U V.z +
        (ε : ℝ) * (modelPotential V ξ + secondOrderRemainder V.U V.z δ ξ) := by
      rw [hδsq] at h
      linarith only [h]
    rw [gibbsDensity, hU, weight, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [noise_ne_zero ε]
    ring
  have hςsq : ς ^ 2 = 1 := by
    rcases hς.1 with h | h <;> norm_num [h]
  have hscaled : (fun ξ : E[d] => (ε : ℝ) * F (V.z + δ • ξ)) =
      (fun ξ : E[d] => Real.exp (-V.U V.z / (ε : ℝ)) * A.indicator G ξ) := by
    funext ξ
    by_cases hξ : ξ ∈ A
    · have hneck : V.z + δ • ξ ∈ neck V r := hξ
      have hpoint : scaledPoint V ε (V.z + δ • ξ) = ξ := by
        change δ⁻¹ • (V.z + δ • ξ - V.z) = ξ
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      simp only [F, g, mainField, indicator_of_mem hξ, indicator_of_mem hneck, hpoint,
        real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        div_pow, hςsq, one_mul, hρ, G]
      change (ε : ℝ) * (_ * (_ / δ ^ 2 * _)) = _
      rw [hδsq]
      field_simp [noise_ne_zero ε]
      ring
    · have hneck : V.z + δ • ξ ∉ neck V r := hξ
      simp only [F, g, mainField, indicator_of_notMem hξ, indicator_of_notMem hneck,
        inner_zero_left, mul_zero]
  rw [energyForm, gibbs_eq_withDensity,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity V ε).measurable.aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos V ε x).le)]
  change (ε : ℝ) * (∫ x, F x) =
    δ ^ d * Real.exp (-V.U V.z / (ε : ℝ)) * ∫ ξ in A, G ξ
  rw [hrescale, mul_left_comm, ← integral_const_mul, hscaled, integral_const_mul,
    integral_indicator hA, mul_assoc]

/-- At each truncation order, the energy of `mainField` is bounded by a constant times
`saddleK V ε` for sufficiently small `ε > 0`. -/
theorem main_energy_bound {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (_hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (_hq : IsNeckProfile (neckj V r) q)
    (_Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        energyForm V ε (mainField V r ς χs χy (saddleCorrectorData V hS) p M ε)
          (mainField V r ς χs χy (saddleCorrectorData V hS) p M ε) ≤ C * saddleK V ε := by
  obtain ⟨hS, hgrad⟩ := hasGradientAt_correctorProfile V
  obtain ⟨_, _, hmass, hweight, _, hK⟩ := model_measure V
  obtain ⟨_, hR⟩ := (taylor_continuation V r).2.2 1 le_rfl
  have hχcont := continuous_cutoff V hχ
  refine ⟨hS, fun p hp M => ?_⟩
  let D := saddleCorrectorData V hS
  obtain ⟨P, hP⟩ := exists_profileSum_gradient_majorant D p M (hgrad p hp)
  let c := saddleLam V / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg hS.1.le (by positivity)
  let W := fun ξ : E[d] => c * (|eval (WithLp.ofLp ξ) P| * Real.exp (-(7 / 8) * modelPhase V ξ))
  have hW : Integrable W :=
    ((polynomial_gaussian_integrable _ hS.2.2 P (7 / 8) (by norm_num)).1).const_mul c
  have hW₀ (ξ : E[d]) : 0 ≤ W ξ :=
    mul_nonneg hc (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
  refine ⟨(∫ ξ, W ξ) / modelMass V, 1, zero_lt_one, fun ε _ => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (noise_le_one ε)⟩
  let A := {ξ : E[d] | V.z + δ • ξ ∈ neck V r}
  let G := fun ξ : E[d] =>
    cutoff V χs χy (V.z + δ • ξ) ^ 2 * Real.exp (-modelPotential V ξ) * weight V δ ξ *
      ‖gradient (profileSum D p M δ) ξ‖ ^ 2
  have hA : MeasurableSet A := (isOpen_neck V r).measurableSet.preimage (by fun_prop)
  have hθ (ξ : E[d]) (hξ : ξ ∈ A) : weight V δ ξ ≤ Real.exp (modelPhase V ξ / 8) := by
    apply Real.exp_le_exp.mpr
    exact (neg_le_abs _).trans (hR ε ξ hξ δ ⟨hδ.1, le_rfl⟩).1
  have hG₀ (ξ : E[d]) : 0 ≤ G ξ := by
    unfold G weight
    positivity
  have hbound (ξ : E[d]) (hξ : ξ ∈ A) : G ξ ≤ W ξ := by
    let x := V.z + δ • ξ
    have hxcut := cutoff_mem_Icc V hχ x
    have hcut : cutoff V χs χy x ^ 2 ≤ 1 := pow_le_one₀ hxcut.1 hxcut.2
    have hpξ := hP δ hδ ξ
    change ‖gradient (profileSum D p M δ) ξ‖ ^ 2 ≤
      leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 *
        |eval (WithLp.ofLp ξ) P| at hpξ
    have hθ₀ : 0 ≤ weight V δ ξ := Real.exp_nonneg _
    calc
      G ξ ≤ 1 * Real.exp (-modelPotential V ξ) * Real.exp (modelPhase V ξ / 8) *
          (leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 *
            |eval (WithLp.ofLp ξ) P|) := by
        dsimp only [G]
        gcongr
        exact hθ ξ hξ
      _ = (Real.exp (-modelPotential V ξ) *
          leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2) *
          (Real.exp (modelPhase V ξ / 8) * |eval (WithLp.ofLp ξ) P|) := by ring
      _ = W ξ := by
        rw [hweight]
        dsimp only [W, c]
        rw [show -(7 / 8 : ℝ) * modelPhase V ξ = -modelPhase V ξ + modelPhase V ξ / 8 by ring,
          Real.exp_add]
        ring
  have hGmeas : Measurable G := by
    have hmodel : Continuous (modelPotential V) := by
      unfold modelPotential quadraticPhase
      fun_prop
    have hcont := (taylor_continuation V r).1.continuous
    have hweightcont : Continuous (weight V δ) := by
      unfold weight
      exact (hcont.comp (continuous_const.prodMk continuous_id)).neg.rexp
    have hgradmeas := TauCeti.measurable_gradient (profileSum D p M δ)
    unfold G
    fun_prop
  have hle : (∫ ξ in A, G ξ) ≤ ∫ ξ, W ξ := by
    have hpoint := ae_restrict_of_forall_mem (μ := volume) hA hbound
    have hint : IntegrableOn G A :=
      hW.integrableOn.mono' hGmeas.aestronglyMeasurable
        (hpoint.mono fun ξ hξ => by rwa [Real.norm_of_nonneg (hG₀ ξ)])
    exact (integral_mono_ae hint hW.integrableOn hpoint).trans
      (setIntegral_le_integral hW (ae_of_all _ hW₀))
  rw [mainField_energy_rescale V r ς hς, hK]
  change δ ^ d * Real.exp (-V.U V.z / (ε : ℝ)) * (∫ ξ in A, G ξ) ≤ _
  calc
    _ ≤ δ ^ d * Real.exp (-V.U V.z / (ε : ℝ)) * (∫ ξ, W ξ) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
      field_simp [hmass.ne']
      ring

/-- For each `l ≤ 2 * M + 1`, the moment of `energyPolynomial` with the squared cutoff on the
rescaled neck differs from its full saddle Gaussian mean by `O(exp(-c/ε))` for some `c > 0`. -/
theorem coefficient_cutoff_removal {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M l : ℕ, l ≤ 2 * M + 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
        ∀ ε : Ioc (0 : ℝ) 1,
          |(∫ ξ in {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
              cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
                eval (WithLp.ofLp ξ) (energyPolynomial (saddleCorrectorData V hS) p M l)
                  ∂saddleGaussian V hS.2.2) -
            gaussMean (saddleAbsHessian V) hS.2.2
              (energyPolynomial (saddleCorrectorData V hS) p M l)| ≤
            C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨hS, _, hmass, hweight, hmeasure, _⟩ := model_measure V
  have hsupp := ((exists_cutoff_pair V r).2 χs χy hχ).2
  let χ : E[d] → ℝ := fun x => cutoff V χs χy (V.z + x)
  have hχcont : Continuous χ := (continuous_cutoff V hχ).comp (by fun_prop)
  have hχrange (x : E[d]) : χ x ∈ Icc (0 : ℝ) 1 := cutoff_mem_Icc V hχ (V.z + x)
  obtain ⟨_, _, _, _, _, _, hsone, _, hyone, _⟩ := hχ
  have hj : 0 < neckj V r :=
    Real.sqrt_pos.mpr (div_pos r.property.pos (mul_pos (by norm_num) hS.1))
  have hscont : Continuous (fun x : E[d] => |saddleS V (V.z + x)|) := by
    unfold saddleS
    fun_prop
  have hycont : Continuous (fun x : E[d] => saddleTransQuad V
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto x)) := by
    unfold saddleTransQuad
    fun_prop
  have hnear : ∀ᶠ x : E[d] in nhds 0,
      |saddleS V (V.z + x)| < neckj V r ∧
        saddleTransQuad V ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto x) <
          (r : ℝ) / 2 := by
    apply (hscont.continuousAt.eventually_lt continuousAt_const ?_).and
      (hycont.continuousAt.eventually_lt continuousAt_const ?_)
    · simpa only [saddleS, add_zero, sub_self, inner_zero_right, abs_zero] using hj
    · simpa only [map_zero, Submodule.coe_zero, saddleTransQuad, WithLp.ofLp_zero,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero] using half_pos r.property.pos
  obtain ⟨b, hb, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hχone (x : E[d]) (hx : ‖x‖ < b) : χ x = 1 := by
    obtain ⟨hs, hy⟩ := hball (by simpa only [dist_zero_right] using hx)
    simp only [χ, cutoff, longitudinalCutoff, transverseCutoff, add_sub_cancel_left,
      hsone _ hs.le, hyone _ hy.le, mul_one]
  let k := (saddleLam V / (2 * Real.pi)) / modelMass V
  have hk : 0 < k := div_pos (div_pos hS.1 (by positivity)) hmass
  have hdensity : saddleGaussian V hS.2.2 = volume.withDensity
      (fun ξ => ENNReal.ofReal (k * Real.exp (-quadraticPhase (saddleAbsHessian V) ξ))) := by
    rw [hmeasure]
    congr 1
    funext ξ
    rw [hweight]
    congr 1
    change _ / modelMass V = k * Real.exp (-modelPhase V ξ)
    dsimp only [k]
    ring
  have hintegral (f : E[d] → ℝ) :
      (∫ ξ, f ξ ∂saddleGaussian V hS.2.2) =
        k * ∫ ξ, f ξ * Real.exp (-quadraticPhase (saddleAbsHessian V) ξ) := by
    rw [hdensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (by unfold quadraticPhase; fun_prop)
      (ae_of_all _ fun ξ => mul_nonneg hk.le (Real.exp_nonneg _)),
      ← integral_const_mul]
    congr 1
    funext ξ
    simp only [smul_eq_mul]
    ring
  refine ⟨hS, fun p hp M l hl => ?_⟩
  let P := energyPolynomial (saddleCorrectorData V hS) p M l
  obtain ⟨C, c, hc, htail⟩ :=
    (polynomial_gaussian_tail (saddleAbsHessian V) hS.2.2 P 1 b zero_lt_one hb).2
      χ hχcont.measurable hχrange hχone
  refine ⟨c, hc, k * C, fun ε => ?_⟩
  have hneck :
      (∫ ξ in {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
          cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
            ∂saddleGaussian V hS.2.2) =
        ∫ ξ, χ (Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
          ∂saddleGaussian V hS.2.2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ hξ
    have hz : cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hξ (hsupp h)
    rw [hz, zero_pow two_ne_zero, zero_mul]
  change |(∫ ξ in {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
      cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
        ∂saddleGaussian V hS.2.2) - gaussMean (saddleAbsHessian V) hS.2.2 P| ≤ _
  rw [hneck, gaussMean_eq_integral]
  change |(∫ ξ, χ (Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
      ∂saddleGaussian V hS.2.2) -
      (∫ ξ, eval (WithLp.ofLp ξ) P ∂saddleGaussian V hS.2.2)| ≤ _
  rw [hintegral, hintegral, ← mul_sub, abs_mul, abs_of_pos hk, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simpa only [neg_one_mul] using htail ε

private theorem memLp_mainField (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsCutoffPair V r χs χy)
    (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (hgrad : ∀ k ξ, HasGradientAt (correctorProfile D p k)
      (leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ) ξ)
    (ε : Ioc (0 : ℝ) 1) :
    MemLp (mainField V r ς χs χy D p M ε) 2 (gibbs V ε) := by
  let δ := Real.sqrt (ε : ℝ)
  have hg := (contDiff_profileSum D p M δ hgrad).continuous_gradient one_ne_zero
  let F : E[d] → E[d] := fun x =>
    cutoff V χs χy x • ((ς / δ) • gradient (profileSum D p M δ) (scaledPoint V ε x))
  have hF : Continuous F := by
    have hscale : Continuous (scaledPoint V ε) := by unfold scaledPoint; fun_prop
    exact (continuous_cutoff V hχ).fun_smul
      (continuous_const.fun_smul (hg.comp hscale))
  obtain ⟨hcompact, hsupp⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  have hsupport : HasCompactSupport F := hcompact.smul_right
  have heq : mainField V r ς χs χy D p M ε = F := by
    funext x
    by_cases hx : x ∈ neck V r
    · simp only [mainField, indicator_of_mem hx, F, smul_smul]
      congr 1
      dsimp only [δ]
      ring
    · have hzero : cutoff V χs χy x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
      simp only [mainField, indicator_of_notMem hx, F, hzero, zero_smul]
  rw [heq]
  exact hF.memLp_of_hasCompactSupport hsupport

/-- For each truncation order, the normalized trial energy differs from `scaledEnergy` by
`O(exp(-c/ε))` for some `c > 0` as `ε` decreases to zero. The error comes from the patch energy and
its cross term with the main field. -/
theorem trial_scaled_energy {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε)
              (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) / saddleK V ε -
            scaledEnergy V r χs χy (saddleCorrectorData V hS) p M ε| ≤
              C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨hS, hpatch⟩ := patch_energy V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hmain⟩ := main_energy_bound V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hgradient⟩ := gradient_trial V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hgrad⟩ := hasGradientAt_correctorProfile V
  obtain ⟨_, _, hmass, _, _, hK⟩ := model_measure V
  refine ⟨hS, fun p hp M => ?_⟩
  obtain ⟨σ, hσ, hpatch⟩ := hpatch p hp
  obtain ⟨A, κ, hpatch⟩ := hpatch M
  obtain ⟨B, ε₀, hε₀, hmain⟩ := hmain p hp M
  let c := σ / 4
  let J := ((κ + d).factorial : ℝ) / (σ / 2) ^ (κ + d)
  let P := |A| / modelMass V * J
  let H := 1 + |B| + P
  have hc : 0 < c := div_pos hσ (by norm_num)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP : 0 ≤ P := mul_nonneg (div_nonneg (abs_nonneg _) hmass.le) hJ
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hPH : P ≤ H := by dsimp only [H]; linarith only [abs_nonneg B]
  have hBH : B ≤ H := by
    dsimp only [H]
    linarith only [le_abs_self B, hP]
  refine ⟨c, hc, 3 * H, ε₀, hε₀, fun ε hεsmall => ?_⟩
  let D := saddleCorrectorData V hS
  let L := mainField V r ς χs χy D p M ε
  let Y := patch Z χs χy D p M ε
  let K := saddleK V ε
  let t := Real.exp (-c / (ε : ℝ))
  have hε := noise_pos ε
  have hδ := Real.sqrt_pos.mpr hε
  have hKpos : 0 < K := by
    dsimp only [K]
    rw [hK]
    positivity
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hε.le)
  have ht₂ : Real.exp (-(σ / 2) / (ε : ℝ)) = t ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  have hmainBound : energyForm V ε L L ≤ K * H := by
    calc
      _ ≤ B * K := hmain ε hεsmall
      _ ≤ H * K := mul_le_mul_of_nonneg_right hBH hKpos.le
      _ = _ := mul_comm _ _
  have hpatchRatio : energyForm V ε Y Y / K ≤ P * t ^ 2 := by
    have hraw : energyForm V ε Y Y ≤
        |A| * (ε : ℝ) ^ (-(κ : ℤ)) *
          Real.exp (-(V.U V.z + σ) / (ε : ℝ)) :=
      (hpatch ε).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
        (Real.exp_nonneg _))
    have hphase : Real.exp (-(V.U V.z + σ) / (ε : ℝ)) =
        Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-(σ / 2) / (ε : ℝ)) *
          Real.exp (-(σ / 2) / (ε : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hpow : (ε : ℝ) ^ (-(κ : ℤ)) / Real.sqrt (ε : ℝ) ^ d ≤
        ((ε : ℝ)⁻¹) ^ (κ + d) := by
      rw [zpow_neg, zpow_natCast, pow_add, inv_pow, inv_pow]
      calc
        _ ≤ ((ε : ℝ) ^ κ)⁻¹ / (ε : ℝ) ^ d := by
          apply div_le_div_of_nonneg_left (by positivity) (pow_pos hε d)
          exact pow_le_pow_left₀ hε.le
            (Real.le_sqrt_self_iff.mpr (noise_le_one ε)) d
        _ = _ := by ring
    have hpoly : ((ε : ℝ)⁻¹) ^ (κ + d) * Real.exp (-(σ / 2) / (ε : ℝ)) ≤ J := by
      simpa only [J, div_eq_mul_inv] using
        TauCeti.pow_mul_exp_neg_mul_le (half_pos hσ) (inv_nonneg.mpr hε.le) (κ + d)
    calc
      _ ≤ (|A| * (ε : ℝ) ^ (-(κ : ℤ)) *
          Real.exp (-(V.U V.z + σ) / (ε : ℝ))) / K :=
        div_le_div_of_nonneg_right hraw hKpos.le
      _ = (|A| / modelMass V) *
          ((ε : ℝ) ^ (-(κ : ℤ)) / Real.sqrt (ε : ℝ) ^ d *
            Real.exp (-(σ / 2) / (ε : ℝ))) *
              Real.exp (-(σ / 2) / (ε : ℝ)) := by
        dsimp only [K]
        rw [hK, hphase]
        field_simp [Real.exp_ne_zero, hmass.ne', hδ.ne']
      _ ≤ (|A| / modelMass V) * J * Real.exp (-(σ / 2) / (ε : ℝ)) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans hpoly
      _ = _ := by rw [ht₂]
  have hpatchBound : energyForm V ε Y Y ≤ (K * H) * t ^ 2 := by
    calc
      _ ≤ P * t ^ 2 * K := (div_le_iff₀ hKpos).mp hpatchRatio
      _ ≤ H * t ^ 2 * K := by gcongr
      _ = _ := by ring
  have hL : MemLp L 2 (gibbs V ε) :=
    memLp_mainField V r ς χs χy hχ D p M (hgrad p hp) ε
  have hsum : MemLp (L + Y) 2 (gibbs V ε) := by
    classical
    let δ := Real.sqrt (ε : ℝ)
    let χ := cutoff V χs χy
    let Q := profileSum D p M δ
    let Ptrial : E[d] → ℝ := fun x => q (ς * saddleS V x)
    let R : E[d] → ℝ := fun x => orientedProfile D p M ς δ (scaledPoint V ε x)
    let u := trial Z χs χy D p M ε
    obtain ⟨hcompact, hsupp⟩ := (exists_cutoff_pair V r).2 χs χy hχ
    have hu : u = Z.ζ + χ * (R - Ptrial) := by
      funext x
      by_cases hx : x ∈ neck V r
      · simp only [u, trial, hx, ite_true]
        rfl
      · have hzero : χ x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
        simp only [u, trial, hx, ite_false, Pi.add_apply, Pi.mul_apply, hzero,
          zero_mul, add_zero]
    have hQ : ContDiff ℝ 1 Q := contDiff_profileSum D p M δ (hgrad p hp)
    have hs : ContDiff ℝ 1 (saddleS V) :=
      (innerSL ℝ (saddleAxis V)).contDiff.comp (contDiff_id.sub contDiff_const)
    have hχdiff : ContDiff ℝ 1 χ := contDiff_one_cutoff V hχ
    have hscale : ContDiff ℝ 1 (scaledPoint V ε) := by unfold scaledPoint; fun_prop
    have hPdiff : ContDiff ℝ 1 Ptrial :=
      (hq.1.of_le (by simp)).comp (contDiff_const.mul hs)
    have hRdiff : ContDiff ℝ 1 R :=
      contDiff_const.add (contDiff_const.mul (hQ.comp hscale))
    have hudiff : ContDiff ℝ 1 u :=
      hu ▸ (Z.contDiff.of_le (by simp)).add (hχdiff.mul (hRdiff.sub hPdiff))
    have hucompact : HasCompactSupport u :=
      hu ▸ Z.hasCompactSupport.add hcompact.mul_right
    have hclassical : MemLp (gradient u) 2 (gibbs V ε) :=
      hucompact.memLp_gradient hudiff
    -- The pointwise splitting transfers integrability from the classical gradient to the sum.
    have hsplit : gradient u = L + Y := funext fun x => hgradient p hp M ε x
    rwa [hsplit] at hclassical
  have hY : MemLp Y 2 (gibbs V ε) := by
    simpa only [add_sub_cancel_left] using hsum.sub hL
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1
    (E := E[d]) (gibbs V ε) L Y hL hY).2
  have hcross : |energyForm V ε L Y| ≤
      Real.sqrt (energyForm V ε L L) * Real.sqrt (energyForm V ε Y Y) := by
    simp only [energyForm, abs_mul, abs_of_pos hε, real_inner_self_eq_norm_sq,
      Real.sqrt_mul hε.le]
    calc
      _ ≤ (ε : ℝ) * ∫ x, |⟪L x, Y x⟫| ∂gibbs V ε :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := gibbs V ε) (fun x => ⟪L x, Y x⟫)) hε.le
      _ ≤ (ε : ℝ) * (Real.sqrt (∫ x, ‖L x‖ ^ 2 ∂gibbs V ε) *
          Real.sqrt (∫ x, ‖Y x‖ ^ 2 ∂gibbs V ε)) :=
        mul_le_mul_of_nonneg_left hcs hε.le
      _ = _ := by
        nth_rw 1 [← Real.mul_self_sqrt hε.le]
        ring
  have hcrossBound : |energyForm V ε L Y| ≤ K * H * t := by
    calc
      _ ≤ Real.sqrt (K * H) * Real.sqrt ((K * H) * t ^ 2) :=
        hcross.trans (mul_le_mul (Real.sqrt_le_sqrt hmainBound)
          (Real.sqrt_le_sqrt hpatchBound) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg hKpos.le hH), Real.sqrt_sq ht, ← mul_assoc,
          Real.mul_self_sqrt (mul_nonneg hKpos.le hH)]
  have hpatchSmall : energyForm V ε Y Y ≤ K * H * t :=
    hpatchBound.trans (mul_le_mul_of_nonneg_left
      (by simpa only [sq] using mul_le_of_le_one_right ht ht₁) (mul_nonneg hKpos.le hH))
  have hexpand := energyForm_add_add_self V ε hL hY
  have hscaled : energyForm V ε L L / K = scaledEnergy V r χs χy D p M ε := by
    dsimp only [L, K]
    rw [mainField_energy_rescale V r ς hς, hK]
    unfold scaledEnergy
    field_simp [hδ.ne', Real.exp_ne_zero, hmass.ne']
  change |energyForm V ε (L + Y) (L + Y) / K - scaledEnergy V r χs χy D p M ε| ≤ _
  rw [← hscaled, ← sub_div, hexpand]
  have hYY₀ : 0 ≤ energyForm V ε Y Y := by
    unfold energyForm
    exact mul_nonneg hε.le (integral_nonneg fun x => real_inner_self_nonneg)
  calc
    _ = |2 * energyForm V ε L Y + energyForm V ε Y Y| / K := by
      rw [abs_div, abs_of_pos hKpos]
      congr 2
      ring
    _ ≤ (2 * |energyForm V ε L Y| + energyForm V ε Y Y) / K := by
      apply div_le_div_of_nonneg_right _ hKpos.le
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg hYY₀] using abs_add_le (2 * energyForm V ε L Y) (energyForm V ε Y Y)
    _ ≤ (2 * (K * H * t) + K * H * t) / K := by
      gcongr
    _ = _ := by dsimp only [t]; field_simp [hKpos.ne']; ring

/-- For a profile of order `M`, replacing the weight in `scaledEnergy` by its degree `2 * M + 1`
Taylor polynomial gives an error of `O(ε^(M+1))` as `ε` decreases to zero. -/
theorem integrated_weight_remainder {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (_hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (_hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (_hq : IsNeckProfile (neckj V r) q)
    (_Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |scaledEnergy V r χs χy (saddleCorrectorData V hS) p M ε -
          taylorEnergy V r χs χy (saddleCorrectorData V hS) p M (2 * M + 1) ε| ≤
            C * (ε : ℝ) ^ (M + 1) := by
  classical
  obtain ⟨hS, hgrad⟩ := hasGradientAt_correctorProfile V
  obtain ⟨_, _, hmass, hweight, _, _⟩ := model_measure V
  refine ⟨hS, fun p hp M => ?_⟩
  let D := saddleCorrectorData V hS
  let L := 2 * M + 1
  let n := 3 * (L + 1)
  obtain ⟨A, hR⟩ := weight_remainder V r L
  obtain ⟨P, hP⟩ := exists_profileSum_gradient_majorant D p M (hgrad p hp)
  -- A scalar polynomial absorbs the radial factor in the weight estimate.
  let Q : MvPolynomial (Fin d) ℝ := (C 2 * (1 + ∑ i, X i ^ 2)) ^ n * P
  have hQ (ξ : E[d]) :
      (1 + ‖ξ‖) ^ n * |eval (WithLp.ofLp ξ) P| ≤ |eval (WithLp.ofLp ξ) Q| := by
    have hrad : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖ξ‖ - 1)]
    have heval : eval (WithLp.ofLp ξ) Q =
        (2 * (1 + ‖ξ‖ ^ 2)) ^ n * eval (WithLp.ofLp ξ) P := by
      simp only [Q, map_mul, map_pow, eval_C, map_add, map_one, map_sum, eval_X,
        EuclideanSpace.real_norm_sq_eq]
    rw [heval, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (1 + ‖ξ‖ ^ 2)) ^ n)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hrad n) (abs_nonneg _)
  let c := saddleLam V / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg hS.1.le (by positivity)
  let W := fun ξ : E[d] =>
    c * (|eval (WithLp.ofLp ξ) Q| * Real.exp (-(7 / 8) * modelPhase V ξ))
  have hW : Integrable W :=
    ((polynomial_gaussian_integrable _ hS.2.2 Q (7 / 8) (by norm_num)).1).const_mul c
  have hW₀ (ξ : E[d]) : 0 ≤ W ξ := by dsimp only [W]; positivity
  refine ⟨(modelMass V)⁻¹ * (|A| * ∫ ξ, W ξ), 1, zero_lt_one, fun ε _ => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  have hδpos : 0 < δ := Real.sqrt_pos.mpr (noise_pos ε)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨hδpos.le, Real.sqrt_le_one.mpr (noise_le_one ε)⟩
  let N := {ξ : E[d] | V.z + δ • ξ ∈ neck V r}
  have hNmeas : MeasurableSet N := (isOpen_neck V r).measurableSet.preimage (by fun_prop)
  let χ := fun ξ : E[d] => cutoff V χs χy (V.z + δ • ξ)
  let T := fun ξ : E[d] => ∑ j ∈ Finset.range (L + 1),
    δ ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j)
  let G := fun ξ : E[d] =>
    χ ξ ^ 2 * Real.exp (-modelPotential V ξ) * weight V δ ξ *
      ‖gradient (profileSum D p M δ) ξ‖ ^ 2
  let H := fun ξ : E[d] =>
    χ ξ ^ 2 * Real.exp (-modelPotential V ξ) * T ξ *
      ‖gradient (profileSum D p M δ) ξ‖ ^ 2
  have hχcont : Continuous χ := (continuous_cutoff V hχ).comp (by fun_prop)
  have hχcompact : HasCompactSupport χ := by
    obtain ⟨hcompact, _⟩ := (exists_cutoff_pair V r).2 χs χy hχ
    exact hcompact.comp_homeomorph
      ((Homeomorph.smulOfNeZero δ hδpos.ne').trans (Homeomorph.addLeft V.z))
  have hgcont := (contDiff_profileSum D p M δ (hgrad p hp)).continuous_gradient one_ne_zero
  have hint (w : E[d] → ℝ) (hw : Continuous w) :
      Integrable (fun ξ => χ ξ ^ 2 * Real.exp (-modelPotential V ξ) * w ξ *
        ‖gradient (profileSum D p M δ) ξ‖ ^ 2) := by
    have hmodel : Continuous (modelPotential V) := by
      unfold modelPotential quadraticPhase
      fun_prop
    have hcont : Continuous (fun ξ => χ ξ ^ 2 * Real.exp (-modelPotential V ξ) * w ξ *
        ‖gradient (profileSum D p M δ) ξ‖ ^ 2) := by fun_prop
    apply hcont.integrable_of_hasCompactSupport
    have hχsq : HasCompactSupport (fun ξ => χ ξ ^ 2) :=
      hχcompact.comp_left (g := fun a : ℝ => a ^ 2) (by norm_num)
    exact ((hχsq.mul_right (f' := fun ξ => Real.exp (-modelPotential V ξ))).mul_right
      (f' := w)).mul_right (f' := fun ξ => ‖gradient (profileSum D p M δ) ξ‖ ^ 2)
  have hG : Integrable G := hint (weight V δ) (by
    unfold weight
    exact ((taylor_continuation V r).1.continuous.comp
      (continuous_const.prodMk continuous_id)).neg.rexp)
  have hH : Integrable H := hint T (by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul
      ((weightPoly D.P j).continuous_eval.comp (PiLp.continuous_ofLp 2 _)))
  have hbound (ξ : E[d]) (hξ : ξ ∈ N) : |G ξ - H ξ| ≤ |A| * δ ^ (L + 1) * W ξ := by
    have hcut : χ ξ ^ 2 ≤ 1 :=
      pow_le_one₀ (cutoff_mem_Icc V hχ _).1 (cutoff_mem_Icc V hχ _).2
    have hrem : |weight V δ ξ - T ξ| ≤
        |A| * δ ^ (L + 1) * (1 + ‖ξ‖) ^ n * Real.exp (modelPhase V ξ / 8) := by
      exact (hR ε ξ hξ).trans (by
        change A * δ ^ (L + 1) * (1 + ‖ξ‖) ^ n * _ ≤ _
        gcongr
        exact le_abs_self A)
    have hpξ := hP δ hδ ξ
    change ‖gradient (profileSum D p M δ) ξ‖ ^ 2 ≤
      leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 *
        |eval (WithLp.ofLp ξ) P| at hpξ
    have hdiff : G ξ - H ξ =
        χ ξ ^ 2 * Real.exp (-modelPotential V ξ) * (weight V δ ξ - T ξ) *
          ‖gradient (profileSum D p M δ) ξ‖ ^ 2 := by dsimp only [G, H]; ring
    rw [hdiff, abs_mul, abs_mul,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)),
      abs_of_nonneg (sq_nonneg ‖gradient (profileSum D p M δ) ξ‖)]
    calc
      _ ≤ 1 * Real.exp (-modelPotential V ξ) *
          (|A| * δ ^ (L + 1) * (1 + ‖ξ‖) ^ n * Real.exp (modelPhase V ξ / 8)) *
          (leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 *
            |eval (WithLp.ofLp ξ) P|) := by gcongr
      _ = |A| * δ ^ (L + 1) *
          ((Real.exp (-modelPotential V ξ) *
            leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2) *
            Real.exp (modelPhase V ξ / 8) *
            ((1 + ‖ξ‖) ^ n * |eval (WithLp.ofLp ξ) P|)) := by ring
      _ ≤ |A| * δ ^ (L + 1) *
          (c * Real.exp (-modelPhase V ξ) * Real.exp (modelPhase V ξ / 8) *
            |eval (WithLp.ofLp ξ) Q|) := by rw [hweight]; gcongr; exact hQ ξ
      _ = _ := by
        dsimp only [W]
        rw [show -(7 / 8 : ℝ) * modelPhase V ξ =
          -modelPhase V ξ + modelPhase V ξ / 8 by ring, Real.exp_add]
        ring
  have hintegral : |(∫ ξ in N, G ξ) - ∫ ξ in N, H ξ| ≤
      |A| * δ ^ (L + 1) * ∫ ξ, W ξ := by
    rw [← integral_sub hG.integrableOn hH.integrableOn]
    calc
      _ ≤ ∫ ξ in N, |A| * δ ^ (L + 1) * W ξ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_of_norm_le (f := fun ξ => G ξ - H ξ)
            ((hW.const_mul (|A| * δ ^ (L + 1))).integrableOn)
            (ae_restrict_of_forall_mem hNmeas fun ξ hξ => by
              simpa only [Real.norm_eq_abs] using hbound ξ hξ)
      _ ≤ ∫ ξ, |A| * δ ^ (L + 1) * W ξ :=
        setIntegral_le_integral (hW.const_mul _) (ae_of_all _ fun ξ => by positivity)
      _ = _ := integral_const_mul _ _
  have hpower : δ ^ (L + 1) = (ε : ℝ) ^ (M + 1) := by
    rw [show L + 1 = 2 * (M + 1) by dsimp only [L]; omega,
      pow_mul, Real.sq_sqrt (noise_pos ε).le]
  change |(modelMass V)⁻¹ * (∫ ξ in N, G ξ) -
    (modelMass V)⁻¹ * (∫ ξ in N, H ξ)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hmass.le)]
  calc
    _ ≤ (modelMass V)⁻¹ * (|A| * δ ^ (L + 1) * ∫ ξ, W ξ) :=
      mul_le_mul_of_nonneg_left hintegral (inv_nonneg.mpr hmass.le)
    _ = _ := by rw [hpower]; ring

end EyringKramer.CorrectorAnalysis

end
