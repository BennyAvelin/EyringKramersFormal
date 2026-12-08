/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Correctors.Algebra.Frame
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
import EyringKramer.Multiwell.LocalSaddle.TrialPatch
import EyringKramer.Multiwell.LocalSaddle.ResidualCoercivity
import EyringKramer.Lib.FunctionalAnalysis.DirichletOrthogonality
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Multiwell.LocalSaddle.ProfileCalculus
import EyringKramer.Multiwell.LocalSaddle.GaussianBounds
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.PolynomialMajorants
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-! # Trial energy comparison and the exponentially small patch

The rescaling and Gaussian majorant adapt the Apache-2.0 proof in
`Correctors/Analysis/Energy.lean` to a single saddle box with the bare energy scale.
-/

public noncomputable section

open MeasureTheory Set MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

/-- Factor the finite profile gradient through the leading Gaussian derivative. -/
theorem profile_field_eq (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) (n : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑ k ∈ Finset.range (n + 1), t ^ k • gradient (profile F.data p k) ξ) =
      profileDerivative z.lam ⟪ξ, z.axis⟫ •
        ∑ k ∈ Finset.range (n + 1), t ^ k •
          evalVec (correctorField F.data p k) ξ := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [((profile_gradient F p hp).1 k ξ).gradient, smul_comm]
  rfl

/-- Rescale the main-field energy to the centered saddle coordinates. -/
theorem main_energy_rescale (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (ε : Ioc (0 : ℝ) 1) :
    gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε) =
      (Real.sqrt (ε : ℝ)) ^ d * Real.exp (-L.H / (ε : ℝ)) *
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) |
            z.val + Real.sqrt (ε : ℝ) • ξ ∈ N.domain},
          χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
            Real.exp (-quadraticTerm U.U z.val ξ) *
              normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ *
                ‖∑ k ∈ Finset.range (n + 1), (Real.sqrt (ε : ℝ)) ^ k •
                  gradient (profile F.data p k) ξ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let δ := Real.sqrt (ε : ℝ)
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  let g := mainField F p χ n ε
  let f := fun x => gibbsDensity U.U ε x * ⟪g x, g x⟫
  let A := {ξ : E | z.val + δ • ξ ∈ N.domain}
  let G := fun ξ : E => χ (z.val + δ • ξ) ^ 2 *
    Real.exp (-quadraticTerm U.U z.val ξ) * normalizedWeight U.U z.val δ ξ *
      ‖∑ k ∈ Finset.range (n + 1), δ ^ k • gradient (profile F.data p k) ξ‖ ^ 2
  have hN := (affine_trace_class N).choose.measurableSet
  have hA : MeasurableSet A := hN.preimage (by fun_prop)
  have hrescale : (∫ x, N.domain.indicator f x) =
      δ ^ d * ∫ ξ, N.domain.indicator f (z.val + δ • ξ) := by
    exact CorrectorAnalysis.integral_eq_pow_mul_integral_add_smul
      (N.domain.indicator f) z.val hδ
  have hρ (ξ : E) : gibbsDensity U.U ε (z.val + δ • ξ) =
      Real.exp (-L.H / (ε : ℝ)) * Real.exp (-quadraticTerm U.U z.val ξ) *
        normalizedWeight U.U z.val δ ξ :=
    gibbsDensity_saddle_rescale F ε ξ
  have hscaled : (fun ξ : E => (ε : ℝ) * N.domain.indicator f (z.val + δ • ξ)) =
      fun ξ => Real.exp (-L.H / (ε : ℝ)) * A.indicator G ξ := by
    funext ξ
    by_cases hξ : ξ ∈ A
    · have hneck : z.val + δ • ξ ∈ N.domain := hξ
      have hpoint : δ⁻¹ • (z.val + δ • ξ - z.val) = ξ := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      simp only [f, g, mainField, indicator_of_mem hξ, indicator_of_mem hneck,
        real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, div_pow, hρ, G]
      dsimp only [δ] at hpoint
      rw [hpoint]
      change (ε : ℝ) * (_ * (χ _ ^ 2 / δ ^ 2 * _)) = _
      rw [hδsq]
      field_simp [ε.property.1.ne']
      ring
    · have hneck : z.val + δ • ξ ∉ N.domain := hξ
      simp only [indicator_of_notMem hξ, indicator_of_notMem hneck, mul_zero]
  rw [gibbsEnergyOn, gibbs_eq_withDensity, restrict_withDensity hN,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity U.smooth.continuous ε).aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
  change (ε : ℝ) * (∫ x in N.domain, f x) =
    δ ^ d * Real.exp (-L.H / (ε : ℝ)) * ∫ ξ in A, G ξ
  rw [← integral_indicator hN, hrescale, mul_left_comm, ← integral_const_mul,
    hscaled, integral_const_mul, integral_indicator hA, mul_assoc]

private theorem main_energy_bound (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : Ioc (0 : ℝ) 1,
      gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε) ≤
        B * energyScale d L.H ε := by
  obtain ⟨P, hP⟩ :=
    CorrectorAnalysis.exists_sum_pow_smul_evalVec_sq_le (correctorField F.data p) n
  let c := z.lam / (2 * Real.pi)
  let W := fun ξ : EuclideanSpace ℝ (Fin d) =>
    c * (|eval (WithLp.ofLp ξ) P| * Real.exp (-(7 / 8) * precisionQuadratic z.precision ξ))
  have hc : 0 ≤ c := div_nonneg F.lam_pos.le (by positivity)
  have hW : Integrable W :=
    (((gaussian_normalization_moments_tails z.precision F.posDef).1 (7 / 8)
      (by norm_num)).2.1 P).const_mul c
  have hW₀ (ξ) : 0 ≤ W ξ :=
    mul_nonneg hc (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
  refine ⟨(∫ ξ, W ξ) + 1, by positivity, fun ε => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ε.property.2⟩
  let A := {ξ : EuclideanSpace ℝ (Fin d) | z.val + δ • ξ ∈ N.domain}
  let G := fun ξ : EuclideanSpace ℝ (Fin d) => χ (z.val + δ • ξ) ^ 2 *
    Real.exp (-quadraticTerm U.U z.val ξ) * normalizedWeight U.U z.val δ ξ *
      ‖∑ k ∈ Finset.range (n + 1), δ ^ k • gradient (profile F.data p k) ξ‖ ^ 2
  have hA : MeasurableSet A :=
    (affine_trace_class N).choose.measurableSet.preimage (by fun_prop)
  have hG₀ (ξ) : 0 ≤ G ξ := by dsimp only [G, normalizedWeight]; positivity
  have hbound (ξ) (hξ : ξ ∈ A) : G ξ ≤ W ξ := by
    have hθ : normalizedWeight U.U z.val δ ξ ≤
        Real.exp (precisionQuadratic z.precision ξ / 8) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        (((saddle_weight_remainder N F).2.1 ε ξ hξ).1 δ ⟨hδ.1, le_rfl⟩))
    have hcut : χ (z.val + δ • ξ) ^ 2 ≤ 1 :=
      pow_le_one₀ (hχ.2.1 _).1 (hχ.2.1 _).2
    have hpoly := hP δ hδ ξ
    have hgrad : ‖∑ k ∈ Finset.range (n + 1),
        δ ^ k • gradient (profile F.data p k) ξ‖ ^ 2 ≤
        profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2 * |eval (WithLp.ofLp ξ) P| := by
      rw [profile_field_eq F p hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
    calc
      G ξ ≤ 1 * Real.exp (-quadraticTerm U.U z.val ξ) *
          Real.exp (precisionQuadratic z.precision ξ / 8) *
            (profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2 * |eval (WithLp.ofLp ξ) P|) := by
        dsimp only [G]
        gcongr
        exact Real.exp_nonneg _
      _ = (Real.exp (-quadraticTerm U.U z.val ξ) *
          profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2) *
            (Real.exp (precisionQuadratic z.precision ξ / 8) * |eval (WithLp.ofLp ξ) P|) :=
        by ring
      _ = W ξ := by
        rw [(leading_gaussian_density F p hp).1]
        dsimp only [W, c]
        rw [show -(7 / 8 : ℝ) * precisionQuadratic z.precision ξ =
          -precisionQuadratic z.precision ξ + precisionQuadratic z.precision ξ / 8 by ring,
          Real.exp_add]
        ring
  have hle : (∫ ξ in A, G ξ) ≤ ∫ ξ, W ξ := by
    exact (integral_mono_of_nonneg (ae_of_all _ hG₀) hW.integrableOn
      (ae_restrict_of_forall_mem hA hbound)).trans
        (setIntegral_le_integral hW (ae_of_all _ hW₀))
  have hscale : δ ^ d = (ε : ℝ) ^ ((d : ℝ) / 2) := by
    dsimp only [δ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ε.property.1.le]
    congr 1
    ring
  rw [main_energy_rescale]
  change δ ^ d * Real.exp (-L.H / (ε : ℝ)) * (∫ ξ in A, G ξ) ≤ _
  rw [hscale]
  have hK : 0 ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / (ε : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
  calc
    _ ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / (ε : ℝ)) * (∫ ξ, W ξ) :=
      mul_le_mul_of_nonneg_left hle hK
    _ ≤ ((∫ ξ, W ξ) + 1) * energyScale d L.H ε := by
      dsimp only [energyScale]
      nlinarith only [hK]

private theorem main_patch_memLp (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ)
    (ε : Ioc (0 : ℝ) 1) :
    MemLp (mainField F p χ n ε) 2 ((gibbs U.U ε).restrict N.domain) ∧
      MemLp (patchField N F p χ n ε) 2 ((gibbs U.U ε).restrict N.domain) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hg (k : ℕ) : Continuous (gradient (profile F.data p k)) :=
    (profile_gradient_contDiff F p hp k).continuous
  have hmain : Continuous (mainField F p χ n ε) := by
    unfold mainField
    apply Continuous.fun_smul (hχ.1.continuous.div_const _)
    apply continuous_finsetSum
    intro k _
    exact continuous_const.fun_smul ((hg k).comp (by fun_prop))
  have hQ : Continuous (profileSum F.data p n (Real.sqrt (ε : ℝ))) := by
    unfold profileSum
    apply continuous_finsetSum
    intro k _
    apply continuous_const.fun_mul
    exact (show Differentiable ℝ (profile F.data p k) from fun ξ =>
      ((profile_gradient F p hp).1 k ξ).differentiableAt).continuous
  have hpatch : Continuous (patchField N F p χ n ε) := by
    have heq : patchField N F p χ n ε = fun x =>
        (1 - χ x) • gradient (lifting N) x +
          (profileSum F.data p n (Real.sqrt (ε : ℝ))
            ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x) • gradient χ x := by
      funext x
      rw [patchField, (trial_variation_and_gradient N F p hp χ hχ n ε).2 x]
      abel
    rw [heq]
    exact ((continuous_const.sub hχ.1.continuous).smul
      ((lifting_contDiff_one N).continuous_gradient one_ne_zero)).add
        (((hQ.comp (by fun_prop)).sub (lifting_contDiff_one N).continuous).smul
          (hχ.1.continuous_gradient (by simp)))
  let K := {x : E | U.U x ≤ L.H + 2 * N.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hN := (affine_trace_class N).choose.measurableSet
  have hNK := box_subset_potential_sublevel N
  exact ⟨hmain.continuousOn.memLp_restrict_of_subset_isCompact hK hN hNK 2,
    hpatch.continuousOn.memLp_restrict_of_subset_isCompact hK hN hNK 2⟩

/-- The leading field has the saddle energy scale; the patch and its cross term have a
strict exponential gap, uniformly over the noise interval. -/
theorem leading_field_energy_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε) ≤
        C * energyScale d L.H ε ∧
      |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
          (gradient (trial N F p χ n ε)) -
        gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε)| ≤
          C * Real.exp (-(L.H + c) / ε) := by
  obtain ⟨B, hB, hmain⟩ := main_energy_bound N F p hp χ hχ n
  obtain ⟨A, σ, hA, hσ, hpatch⟩ := patch_energy_bound N F p hp χ hχ n
  refine ⟨B + 2 * A, σ / 2, by positivity, half_pos hσ, fun ε => ?_⟩
  constructor
  · exact (hmain ε).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity))
        (mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)))
  let g := mainField F p χ n ε
  let b := patchField N F p χ n ε
  let μ := (gibbs U.U ε).restrict N.domain
  let t := Real.exp (-(σ / 2) / (ε : ℝ))
  have ht : 0 < t := Real.exp_pos _
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hσ).le) ε.property.1.le)
  obtain ⟨hg, hb⟩ := main_patch_memLp N F p hp χ hχ n ε
  have hgg := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ g g hg hg).1
  have hgb := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ g b hg hb).1
  have hbb := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ b b hb hb).1
  have hsplit : gradient (trial N F p χ n ε) = g + b := by
    funext x
    dsimp only [g, b, patchField, Pi.add_apply]
    abel
  have hexpand : gibbsEnergyOn U.U ε N.domain (g + b) (g + b) -
      gibbsEnergyOn U.U ε N.domain g g =
        2 * gibbsEnergyOn U.U ε N.domain g b + gibbsEnergyOn U.U ε N.domain b b := by
    simp only [gibbsEnergyOn, Pi.add_apply, real_inner_add_add_self]
    have hsum : Integrable (fun x => ⟪g x, g x⟫ + 2 * ⟪g x, b x⟫) μ :=
      hgg.fun_add (hgb.const_mul 2)
    rw [integral_add hsum hbb, integral_add hgg (hgb.const_mul 2), integral_const_mul]
    ring
  have hcross : 2 * |gibbsEnergyOn U.U ε N.domain g b| ≤
      t * gibbsEnergyOn U.U ε N.domain g g +
        t⁻¹ * gibbsEnergyOn U.U ε N.domain b b := by
    have hnormg : Integrable (fun x => ‖g x‖ ^ 2) μ := by
      simpa only [real_inner_self_eq_norm_sq] using hgg
    have hnormb : Integrable (fun x => ‖b x‖ ^ 2) μ := by
      simpa only [real_inner_self_eq_norm_sq] using hbb
    have hnormneg : Integrable (fun x => ‖-b x‖ ^ 2) μ := by
      simpa only [norm_neg] using hnormb
    have hone (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ (1 : ℝ) := zero_le_one
    have hpos := TauCeti.integral_mul_inner_le (G := b) (η := g) hone
      (by simpa only [one_mul] using hnormg)
      (by simpa only [one_mul] using hnormb) ht
    have hneg := TauCeti.integral_mul_inner_le (G := fun x => -b x) (η := g) hone
      (by simpa only [one_mul] using hnormg)
      (by simpa only [one_mul] using hnormneg) ht
    simp only [one_mul] at hpos
    simp only [one_mul, inner_neg_left, integral_neg, norm_neg] at hneg
    have hcomm : (∫ x, ⟪b x, g x⟫ ∂μ) = ∫ x, ⟪g x, b x⟫ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    have hinv : 1 / (2 * t) = t⁻¹ / 2 := by rw [div_mul_eq_div_div_swap, one_div]
    rw [hcomm, hinv] at hpos hneg
    have hpair := abs_le.mpr ⟨neg_le.mp hneg, hpos⟩
    simp only [gibbsEnergyOn, abs_mul, abs_of_pos ε.property.1,
      real_inner_self_eq_norm_sq]
    dsimp only [μ] at hpair
    nlinarith only [mul_le_mul_of_nonneg_left hpair ε.property.1.le]
  let W := Real.exp (-(L.H + σ / 2) / (ε : ℝ))
  have hphase : Real.exp (-(L.H + σ) / (ε : ℝ)) = t * W := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmain' : t * gibbsEnergyOn U.U ε N.domain g g ≤ B * W := by
    have hpow : (ε : ℝ) ^ ((d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one ε.property.1.le ε.property.2 (by positivity)
    have henergy := (hmain ε).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) hB.le)
    have hphase' : t * Real.exp (-L.H / (ε : ℝ)) = W := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ t * (B * (1 * Real.exp (-L.H / (ε : ℝ)))) :=
        mul_le_mul_of_nonneg_left henergy ht.le
      _ = B * W := by rw [one_mul, mul_left_comm, hphase']
  have hpatch' : gibbsEnergyOn U.U ε N.domain b b ≤ A * (t * W) := by
    simpa only [hphase] using hpatch ε
  have hpatch₀ : 0 ≤ gibbsEnergyOn U.U ε N.domain b b := by
    unfold gibbsEnergyOn
    exact mul_nonneg ε.property.1.le
      (integral_nonneg fun x => real_inner_self_nonneg)
  have hpatch₁ : gibbsEnergyOn U.U ε N.domain b b ≤ A * W :=
    hpatch'.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_nonneg _) ht₁) hA.le)
  have hpatch₂ : t⁻¹ * gibbsEnergyOn U.U ε N.domain b b ≤ A * W := by
    calc
      _ ≤ t⁻¹ * (A * (t * W)) :=
        mul_le_mul_of_nonneg_left hpatch' (inv_nonneg.mpr ht.le)
      _ = A * W := by field_simp
  rw [hsplit, hexpand]
  calc
    _ ≤ 2 * |gibbsEnergyOn U.U ε N.domain g b| +
        gibbsEnergyOn U.U ε N.domain b b := by
      simpa only [abs_mul, abs_two, abs_of_nonneg hpatch₀] using
        abs_add_le (2 * gibbsEnergyOn U.U ε N.domain g b)
          (gibbsEnergyOn U.U ε N.domain b b)
    _ ≤ (B + 2 * A) * W := by linarith only [hcross, hmain', hpatch₁, hpatch₂]

/-- The trial energy excess is the difference energy and has order `ε ^ (n + 1)`. -/
theorem trial_energy_error {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : IsBoxCutoff N χ) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m)))
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
        MemVariation N v g →
        (∀ (w : (EuclideanSpace ℝ (Fin d)) → ℝ)
          (h : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
          MemVariation N w h →
          gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + g x))
              ((fun x => gradient (lifting N) x + g x)) ≤
            gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + h x))
              ((fun x => gradient (lifting N) x + h x))) →
        0 ≤ gibbsEnergyOn U.U ε (N.domain) (gradient (trial N F p χ n ε))
            (gradient (trial N F p χ n ε)) -
          gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + g x))
            ((fun x => gradient (lifting N) x + g x)) ∧
        gibbsEnergyOn U.U ε (N.domain) (gradient (trial N F p χ n ε))
            (gradient (trial N F p χ n ε)) -
          gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + g x))
            ((fun x => gradient (lifting N) x + g x)) =
          gibbsEnergyOn U.U ε (N.domain)
            ((fun x => gradient (trial N F p χ n ε) x -
              ((fun x => gradient (lifting N) x + g x)) x))
            ((fun x => gradient (trial N F p χ n ε) x -
              ((fun x => gradient (lifting N) x + g x)) x)) ∧
        gibbsEnergyOn U.U ε (N.domain) (gradient (trial N F p χ n ε))
            (gradient (trial N F p χ n ε)) -
          gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + g x))
            ((fun x => gradient (lifting N) x + g x)) ≤
          C * (ε:ℝ) ^ (n + 1) * (energyScale d L.H ε) := by
  obtain ⟨C, hC, hres⟩ := trial_residual_bound N F p hp χ hχ A hA n
  obtain ⟨_, _, hweighted⟩ := variation_all_minima_coercivity N A hA 1 zero_lt_one
  refine ⟨C ^ 2, sq_pos_of_pos hC, ?_⟩
  intro ε v g hv hmin
  let E := EuclideanSpace ℝ (Fin d)
  let μ := (gibbs U.U ε).restrict N.domain
  let H : Submodule ℝ ((E → ℝ) × (E → E)) :=
    { carrier := {J | MemLp J.2 2 μ}
      zero_mem' := MemLp.zero
      add_mem' := fun hJ hK => hJ.add hK
      smul_mem' := fun c _ hJ => hJ.const_smul c }
  let V : Submodule ℝ ((E → ℝ) × (E → E)) :=
    { carrier := {J | MemVariation N J.1 J.2}
      zero_mem' := ⟨isWeakGradient_zero, MemLp.zero, MemLp.zero,
        ae_of_all _ fun _ _ => rfl⟩
      add_mem' := by
        intro J K hJ hK
        obtain ⟨hJw, hJv, hJg, hJ0⟩ := (memVariation_iff N _ _).mp hJ
        obtain ⟨hKw, hKv, hKg, hK0⟩ := (memVariation_iff N _ _).mp hK
        refine ⟨hJw.add hKw, hJv.add hKv, hJg.add hKg, ?_⟩
        filter_upwards [hJ0, hK0] with x hxJ hxK hx
        exact show J.1 x + K.1 x = 0 by rw [hxJ hx, hxK hx, add_zero]
      smul_mem' := by
        intro c J hJ
        obtain ⟨hJw, hJv, hJg, hJ0⟩ := (memVariation_iff N _ _).mp hJ
        refine ⟨hJw.const_smul c, hJv.const_smul c, hJg.const_smul c, ?_⟩
        filter_upwards [hJ0] with x hxJ hx
        exact show c • J.1 x = 0 by rw [hxJ hx, smul_zero] }
  let S := V.comap H.subtype
  have hLp (w : E → ℝ) (k : E → E) (hw : MemVariation N w k) : MemLp k 2 μ :=
    ((hweighted ε w k hw).1.1.2.2).restrict N.domain
  let toL2 : H →ₗ[ℝ] Lp E 2 μ :=
    { toFun := fun J => J.property.toLp J.val.2
      map_add' := fun J K => MemLp.toLp_add J.property K.property
      map_smul' := fun c J => MemLp.toLp_const_smul c J.property }
  let a : LinearMap.BilinForm ℝ H :=
    (ε : ℝ) • (innerₗ (Lp E 2 μ)).compl₁₂ toL2 toL2
  have happ (J K : H) : a J K = gibbsEnergyOn U.U ε N.domain J.val.2 K.val.2 := by
    change (ε : ℝ) * ⟪toL2 J, toL2 K⟫ = _
    rw [L2.inner_def, gibbsEnergyOn]
    congr 1
    apply integral_congr_ae
    filter_upwards [J.property.coeFn_toLp, K.property.coeFn_toLp] with x hxJ hxK
    change ⟪J.property.toLp J.val.2 x, K.property.toLp K.val.2 x⟫ = _
    rw [hxJ, hxK]
  have ha : a.IsPosSemidef := by
    apply LinearMap.BilinForm.IsPosSemidef.smul _ ε.property.1.le
    refine ⟨⟨fun J K => ?_⟩, ⟨fun J => ?_⟩⟩
    · exact (isSymm_inner).eq (toL2 J) (toL2 K)
    · exact (isNonneg_inner).nonneg (toL2 J)
  have hN := (affine_trace_class N).choose.measurableSet
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hP : MemLp (gradient (lifting N)) 2 μ :=
    (lifting_contDiff_one N).continuous_gradient one_ne_zero |>.continuousOn
      |>.memLp_restrict_of_subset_isCompact (Geometry.isCompact_sublevel U _)
        hN (box_subset_potential_sublevel N) 2
  have htrial := (trial_variation_and_gradient N F p hp χ hχ n ε).1
  let P : H := ⟨(lifting N, gradient (lifting N)), hP⟩
  let Q : H := P + ⟨(v, g), hLp v g hv⟩
  let T : H := P + ⟨((fun x => trial N F p χ n ε x - lifting N x),
    (fun x => gradient (trial N F p χ n ε) x - gradient (lifting N) x)), hLp _ _ htrial⟩
  have hT : T.val.2 = gradient (trial N F p χ n ε) := by
    funext x
    exact add_sub_cancel _ _
  have hQg : Q.val.2 = fun x => gradient (lifting N) x + g x := rfl
  have hQ : Q - P ∈ S := by
    change (P + ⟨(v, g), hLp v g hv⟩ - P).val ∈ V
    rw [add_sub_cancel_left]
    exact hv
  have hTmem : T - P ∈ S := by
    change (T - P).val ∈ V
    dsimp only [T]
    rw [add_sub_cancel_left]
    exact htrial
  have hmin' (J : H) (hJ : J - P ∈ S) : a Q Q ≤ a J J := by
    have hj : MemVariation N (J.val.1 - lifting N) (J.val.2 - gradient (lifting N)) := hJ
    have hm := hmin _ _ hj
    have heq : (fun x => gradient (lifting N) x +
        (J.val.2 - gradient (lifting N)) x) = J.val.2 := by
      funext x
      exact add_sub_cancel _ _
    simpa only [happ, hQg, heq] using hm
  have hexcess := bilin_energy_excess a ha S P Q hQ hmin' T hTmem
  have hnonneg : 0 ≤ a T T - a Q Q := hexcess.symm ▸ ha.isNonneg.nonneg (T - Q)
  have hK : 0 ≤ energyScale d L.H ε :=
    mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
  have hbound : a T T - a Q Q ≤ C ^ 2 * (ε : ℝ) ^ (n + 1) * energyScale d L.H ε := by
    rw [hexcess]
    rcases (ha.isNonneg.nonneg (T - Q)).eq_or_lt with hz | hpos
    · rw [← hz]
      exact mul_nonneg (mul_nonneg (sq_nonneg C) (pow_nonneg ε.property.1.le _)) hK
    obtain ⟨J, _, hJ, hE, hvalue⟩ :=
      (bilin_residual_dual_norm a ha S P Q hQ hmin' T hTmem).2.1 hpos
    have hj : MemVariation N J.val.1 J.val.2 := hJ
    have hb := hres ε _ _ hj
    change |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε)) J.val.2| ≤ _ at hb
    rw [← hT, ← happ, ← happ, hE, Real.sqrt_one, mul_one, hvalue] at hb
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hb
    rw [Real.sq_sqrt hpos.le, mul_pow, mul_pow,
      ← pow_mul, Nat.mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt ε.property.1.le,
      Real.sq_sqrt hK] at hsq
    exact hsq
  have hdiff : (T - Q).val.2 = fun x =>
      gradient (trial N F p χ n ε) x - (gradient (lifting N) x + g x) := by
    funext x
    change T.val.2 x - Q.val.2 x = _
    rw [hT, hQg]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [happ, hT, hQg] using hnonneg
  · simpa only [happ, hT, hQg, hdiff] using hexcess
  · simpa only [happ, hT, hQg] using hbound

end EyringKramer.Multiwell.LocalSaddle

end
