/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Analysis.Pairing
import EyringKramer.Correctors.Analysis.Current
import EyringKramer.Correctors.Analysis.CutoffExistence
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.ModelMeasure
import EyringKramer.Correctors.Analysis.PolynomialMoments
import EyringKramer.Correctors.Analysis.PolynomialMajorants
import EyringKramer.Correctors.Analysis.Taylor
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Poisson.Coercivity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The compact cutoff source identity and exponential gap

Integration by parts turns the finite divergence-free currents into a source on the cutoff
transition. The fixed Gaussian phase gap there absorbs the loss in the two-terminal coercivity
estimate.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace EyringKramer.CorrectorAnalysis

/-- For a smooth test `v` with compact support away from the terminals, `currentPairing` against
`gradient v` equals the Gibbs integral of `cutoffSource * v`. -/
theorem current_pairing_eq_source {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ (Tm.A ∪ Tm.B)ᶜ →
        currentPairing V r ς χs χy (saddleCorrectorData V hS) p M ε (gradient v) =
          ∫ x, cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x * v x
            ∂gibbs V ε := by
  obtain ⟨hS, hsource⟩ := compact_current_pairing_eq_source V Tm r hN ς hς q hq Z χs χy hχ
  exact ⟨hS, fun p hp M ε v hv _ _ => hsource p hp M ε v hv⟩

private theorem cutoff_gradient_phase_gap {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsCutoffPair V r χs χy)
    (hS : (saddleAbsHessian V).PosDef) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ tsupport (gradient (cutoff V χs χy)),
      b ≤ modelPhase V (x - V.z) := by
  have hr := r.property.pos
  have hlam := (saddleAxis_spec V).1
  have hj : 0 < neckj V r :=
    Real.sqrt_pos.mpr (div_pos hr (mul_pos (by norm_num) hlam))
  have hs : Continuous (fun x => |saddleS V x|) := by
    unfold saddleS
    fun_prop
  have hy : Continuous (fun x : EuclideanSpace ℝ (Fin d) => saddleTransQuad V
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))) := by
    unfold saddleTransQuad dotProduct Matrix.mulVec
    fun_prop
  have hs₀ : |saddleS V V.z| < neckj V r := by
    simpa only [saddleS, sub_self, inner_zero_right, abs_zero] using hj
  have hy₀ : saddleTransQuad V
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (V.z - V.z)) < (r : ℝ) / 2 := by
    simpa only [sub_self, map_zero, Submodule.coe_zero, saddleTransQuad,
      WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero] using
      half_pos hr
  have hone : cutoff V χs χy =ᶠ[𝓝 V.z] fun _ => (1 : ℝ) := by
    filter_upwards [hs.continuousAt.eventually_lt continuousAt_const hs₀,
      hy.continuousAt.eventually_lt continuousAt_const hy₀] with x hx hX
    rw [cutoff, longitudinalCutoff, transverseCutoff,
      hχ.2.2.2.2.2.2.1 _ hx.le, hχ.2.2.2.2.2.2.2.2.1 _ hX.le, mul_one]
  have hz : V.z ∉ tsupport (gradient (cutoff V χs χy)) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact hone.gradient.mono fun x hx => hx.trans (gradient_const _ _)
  have hphase : Continuous (fun x => modelPhase V (x - V.z)) := by
    unfold modelPhase quadraticPhase
    fun_prop
  apply ((exists_cutoff_pair V r).2 χs χy hχ).1.gradient.exists_forall_le'
    hphase.continuousOn
  intro x hx
  have hne : WithLp.ofLp (x - V.z) ≠ 0 := by
    intro heq
    have heq' : x - V.z = 0 := (WithLp.ofLp_injective 2) heq
    exact hz (sub_eq_zero.mp heq' ▸ hx)
  have hp := hS.dotProduct_mulVec_pos hne
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum] at hp
  exact half_pos (by simpa only [modelPhase, quadraticPhase, mul_assoc] using hp)

/-- A polynomial majorizes every truncated Taylor current after removing its Gaussian factor. -/
private theorem current_polynomial_majorant {d : ℕ} (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (hgrad : ∀ k ξ, HasGradientAt (correctorProfile D p k)
      (leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ) ξ) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∑ l ∈ Finset.range (M + 1), t ^ l • current D p l ξ‖ ^ 2 ≤
        leadingProfileDeriv D.lam ⟪D.e, ξ⟫ ^ 2 *
          |MvPolynomial.eval (WithLp.ofLp ξ) P| := by
  classical
  let R : ℕ → Fin d → MvPolynomial (Fin d) ℝ := fun l i =>
    ∑ k ∈ Finset.range (l + 1),
      weightPoly D.P (l - k) * correctorField D p k i
  have hcurrent (l : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
      current D p l ξ = leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (R l) ξ := by
    simp only [current, fun k => (hgrad k ξ).gradient, smul_smul]
    ext i
    simp only [R, evalVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      WithLp.ofLp_smul, Pi.smul_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨P, hP⟩ := exists_sum_pow_smul_evalVec_sq_le R M
  refine ⟨P, fun t ht ξ => ?_⟩
  simp only [hcurrent, smul_comm (t ^ _) (leadingProfileDeriv _ _),
    ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (hP t ht ξ) (sq_nonneg _)

/-- The cutoff source belongs to Gibbs `L²`, and its squared norm is bounded by
`C * ε^(-κ) * exp(-(V.U V.z + σ)/ε)` for `0 < ε ≤ 1`. The positive gap `σ` is independent of the
truncation order, while `C` and `κ` may depend on it. -/
theorem source_gap {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (_hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (_hq : IsNeckProfile (neckj V r) q)
    (_Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∃ σ : ℝ, 0 < σ ∧ ∀ M : ℕ, ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1,
        MemLp (cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε) 2 (gibbs V ε) ∧
        (∫ x, (cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x) ^ 2
          ∂gibbs V ε) ≤ C * (ε : ℝ) ^ (-(κ : ℤ)) *
            Real.exp (-(V.U V.z + σ) / (ε : ℝ)) := by
  classical
  obtain ⟨hS, hgrad⟩ := hasGradientAt_correctorProfile V
  obtain ⟨_, _, _, hmodel, _, _⟩ := model_measure V
  obtain ⟨_, hR⟩ := (taylor_continuation V r).2.2 1 le_rfl
  obtain ⟨hcompact, hneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  obtain ⟨b, hb, hgap⟩ := cutoff_gradient_phase_gap V r χs χy hχ hS.2.2
  let χ := cutoff V χs χy
  have hχdiff : ContDiff ℝ 1 χ := contDiff_one_cutoff V hχ
  obtain ⟨B, hB⟩ := hcompact.gradient.exists_bound_of_continuous
    (hχdiff.continuous_gradient one_ne_zero)
  let c := saddleLam V / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg hS.1.le (by positivity)
  let σ : ℝ := (7 / 16) * b
  refine ⟨hS, fun p hp => ⟨σ, mul_pos (by norm_num) hb, fun M => ?_⟩⟩
  let D := saddleCorrectorData V hS
  obtain ⟨P, hP⟩ := current_polynomial_majorant D p M (hgrad p hp)
  let W := fun ξ : EuclideanSpace ℝ (Fin d) =>
    |MvPolynomial.eval (WithLp.ofLp ξ) P| * Real.exp (-(7 / 16) * modelPhase V ξ)
  have hW : Integrable W :=
    (polynomial_gaussian_integrable _ hS.2.2 P (7 / 16) (by norm_num)).1
  have hW₀ (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ W ξ := by dsimp only [W]; positivity
  let A := B ^ 2 * c
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) hc
  refine ⟨A * ∫ ξ, W ξ, 0, fun ε => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ξ := scaledPoint V ε
  let J := fun y : EuclideanSpace ℝ (Fin d) =>
    ∑ l ∈ Finset.range (M + 1), δ ^ l • current D p l y
  let S := cutoffSource V r ς χs χy D p M ε
  let a := Real.exp (-(V.U V.z + σ) / (ε : ℝ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (noise_pos ε)
  have hδle : δ ≤ 1 := Real.sqrt_le_one.mpr (noise_le_one ε)
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt (noise_pos ε).le
  have hξ : Continuous ξ := by unfold ξ scaledPoint; fun_prop
  have hback (x : EuclideanSpace ℝ (Fin d)) : V.z + δ • ξ x = x := by
    change V.z + δ • (δ⁻¹ • (x - V.z)) = x
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hphase (x : EuclideanSpace ℝ (Fin d)) :
      modelPhase V (x - V.z) = (ε : ℝ) * modelPhase V (ξ x) := by
    have hdisp : x - V.z = δ • ξ x := by
      change x - V.z = δ • (δ⁻¹ • (x - V.z))
      rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [hdisp]
    simp only [modelPhase, quadraticPhase, PiLp.smul_apply, smul_eq_mul]
    simp_rw [show ∀ i j, δ * ξ x i * saddleAbsHessian V i j * (δ * ξ x j) =
      δ ^ 2 * (ξ x i * saddleAbsHessian V i j * ξ x j) from fun i j => by ring,
      ← Finset.mul_sum]
    rw [hδsq]
    ring
  have hρ (x : EuclideanSpace ℝ (Fin d)) : gibbsDensity V ε x =
      Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-modelPotential V (ξ x)) *
        weight V δ (ξ x) := by
    have h := (taylor_continuation V r).2.1 δ (ξ x)
    rw [hback, hδsq] at h
    have hU : V.U x = V.U V.z + (ε : ℝ) *
        (modelPotential V (ξ x) + secondOrderRemainder V.U V.z δ (ξ x)) := by
      linarith only [h]
    rw [gibbsDensity, hU, weight, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [noise_ne_zero ε]
    ring
  have hςsq : ς ^ 2 = 1 := by
    rcases hς.1 with h | h <;> norm_num [h]
  have hmeasN : MeasurableSet (neck V r) := (isOpen_neck V r).measurableSet
  have hθcont : Continuous (weight V δ) := continuous_weight V r δ
  have hJmeas : Measurable J := by
    apply Finset.measurable_sum
    intro l _
    have hcurrent : Measurable (current D p l) := by
      unfold current
      apply Finset.measurable_sum
      intro k _
      exact ((weightPoly D.P (l - k)).continuous_eval.comp
        (PiLp.continuous_ofLp 2 _)).measurable.smul
          (TauCeti.measurable_gradient (correctorProfile D p k))
    exact hcurrent.const_smul (δ ^ l)
  have hSmeas : Measurable S := by
    apply Measurable.indicator _ hmeasN
    exact (measurable_const.div (hθcont.measurable.comp hξ.measurable)).mul
      ((hJmeas.comp hξ.measurable).inner (hχdiff.continuous_gradient one_ne_zero).measurable)
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      gibbsDensity V ε x * S x ^ 2 ≤ A * a * W (ξ x) := by
    by_cases hx : x ∈ neck V r
    swap
    · simp only [S, cutoffSource, indicator_of_notMem hx, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (hW₀ _)
    by_cases hg : gradient χ x = 0
    · simp only [S, cutoffSource, indicator_of_mem hx]
      change gibbsDensity V ε x * (_ * ⟪J (ξ x), gradient χ x⟫) ^ 2 ≤ _
      rw [hg, inner_zero_right, mul_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (hW₀ _)
    have hbgap := hgap x (subset_tsupport _ hg)
    rw [hphase] at hbgap
    have hRbound : secondOrderRemainder V.U V.z δ (ξ x) ≤ modelPhase V (ξ x) / 8 :=
      (le_abs_self _).trans (hR ε (ξ x) (by rw [hback]; exact hx) δ
        ⟨hδ.le, le_rfl⟩).1
    have hBsq : ‖gradient χ x‖ ^ 2 ≤ B ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hB x))).2 (hB x)
    have hinner : ⟪J (ξ x), gradient χ x⟫ ^ 2 ≤
        (leadingProfileDeriv D.lam ⟪D.e, ξ x⟫ ^ 2 *
          |MvPolynomial.eval (WithLp.ofLp (ξ x)) P|) * B ^ 2 := by
      calc
        _ ≤ ‖J (ξ x)‖ ^ 2 * ‖gradient χ x‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
            pow_le_pow_left₀ (norm_nonneg (⟪J (ξ x), gradient χ x⟫ : ℝ))
              (norm_inner_le_norm (𝕜 := ℝ) (J (ξ x)) (gradient χ x)) 2
        _ ≤ _ := mul_le_mul (hP δ ⟨hδ.le, hδle⟩ (ξ x)) hBsq
          (sq_nonneg _) (by positivity)
    have hθpos : 0 < weight V δ (ξ x) := Real.exp_pos _
    have hsq : gibbsDensity V ε x * S x ^ 2 =
        (ε : ℝ) * Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-modelPotential V (ξ x)) /
          weight V δ (ξ x) * ⟪J (ξ x), gradient χ x⟫ ^ 2 := by
      simp only [S, cutoffSource, indicator_of_mem hx]
      change gibbsDensity V ε x *
        (-(ς * δ) / weight V δ (ξ x) * ⟪J (ξ x), gradient χ x⟫) ^ 2 = _
      rw [hρ, mul_pow, div_pow, neg_sq, mul_pow, hςsq, one_mul, hδsq]
      field_simp [hθpos.ne']
    rw [hsq]
    calc
      _ ≤ Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-modelPotential V (ξ x)) /
          weight V δ (ξ x) *
          ((leadingProfileDeriv D.lam ⟪D.e, ξ x⟫ ^ 2 *
            |MvPolynomial.eval (WithLp.ofLp (ξ x)) P|) * B ^ 2) := by
        gcongr
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (noise_le_one ε)
      _ = A * |MvPolynomial.eval (WithLp.ofLp (ξ x)) P| *
          Real.exp (-V.U V.z / (ε : ℝ) - modelPhase V (ξ x) +
            secondOrderRemainder V.U V.z δ (ξ x)) := by
        rw [show D.lam = saddleLam V from rfl, show D.e = saddleAxis V from rfl]
        rw [show Real.exp (-V.U V.z / (ε : ℝ) - modelPhase V (ξ x) +
            secondOrderRemainder V.U V.z δ (ξ x)) =
          Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-modelPhase V (ξ x)) /
            weight V δ (ξ x) by
              simp only [weight, Real.exp_add, Real.exp_sub, Real.exp_neg,
                div_inv_eq_mul]
              ring]
        calc
          _ = (Real.exp (-modelPotential V (ξ x)) *
              leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ x⟫ ^ 2) *
              (Real.exp (-V.U V.z / (ε : ℝ)) / weight V δ (ξ x) *
                |MvPolynomial.eval (WithLp.ofLp (ξ x)) P| * B ^ 2) := by ring
          _ = _ := by rw [hmodel]; dsimp only [A, c]; ring
      _ ≤ A * |MvPolynomial.eval (WithLp.ofLp (ξ x)) P| *
          Real.exp (-(V.U V.z + σ) / (ε : ℝ) - (7 / 16) * modelPhase V (ξ x)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (abs_nonneg _))
        apply Real.exp_le_exp.mpr
        have hg' : b / (ε : ℝ) ≤ modelPhase V (ξ x) :=
          (div_le_iff₀ (noise_pos ε)).2 (by simpa only [mul_comm] using hbgap)
        dsimp only [σ]
        simp only [neg_add, div_eq_mul_inv] at hg' ⊢
        linarith only [hRbound, hg']
      _ = A * a * W (ξ x) := by
        dsimp only [a, W]
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
  have hscaledW : Integrable (fun x => W (ξ x)) :=
    (hW.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right V.z
  have hdensity : Integrable (fun x => gibbsDensity V ε x * S x ^ 2) :=
    ((hscaledW.const_mul (A * a))).mono'
      ((continuous_gibbsDensity V ε).measurable.mul (hSmeas.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (gibbsDensity_pos V ε x).le (sq_nonneg _))]
        exact hpoint x)
  have hLp : MemLp S 2 (gibbs V ε) := by
    apply (memLp_two_iff_integrable_sq hSmeas.aestronglyMeasurable).2
    rw [gibbs_eq_withDensity]
    exact (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (continuous_gibbsDensity V ε).measurable.aemeasurable
      (Filter.Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le)).2 hdensity
  refine ⟨hLp, ?_⟩
  rw [gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (continuous_gibbsDensity V ε).measurable.aemeasurable
    (Filter.Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le)]
  change (∫ x, gibbsDensity V ε x * S x ^ 2) ≤ _
  have hint : (∫ x, W (ξ x)) = δ ^ d * ∫ y, W y := by
    rw [integral_eq_pow_mul_integral_add_smul (fun x => W (ξ x)) V.z hδ]
    congr 2 with y
    change W (δ⁻¹ • (V.z + δ • y - V.z)) = W y
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  calc
    _ ≤ ∫ x, A * a * W (ξ x) :=
      integral_mono hdensity (hscaledW.const_mul _) hpoint
    _ = A * a * (δ ^ d * ∫ y, W y) := by rw [integral_const_mul, hint]
    _ ≤ A * a * (1 * ∫ y, W y) := by
      gcongr
      exact pow_le_one₀ hδ.le hδle
    _ = _ := by simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]; ring

/-- For a test in the two-terminal Dirichlet space, the squared cutoff source pairing is bounded by
the test energy times `C * ε^(-(κ + 1)) * exp(-(V.U V.z + σ - ϑ)/ε)`. The positive gap `σ` is
uniform in the truncation order, and any loss `ϑ > 0` is allowed. -/
theorem source_coercivity {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∃ σ : ℝ, 0 < σ ∧ ∀ M : ℕ, ∃ κ : ℕ, ∀ ϑ : ℝ, 0 < ϑ → ∃ C : ℝ,
        ∀ ε : Ioc (0 : ℝ) 1, ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVD Tm ε v g →
          |∫ x, cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x * v x
            ∂gibbs V ε| ^ 2 ≤ C * (ε : ℝ) ^ (-((κ : ℤ) + 1)) *
              Real.exp (-(V.U V.z + σ - ϑ) / (ε : ℝ)) * energyForm V ε g g := by
  obtain ⟨hS, hgap⟩ := source_gap V Tm r hN ς hς q hq Z χs χy hχ
  refine ⟨hS, fun p hp => ?_⟩
  obtain ⟨σ, hσ, horder⟩ := hgap p hp
  refine ⟨σ, hσ, fun M => ?_⟩
  obtain ⟨Csource, κ, hsource⟩ := horder M
  refine ⟨κ, fun ϑ hϑ => ?_⟩
  obtain ⟨Ccoercivity, _, hcoercivity⟩ := Poisson.two_terminal_coercivity V Tm ϑ hϑ
  refine ⟨Csource * Ccoercivity, fun ε v g hv => ?_⟩
  let S := cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε
  let A := ∫ x, S x ^ 2 ∂gibbs V ε
  let B := ∫ x, v x ^ 2 ∂gibbs V ε
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (S x)
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg (v x)
  obtain ⟨hSLp, hAbound⟩ := hsource ε
  have hcs : (∫ x, |S x * v x| ∂gibbs V ε) ≤ Real.sqrt A * Real.sqrt B := by
    simpa only [A, B, RCLike.inner_apply', conj_trivial, Real.norm_eq_abs, sq_abs]
      using (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs V ε) S v
        hSLp hv.1.2.1).2
  have hpair : |∫ x, S x * v x ∂gibbs V ε| ≤ Real.sqrt A * Real.sqrt B :=
    abs_integral_le_integral_abs.trans hcs
  calc
    _ ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpair 2
    _ = A * B := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    _ ≤ (Csource * (ε : ℝ) ^ (-(κ : ℤ)) * Real.exp (-(V.U V.z + σ) / (ε : ℝ))) *
        (Ccoercivity * (ε : ℝ)⁻¹ * Real.exp (ϑ / (ε : ℝ)) * energyForm V ε g g) :=
      mul_le_mul hAbound (hcoercivity ε v g hv) hB (hA.trans hAbound)
    _ = _ := by
      rw [neg_add (κ : ℤ) 1, zpow_add₀ (noise_ne_zero ε), zpow_neg_one]
      rw [show -(V.U V.z + σ - ϑ) / (ε : ℝ) =
        -(V.U V.z + σ) / (ε : ℝ) + ϑ / (ε : ℝ) by
          simp only [div_eq_mul_inv]
          ring,
        Real.exp_add]
      ring

/-- For a test in `MemVD`, the squared cutoff source pairing is bounded by a constant times
`exp(-c/ε) * saddleK V ε` times the test energy, for `0 < ε ≤ 1`. The positive rate `c` is
independent of the truncation order. -/
theorem source_pairing_exponential {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
        ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVD Tm ε v g →
          |∫ x, cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x * v x
            ∂gibbs V ε| ^ 2 ≤ C * Real.exp (-c / (ε : ℝ)) * saddleK V ε *
              energyForm V ε g g := by
  obtain ⟨hS, hcoercivity⟩ := source_coercivity V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, _, hmass, _, _, hK⟩ := model_measure V
  refine ⟨hS, fun p hp => ?_⟩
  obtain ⟨σ, hσ, horder⟩ := hcoercivity p hp
  let a := σ / 4
  have ha : 0 < a := div_pos hσ (by norm_num)
  refine ⟨σ / 2, half_pos hσ, fun M => ?_⟩
  obtain ⟨κ, hκ⟩ := horder M
  obtain ⟨B, hB⟩ := hκ a ha
  let n := κ + 1 + d
  let L : ℝ := (n.factorial : ℝ) / a ^ n
  refine ⟨|B| * L / modelMass V, fun ε v g hv => ?_⟩
  let e : ℝ := ε
  let t := e⁻¹
  let H := V.U V.z
  have he : 0 < e := noise_pos ε
  have henergy : 0 ≤ energyForm V ε g g :=
    mul_nonneg he.le (integral_nonneg fun _ => real_inner_self_nonneg)
  -- The second quarter of the gap absorbs both the inverse powers and the volume factor.
  have hpoly : t ^ n * Real.exp (-a * t) ≤ L :=
    TauCeti.pow_mul_exp_neg_mul_le ha (inv_nonneg.mpr he.le) n
  have hpow : e ^ d * t ^ n = e ^ (-((κ : ℤ) + 1)) := by
    have hcast : ((κ + 1 : ℕ) : ℤ) = (κ : ℤ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
    rw [← hcast, zpow_neg, zpow_natCast]
    simp only [n, t, pow_add (e⁻¹) (κ + 1) d, inv_pow]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero d he.ne'), mul_one]
  have hexp : Real.exp (-(H + σ - a) / e) =
      Real.exp (-a * t) * (Real.exp (-(σ / 2) / e) * Real.exp (-H / e)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [a, t]
    ring
  calc
    _ ≤ B * e ^ (-((κ : ℤ) + 1)) * Real.exp (-(H + σ - a) / e) *
        energyForm V ε g g := hB ε v g hv
    _ ≤ |B| * e ^ (-((κ : ℤ) + 1)) * Real.exp (-(H + σ - a) / e) *
        energyForm V ε g g := by
      gcongr
      exact le_abs_self B
    _ = |B| * (t ^ n * Real.exp (-a * t)) *
        (e ^ d * Real.exp (-(σ / 2) / e) * Real.exp (-H / e)) * energyForm V ε g g := by
      rw [← hpow, hexp]
      ring
    _ ≤ |B| * L * ((Real.sqrt e) ^ d * Real.exp (-(σ / 2) / e) * Real.exp (-H / e)) *
        energyForm V ε g g := by
      have heδ : e ≤ Real.sqrt e := Real.le_sqrt_self_iff.mpr (noise_le_one ε)
      gcongr
    _ = _ := by
      rw [hK ε]
      change _ = (|B| * L / modelMass V) * Real.exp (-(σ / 2) / e) *
        ((Real.sqrt e) ^ d * Real.exp (-H / e) * modelMass V) * energyForm V ε g g
      field_simp [hmass.ne']

end EyringKramer.CorrectorAnalysis

end
