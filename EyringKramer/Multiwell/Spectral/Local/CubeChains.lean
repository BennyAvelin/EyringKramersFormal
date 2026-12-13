/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Poisson.Objects
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Poisson.CubeChains
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import EyringKramer.Multiwell.Spectral.Local.CubePoincareAnalytic
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! # Local Sobolev estimates on cubes -/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

open TauCeti

/-- Local Sobolev values and weak gradients on a cube are approximated in L² by
globally smooth functions and their classical gradients. -/
theorem cube_smooth_density {d : ℕ} (Q : Poisson.Cube d) (f : Point d → ℝ)
    (g : Point d → Point d) (_hf : Poisson.MemH1LocOn ⊤ f g) :
    ∃ fn : ℕ → Point d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fn n)) ∧
      Tendsto (fun n => (∫ x in Q.set, |fn n x - f x| ^ 2) +
        ∫ x in Q.set, ‖gradient (fn n) x - g x‖ ^ 2) atTop (𝓝 0) := by
  let R := ((d : ℝ) + 1) * Q.radius
  let K := closedBall Q.center R
  let V : Opens (Point d) := ⟨ball Q.center (R + 1), isOpen_ball⟩
  let U : Opens (Point d) := ⟨Q.set, Q.isOpen_set⟩
  have hQK : Q.set ⊆ K := Poisson.cube_subset_closedBall Q
  have hKV : K ⊆ V := closedBall_subset_ball (lt_add_one R)
  have hUV : U ≤ V := hQK.trans hKV
  -- Realize the local values and gradients as a Sobolev jet on the larger ball.
  have hLp := _hf.2 (closedBall Q.center (R + 1)) (isCompact_closedBall _ _) (subset_univ _)
  have hμ :
      volume.restrict (V : Set (Point d)) ≤ volume.restrict (closedBall Q.center (R + 1)) :=
    Measure.restrict_mono_set _ ball_subset_closedBall
  obtain ⟨v, hv, hgv⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    (Omega := V) (hLp.1.mono_measure hμ) (hLp.2.mono_measure hμ) (_hf.1.mono le_top)
  obtain ⟨w, hw, hgw⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact
    ENNReal.ofNat_ne_top v (isCompact_closedBall Q.center R) hKV
  have hvalue : W1p.value (W1p.restrictL (le_top : U ≤ ⊤) w) =ᵐ[volume.restrict Q.set] f := by
    refine (W1p.value_restrictL_ae le_top w).trans ?_
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_mem Q.isOpen_set.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hUV hv] with x hx hxQ hvx
    exact (hx (hQK hxQ)).trans hvx
  have hgradient :
      W1p.gradient (W1p.restrictL (le_top : U ≤ ⊤) w) =ᵐ[volume.restrict Q.set] g := by
    refine (W1p.gradient_restrictL_ae le_top w).trans ?_
    filter_upwards [ae_restrict_of_ae hgw, ae_restrict_mem Q.isOpen_set.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hUV hgv] with x hx hxQ hvx
    exact (hx (hQK hxQ)).trans hvx
  -- Apply whole-space density and restrict the convergent sequence to the cube.
  obtain ⟨s, hs, hs_lim⟩ := mem_closure_iff_seq_limit.1
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) ENNReal.ofNat_ne_top w)
  choose φ hφ using hs
  let u n := W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))
  let u₀ := W1p.restrictL (le_top : U ≤ ⊤) w
  have hu : Tendsto u atTop (𝓝 u₀) :=
    ((W1p.restrictL (le_top : U ≤ ⊤)).continuous.tendsto w).comp
      (hs_lim.congr fun n => (hφ n).symm)
  obtain ⟨h₁, h₂⟩ := W1p.tendsto_iff_value_gradient.1 hu
  rw [tendsto_iff_norm_sub_tendsto_zero] at h₁ h₂
  refine ⟨fun n x => φ n x, fun n => (φ n).contDiff, ?_⟩
  refine (show Tendsto (fun n => ‖W1p.value (u n) - W1p.value u₀‖ ^ 2 +
      ‖W1p.gradient (u n) - W1p.gradient u₀‖ ^ 2) atTop (𝓝 0) by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      (h₁.pow 2).add (h₂.pow 2)).congr fun n => ?_
  congr 1
  · rw [← Lp.integral_norm_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (W1p.value (u n)) (W1p.value u₀),
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : U ≤ ⊤) (φ n),
      hvalue] with x hx hxφ hxf
    rw [hx, Pi.sub_apply, hxφ, hxf, Real.norm_eq_abs]
  · rw [← Lp.integral_norm_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (W1p.gradient (u n)) (W1p.gradient u₀),
      W1p.gradient_restrictL_ofTestFunctionₗ_ae
        (mu := volume) (p := 2) (le_top : U ≤ ⊤) (φ n),
      hgradient] with x hx hxφ hxg
    rw [hx, Pi.sub_apply, hxφ, hxg]

private theorem cube_double_oscillation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : MemLp f 2 μ) :
    (∫ y, ∫ x, (f x - f y) ^ 2 ∂μ ∂μ) =
      2 * μ.real univ * ∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ := by
  let u : α → ℝ := fun x => f x - ⨍ y, f y ∂μ
  have hu : MemLp u 2 μ := hf.sub (memLp_const _)
  have hz : (∫ x, u x ∂μ) = 0 := integral_sub_average μ f
  have h := CubePoincare.integral_norm_sub_sq_prod hu
  rw [hz, norm_zero, zero_pow two_ne_zero, sub_zero] at h
  calc
    _ = ∫ z : α × α, (f z.1 - f z.2) ^ 2 ∂μ.prod μ := by
      rw [integral_prod (fun z : α × α => (f z.1 - f z.2) ^ 2)
        (by simpa only [Pi.sub_apply] using
          ((hf.comp_fst μ).sub (hf.comp_snd μ)).integrable_sq)]
      apply integral_congr_ae
      filter_upwards [] with y
      apply integral_congr_ae
      filter_upwards [] with x
      exact sub_sq_comm (f x) (f y)
    _ = _ := by
      simpa only [u, sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs, mul_assoc] using h

private def cubeMix {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i.val < k then y i else x i

private theorem cubeMix_zero {d : ℕ} (x y : Fin d → ℝ) : cubeMix 0 x y = x := by
  funext i
  simp only [cubeMix, Nat.not_lt_zero, ↓reduceIte]

private theorem cubeMix_dim {d : ℕ} (x y : Fin d → ℝ) : cubeMix d x y = y := by
  funext i
  simp only [cubeMix, i.isLt, ↓reduceIte]

private theorem cubeMix_succ {d : ℕ} (i : Fin d) (x y : Fin d → ℝ) :
    cubeMix (i.val + 1) x y = Function.update (cubeMix i.val x y) i (y i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp only [cubeMix, Nat.lt_succ_self, ↓reduceIte, Function.update_self]
  · rw [Function.update_of_ne h]
    have hji : j.val ≠ i.val := fun hval => h (Fin.ext hval)
    have heq : (j.val < i.val + 1) = (j.val < i.val) := propext (by omega)
    simp only [cubeMix, heq]

private theorem cube_coordinate_telescoping {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) :
    (F y - F x) ^ 2 ≤ (d : ℝ) *
      ∑ i : Fin d, (F (cubeMix (i.val + 1) x y) - F (cubeMix i.val x y)) ^ 2 := by
  have ht := Finset.sum_range_sub (fun k => F (cubeMix k x y)) d
  rw [cubeMix_dim, cubeMix_zero] at ht
  rw [← ht]
  simpa only [Finset.card_range, ← Fin.sum_univ_eq_sum_range] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.range d)
      (f := fun k => F (cubeMix (k + 1) x y) - F (cubeMix k x y)))

private theorem cubeMix_measurePreserving {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (k : ℕ) :
    MeasurePreserving (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      (cubeMix k z.1 z.2, cubeMix k z.2 z.1))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) μ μ
  have hp : ∀ i : Fin d, MeasurePreserving
      (fun z : ℝ × ℝ => if i.val < k then z.swap else z)
      ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
    intro i
    by_cases hi : i.val < k
    · simpa only [hi, ↓reduceIte] using
        (Measure.measurePreserving_swap (μ := μ i) (ν := μ i))
    · simp only [hi, ↓reduceIte]
      exact MeasurePreserving.id ((μ i).prod (μ i))
  have h := he.comp ((measurePreserving_pi _ _ hp).comp (he.symm e))
  convert h using 1
  funext z
  apply Prod.ext <;> funext i <;> simp only [Function.comp_apply,
    MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
    Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, cubeMix] <;> split <;> rfl

private theorem cubeMix_continuous {d : ℕ} (k : ℕ) :
    Continuous (fun z : (Fin d → ℝ) × (Fin d → ℝ) => cubeMix k z.1 z.2) := by
  apply continuous_pi
  intro i
  dsimp only [cubeMix]
  split <;> fun_prop

private theorem cubeMix_twice {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) :
    cubeMix k (cubeMix k x y) (cubeMix k y x) = x := by
  funext i
  dsimp only [cubeMix]
  split <;> rfl

private theorem cube_step_lintegral {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (F : (Fin d → ℝ) → ℝ) (hF : Continuous F) (i : Fin d) :
    (∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
      ‖F (cubeMix (i.val + 1) z.1 z.2) - F (cubeMix i.val z.1 z.2)‖ₑ ^ 2
        ∂(Measure.pi μ).prod (Measure.pi μ)) =
    ∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
      ‖F (Function.update z.1 i (z.2 i)) - F z.1‖ₑ ^ 2
        ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have hm : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      ‖F (cubeMix (i.val + 1) z.1 z.2) - F (cubeMix i.val z.1 z.2)‖ₑ ^ 2) :=
    (((hF.comp (cubeMix_continuous _)).sub
      (hF.comp (cubeMix_continuous _))).measurable.eNorm).pow_const _
  rw [← (cubeMix_measurePreserving μ i.val).lintegral_comp hm]
  apply lintegral_congr
  intro z
  rw [cubeMix_succ, cubeMix_twice]
  have he : cubeMix i.val z.2 z.1 i = z.2 i := by
    simp only [cubeMix, Nat.lt_irrefl, ↓reduceIte]
  simp only [he]

private theorem cube_path_lintegral_le {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (F : (Fin d → ℝ) → ℝ) (hF : Continuous F) :
    (∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ), ‖F z.2 - F z.1‖ₑ ^ 2
      ∂(Measure.pi μ).prod (Measure.pi μ)) ≤
    (d : ℝ≥0∞) * ∑ i : Fin d,
      ∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
        ‖F (Function.update z.1 i (z.2 i)) - F z.1‖ₑ ^ 2
          ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have he (r : ℝ) : ENNReal.ofReal (r ^ 2) = ‖r‖ₑ ^ 2 := by
    rw [← sq_abs r, ENNReal.ofReal_pow (abs_nonneg r), ← Real.norm_eq_abs, ofReal_norm]
  have hm (i : Fin d) : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      ‖F (cubeMix (i.val + 1) z.1 z.2) - F (cubeMix i.val z.1 z.2)‖ₑ ^ 2) :=
    (((hF.comp (cubeMix_continuous _)).sub
      (hF.comp (cubeMix_continuous _))).measurable.eNorm).pow_const _
  calc
    _ ≤ ∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ), (d : ℝ≥0∞) *
        ∑ i : Fin d, ‖F (cubeMix (i.val + 1) z.1 z.2) -
          F (cubeMix i.val z.1 z.2)‖ₑ ^ 2
            ∂(Measure.pi μ).prod (Measure.pi μ) := by
      apply lintegral_mono
      intro z
      have h := ENNReal.ofReal_le_ofReal (cube_coordinate_telescoping F z.1 z.2)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg d),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
      simpa only [he, ENNReal.ofReal_natCast] using h
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (fun i _ => hm i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => cube_step_lintegral μ F hF i

private theorem cube_coordinate_displacement {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (hF : ContDiff ℝ 1 F) (x : Fin d → ℝ) (i : Fin d) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖F (Function.update x i t) - F (Function.update x i s)‖ₑ ^ 2 ≤
      ENNReal.ofReal (b - a) * ∫⁻ r in Icc a b,
        ‖fderiv ℝ F (Function.update x i r) (Pi.single i 1)‖ₑ ^ 2 := by
  classical
  let v : ℝ → ℝ := F ∘ Function.update x i
  have hv : ContDiff ℝ 1 v := hF.comp (contDiff_update 1 x i)
  have hd (r : ℝ) : deriv v r =
      fderiv ℝ F (Function.update x i r) (Pi.single i 1) :=
    ((hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_update x i r)).deriv
  simpa only [hd, v, Function.comp_apply] using
    CubePoincare.eNorm_sub_sq_le_lintegral_eNorm_deriv_sq hv.contDiffOn hs ht

private noncomputable def cubeCoordinateLaw {d : ℕ} (Q : Poisson.Cube d) (i : Fin d) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (Q.center i - Q.radius) (Q.center i + Q.radius))

private instance cubeCoordinateLaw_probability {d : ℕ} (Q : Poisson.Cube d) (i : Fin d) :
    IsProbabilityMeasure (cubeCoordinateLaw Q i) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc, show Q.center i + Q.radius -
      (Q.center i - Q.radius) = 2 * Q.radius by ring]
    exact (ENNReal.ofReal_pos.mpr (mul_pos two_pos Q.radius_pos)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

private theorem cubeCoordinateLaw_lintegral {d : ℕ} (Q : Poisson.Cube d) (i : Fin d)
    (H : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (2 * Q.radius) * (∫⁻ t, H t ∂cubeCoordinateLaw Q i) =
      ∫⁻ t in Icc (Q.center i - Q.radius) (Q.center i + Q.radius), H t := by
  rw [cubeCoordinateLaw, ProbabilityTheory.cond, Real.volume_Icc,
    show Q.center i + Q.radius - (Q.center i - Q.radius) = 2 * Q.radius by ring,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (mul_pos two_pos Q.radius_pos)).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem cube_coordinate_lintegral_le {d : ℕ} (Q : Poisson.Cube d)
    (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (i : Fin d) :
    (∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
      ‖F (Function.update z.1 i (z.2 i)) - F z.1‖ₑ ^ 2
        ∂(Measure.pi (cubeCoordinateLaw Q)).prod (Measure.pi (cubeCoordinateLaw Q))) ≤
    ENNReal.ofReal ((2 * Q.radius) ^ 2) *
      ∫⁻ x, ‖fderiv ℝ F x (Pi.single i 1)‖ₑ ^ 2 ∂Measure.pi (cubeCoordinateLaw Q) := by
  classical
  let μ := Measure.pi (cubeCoordinateLaw Q)
  let H : (Fin d → ℝ) → ℝ≥0∞ := fun x => ‖fderiv ℝ F x (Pi.single i 1)‖ₑ ^ 2
  have hH : Measurable H :=
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.eNorm).pow_const _
  have hx : ∀ᵐ x ∂μ, x i ∈ Icc (Q.center i - Q.radius) (Q.center i + Q.radius) :=
    Measure.tendsto_eval_ae_ae (ProbabilityTheory.ae_cond_mem measurableSet_Icc)
  have hrefresh : (∫⁻ x, ∫⁻ t, H (Function.update x i t) ∂cubeCoordinateLaw Q i ∂μ) =
      ∫⁻ x, H x ∂μ := by
    exact TauCeti.lintegral_pi_update (cubeCoordinateLaw Q) hH i
  have hdisp (x y : Fin d → ℝ)
      (hx : x i ∈ Icc (Q.center i - Q.radius) (Q.center i + Q.radius))
      (hy : y i ∈ Icc (Q.center i - Q.radius) (Q.center i + Q.radius)) :
      ‖F (Function.update x i (y i)) - F x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Q.radius) ^ 2) *
        ∫⁻ t, H (Function.update x i t) ∂cubeCoordinateLaw Q i := by
    have h := cube_coordinate_displacement F hF x i hx hy
    rw [Function.update_eq_self, show Q.center i + Q.radius -
      (Q.center i - Q.radius) = 2 * Q.radius by ring] at h
    rw [← cubeCoordinateLaw_lintegral Q i] at h
    rw [ENNReal.ofReal_pow (mul_pos two_pos Q.radius_pos).le 2]
    simpa only [H, pow_two, mul_assoc] using h
  rw [lintegral_prod _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ x, ∫⁻ _y : Fin d → ℝ, ENNReal.ofReal ((2 * Q.radius) ^ 2) *
        (∫⁻ t, H (Function.update x i t) ∂cubeCoordinateLaw Q i) ∂μ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hx] with x hxi
      apply lintegral_mono_ae
      filter_upwards [hx] with y hyi
      exact hdisp x y hxi hyi
    _ = _ := by
      simp only [lintegral_const, measure_univ, mul_one]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrefresh]

private theorem cube_coordinate_law_scaled {d : ℕ} (Q : Poisson.Cube d) :
    ENNReal.ofReal ((2 * Q.radius) ^ d) • Measure.pi (cubeCoordinateLaw Q) =
      volume.restrict (univ.pi fun i : Fin d =>
        Ioo (Q.center i - Q.radius) (Q.center i + Q.radius)) := by
  let L : ℝ≥0 := (2 * Q.radius).toNNReal
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (2 * Q.radius) := rfl
  have hcoeff : ENNReal.ofReal ((2 * Q.radius) ^ d) =
      ((∏ _i : Fin d, L : ℝ≥0) : ℝ≥0∞) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]
    rw [hL, ENNReal.ofReal_pow (mul_pos two_pos Q.radius_pos).le d]
  rw [hcoeff, Measure.coe_nnreal_smul, ← Measure.pi_smul,
    volume_pi, Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [← Measure.coe_nnreal_smul, hL, cubeCoordinateLaw, ProbabilityTheory.cond,
    Real.volume_Icc, show Q.center i + Q.radius -
      (Q.center i - Q.radius) = 2 * Q.radius by ring, smul_smul,
    ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (mul_pos two_pos Q.radius_pos)).ne' ENNReal.ofReal_ne_top,
    one_smul, restrict_Ioo_eq_restrict_Icc]

private theorem cube_ofLp_measurePreserving {d : ℕ} (Q : Poisson.Cube d) :
    MeasurePreserving (WithLp.ofLp : Point d → (Fin d → ℝ)) (volume.restrict Q.set)
      (ENNReal.ofReal ((2 * Q.radius) ^ d) • Measure.pi (cubeCoordinateLaw Q)) := by
  let S := univ.pi fun i : Fin d =>
    Ioo (Q.center i - Q.radius) (Q.center i + Q.radius)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he : WithLp.ofLp ⁻¹' S = Q.set := by
    ext x
    simp only [S, Poisson.Cube.set, mem_preimage, Set.mem_pi, mem_univ, true_implies,
      mem_Ioo, mem_ofPred_eq, abs_lt]
    constructor <;> intro hx i <;> obtain ⟨h₁, h₂⟩ := hx i <;> constructor <;> linarith
  rw [cube_coordinate_law_scaled]
  simpa only [he] using (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hS

private theorem cube_pullback_partial {d : ℕ} (f : Point d → ℝ)
    (hf : ContDiff ℝ 1 f) (x : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ (f ∘ WithLp.toLp 2) x (Pi.single i 1) =
      gradient f (WithLp.toLp 2 x) i := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he : (e : (Fin d → ℝ) → Point d) = WithLp.toLp 2 := rfl
  rw [← he, fderiv_comp _ (hf.differentiable one_ne_zero _) e.differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  rw [← inner_gradient_left]
  change ⟪gradient f (WithLp.toLp 2 x), PiLp.single 2 i 1⟫ = _
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rfl

private theorem cube_gradient_lintegral_le {d : ℕ} (Q : Poisson.Cube d)
    (f : Point d → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
      ‖f (WithLp.toLp 2 z.2) - f (WithLp.toLp 2 z.1)‖ₑ ^ 2
        ∂(Measure.pi (cubeCoordinateLaw Q)).prod (Measure.pi (cubeCoordinateLaw Q))) ≤
    (d : ℝ≥0∞) * ENNReal.ofReal ((2 * Q.radius) ^ 2) *
      ∫⁻ x, ‖gradient f (WithLp.toLp 2 x)‖ₑ ^ 2 ∂Measure.pi (cubeCoordinateLaw Q) := by
  let F : (Fin d → ℝ) → ℝ := f ∘ WithLp.toLp 2
  have hF : ContDiff ℝ 1 F :=
    hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff
  have hm (i : Fin d) : Measurable (fun x : Fin d → ℝ =>
      ‖fderiv ℝ F x (Pi.single i 1)‖ₑ ^ 2) :=
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.eNorm).pow_const _
  have hsum (x : Fin d → ℝ) :
      (∑ i : Fin d, ‖fderiv ℝ F x (Pi.single i 1)‖ₑ ^ 2) =
        ‖gradient f (WithLp.toLp 2 x)‖ₑ ^ 2 := by
    dsimp only [F]
    simp_rw [cube_pullback_partial f hf]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc
    _ ≤ (d : ℝ≥0∞) * ∑ i : Fin d,
        ∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
          ‖F (Function.update z.1 i (z.2 i)) - F z.1‖ₑ ^ 2
            ∂(Measure.pi (cubeCoordinateLaw Q)).prod (Measure.pi (cubeCoordinateLaw Q)) :=
      cube_path_lintegral_le _ F hF.continuous
    _ ≤ (d : ℝ≥0∞) * ∑ i : Fin d, ENNReal.ofReal ((2 * Q.radius) ^ 2) *
        ∫⁻ x, ‖fderiv ℝ F x (Pi.single i 1)‖ₑ ^ 2 ∂Measure.pi (cubeCoordinateLaw Q) := by
      gcongr with i
      exact cube_coordinate_lintegral_le Q F hF i
    _ = _ := by
      rw [← Finset.mul_sum, ← lintegral_finsetSum _ (fun i _ => hm i)]
      simp only [hsum, mul_assoc]

private theorem cube_integral_pullback {d : ℕ} (Q : Poisson.Cube d) (H : Point d → ℝ) :
    (∫ x in Q.set, H x) = (ENNReal.ofReal ((2 * Q.radius) ^ d)).toReal *
      ∫ x, H (WithLp.toLp 2 x) ∂Measure.pi (cubeCoordinateLaw Q) := by
  have h := (cube_ofLp_measurePreserving Q).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (H ∘ WithLp.toLp 2)
  simpa only [Function.comp_apply, WithLp.toLp_ofLp, integral_smul_measure,
    smul_eq_mul] using h

private theorem cube_pullback_memLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Q : Poisson.Cube d) (H : Point d → E) (hH : MemLp H 2 (volume.restrict Q.set)) :
    MemLp (H ∘ WithLp.toLp 2) 2 (Measure.pi (cubeCoordinateLaw Q)) := by
  have hS : ENNReal.ofReal ((2 * Q.radius) ^ d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos two_pos Q.radius_pos) d)).ne'
  have he := (cube_ofLp_measurePreserving Q).symm
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have h := (hH.comp_measurePreserving he).smul_measure (ENNReal.inv_ne_top.mpr hS)
  simpa only [smul_smul, ENNReal.inv_mul_cancel hS ENNReal.ofReal_ne_top, one_smul,
    MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp] using h

private theorem cube_poincare_smooth {d : ℕ} (Q : Poisson.Cube d)
    (f : Point d → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in Q.set, (f x - EyringKramer.Multiwell.Comparison.referenceMean Q.set f) ^ 2) ≤
      ((d : ℝ) / 2) * (2 * Q.radius) ^ 2 * ∫ x in Q.set, ‖gradient f x‖ ^ 2 := by
  let μ := Measure.pi (cubeCoordinateLaw Q)
  let F : (Fin d → ℝ) → ℝ := f ∘ WithLp.toLp 2
  let G : (Fin d → ℝ) → Point d := gradient f ∘ WithLp.toLp 2
  have hQK := Poisson.cube_subset_closedBall Q
  have hK := isCompact_closedBall Q.center (((d : ℝ) + 1) * Q.radius)
  have hfQ : MemLp f 2 (volume.restrict Q.set) :=
    hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hK Q.isOpen_set.measurableSet hQK 2
  have hgQ : MemLp (gradient f) 2 (volume.restrict Q.set) :=
    (hf.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact
      hK Q.isOpen_set.measurableSet hQK 2
  have hfμ : MemLp F 2 μ := cube_pullback_memLp Q f hfQ
  have hgμ : MemLp G 2 μ := cube_pullback_memLp Q (gradient f) hgQ
  have hp : MemLp (fun z : (Fin d → ℝ) × (Fin d → ℝ) => F z.2 - F z.1) 2 (μ.prod μ) :=
    (hfμ.comp_snd μ).sub (hfμ.comp_fst μ)
  have hpair : ENNReal.ofReal (∫ z, ‖F z.2 - F z.1‖ ^ 2 ∂μ.prod μ) =
      ∫⁻ z, ‖F z.2 - F z.1‖ₑ ^ 2 ∂μ.prod μ := by
    simpa only [Measure.restrict_univ, ENNReal.rpow_two] using
      (TauCeti.MeasureTheory.ofReal_setIntegral_norm_sq_eq (S := univ)
        (hp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn)
  have hgrad : ENNReal.ofReal (∫ x, ‖G x‖ ^ 2 ∂μ) = ∫⁻ x, ‖G x‖ₑ ^ 2 ∂μ := by
    simpa only [Measure.restrict_univ, ENNReal.rpow_two] using
      (TauCeti.MeasureTheory.ofReal_setIntegral_norm_sq_eq (S := univ)
        (hgμ.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn)
  have h := cube_gradient_lintegral_le Q f hf
  change (∫⁻ z, ‖F z.2 - F z.1‖ₑ ^ 2 ∂μ.prod μ) ≤
    (d : ℝ≥0∞) * ENNReal.ofReal ((2 * Q.radius) ^ 2) * ∫⁻ x, ‖G x‖ₑ ^ 2 ∂μ at h
  rw [← hpair, ← hgrad, ← ENNReal.ofReal_natCast d,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hdbl : (∫ z, ‖F z.2 - F z.1‖ ^ 2 ∂μ.prod μ) =
      2 * ∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_prod _ hp.integrable_sq, cube_double_oscillation μ F hfμ]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, average_eq_integral, mul_one]
  rw [hdbl] at hreal
  have hvar : (∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ) ≤
      ((d : ℝ) / 2) * (2 * Q.radius) ^ 2 * ∫ x, ‖G x‖ ^ 2 ∂μ := by
    linarith only [hreal]
  have hvol : (volume Q.set).toReal = (ENNReal.ofReal ((2 * Q.radius) ^ d)).toReal := by
    simpa only [integral_const, Measure.restrict_apply_univ, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one, mul_one] using
      (cube_integral_pullback Q (fun _ => 1))
  have hm : EyringKramer.Multiwell.Comparison.referenceMean Q.set f = ∫ x, F x ∂μ := by
    have hS : (ENNReal.ofReal ((2 * Q.radius) ^ d)).toReal ≠ 0 :=
      (ENNReal.toReal_pos
        (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos two_pos Q.radius_pos) d)).ne'
        ENNReal.ofReal_ne_top).ne'
    rw [EyringKramer.Multiwell.Comparison.referenceMean, hvol, cube_integral_pullback Q f,
      ← mul_assoc, inv_mul_cancel₀ hS, one_mul]
    rfl
  rw [cube_integral_pullback Q, cube_integral_pullback Q, hm]
  change (ENNReal.ofReal ((2 * Q.radius) ^ d)).toReal *
      (∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ) ≤
    ((d : ℝ) / 2) * (2 * Q.radius) ^ 2 *
      ((ENNReal.ofReal ((2 * Q.radius) ^ d)).toReal * ∫ x, ‖G x‖ ^ 2 ∂μ)
  convert mul_le_mul_of_nonneg_left hvar ENNReal.toReal_nonneg using 1
  ring

/-- The coordinate-segment Poincaré estimate on a cube, with coefficient `d / 2`,
extended from smooth functions by local Sobolev density. -/
theorem cube_poincare_sharp {d : ℕ} (_hd : 1 ≤ d) (Q : Poisson.Cube d)
    (f : Point d → ℝ) (g : Point d → Point d) (_hf : Poisson.MemH1LocOn ⊤ f g) :
    (∫ x in Q.set, (f x - EyringKramer.Multiwell.Comparison.referenceMean Q.set f) ^ 2) ≤
      ((d : ℝ) / 2) * (2 * Q.radius) ^ 2 * ∫ x in Q.set, ‖g x‖ ^ 2 := by
  let μ := volume.restrict Q.set
  let K := closedBall Q.center (((d : ℝ) + 1) * Q.radius)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hQK : Q.set ⊆ K := Poisson.cube_subset_closedBall Q
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (hK.isBounded.subset hQK).measure_lt_top.ne
  have hV : 0 < μ.real univ := by
    change 0 < (volume.restrict Q.set).real univ
    rw [Measure.real, Measure.restrict_apply_univ]
    apply ENNReal.toReal_pos _ (hK.isBounded.subset hQK).measure_lt_top.ne
    exact (ne_of_gt ((measure_ball_pos volume Q.center Q.radius_pos).trans_le
      (measure_mono (Poisson.ball_subset_cube Q))))
  have hLp := _hf.2 K hK (subset_univ _)
  have hf : MemLp f 2 μ := hLp.1.mono_measure (Measure.restrict_mono_set _ hQK)
  have hg : MemLp g 2 μ := hLp.2.mono_measure (Measure.restrict_mono_set _ hQK)
  obtain ⟨fn, hfn, hlim⟩ := cube_smooth_density Q f g _hf
  have hfnLp (n : ℕ) : MemLp (fn n) 2 μ :=
    (hfn n).continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hK Q.isOpen_set.measurableSet hQK 2
  have hgnLp (n : ℕ) : MemLp (gradient (fn n)) 2 μ :=
    ((hfn n).continuous_gradient (by simp)).continuousOn.memLp_restrict_of_subset_isCompact
      hK Q.isOpen_set.measurableSet hQK 2
  have hval : Tendsto (fun n => ∫ x, |fn n x - f x| ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) hlim
  have hgrad : Tendsto (fun n => ∫ x, ‖gradient (fn n) x - g x‖ ^ 2 ∂μ)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) hlim
  have hge : Tendsto (fun n => eLpNorm (gradient (fn n) - g) 2 μ) atTop (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hgrad)
    simpa only [MemLp.eLpNorm_two_eq_ofReal_sqrt_integral ((hgnLp _).sub hg),
      Pi.sub_apply, Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using ht
  have henergy := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hg hgnLp hge
  let P (v : Point d → ℝ) : Point d × Point d → ℝ := fun z => v z.2 - v z.1
  have hP (v : Point d → ℝ) (hv : MemLp v 2 μ) : MemLp (P v) 2 (μ.prod μ) :=
    (hv.comp_snd μ).sub (hv.comp_fst μ)
  have herr (n : ℕ) : (∫ z, ‖P (fn n) z - P f z‖ ^ 2 ∂μ.prod μ) ≤
      (4 * μ.real univ) * ∫ x, |fn n x - f x| ^ 2 ∂μ := by
    let e : Point d → ℝ := fun x => fn n x - f x
    have he : MemLp e 2 μ := (hfnLp n).sub hf
    calc
      _ ≤ ∫ z : Point d × Point d, 2 * (e z.2) ^ 2 + 2 * (e z.1) ^ 2 ∂μ.prod μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (((he.comp_snd μ).integrable_sq.const_mul 2).add
            ((he.comp_fst μ).integrable_sq.const_mul 2))
        apply ae_of_all
        intro z
        simp only [P, Pi.add_apply, Real.norm_eq_abs, sq_abs]
        dsimp only [e]
        nlinarith only [sq_nonneg ((fn n z.2 - f z.2) + (fn n z.1 - f z.1))]
      _ = _ := by
        rw [integral_add ((he.comp_snd μ).integrable_sq.const_mul 2)
          ((he.comp_fst μ).integrable_sq.const_mul 2), integral_const_mul,
          integral_const_mul, integral_fun_snd (fun x : Point d => e x ^ 2),
          integral_fun_fst (fun x : Point d => e x ^ 2)]
        simp only [smul_eq_mul, sq_abs]
        ring
  have hPerr : Tendsto (fun n => ∫ z, ‖P (fn n) z - P f z‖ ^ 2 ∂μ.prod μ)
      atTop (𝓝 0) := by
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) herr
      (by simpa only [mul_zero] using hval.const_mul (4 * μ.real univ))
  have hPe : Tendsto (fun n => eLpNorm (P (fn n) - P f) 2 (μ.prod μ)) atTop (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hPerr)
    simpa only [MemLp.eLpNorm_two_eq_ofReal_sqrt_integral
      ((hP (fn _) (hfnLp _)).sub (hP f hf)), Pi.sub_apply,
      Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using ht
  have hPE := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    (hP f hf) (fun n => hP (fn n) (hfnLp n)) hPe
  have hm (v : Point d → ℝ) : EyringKramer.Multiwell.Comparison.referenceMean Q.set v =
      ⨍ x, v x ∂μ := by
    rw [EyringKramer.Multiwell.Comparison.referenceMean, average_eq, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ]
  have hdbl (v : Point d → ℝ) (hv : MemLp v 2 μ) :
      (∫ z, ‖P v z‖ ^ 2 ∂μ.prod μ) =
      (2 * μ.real univ) * ∫ x, (v x -
        EyringKramer.Multiwell.Comparison.referenceMean Q.set v) ^ 2 ∂μ := by
    simp only [P, Real.norm_eq_abs, sq_abs]
    rw [integral_prod _ (hP v hv).integrable_sq, cube_double_oscillation μ v hv, hm]
  have hi (n : ℕ) : (∫ z, ‖P (fn n) z‖ ^ 2 ∂μ.prod μ) ≤
      ((2 * μ.real univ) * (((d : ℝ) / 2) * (2 * Q.radius) ^ 2)) *
        ∫ x, ‖gradient (fn n) x‖ ^ 2 ∂μ := by
    rw [hdbl (fn n) (hfnLp n)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (cube_poincare_smooth Q (fn n) ((hfn n).of_le (by simp)))
      (mul_nonneg two_pos.le hV.le)
  have hle := le_of_tendsto_of_tendsto hPE
    (henergy.const_mul ((2 * μ.real univ) * (((d : ℝ) / 2) * (2 * Q.radius) ^ 2)))
    (Eventually.of_forall hi)
  rw [hdbl f hf] at hle
  exact (mul_le_mul_iff_right₀ (mul_pos two_pos hV)).1 (by simpa only [mul_assoc] using hle)

/-- Consecutive overlaps control the deviation from the last cube's mean. The sum of
the cube energies is bounded by the energy on the union times the number of cubes. -/
theorem cube_chain_telescoping {d : ℕ} (_hd : 1 ≤ d) (Q : Poisson.CubeChain d)
    (ell omega : ℝ) (_hell : ∀ i, 2 * (Q.cube i).radius ≤ ell) (_homega : 0 < omega)
    (_hover : ∀ i : Fin Q.length,
      omega ≤ volume.real ((Q.cube i.castSucc).set ∩ (Q.cube i.succ).set))
    (f : Point d → ℝ) (g : Point d → Point d) (_hf : Poisson.MemH1LocOn ⊤ f g) :
    (∫ x in (Q.cube 0).set, (f x - EyringKramer.Multiwell.Comparison.referenceMean
      (Q.cube (Fin.last Q.length)).set f) ^ 2) ≤
      ((1 + 4 * (Q.length : ℝ) * ell ^ d / omega) * (d : ℝ) * ell ^ 2) *
        (∑ i, ∫ x in (Q.cube i).set, ‖g x‖ ^ 2) ∧
      (∑ i, ∫ x in (Q.cube i).set, ‖g x‖ ^ 2) ≤
        ((Q.length : ℝ) + 1) * ∫ x in Q.set, ‖g x‖ ^ 2 := by
  let S (i : Fin (Q.length + 1)) := (Q.cube i).set
  let O (i : Fin Q.length) := S i.castSucc ∩ S i.succ
  let a (i : Fin (Q.length + 1)) :=
    EyringKramer.Multiwell.Comparison.referenceMean (S i) f
  let D (i : Fin (Q.length + 1)) := ∫ x in S i, (f x - a i) ^ 2
  let E (i : Fin (Q.length + 1)) := ∫ x in S i, ‖g x‖ ^ 2
  let A := (d : ℝ) / 2 * ell ^ 2
  let K (i : Fin (Q.length + 1)) :=
    closedBall (Q.cube i).center (((d : ℝ) + 1) * (Q.cube i).radius)
  have hK (i : Fin (Q.length + 1)) : IsCompact (K i) := isCompact_closedBall _ _
  have hSK (i : Fin (Q.length + 1)) : S i ⊆ K i := Poisson.cube_subset_closedBall _
  have hfinite (i : Fin (Q.length + 1)) : IsFiniteMeasure (volume.restrict (S i)) :=
    isFiniteMeasure_restrict.2 ((hK i).isBounded.subset (hSK i)).measure_lt_top.ne
  have hLp (i : Fin (Q.length + 1)) :
      MemLp f 2 (volume.restrict (S i)) ∧ MemLp g 2 (volume.restrict (S i)) := by
    obtain ⟨hf, hg⟩ := _hf.2 (K i) (hK i) (subset_univ _)
    exact ⟨hf.mono_measure (Measure.restrict_mono_set _ (hSK i)),
      hg.mono_measure (Measure.restrict_mono_set _ (hSK i))⟩
  have hdev (i : Fin (Q.length + 1)) : IntegrableOn (fun x => (f x - a i) ^ 2) (S i) := by
    let := hfinite i
    exact ((hLp i).1.sub (memLp_const (a i))).integrable_sq
  have hD (i : Fin (Q.length + 1)) : 0 ≤ D i := integral_nonneg fun _ => sq_nonneg _
  have hE (i : Fin (Q.length + 1)) : 0 ≤ E i := integral_nonneg fun _ => sq_nonneg _
  have hell : 0 ≤ ell := (mul_pos two_pos (Q.cube 0).radius_pos).le.trans (_hell 0)
  have hP (i : Fin (Q.length + 1)) : D i ≤ A * E i := by
    refine (cube_poincare_sharp _hd (Q.cube i) f g _hf).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos two_pos (Q.cube i).radius_pos).le (_hell i) 2)
      (by positivity)) (hE i)
  have hvol : volume.real (S 0) ≤ ell ^ d := by
    have heq : volume.real (S 0) = (2 * (Q.cube 0).radius) ^ d := by
      simpa only [integral_const, Measure.restrict_apply_univ, Measure.real, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (pow_nonneg (mul_pos two_pos (Q.cube 0).radius_pos).le d)] using
        (cube_integral_pullback (Q.cube 0) (fun _ => 1))
    exact heq.le.trans
      (pow_le_pow_left₀ (mul_pos two_pos (Q.cube 0).radius_pos).le (_hell 0) d)
  have hstep (i : Fin Q.length) :
      (a i.castSucc - a i.succ) ^ 2 ≤ (2 / omega) * (D i.castSucc + D i.succ) := by
    have hleft : O i ⊆ S i.castSucc := inter_subset_left
    have hright : O i ⊆ S i.succ := inter_subset_right
    have hadd := TauCeti.MeasureTheory.setIntegral_norm_add_sq_le
      (g := fun x => -(f x - a i.castSucc)) (h := fun x => f x - a i.succ)
      (by simpa only [norm_neg, Real.norm_eq_abs, sq_abs] using (hdev i.castSucc).mono_set hleft)
      (by simpa only [Real.norm_eq_abs, sq_abs] using (hdev i.succ).mono_set hright)
    rw [div_mul_eq_mul_div, le_div_iff₀ _homega, mul_comm _ omega]
    calc
      _ ≤ volume.real (O i) * (a i.castSucc - a i.succ) ^ 2 :=
        mul_le_mul_of_nonneg_right (_hover i) (sq_nonneg _)
      _ ≤ 2 * (∫ x in O i, (f x - a i.castSucc) ^ 2) +
          2 * (∫ x in O i, (f x - a i.succ) ^ 2) := by
        simpa only [neg_sub, sub_add_sub_cancel, Real.norm_eq_abs, sq_abs,
          sub_sq_comm (a i.castSucc), setIntegral_const, smul_eq_mul] using hadd
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hdev i.castSucc) (ae_of_all _ fun _ => sq_nonneg _)
              hleft.eventuallySubset) two_pos.le)
          (mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hdev i.succ) (ae_of_all _ fun _ => sq_nonneg _)
              hright.eventuallySubset) two_pos.le)
  have htel : (∑ i : Fin Q.length, (a i.castSucc - a i.succ)) =
      a 0 - a (Fin.last Q.length) := by
    have h := (Fin.sum_univ_castSucc a).symm.trans (Fin.sum_univ_succ a)
    rw [Finset.sum_sub_distrib]
    linarith only [h]
  have hleft : (∑ i : Fin Q.length, D i.castSucc) ≤ ∑ i, D i := by
    rw [Fin.sum_univ_castSucc D]
    exact le_add_of_nonneg_right (hD _)
  have hright : (∑ i : Fin Q.length, D i.succ) ≤ ∑ i, D i := by
    rw [Fin.sum_univ_succ D]
    exact le_add_of_nonneg_left (hD _)
  have hmean : (a 0 - a (Fin.last Q.length)) ^ 2 ≤
      (4 * (Q.length : ℝ) / omega) * ∑ i, D i := by
    calc
      _ ≤ (Q.length : ℝ) * ∑ i : Fin Q.length, (a i.castSucc - a i.succ) ^ 2 := by
        rw [← htel]
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i : Fin Q.length => a i.castSucc - a i.succ))
      _ ≤ (Q.length : ℝ) * ((2 / omega) * ((∑ i, D i) + (∑ i, D i))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ ≤ ∑ i : Fin Q.length, (2 / omega) * (D i.castSucc + D i.succ) :=
            Finset.sum_le_sum fun i _ => hstep i
          _ ≤ _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            exact mul_le_mul_of_nonneg_left (add_le_add hleft hright)
              (div_nonneg two_pos.le _homega.le)
      _ = _ := by ring
  constructor
  · let b := a 0 - a (Fin.last Q.length)
    let := hfinite 0
    change (∫ x in S 0, (f x - a (Fin.last Q.length)) ^ 2) ≤ _
    have hsum : (∑ i, D i) ≤ A * ∑ i, E i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hP i
    have hzero : D 0 ≤ ∑ i, D i :=
      Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ _)
    calc
      _ ≤ 2 * D 0 + 2 * (volume.real (S 0) * b ^ 2) := by
        have h := TauCeti.MeasureTheory.setIntegral_norm_add_sq_le (s := S 0)
          (g := fun x => f x - a 0) (h := fun _ => b)
          (by simpa only [Real.norm_eq_abs, sq_abs] using hdev 0)
          (show Integrable (fun _ : Point d => ‖b‖ ^ 2) (volume.restrict (S 0)) from
            integrable_const _)
        simpa only [b, sub_add_sub_cancel, Real.norm_eq_abs, sq_abs,
          setIntegral_const, smul_eq_mul, D] using h
      _ ≤ 2 * (∑ i, D i) + 2 * (ell ^ d * ((4 * (Q.length : ℝ) / omega) * ∑ i, D i)) :=
        add_le_add (mul_le_mul_of_nonneg_left hzero two_pos.le)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hvol hmean (sq_nonneg b) (pow_nonneg hell _)) two_pos.le)
      _ = (2 + 2 * ell ^ d * (4 * (Q.length : ℝ) / omega)) * ∑ i, D i := by ring
      _ ≤ (2 + 2 * ell ^ d * (4 * (Q.length : ℝ) / omega)) * (A * ∑ i, E i) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        change _ = ((1 + 4 * (Q.length : ℝ) * ell ^ d / omega) * (d : ℝ) * ell ^ 2) *
          ∑ i, E i
        dsimp only [A]
        ring
  · have hg : IntegrableOn (fun x => ‖g x‖ ^ 2) Q.set :=
      integrableOn_finite_iUnion.2 fun i =>
        (hLp i).2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hsub (i : Fin (Q.length + 1)) : S i ⊆ Q.set := subset_iUnion S i
    calc
      (∑ i, E i) ≤ ∑ _i : Fin (Q.length + 1), ∫ x in Q.set, ‖g x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          setIntegral_mono_set hg (ae_of_all _ fun _ => sq_nonneg _) (hsub i).eventuallySubset
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]

/-- The sharp cube-chain estimate with Gibbs weight and energy restricted to the chain union.
The terminal reference is the Lebesgue mean, and no global integrability is required.
The weighting argument adapts `Analytic.weighted_cube_chain_bound_of_local`
(Benny Avelin, Apache-2.0) to the sharp constant and local union energy. -/
theorem weighted_cube_chain_sharp {d : ℕ} (_hd : 1 ≤ d) (Q : Poisson.CubeChain d)
    (ell omega : ℝ) (_hell : ∀ i, 2 * (Q.cube i).radius ≤ ell) (_homega : 0 < omega)
    (_hover : ∀ i : Fin Q.length,
      omega ≤ volume.real ((Q.cube i.castSucc).set ∩ (Q.cube i.succ).set))
    (V : Point d → ℝ) (_hV : Continuous V) (f : Point d → ℝ) (g : Point d → Point d)
    (_hf : Poisson.MemH1LocOn ⊤ f g) (ε : ℝ) (_hε : 0 < ε) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x / ε)))
    (∫ x in (Q.cube 0).set, (f x - EyringKramer.Multiwell.Comparison.referenceMean
      (Q.cube (Fin.last Q.length)).set f) ^ 2 ∂μ) ≤
      (((Q.length : ℝ) + 1) *
        ((1 + 4 * (Q.length : ℝ) * ell ^ d / omega) * (d : ℝ) * ell ^ 2)) * ε⁻¹ *
        Real.exp ((sSup (V '' Q.set) - sInf (V '' (Q.cube 0).set)) / ε) *
          (ε * ∫ x in Q.set, ‖g x‖ ^ 2 ∂μ) := by
  intro μ
  let a := EyringKramer.Multiwell.Comparison.referenceMean
    (Q.cube (Fin.last Q.length)).set f
  let C := (1 + 4 * (Q.length : ℝ) * ell ^ d / omega) * (d : ℝ) * ell ^ 2
  let K := ⋃ i : Fin (Q.length + 1),
    closedBall (Q.cube i).center (((d : ℝ) + 1) * (Q.cube i).radius)
  have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_closedBall _ _
  have hsub : Q.set ⊆ K := iUnion_mono fun i => Poisson.cube_subset_closedBall (Q.cube i)
  have hfirst : (Q.cube 0).set ⊆ Q.set := subset_iUnion (fun i => (Q.cube i).set) 0
  have hQ : MeasurableSet Q.set := (isOpen_iUnion fun i => (Q.cube i).isOpen_set).measurableSet
  have hLp := _hf.2 K hK (subset_univ _)
  have hfinite : IsFiniteMeasure (volume.restrict (Q.cube 0).set) :=
    isFiniteMeasure_restrict.2 (hK.isBounded.subset (hfirst.trans hsub)).measure_lt_top.ne
  have hdev : IntegrableOn (fun x => (f x - a) ^ 2) (Q.cube 0).set := by
    let := hfinite
    exact ((hLp.1.mono_measure
      (Measure.restrict_mono_set _ (hfirst.trans hsub))).sub (memLp_const a)).integrable_sq
  have hg : IntegrableOn (fun x => ‖g x‖ ^ 2) Q.set :=
    IntegrableOn.mono_set (hLp.2.integrable_norm_pow two_ne_zero) hsub
  have hρ : Continuous (fun x => Real.exp (-V x / ε)) := by fun_prop
  have hgμ : IntegrableOn (fun x => ‖g x‖ ^ 2) Q.set μ := by
    rw [show μ = volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-V x / ε))) from rfl,
      IntegrableOn, restrict_withDensity hQ]
    apply (integrable_withDensity_iff_integrable_smul'
      hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    simpa only [IntegrableOn, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using
      IntegrableOn.continuousOn_mul_of_subset hρ.continuousOn hg hK hQ hsub
  let m := sInf (V '' (Q.cube 0).set)
  let M := sSup (V '' Q.set)
  have hm : BddBelow (V '' (Q.cube 0).set) :=
    (hK.image _hV).bddBelow.mono (image_mono (hfirst.trans hsub))
  have hM : BddAbove (V '' Q.set) :=
    (hK.image _hV).bddAbove.mono (image_mono hsub)
  let A := Real.exp (-m / ε)
  let B := Real.exp (M / ε)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hupper : μ.restrict (Q.cube 0).set ≤
      ENNReal.ofReal A • volume.restrict (Q.cube 0).set := by
    rw [show μ = volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-V x / ε))) from rfl,
      restrict_withDensity (Q.cube 0).isOpen_set.measurableSet, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (Q.cube 0).isOpen_set.measurableSet] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (csInf_le hm ⟨x, hx, rfl⟩)) _hε.le)
  have hlower : volume.restrict Q.set ≤ ENNReal.ofReal B • μ.restrict Q.set := by
    calc
      _ = (volume.restrict Q.set).withDensity 1 := withDensity_one.symm
      _ ≤ _ := by
        rw [show μ = volume.withDensity
          (fun x => ENNReal.ofReal (Real.exp (-V x / ε))) from rfl,
          restrict_withDensity hQ, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hQ] with x hx
        have hxV : V x ≤ M := le_csSup hM ⟨x, hx, rfl⟩
        change 1 ≤ ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-V x / ε))
        rw [← ENNReal.ofReal_mul hB, show B = Real.exp (M / ε) from rfl,
          ← Real.exp_add, ← add_div, ← sub_eq_add_neg, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hxV) _hε.le))
  have hmass : (∫ x in (Q.cube 0).set, (f x - a) ^ 2 ∂μ) ≤
      A * ∫ x in (Q.cube 0).set, (f x - a) ^ 2 := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hA, smul_eq_mul] using
      integral_mono_measure hupper (ae_of_all _ fun x => sq_nonneg (f x - a))
        (hdev.smul_measure ENNReal.ofReal_ne_top)
  have hgrad : (∫ x in Q.set, ‖g x‖ ^ 2) ≤ B * ∫ x in Q.set, ‖g x‖ ^ 2 ∂μ := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul] using
      integral_mono_measure hlower (ae_of_all _ fun x => sq_nonneg ‖g x‖)
        (hgμ.smul_measure ENNReal.ofReal_ne_top)
  have hell : 0 ≤ ell := (mul_pos two_pos (Q.cube 0).radius_pos).le.trans (_hell 0)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hplain, hsum⟩ := cube_chain_telescoping _hd Q ell omega _hell _homega _hover f g _hf
  have hexp : A * B = Real.exp ((M - m) / ε) := by
    dsimp only [A, B]
    rw [← Real.exp_add, ← add_div, neg_add_eq_sub]
  calc
    _ ≤ A * (C * (((Q.length : ℝ) + 1) * ∫ x in Q.set, ‖g x‖ ^ 2)) :=
      hmass.trans (mul_le_mul_of_nonneg_left
        (hplain.trans (mul_le_mul_of_nonneg_left hsum hC)) hA)
    _ ≤ A * (C * (((Q.length : ℝ) + 1) *
        (B * ∫ x in Q.set, ‖g x‖ ^ 2 ∂μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgrad (by positivity)) hC) hA
    _ = (((Q.length : ℝ) + 1) * C) * Real.exp ((M - m) / ε) *
        (∫ x in Q.set, ‖g x‖ ^ 2 ∂μ) := by rw [← hexp]; ring
    _ = _ := by
      dsimp only [C, M, m]
      field_simp

end EyringKramer.Multiwell.Spectral
