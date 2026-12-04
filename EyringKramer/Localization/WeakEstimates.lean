/-
Copyright (c) 2026 Benny Avelin and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, the Tau Ceti contributors
-/
module

public import EyringKramer.Localization.Objects
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LocalBoundsOnBalls
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.LowerOrder
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.MeasureTheory.Measure.Restrict.Chain

/-! # Local estimates for the weak drift equation

The local weak formulation uses a specified gradient. The lemmas below connect that
formulation to the bundled Sobolev functions used in the De Giorgi estimates.

The cutoff integrability arguments adapt
`TauCeti/Analysis/PDE/Regularity/LocalBoundedness/LowerOrder.lean`, by the Tau Ceti
contributors and distributed under the Apache 2.0 license.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

namespace EyringKramer.Localization

variable {d : ℕ}

/-- Choose an everywhere bounded representative of an essentially bounded drift. -/
private theorem exists_bounded_drift {W : Opens (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : 0 ≤ M) (hb : AEStronglyMeasurable b (volume.restrict W))
    (hbb : ∀ᵐ x ∂volume.restrict W, ‖b x‖ ≤ M) :
    ∃ b' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      b' =ᵐ[volume.restrict W] b ∧ AEStronglyMeasurable b' (volume.restrict W) ∧
        ∀ x, ‖b' x‖ ≤ M := by
  classical
  let b' := fun x => if ‖b x‖ ≤ M then b x else 0
  have heq : b' =ᵐ[volume.restrict W] b :=
    hbb.mono fun x hx => ite_eq_left hx
  refine ⟨b', heq, hb.congr heq.symm, fun x => ?_⟩
  dsimp only [b']
  split_ifs with hx
  · exact hx
  · simpa only [norm_zero] using hM

/-- Restrict local `H¹` data to a ball whose closure stays in the original domain. -/
private theorem exists_sobolev_ball
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : EyringKramer.Poisson.MemH1LocOn W u g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hball : Metric.closedBall x₀ r ⊆ W) :
    ∃ v : W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2,
      W1p.value v =ᵐ[volume.restrict (Metric.ball x₀ r)] u ∧
        W1p.gradient v =ᵐ[volume.restrict (Metric.ball x₀ r)] g := by
  have hLp := hu.2 _ (isCompact_closedBall x₀ r) hball
  have hmono : volume.restrict (Metric.ball x₀ r) ≤
      volume.restrict (Metric.closedBall x₀ r) :=
    Measure.restrict_mono Metric.ball_subset_closedBall le_rfl
  exact W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    (hLp.1.mono_measure hmono) (hLp.2.mono_measure hmono)
    (hu.1.mono (Metric.ball_subset_closedBall.trans hball))

/-- The weak equation is unchanged when the drift is changed on a null set. -/
private theorem weakDriftSolution_congr_drift
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {b b' g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakDriftSolution W b f u g) (hb : b' =ᵐ[volume.restrict W] b) :
    IsWeakDriftSolution W b' f u g := by
  refine ⟨hu.1, fun φ hφ hcpt hts => ?_⟩
  have heq : (∫ x in W, ⟪b' x, g x⟫_ℝ * φ x) =
      ∫ x in W, ⟪b x, g x⟫_ℝ * φ x :=
    integral_congr_ae (hb.mono fun x hx =>
      congrArg (fun z => ⟪z, g x⟫_ℝ * φ x) hx)
  rw [heq]
  exact hu.2 φ hφ hcpt hts

/-- Bundle the weak equation on an interior ball, extending smooth tests by density. -/
private theorem exists_sobolev_solution_ball
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {b g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakDriftSolution W b f u g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hball : Metric.closedBall x₀ r ⊆ W)
    (hb : MemLp b ⊤ (volume.restrict (Metric.ball x₀ r)))
    (hf : MemLp f 2 (volume.restrict (Metric.ball x₀ r))) :
    ∃ v : W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2,
      W1p.value v =ᵐ[volume.restrict (Metric.ball x₀ r)] u ∧
      W1p.gradient v =ᵐ[volume.restrict (Metric.ball x₀ r)] g ∧
      ∀ w : W1p0 volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2,
        energyFormH1 (fun _ => 1) b 0 v (w : W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2) =
          ∫ x in Metric.ball x₀ r,
            f x * W1p.value (w : W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2) x := by
  obtain ⟨v, hv, hg⟩ := exists_sobolev_ball hu.1 hball
  have hcoeff := memLp_energyIntegrand_of_memLp_top (mu := volume)
    (Omega := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩)
    (b := b) (a := fun _ => 1) (c := 0) (Lam := 1) (by norm_num)
    (aestronglyMeasurable_const (b := (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun x _ eta xi => by
      simpa only [Matrix.one_mulVec, one_mul, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, mul_comm] using (abs_real_inner_le_norm xi eta)) hb MemLp.zero
  refine ⟨v, hv, hg, fun w => ?_⟩
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
    (hf.toLp f) v).2 (fun φ => ?_) w).trans (integral_congr_ae ?_)
  · have hφ := hu.2 φ φ.contDiff φ.hasCompactSupport
      (φ.tsupport_subset.trans (Metric.ball_subset_closedBall.trans hball))
    have hB : ∫ x in W, ⟪b x, g x⟫_ℝ * φ x = ∫ x, ⟪b x, g x⟫_ℝ * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h =>
          hx ((φ.tsupport_subset.trans (Metric.ball_subset_closedBall.trans hball)) h),
          mul_zero]
    have hF : ∫ x in W, f x * φ x = ∫ x, f x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h =>
          hx ((φ.tsupport_subset.trans (Metric.ball_subset_closedBall.trans hball)) h),
          mul_zero]
    rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient g
      (φ.tsupport_subset.trans (Metric.ball_subset_closedBall.trans hball)), hB, hF] at hφ
    rw [energyFormH1_eq_principal_add_setIntegral (ι := Fin d) (mu := volume)
      (Omega := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩)
      (memLp_energyIntegrand_const_zero_zero (ι := Fin d) (mu := volume)
        (Omega := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) 1) hb MemLp.zero,
      energyFormH1_one_zero_zero_apply]
    have h1 : (∫ x in Metric.ball x₀ r,
        W1p.gradient (W1p.ofTestFunctionₗ volume _ 2 φ) x ⬝ᵥ W1p.gradient v x) =
        ∫ x, ⟪g x, gradient φ x⟫_ℝ := by
      rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient g φ.tsupport_subset]
      refine integral_congr_ae ?_
      filter_upwards [hg, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx hψ
      rw [W1p.gradient_ofTestFunctionₗ, hψ, hx]
      exact (EuclideanSpace.inner_eq_star_dotProduct (g x) (gradient φ x)).symm
    have h2 : (∫ x in Metric.ball x₀ r,
        (⟪b x, W1p.gradient v x⟫_ℝ + (0 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          W1p.value v x) * W1p.value (W1p.ofTestFunctionₗ volume _ 2 φ) x) =
        ∫ x, ⟪b x, g x⟫_ℝ * φ x := by
      have hsmall : (∫ x in Metric.ball x₀ r, ⟪b x, g x⟫_ℝ * φ x) =
          ∫ x, ⟪b x, g x⟫_ℝ * φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp only [φ.zero_on_compl hx, Pi.zero_apply, mul_zero]
      refine (integral_congr_ae ?_).trans hsmall
      filter_upwards [hg, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
        with x hx hψ
      simp only [hx, hψ, Pi.zero_apply, zero_mul, add_zero]
    have hsmall : (∫ x in Metric.ball x₀ r, f x * φ x) = ∫ x, f x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp only [φ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    have hforce : (∫ x in Metric.ball x₀ r, (hf.toLp f) x * φ x) =
        ∫ x in Metric.ball x₀ r, f x * φ x :=
      integral_congr_ae (hf.coeFn_toLp.mono fun x hx =>
        congrArg (· * φ x) hx)
    exact (congrArg₂ (· + ·) h1 h2).trans (hφ.trans (hsmall.symm.trans hforce.symm))
  · filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]

private theorem truncation_max_identity (a F l : ℝ) :
    max (max (a - F) 0 + F - l) 0 =
      max (a - max l F) 0 + max (F - l) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Bounded forcing enters De Giorgi's class after flooring the solution at its bound. -/
private theorem caccioppoli_floor
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M F : ℝ}
    (hF : 0 ≤ F) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hbb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ M)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (hfb : ∀ᵐ x ∂volume.restrict Ω, f x ≤ F) (u : W1p volume Ω 2)
    (hu : ∀ w : W1p0 volume Ω 2,
      energyFormH1 (fun _ => 1) b 0 u (w : W1p volume Ω 2) =
        ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x) :
    CaccioppoliAboveLinear (W1p.posPartAbove (by norm_num) hF u + W1p.const F)
      0 8 ((2 * M) ^ 2 + 4) 4 := by
  let v := W1p.posPartAbove (by norm_num) hF u + W1p.const F
  have hv : ∀ᵐ x ∂volume.restrict Ω,
      W1p.value v x = max (W1p.value u x - F) 0 + F := by
    filter_upwards [W1p.value_add_const_ae (W1p.posPartAbove (by norm_num) hF u) F,
      W1p.value_posPartAbove_ae (by norm_num) hF u] with x hx hy
    exact hx.trans (congrArg (· + F) hy)
  refine CaccioppoliAboveLinear.intro fun l hl hwl ψ hψ hcpt hts => ?_
  let k := max l F
  have hk : 0 ≤ k := hF.trans (le_max_right _ _)
  have hwk := W1p.memLp_posPartAbove hk u
  let z := W1p.posPartAboveOfMemLp (by norm_num) k u hwk
  let w := W1p.posPartAboveOfMemLp (by norm_num) l v hwl
  have hz := W1p.value_posPartAboveOfMemLp_ae (by norm_num) k u hwk
  have hw := W1p.value_posPartAboveOfMemLp_ae (by norm_num) l v hwl
  have heq : w = z + W1p.const (max (F - l) 0) := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [hw, hz, hv, W1p.value_add_const_ae z (max (F - l) 0)]
      with x hx hy hvx hc
    rw [hx, hvx, hc, hy]
    exact truncation_max_identity _ _ _
  have hg : W1p.gradient w = W1p.gradient z := by
    rw [heq, W1p.gradient_add_const]
  have hzw : ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ W1p.value z x ∧ 0 ≤ W1p.value w x ∧ W1p.value z x ≤ W1p.value w x ∧
        f x * W1p.value z x ≤ W1p.value w x ^ 2 + l * W1p.value w x := by
    filter_upwards [hz, hw, hv, hfb] with x hzx hwx hvx hfx
    have hz0 : 0 ≤ W1p.value z x := hzx.symm ▸ le_max_right _ _
    have hw0 : 0 ≤ W1p.value w x := hwx.symm ▸ le_max_right _ _
    have hzw : W1p.value z x ≤ W1p.value w x := by
      rw [hwx, hvx, truncation_max_identity, ← hzx]
      exact le_add_of_nonneg_right (le_max_right _ _)
    have hFv : F ≤ W1p.value v x := by
      rw [hvx]
      exact le_add_of_nonneg_left (le_max_right _ _)
    have hprod : W1p.value v x * W1p.value w x =
        W1p.value w x ^ 2 + l * W1p.value w x := by
      rw [hwx]
      rcases le_or_gt (W1p.value v x) l with hx | hx
      · rw [max_eq_right (sub_nonpos.mpr hx)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr hx.le)]
        ring
    refine ⟨hz0, hw0, hzw, ?_⟩
    calc
      f x * W1p.value z x ≤ F * W1p.value z x :=
        mul_le_mul_of_nonneg_right hfx hz0
      _ ≤ F * W1p.value w x := mul_le_mul_of_nonneg_left hzw hF
      _ ≤ W1p.value v x * W1p.value w x := mul_le_mul_of_nonneg_right hFv hw0
      _ = _ := hprod
  obtain ⟨K, -, hψK, hgradK⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hψm := (hψ.continuous.pow 2).aestronglyMeasurable (μ := volume.restrict Ω)
  have hψb : ∀ᵐ x ∂volume.restrict Ω, ‖ψ x ^ 2‖ ≤ K ^ 2 := .of_forall fun x => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hψK x) 2
  have hgm := (((hψ.continuous_gradient (by simp)).norm).pow 2).aestronglyMeasurable
    (μ := volume.restrict Ω)
  have hgb : ∀ᵐ x ∂volume.restrict Ω, ‖‖gradient ψ x‖ ^ 2‖ ≤ K ^ 2 :=
    .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgradK x) 2
  have hY := (Lp.memLp (W1p.value w)).integrable_sq.bdd_mul hgm hgb
  have hZ := (Lp.memLp (W1p.value w)).integrable_sq.bdd_mul hψm hψb
  have hW := ((Lp.memLp (W1p.value w)).integrable one_le_two).bdd_mul hψm hψb
  simp only [Pi.pow_apply] at hY hZ hW
  have hsource : Integrable (fun x => ψ x ^ 2 * f x * W1p.value z x)
      (volume.restrict Ω) := by
    convert ((Lp.memLp f).integrable_mul (Lp.memLp (W1p.value z))).bdd_mul hψm hψb using 1
    ext x
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  have hYle : (∫ x in Ω, ‖gradient ψ x‖ ^ 2 * W1p.value z x ^ 2) ≤
      ∫ x in Ω, ‖gradient ψ x‖ ^ 2 * W1p.value w x ^ 2 := by
    apply integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hY
    exact hzw.mono fun x hx =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.2.1 2) (sq_nonneg _)
  have hZle : (∫ x in Ω, ψ x ^ 2 * W1p.value z x ^ 2) ≤
      ∫ x in Ω, ψ x ^ 2 * W1p.value w x ^ 2 := by
    apply integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hZ
    exact hzw.mono fun x hx =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.2.1 2) (sq_nonneg _)
  have hSle : (∫ x in Ω, ψ x ^ 2 * f x * W1p.value z x) ≤
      (∫ x in Ω, ψ x ^ 2 * W1p.value w x ^ 2) +
        l * ∫ x in Ω, ψ x ^ 2 * W1p.value w x := by
    rw [← integral_const_mul, ← integral_add hZ (hW.const_mul l)]
    apply integral_mono_ae hsource (hZ.add (hW.const_mul l))
    filter_upwards [hzw] with x hx
    simp only [Pi.add_apply]
    nlinarith only [mul_le_mul_of_nonneg_left hx.2.2.2 (sq_nonneg (ψ x))]
  have hell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one _
  have hc := hell.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_memLp
      (c := (0 : EuclideanSpace ℝ (Fin d) → ℝ))
      aestronglyMeasurable_const hb aestronglyMeasurable_const hbb
      (gamma := 0) (fun x _ => by change ‖(0 : ℝ)‖ ≤ 0; exact norm_zero.le)
      (f := f) (fun w _ => (hu w).le) hwk hψ hcpt hts
  change (∫ x in Ω, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2) ≤ _
  dsimp only at hc
  change (∫ x in Ω, ψ x ^ 2 * ‖W1p.gradient z x‖ ^ 2) ≤ _ at hc
  simp only [div_one, mul_one, Pi.zero_apply, zero_mul, sub_zero] at hc
  rw [hg]
  simp only [sub_zero]
  nlinarith only [hc, hYle, mul_le_mul_of_nonneg_left hZle (sq_nonneg (2 * M)), hSle]

/-- Uniform half-ball bounds for the solution floored at the forcing bound. -/
private theorem exists_floor_local_l2 (hd : 1 ≤ d) (M : ℝ) :
    ∃ D > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (F : ℝ),
      0 ≤ F →
      AEStronglyMeasurable b (volume.restrict (Metric.ball 0 4)) →
      (∀ x, ‖b x‖ ≤ M) →
      AEStronglyMeasurable f (volume.restrict (Metric.ball 0 4)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 4), |f x| ≤ F) →
      IsWeakDriftSolution ⟨Metric.ball 0 4, Metric.isOpen_ball⟩ b f u g →
      ∀ y s, 0 < s → Metric.ball y s ⊆ Metric.ball 0 3 →
        ∀ᵐ x ∂volume.restrict (Metric.ball y (s / 2)),
          max (u x - F) 0 + F ≤ D * s ^ (-(d : ℝ) / 2) *
            √(∫ x in Metric.ball y s, (max (u x - F) 0 + F) ^ 2) := by
  have instNonemptyFinForUpper : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨D, hD, hmain⟩ :=
    exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_of_caccioppoliAboveLinear
      (ι := Fin d) (mu := volume)
  refine ⟨D * (9 + ((2 * M) ^ 2 + 8) * 9) ^ d, by positivity, ?_⟩
  intro b f u g F hF hb hbb hf hfb hu y s hs hsub
  have hrad : s + dist y 0 ≤ 3 := (TauCeti.ball_subset_ball_iff hs).mp hsub
  have hs3 : s ≤ 3 := by linarith only [hrad, dist_nonneg (x := y) (y := 0)]
  have hcl : Metric.closedBall y s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4 :=
    Metric.closedBall_subset_ball' (by linarith only [hrad])
  have hsub4 := Metric.ball_subset_closedBall.trans hcl
  have hmono : volume.restrict (Metric.ball y s) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
    Measure.restrict_mono hsub4 le_rfl
  have instFiniteBallVolume : IsFiniteMeasure (volume.restrict (Metric.ball y s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hbU := hb.mono_measure hmono
  have hfU := hf.mono_measure hmono
  have hfbU := ae_restrict_of_ae_restrict_of_subset hsub4 hfb
  have hbtop := memLp_top_of_bound hbU M (.of_forall hbb)
  have hf2 : MemLp f 2 (volume.restrict (Metric.ball y s)) :=
    MemLp.of_bound hfU F (hfbU.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
  obtain ⟨v, hv, _, hveq⟩ := exists_sobolev_solution_ball hu hcl hbtop hf2
  have hforce : ∀ w : W1p0 volume ⟨Metric.ball y s, Metric.isOpen_ball⟩ 2,
      energyFormH1 (fun _ => 1) b 0 v (w : W1p volume ⟨Metric.ball y s, Metric.isOpen_ball⟩ 2) =
        ∫ x in Metric.ball y s, (hf2.toLp f) x *
          W1p.value (w : W1p volume ⟨Metric.ball y s, Metric.isOpen_ball⟩ 2) x := by
    intro w
    exact (hveq w).trans (integral_congr_ae (hf2.coeFn_toLp.symm.mono fun x hx =>
      congrArg (· * W1p.value (w : W1p volume ⟨Metric.ball y s, Metric.isOpen_ball⟩ 2) x) hx))
  have hboundf : ∀ᵐ x ∂volume.restrict (Metric.ball y s), (hf2.toLp f) x ≤ F := by
    filter_upwards [hf2.coeFn_toLp, hfbU] with x hx hfx
    exact hx.trans_le ((le_abs_self _).trans hfx)
  let vF := W1p.posPartAbove (by norm_num) hF v + W1p.const F
  have hcacc := caccioppoli_floor (Ω := ⟨Metric.ball y s, Metric.isOpen_ball⟩)
    hF hbU (fun x _ => hbb x) (hf2.toLp f) hboundf v hforce
  have hbound := hmain (u := vF) (k := 0) (A := 8) (B := (2 * M) ^ 2 + 4)
    (E := 4) (x₀ := y) (R := s) subset_rfl (by norm_num) (by positivity)
    (by norm_num) hs (by simpa only [W1p.restrictL_self] using hcacc)
  have hvF : ∀ᵐ x ∂volume.restrict (Metric.ball y s),
      W1p.value vF x = max (u x - F) 0 + F := by
    filter_upwards [W1p.value_add_const_ae (W1p.posPartAbove (by norm_num) hF v) F,
      W1p.value_posPartAbove_ae (by norm_num) hF v, hv] with x hx hy hz
    rw [hx, hy, hz]
  have hint : (∫ x in Metric.ball y s, max (W1p.value vF x - 0) 0 ^ 2) =
      ∫ x in Metric.ball y s, (max (u x - F) 0 + F) ^ 2 := by
    refine integral_congr_ae (hvF.mono fun x hx => ?_)
    simp only [hx, sub_zero, max_eq_left (add_nonneg (le_max_right _ _) hF)]
  have hvhalf := ae_restrict_of_ae_restrict_of_subset
    (Metric.ball_subset_ball (show s / 2 ≤ s by linarith only [hs])) hvF
  have hfac : D * (1 + 8 + (((2 * M) ^ 2 + 4) + 4) * s ^ 2) ^ d ≤
      D * (9 + ((2 * M) ^ 2 + 8) * 9) ^ d := by
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply pow_le_pow_left₀ (by positivity)
    have hsSq : s ^ 2 ≤ 9 := by nlinarith only [pow_le_pow_left₀ hs.le hs3 2]
    nlinarith only [mul_le_mul_of_nonneg_left hsSq
      (show 0 ≤ (2 * M) ^ 2 + 8 by positivity)]
  simp only [zero_add, Fintype.card_fin, hint] at hbound
  filter_upwards [hbound, hvhalf] with x hx hvx
  rw [hvx] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hs.le _)) (Real.sqrt_nonneg _))

/-- Half-ball estimates give an essential bound on a smaller concentric ball. -/
private theorem ae_bound_on_two_of_local_l2
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {D e : ℝ} (hD : 0 ≤ D)
    (hw : MemLp w 2 (volume.restrict (Metric.ball 0 3)))
    (H : ∀ y s, 0 < s → Metric.ball y s ⊆ Metric.ball 0 3 →
      ∀ᵐ x ∂volume.restrict (Metric.ball y (s / 2)),
        w x ≤ D * s ^ e * √(∫ x in Metric.ball y s, w x ^ 2)) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2),
      w x ≤ D * √(∫ x in Metric.ball 0 3, w x ^ 2) := by
  refine TauCeti.ae_restrict_of_subset_iUnion_isOpen
    (t := fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 =>
      Metric.ball (y : EuclideanSpace ℝ (Fin d)) (1 / 2))
    (fun _ => Metric.isOpen_ball) ?_ ?_
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by norm_num)⟩
  · intro y
    have hsub : Metric.ball (y : EuclideanSpace ℝ (Fin d)) 1 ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 3 :=
      Metric.ball_subset_ball' (by linarith only [Metric.mem_ball.mp y.property])
    have hybound := H y 1 zero_lt_one hsub
    simp only [Real.one_rpow, mul_one] at hybound
    filter_upwards [hybound] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (setIntegral_mono_set hw.integrable_sq (.of_forall fun x => sq_nonneg (w x))
        hsub.eventuallySubset)) hD)

private theorem lpNorm_floor_le
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {p q F : ℝ}
    (hF : 0 ≤ F) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hu : MemLp (fun x => max (u x) 0) (ENNReal.ofReal p) μ) :
    lpNorm (fun x => max (u x - F) 0 + F) (ENNReal.ofReal q) μ ≤
      lpNorm (fun x => max (u x) 0) (ENNReal.ofReal p) μ *
          (μ univ ^ (1 / q - 1 / p)).toReal + F * (μ.real univ) ^ q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : 0 < p := hq0.trans_le hqp
  have hqe : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have huq := hu.mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  have hsum := huq.add (memLp_const F)
  have hdom : ∀ x, ‖max (u x - F) 0 + F‖ ≤ max (u x) 0 + F := fun x => by
    rw [Real.norm_of_nonneg (add_nonneg (le_max_right _ _) hF)]
    exact add_le_add (max_le_max (sub_le_self (u x) hF) le_rfl) le_rfl
  have hcomp : lpNorm (fun x => max (u x) 0) (ENNReal.ofReal q) μ ≤
      lpNorm (fun x => max (u x) 0) (ENNReal.ofReal p) μ *
        (μ univ ^ (1 / q - 1 / p)).toReal := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
      (ENNReal.ofReal_le_ofReal hqp) hu.aestronglyMeasurable
    have hfinite : eLpNorm (fun x => max (u x) 0) (ENNReal.ofReal p) μ *
        μ univ ^ (1 / q - 1 / p) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top hu.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp)) (measure_ne_top μ univ))
    have h' := ENNReal.toReal_mono hfinite (by
      simpa only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le] using h)
    simpa only [ENNReal.toReal_mul, lpNorm] using h'
  have hconst : lpNorm (fun _ : EuclideanSpace ℝ (Fin d) => F) (ENNReal.ofReal q) μ =
      F * (μ.real univ) ^ q⁻¹ := by
    rw [lpNorm_const' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
      Real.norm_of_nonneg hF, ENNReal.toReal_ofReal hq0.le]
  calc
    _ ≤ lpNorm (fun x => max (u x) 0 + F) (ENNReal.ofReal q) μ :=
      lpNorm_mono_real hsum hdom
    _ ≤ lpNorm (fun x => max (u x) 0) (ENNReal.ofReal q) μ +
        lpNorm (fun _ : EuclideanSpace ℝ (Fin d) => F) (ENNReal.ofReal q) μ :=
      lpNorm_add_le huq hqe
    _ ≤ _ := add_le_add hcomp hconst.le

/-- The local upper estimate for the weak drift equation, with bounded forcing. -/
theorem weak_drift_local_upper {d : ℕ} (hd : 1 ≤ d) (p M : ℝ)
    (hp : 1 < p) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (F : ℝ)
      (_hF : 0 ≤ F)
      (_hb : AEStronglyMeasurable b
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)))
      (_hbb : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4),
        ‖b x‖ ≤ M)
      (_hf : AEStronglyMeasurable f
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)))
      (_hfb : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4),
        |f x| ≤ F)
      (_hu : IsWeakDriftSolution
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, Metric.isOpen_ball⟩ b f u g),
      MemLp (fun x => max (u x) 0) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        max (u x) 0 ≤ C *
          ((eLpNorm (fun x => max (u x) 0) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal + F) := by
  let q := min p 2
  have hq : 1 < q := lt_min hp (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq2 : q ≤ 2 := min_le_right _ _
  have hqp : q ≤ p := min_le_left _ _
  obtain ⟨D, hD, H⟩ := exists_floor_local_l2 hd M
  obtain ⟨C₀, hC₀, hmain⟩ :=
    TauCeti.exists_ae_le_mul_rpow_mul_setIntegral_rpow_of_forall_ball
      (mu := volume) (X := EuclideanSpace ℝ (Fin d)) (-(d : ℝ) / 2) D hq0 hq2
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball 0 2)
  let A := (μ univ ^ (1 / q - 1 / p)).toReal
  let B := (μ.real univ) ^ q⁻¹
  let L := C₀ * (2 : ℝ) ^ (2 * (-(d : ℝ) / 2) / q)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hL : 0 < L := mul_pos hC₀ (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨L * (1 + A + B), mul_pos hL (by linarith only [hA, hB]), ?_⟩
  intro b f u g F hF hb hbb hf hfb hu
  obtain ⟨b', heq, hb', hbb'⟩ := exists_bounded_drift
    (W := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, Metric.isOpen_ball⟩) hM hb hbb
  have hu' := weakDriftSolution_congr_drift hu heq
  have Hloc := H b' f u g F hF hb' hbb' hf hfb hu'
  let w := fun x => max (u x - F) 0 + F
  have hw0 : ∀ x, 0 ≤ w x := fun x => add_nonneg (le_max_right _ _) hF
  have hupw : ∀ x, max (u x) 0 ≤ w x := fun x => by
    refine max_le ?_ (hw0 x)
    have := le_max_left (u x - F) 0
    dsimp only [w]
    linarith only [this]
  have hK : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 3 ⊆ Metric.ball 0 4 :=
    Metric.closedBall_subset_ball (by norm_num)
  have huK := hu.1.2 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 3) hK
  have hu3 : MemLp u 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 3)) :=
    huK.1.mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have instFiniteThreeBallVolume :
    IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 3)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have instFiniteTwoBallVolume : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw3 : MemLp w 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 3)) :=
    ((hu3.sub (memLp_const F)).pos_part).add (memLp_const F)
  have h23 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ Metric.ball 0 3 :=
    Metric.ball_subset_ball (by norm_num)
  have hw2 : MemLp w 2 μ := hw3.mono_measure (Measure.restrict_mono h23 le_rfl)
  have hbdd := ae_bound_on_two_of_local_l2 hD.le hw3 Hloc
  have hup : MemLp (fun x => max (u x) 0) (ENNReal.ofReal p) μ :=
    MemLp.of_bound ((hu3.pos_part).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono h23 le_rfl)) (D * √(∫ x in Metric.ball 0 3, w x ^ 2))
      (hbdd.mono fun x hx => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact (hupw x).trans hx)
  refine ⟨hup, ?_⟩
  have hest := hmain hw0 hw2 fun y s hs hsub => Hloc y s hs (hsub.trans h23)
  have hwq := hw2.mono_exponent (ENNReal.ofReal_le_of_le_toReal (by simpa using hq2))
  have hnorm : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, w x ^ q) ^ q⁻¹ =
      lpNorm w (ENNReal.ofReal q) μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hwq.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [Real.norm_of_nonneg (hw0 _), μ]
  have hnormle := lpNorm_floor_le hF hq.le hqp hup
  change lpNorm w (ENNReal.ofReal q) μ ≤
    lpNorm (fun x => max (u x) 0) (ENNReal.ofReal p) μ * A + F * B at hnormle
  have hfin : lpNorm (fun x => max (u x) 0) (ENNReal.ofReal p) μ * A + F * B ≤
      (1 + A + B) * (lpNorm (fun x => max (u x) 0) (ENNReal.ofReal p) μ + F) := by
    nlinarith only [hF, lpNorm_nonneg (f := fun x => max (u x) 0)
      (p := ENNReal.ofReal p) (μ := μ), mul_nonneg hA hF,
      mul_nonneg hB (lpNorm_nonneg (f := fun x => max (u x) 0)
        (p := ENNReal.ofReal p) (μ := μ))]
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num] at hest
  filter_upwards [hest] with x hx
  rw [hnorm] at hx
  exact (hupw x).trans (hx.trans ((mul_le_mul_of_nonneg_left
    (hnormle.trans hfin) hL.le).trans_eq (by simp only [lpNorm, μ]; ring)))

/-! The shift by the forcing bound converts the equation into a homogeneous equation.
The clipped coefficient below also handles a zero forcing bound. -/

private theorem exists_shifted_homogeneous
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : ℝ} (hF : 0 ≤ F)
    (hb : MemLp b ⊤ (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω))
    (hfb : ∀ᵐ x ∂volume.restrict Ω, |f x| ≤ F)
    (v : W1p volume Ω 2)
    (hv0 : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value v x)
    (hv : ∀ w : W1p0 volume Ω 2,
      energyFormH1 (fun _ => 1) b 0 v (w : W1p volume Ω 2) =
        ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x) :
    ∃ c : EuclideanSpace ℝ (Fin d) → ℝ,
      AEStronglyMeasurable c (volume.restrict Ω) ∧ (∀ x, ‖c x‖ ≤ 1) ∧
      ∀ w : W1p0 volume Ω 2,
        energyFormH1 (fun _ => 1) b c (v + W1p.const F)
          (w : W1p volume Ω 2) = 0 := by
  classical
  let q := fun x => -f x / (W1p.value v x + F)
  have hqm : AEStronglyMeasurable q (volume.restrict Ω) :=
    (hf.aestronglyMeasurable.aemeasurable.neg.div
      ((Lp.aestronglyMeasurable (W1p.value v)).aemeasurable.add
        aemeasurable_const)).aestronglyMeasurable
  let c := fun x => max (-1) (min 1 (q x))
  have hcm : AEStronglyMeasurable c (volume.restrict Ω) :=
    (aemeasurable_const.max (aemeasurable_const.min hqm.aemeasurable)).aestronglyMeasurable
  have hcb : ∀ x, ‖c x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hc : MemLp c ⊤ (volume.restrict Ω) := MemLp.of_bound hcm 1 (.of_forall hcb)
  have heq : ∀ᵐ x ∂volume.restrict Ω,
      c x * (W1p.value v x + F) = -f x := by
    filter_upwards [hv0, hfb] with x hx hfx
    have hden : 0 ≤ W1p.value v x + F := add_nonneg hx hF
    have hq : |q x| ≤ 1 := by
      dsimp only [q]
      rw [abs_div, abs_neg, abs_of_nonneg hden]
      rcases eq_or_lt_of_le hden with hz | hz
      · rw [← hz, div_zero]
        norm_num
      · exact (div_le_one hz).mpr (hfx.trans (le_add_of_nonneg_left hx))
    have hcx : c x = q x := by
      rw [show c x = max (-1) (min 1 (q x)) from rfl,
        min_eq_right (abs_le.mp hq).2, max_eq_right (abs_le.mp hq).1]
    rw [hcx]
    by_cases hz : W1p.value v x + F = 0
    · have hzero : f x = 0 := abs_eq_zero.mp (le_antisymm
        (hfx.trans (by linarith only [hx, hz])) (abs_nonneg _))
      rw [hz, mul_zero, hzero, neg_zero]
    · exact div_mul_cancel₀ _ hz
  refine ⟨c, hcm, hcb, fun w => ?_⟩
  rw [energyFormH1_eq_principal_add_setIntegral (ι := Fin d) (mu := volume) (Omega := Ω)
    (memLp_energyIntegrand_const_zero_zero (ι := Fin d) (mu := volume) (Omega := Ω) 1) hb hc,
    energyFormH1_add_const_left]
  have hsplit := energyFormH1_eq_principal_add_setIntegral
    (ι := Fin d) (mu := volume) (Omega := Ω)
    (memLp_energyIntegrand_const_zero_zero (ι := Fin d) (mu := volume) (Omega := Ω) 1)
    hb (MemLp.zero) v (w : W1p volume Ω 2)
  have hgrad := W1p.gradient_add_const (u := v) F
  have hint := (memLp_inner_gradient hb v).integrable_mul
    (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
  have hforce := hf.integrable_mul (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
  change Integrable (fun x => ⟪b x, W1p.gradient v x⟫_ℝ *
    W1p.value (w : W1p volume Ω 2) x) (volume.restrict Ω) at hint
  change Integrable (fun x => f x * W1p.value (w : W1p volume Ω 2) x)
    (volume.restrict Ω) at hforce
  have hmass : (∫ x in Ω,
      (⟪b x, W1p.gradient (v + W1p.const F) x⟫_ℝ +
        c x * W1p.value (v + W1p.const F) x) *
          W1p.value (w : W1p volume Ω 2) x) =
      (∫ x in Ω, ⟪b x, W1p.gradient v x⟫_ℝ *
        W1p.value (w : W1p volume Ω 2) x) -
      ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x := by
    rw [← integral_sub hint hforce]
    apply integral_congr_ae
    filter_upwards [heq, W1p.value_add_const_ae v F] with x hx hval
    rw [hgrad, hval, hx]
    ring
  rw [hmass]
  simp only [Pi.zero_apply, zero_mul, add_zero] at hsplit
  linarith only [hv w, hsplit]

/-- The weak Harnack estimate for nonnegative solutions with bounded drift and forcing. -/
theorem weak_drift_weak_harnack {d : ℕ} (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ p : ℝ, 1 < p ∧ ∃ C > 0,
      ∀ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (f u : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (F : ℝ)
        (_hF : 0 ≤ F)
        (_hb : AEStronglyMeasurable b
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)))
        (_hbb : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4),
          ‖b x‖ ≤ M)
        (_hf : AEStronglyMeasurable f
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)))
        (_hfb : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4),
          |f x| ≤ F)
        (_hu : IsWeakDriftSolution
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, Metric.isOpen_ball⟩ b f u g),
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4),
          0 ≤ u x) →
        MemLp u (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) ∧
          (eLpNorm u (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal ≤
            C * (essInf u
              (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) + F) := by
  have instNonemptyFinForHarnack : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hsqrt : 1 ≤ Real.sqrt (d : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  let ρ : ℝ := 1 / (32 * Real.sqrt (d : ℝ))
  have hρ : 0 < ρ := div_pos zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hsqrt])
  have hρlarge : 16 * Real.sqrt (d : ℝ) * ρ = 1 / 2 := by
    dsimp only [ρ]
    field_simp
    ring
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ρ)
  have hmρ : (2 : ℝ) < m * ρ := (div_lt_iff₀ hρ).mp hm
  obtain ⟨K, hK, H⟩ :=
    TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder
      (ι := Fin d) (mu := volume) (lam := 1) (Lam := 1) (M + 1)
  let L : ℝ := K ^ (2 * m + 2)
  let V : ℝ := (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) ^ (1 / 2 : ℝ)
  have hL : 0 < L := pow_pos hK _
  have hV : 0 < V := Real.rpow_pos_of_pos
    (Metric.measureReal_ball_pos volume 0 (by norm_num)) _
  let C := L * V
  have hC : 0 < C := mul_pos hL hV
  refine ⟨2, by norm_num, C, hC, ?_⟩
  intro b f u g F hF hb hbb hf hfb hu hu0
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 3, Metric.isOpen_ball⟩
  have h34 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 3 ⊆ Metric.ball 0 4 :=
    Metric.closedBall_subset_ball (by norm_num)
  have h34' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 3 ⊆ Metric.ball 0 4 :=
    Metric.ball_subset_closedBall.trans h34
  have h23 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ Metric.ball 0 3 :=
    Metric.ball_subset_ball (by norm_num)
  have h12 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hμ : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
    Measure.restrict_mono h34' le_rfl
  have instFiniteDriftDomainVolume :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨b', heq, hb', hbb'⟩ := exists_bounded_drift
    (W := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, Metric.isOpen_ball⟩) hM hb hbb
  have hbLp : MemLp b' ⊤ (volume.restrict Ω) :=
    MemLp.of_bound (hb'.mono_measure hμ) M (.of_forall hbb')
  have hfLp : MemLp f 2 (volume.restrict Ω) :=
    MemLp.of_bound (hf.mono_measure hμ) F
      ((ae_restrict_of_ae_restrict_of_subset h34' hfb).mono fun x hx =>
        by rwa [Real.norm_eq_abs])
  obtain ⟨v, hv, -, hvsol⟩ :=
    exists_sobolev_solution_ball (weakDriftSolution_congr_drift hu heq) h34 hbLp hfLp
  have hv0 : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value v x := by
    filter_upwards [hv, ae_restrict_of_ae_restrict_of_subset h34' hu0] with x hx hx0
    rwa [hx]
  obtain ⟨c, hcm, hcb, hcsol⟩ := exists_shifted_homogeneous hF hbLp hfLp
    (ae_restrict_of_ae_restrict_of_subset h34' hfb) v hv0 hvsol
  have hvshift : W1p.value (v + W1p.const F) =ᵐ[volume.restrict Ω] (fun x => u x + F) := by
    filter_upwards [hv, W1p.value_add_const_ae v F] with x hx hshift
    rw [hshift, hx]
  have hvshift0 : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (v + W1p.const F) x := by
    filter_upwards [hvshift, ae_restrict_of_ae_restrict_of_subset h34' hu0] with x hx hx0
    rw [hx]
    exact add_nonneg hx0 hF
  have hloc : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
      ∀ᵐ x ∂volume.restrict (Metric.ball z ρ),
        ∀ᵐ y ∂volume.restrict (Metric.ball z ρ), u y + F ≤ K * (u x + F) := by
    intro z hz
    have hball : Metric.ball z (16 * Real.sqrt (Fintype.card (Fin d) : ℝ) * ρ) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [Fintype.card_fin, hρlarge]
      exact Metric.ball_subset_ball' (by
        have := Metric.mem_closedBall.mp hz
        linarith only [this])
    have hsmall : Metric.ball z ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (Metric.ball_subset_ball (by
        rw [Fintype.card_fin]
        nlinarith only [hρ.le, hsqrt])).trans hball
    have h := H (uniformlyEllipticOn_const_one_one _)
      aestronglyMeasurable_const (hb'.mono_measure hμ) hcm
      (fun x _ => hbb' x) (fun x _ => hcb x) hcsol hvshift0 hball
      (by nlinarith only [hM, hρ1]) (by nlinarith only [hM, hρ.le, hρ1])
    have he := ae_restrict_of_ae_restrict_of_subset hsmall hvshift
    filter_upwards [h, he] with x hx hex
    filter_upwards [hx, he] with y hy hey
    rwa [hex, hey] at hy
  have hchain := TauCeti.ae_ae_le_pow_mul_of_forall_mem_closedBall hK.le hρ hmρ hloc
  change ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2),
    ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2),
      u y + F ≤ L * (u x + F) at hchain
  have hu2 : MemLp u 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) :=
    ((Lp.memLp (W1p.value v)).ae_eq hv).mono_measure (Measure.restrict_mono h23 le_rfl)
  norm_num only [ENNReal.ofReal_ofNat] at ⊢
  refine ⟨hu2, ?_⟩
  let μ₁ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let μ₂ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)
  have instFiniteOuterBallVolume : IsFiniteMeasure μ₂ :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have instNonzeroInnerBallVolume : NeZero μ₁ := ⟨Measure.restrict_eq_zero.not.mpr
    (Metric.measure_ball_pos volume 0 (by norm_num)).ne'⟩
  have hnonneg2 := ae_restrict_of_ae_restrict_of_subset (h23.trans h34') hu0
  have hnonneg1 := ae_restrict_of_ae_restrict_of_subset h12 hnonneg2
  have hnorm : ∀ᵐ x ∂μ₁, lpNorm u 2 μ₂ ≤ C * (u x + F) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h12 hchain, hnonneg1]
      with x hx hx0
    have hbnd : ∀ᵐ y ∂μ₂, ‖u y‖ ≤ L * (u x + F) := by
      filter_upwards [hx, hnonneg2] with y hy hy0
      rw [Real.norm_of_nonneg hy0]
      exact (le_add_of_nonneg_right hF).trans hy
    have hn := eLpNorm_le_of_ae_bound (p := 2) hu2.aestronglyMeasurable hbnd
    have hc0 : 0 ≤ L * (u x + F) := mul_nonneg hL.le (add_nonneg hx0 hF)
    have hn' := ENNReal.toReal_mono (show μ₂ univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal (L * (u x + F)) ≠ (∞ : ℝ≥0∞) from
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (measure_ne_top μ₂ univ)) ENNReal.ofReal_ne_top) hn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← ENNReal.toReal_rpow] at hn'
    simpa only [lpNorm, ENNReal.toReal_ofNat, Measure.real,
      Measure.restrict_apply_univ, μ₂, C, V, one_div, mul_assoc, mul_comm, mul_left_comm] using hn'
  obtain ⟨x₀, hx₀⟩ := (ae_restrict_of_ae_restrict_of_subset h12 hchain).exists
  have hub : ∀ᵐ y ∂μ₁, u y ≤ L * (u x₀ + F) :=
    (ae_restrict_of_ae_restrict_of_subset h12 hx₀).mono fun y hy =>
      (le_add_of_nonneg_right hF).trans hy
  have hlow : ∀ᵐ x ∂μ₁, lpNorm u 2 μ₂ / C - F ≤ u x :=
    hnorm.mono fun x hx => by
      have := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hx)
      linarith only [this]
  have hinf := le_essInf_of_ae_le (lpNorm u 2 μ₂ / C - F) hlow
    (Filter.isCoboundedUnder_ge_of_eventually_le _ hub)
  have hdiv : lpNorm u 2 μ₂ / C ≤ essInf u μ₁ + F := by linarith only [hinf]
  exact (div_le_iff₀ hC).mp hdiv |>.trans_eq (mul_comm _ _)

end EyringKramer.Localization

end
