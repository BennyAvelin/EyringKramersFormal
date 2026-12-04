/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.WeightedSobolev
import EyringKramer.Setting.Assumptions
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.CubeChains
import EyringKramer.Poisson.Topology
import EyringKramer.Poisson.Boundary
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Integration
import EyringKramer.Poisson.WeightedCubeChains
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Compact and global weighted coercivity

The energy controls the Gibbs-weighted `L²` norm squared on the two-terminal Dirichlet space
and, at fixed noise, on the target Dirichlet space. Weighted cube chains control the mass on
compact balls. A square completion involving the gradient of the potential controls the tail,
first for compactly supported smooth functions and then by approximation. A quadratic lower
bound on the potential gives finite Gibbs mass for the Poisson exhaustion.
-/

public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Laplacian InnerProductSpace RealInnerProductSpace Topology

namespace EyringKramer.Poisson

variable {d : ℕ}

/-- For `η > 0`, the Gibbs-weighted `L²` mass of a `MemVD` function on a closed ball
is bounded by its squared weighted gradient norm times `C exp(η / (2ε))`, with `C > 0`
independent of `ε ∈ (0, 1]` and of the function. -/
theorem compact_two_terminal_bound {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε u g → (∫ x in Metric.closedBall a r, u x ^ 2 ∂gibbs V ε) ≤
          C * Real.exp (η / (2 * (ε : ℝ))) * (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε) := by
  classical
  choose Q hstart hend hosc using fun x : EuclideanSpace ℝ (Fin d) => low_cube_chain V Tm x η hη
  let O (x : EuclideanSpace ℝ (Fin d)) := ((Q x).cube 0).set
  obtain ⟨s, hs⟩ := compact_finite_subcover (closedBall a r) (isCompact_closedBall a r)
    O (fun x => ((Q x).cube 0).isOpen_set) (fun x _ => mem_iUnion.mpr ⟨x, hstart x⟩)
  choose C hC hchain using fun x =>
    weighted_cube_chain_bound V (Q x) (η / 2) (sub_le_iff_le_add'.2 (hosc x).le)
  have hsum : 0 ≤ ∑ x ∈ s, C x := Finset.sum_nonneg fun x _ => (hC x).le
  refine ⟨1 + ∑ x ∈ s, C x, add_pos_of_pos_of_nonneg one_pos hsum, ?_⟩
  intro ε u g hu
  have hzero (x : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ y ∂volume.restrict ((Q x).cube (Fin.last (Q x).length)).set, u y = 0 := by
    have hlast := ((Q x).cube (Fin.last (Q x).length)).isOpen_set.measurableSet
    rcases hend x with hA | hB
    · filter_upwards [ae_restrict_mem hlast, ae_restrict_of_ae hu.2.1] with y hy hz
      exact hz (hA hy)
    · filter_upwards [ae_restrict_mem hlast, ae_restrict_of_ae hu.2.2] with y hy hz
      exact hz (hB hy)
  have huInt := (memLp_two_iff_integrable_sq hu.1.2.1.aestronglyMeasurable).mp hu.1.2.1
  have hmeasure : (gibbs V ε).restrict (closedBall a r) ≤
      ∑ x ∈ s, (gibbs V ε).restrict (O x) := by
    rw [← Measure.sum_coe_finset]
    exact (Measure.restrict_mono hs le_rfl).trans
      (Measure.restrict_biUnion_le s.finite_toSet.countable)
  have hrestricted : ∀ x ∈ s, Integrable (fun y => u y ^ 2) ((gibbs V ε).restrict (O x)) :=
    fun _ _ => huInt.integrableOn
  calc
    _ ≤ ∫ y, u y ^ 2 ∂(∑ x ∈ s, (gibbs V ε).restrict (O x)) :=
      integral_mono_measure hmeasure (Eventually.of_forall fun y => sq_nonneg (u y))
        (integrable_finsetSum_measure.mpr hrestricted)
    _ = ∑ x ∈ s, ∫ y in O x, u y ^ 2 ∂gibbs V ε := integral_finsetSum_measure hrestricted
    _ ≤ ∑ x ∈ s, C x * Real.exp (η / (2 * (ε : ℝ))) *
        ∫ y, ‖g y‖ ^ 2 ∂gibbs V ε :=
      Finset.sum_le_sum fun x _ => by
        simpa only [div_div] using hchain x ε u g hu.1 (hzero x)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _))
        (integral_nonneg fun y => sq_nonneg ‖g y‖)

/-- The Gibbs-weighted `L²` mass of a `MemVB` function on a closed ball is bounded by
its squared weighted gradient norm times `C exp(Cprime / ε)`, with `C > 0` and `Cprime`
independent of `ε ∈ (0, 1]` and of the function. -/
theorem compact_target_bound {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ C Cprime : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)), MemVB Tm ε u g →
        (∫ x in Metric.closedBall a r, u x ^ 2 ∂gibbs V ε) ≤
          C * Real.exp (Cprime / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε) := by
  obtain ⟨n, Q, H, hcover, hQ⟩ := target_cube_cover V Tm a r
  choose C hC hbound using fun i => weighted_cube_chain_bound V (Q i) H (hQ i).2
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ i, C i) + 1, H, by linarith only [hsum], ?_⟩
  intro ε u g hu
  let μ := gibbs V ε
  let S (i : Fin n) := ((Q i).cube 0).set
  let f := fun x => u x ^ 2
  let I := ∫ x, ‖g x‖ ^ 2 ∂μ
  have hf : Integrable f (Measure.sum fun i => μ.restrict (S i)) :=
    integrable_sum_measure (fun _ => hu.1.2.1.integrable_sq.integrableOn) Summable.of_finite
  have hle : μ.restrict (closedBall a r) ≤ Measure.sum (fun i => μ.restrict (S i)) :=
    (Measure.restrict_mono hcover le_rfl).trans Measure.restrict_iUnion_le
  have hz : ∀ᵐ x ∂volume.restrict (interior Tm.B), u x = 0 :=
    (ae_restrict_iff' isOpen_interior.measurableSet).mpr hu.2
  have hpiece (i : Fin n) : (∫ x in S i, f x ∂μ) ≤ C i * Real.exp (H / (ε : ℝ)) * I := by
    exact hbound i ε u g hu.1 (ae_mono (Measure.restrict_mono (hQ i).1 le_rfl) hz)
  calc
    _ ≤ ∫ x, f x ∂Measure.sum (fun i => μ.restrict (S i)) :=
      integral_mono_measure hle (ae_of_all _ fun x => sq_nonneg (u x)) hf
    _ = ∑ i, ∫ x in S i, f x ∂μ := by rw [integral_sum_measure hf, tsum_fintype]
    _ ≤ ∑ i, C i * Real.exp (H / (ε : ℝ)) * I := Finset.sum_le_sum fun i _ => hpiece i
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
        (integral_nonneg fun x => sq_nonneg ‖g x‖)

/-- The ball `B(0, R)` is a bounded `C¹` domain with defining function `‖x‖² - R²`, and the
normalized gradient of that function is an outward normal of its closure. -/
private theorem ball_hasC1Boundary_isOutwardNormal {R : ℝ} (hR : 0 < R) :
    HasC1Boundary (ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
      IsOutwardNormal (closure (ball (0 : EuclideanSpace ℝ (Fin d)) R)) fun p =>
        ‖gradient (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 - R ^ 2) p‖⁻¹ •
          gradient (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 - R ^ 2) p := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ‖y‖ ^ 2 - R ^ 2 with hfdef
  have hf : ContDiff ℝ 1 f := (contDiff_norm_sq ℝ).sub contDiff_const
  have hg : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → gradient f x ≠ 0 := by
    intro x hx h
    have hgrad : gradient f x = (2 : ℝ) • x := by
      simp only [hfdef, sub_eq_add_neg, TauCeti.gradient_add_const]
      simpa only [sub_zero] using
        TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
    exact hx ((smul_eq_zero.mp (hgrad.symm.trans h)).resolve_left two_ne_zero)
  have hfr : ∀ p ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R),
      p ∈ ({0}ᶜ : Set _) := by
    rintro p hp (rfl : p = 0)
    refine hp.2 ?_
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self hR
  refine ⟨⟨isOpen_ball, isBounded_ball, fun p hp => ⟨{0}ᶜ, isOpen_compl_singleton, hfr p hp,
    f, hf.contDiffOn, fun x hx => hg x hx, fun x _ => ?_⟩⟩, fun p hp => ⟨{0}ᶜ,
    isOpen_compl_singleton, hfr p (frontier_closure_subset hp), f, hf.contDiffOn,
    hg p (hfr p (frontier_closure_subset hp)), fun x _ => ?_, rfl⟩⟩
  · rw [mem_ball_zero_iff, hfdef, sub_neg, sq_lt_sq₀ (norm_nonneg _) hR.le]
  · rw [closure_ball _ hR.ne', mem_closedBall_zero_iff, hfdef, sub_nonpos,
      sq_le_sq₀ (norm_nonneg _) hR.le]

/-- For smooth compactly supported `w`, the energy minus the Gibbs integral of
`(|∇U|² / (4ε) - ΔU / 2) w²` equals `ε ∫ |∇w - w ∇U / (2ε)|² dμ_ε`,
where `U` is the potential and `μ_ε` is the Gibbs measure. -/
theorem weighted_square_identity {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hc : HasCompactSupport w) :
    energyForm V ε (gradient w) (gradient w) -
        (∫ x, (‖gradient V.U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ V.U x / 2) * w x ^ 2
          ∂gibbs V ε) =
      (ε : ℝ) * ∫ x, ‖gradient w x - (w x / (2 * (ε : ℝ))) • gradient V.U x‖ ^ 2
        ∂gibbs V ε := by
  set U := V.U with hUdef
  set ρ := gibbsDensity V ε with hρdef
  have hε := noise_ne_zero ε
  have hU2 : ContDiff ℝ 2 U := (potential_assumptions V).smooth.of_le
    (WithTop.coe_le_coe.2 le_top)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdU : ContDiff ℝ 1 (fderiv ℝ U) := hU2.fderiv_right (by norm_num)
  have hUd : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw1.differentiable (by norm_num)
  have hρc : Continuous ρ := continuous_gibbsDensity V ε
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  -- Gibbs integrals as Lebesgue integrals against `ρ`
  have hconv : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ x, f x ∂gibbs V ε = ∫ x, ρ x * f x := by
    intro f
    rw [gibbs_eq_withDensity]
    simpa only [smul_eq_mul, ρ] using
      TauCeti.MeasureTheory.integral_withDensity_ofReal hρc.aemeasurable
        (Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le) f
  have hgU1 : ContDiff ℝ 1 (gradient U) := hU2.gradient_right (by norm_num)
  have hgUc : Continuous (gradient U) := hgU1.continuous
  have hgwc : Continuous (gradient w) := hw1.continuous_gradient one_ne_zero
  have hΔc : Continuous (Δ U) := hU2.continuous_laplacian
  -- compact support and integrability
  have hw0 : ∀ x, x ∉ tsupport w → w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hint : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, Continuous F →
      (∀ x, x ∉ tsupport w → F x = 0) → Integrable F := fun F hF h0 =>
    hF.integrable_of_support_subset_isCompact hc.isCompact
      (Function.support_subset_iff'.2 h0)
  -- Tau Ceti's weighted divergence, adapted to the coordinates used by Gauss–Green
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y => U y / ε
  let X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => (w y ^ 2) • gradient U y
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => Real.exp (-W y) • X y
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    ρ x * (w x ^ 2 * Δ U x - w x ^ 2 / ε * ‖gradient U x‖ ^ 2 +
      2 * w x * ⟪gradient w x, gradient U x⟫)
  have hW : ContDiff ℝ 1 W := (hU2.of_le (by norm_num)).div_const _
  have hX : ContDiff ℝ 1 X := (hw1.pow 2).smul hgU1
  have hF : ContDiff ℝ 1 F := hW.neg.exp.smul hX
  have hdiv : ∀ x, ∑ i, (fderiv ℝ F x (EuclideanSpace.single i 1)) i = A x := by
    intro x
    have htrace : (∑ i, (fderiv ℝ F x (EuclideanSpace.single i 1)) i) =
        LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    have hΔ : LinearMap.trace ℝ _ (fderiv ℝ (gradient U) x).toLinearMap = Δ U x := by
      rw [TauCeti.trace_fderiv_eq_sum_fderiv_apply_single
        (hgU1.differentiable one_ne_zero x),
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hdU.differentiable one_ne_zero x)]
      simp only [TauCeti.gradient_apply_eq_fderiv_apply_single, b, EuclideanSpace.basisFun_apply]
    have hW' : fderiv ℝ W x = (ε : ℝ)⁻¹ • fderiv ℝ U x := by
      change fderiv ℝ (fun y => U y / (ε : ℝ)) x = _
      simp_rw [div_eq_inv_mul]
      exact fderiv_const_mul (hUd x) _
    have hexp : Real.exp (-W x) = ρ x := by simp [W, ρ, U, gibbsDensity, neg_div]
    rw [htrace, show F = _ from rfl, TauCeti.trace_fderiv_exp_neg_smul
      (hW.differentiable one_ne_zero x) (hX.differentiable one_ne_zero x), hexp]
    dsimp only [X]
    rw [TauCeti.trace_fderiv_smul (χ := fun y => w y ^ 2) ((hwd x).pow 2)
      (hgU1.differentiable one_ne_zero x), hΔ, hW', fderiv_fun_pow 2 (hwd x)]
    simp only [A, Nat.reduceSub, pow_one, smul_apply, smul_eq_mul,
      map_smul, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    ring
  have hAc : Continuous A := by dsimp only [A]; fun_prop
  obtain ⟨R, hR0, hR⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  have hball := ball_hasC1Boundary_isOutwardNormal (d := d) hR0
  have hGG := gauss_green (ball (0 : EuclideanSpace ℝ (Fin d)) R) hball.1 _ hball.2 F
    hF.contDiffOn
  have hflux : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R), F x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport w := fun h => hx.2 (by rw [isOpen_ball.interior_eq]; exact hR h)
    simp [F, X, hw0 x hxs]
  have hA0 : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R → A x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport w := fun h => hx (hR h)
    simp [A, hw0 x hxs]
  have hS0 : ∫ x, A x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hA0]
    simp_rw [← hdiv]
    rw [hGG]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [hflux x hx]
  -- the pointwise identity
  have hkey : ∀ x,
      (ε : ℝ) * (ρ x * ‖gradient w x - (w x / (2 * (ε : ℝ))) • gradient U x‖ ^ 2) =
      (ε : ℝ) * (ρ x * ⟪gradient w x, gradient w x⟫) -
        ρ x * ((‖gradient U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U x / 2) * w x ^ 2) -
        A x / 2 := by
    intro x
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq (gradient w x)]
    dsimp only [A]
    field_simp
    ring
  have hF1 : Integrable fun x => (ε : ℝ) * (ρ x * ⟪gradient w x, gradient w x⟫) :=
    hint _ (by fun_prop) fun x hx => by
      simp [TauCeti.gradient_of_notMem_tsupport hx]
  have hF2 : Integrable fun x =>
      ρ x * ((‖gradient U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U x / 2) * w x ^ 2) :=
    hint _ (by fun_prop) fun x hx => by simp [hw0 x hx]
  have hF3 : Integrable fun x => A x / 2 :=
    (hint A hAc fun x hx => by simp [A, hw0 x hx]).div_const _
  rw [energyForm, hconv, hconv, hconv, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hF1 hF2, integral_congr_ae (Eventually.of_forall hkey),
    integral_sub (f := fun x => (ε : ℝ) * (ρ x * ⟪gradient w x, gradient w x⟫) -
        ρ x * ((‖gradient U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U x / 2) * w x ^ 2))
      (hF1.sub hF2) hF3, integral_div, hS0, zero_div, sub_zero]

/-- The Gibbs measure `gibbs V ε` has finite total mass for every `ε ∈ (0, 1]`. -/
theorem gibbs_mass_finite {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    gibbs V ε Set.univ < ∞ := by
  obtain ⟨c, hc, C, hC⟩ := (potential_assumptions V).quadratic_lower
  have hε := noise_pos ε
  have hgaussian := (isotropic_gaussian_integrable (d := d) (c / ε) (div_pos hc hε)).const_mul
    (Real.exp (C / ε))
  have hnonneg : 0 ≤ᵐ[volume] gibbsDensity V ε :=
    ae_of_all _ fun x => (gibbsDensity_pos V ε x).le
  have hdensity : Integrable (gibbsDensity V ε) := by
    refine hgaussian.mono_nonneg (continuous_gibbsDensity V ε).aestronglyMeasurable hnonneg ?_
    refine ae_of_all _ fun x => ?_
    rw [gibbsDensity, ← Real.exp_add, Real.exp_le_exp]
    calc
      -V.U x / ε ≤ -(c * ‖x‖ ^ 2 - C) / ε :=
        div_le_div_of_nonneg_right (neg_le_neg (hC x)) hε.le
      _ = C / ε + -(c / ε) * ‖x‖ ^ 2 := by ring
  rw [gibbs_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal hnonneg).1 hdensity.hasFiniteIntegral

/-- For smooth compactly supported functions, the Gibbs-weighted `L²` mass on
`{x | R + 1 ≤ ‖x‖}` is at most twice the energy plus `C ε` times the mass on the closed
ball of radius `R + 1`. The positive constants `R` and `C` are uniform in `ε ∈ (0, 1]`. -/
theorem smooth_tail_bound {d : ℕ} (V : EKPotential d) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ ε : Ioc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖},
          (u x) ^ 2 ∂gibbs V ε) ≤
          2 * energyForm V ε (gradient u) (gradient u) +
            C * (ε : ℝ) * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
              (u x) ^ 2 ∂gibbs V ε) := by
  obtain ⟨K, hK, hconf⟩ := (potential_assumptions V).confinement
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨θ, hθ, hθc, hθrange, hθone, hθzero, _, M, hM⟩ :=
    (smooth_cutoffs (d := d)).2 R (R + 1) hR (by linarith)
  have hθsupp : tsupport θ ⊆ closedBall 0 (R + 1) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hn
    exact hx (hθzero x (le_of_not_ge hn))
  refine ⟨R, 2 * M ^ 2 + 1, hR, by positivity, ?_⟩
  intro ε u hu hc
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - θ x
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ x * u x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub hθ
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hχ.mul hu
  have hwc : HasCompactSupport w := hc.mul_left
  have hχrange (x) : 0 ≤ χ x ∧ χ x ≤ 1 := by
    dsimp only [χ]
    constructor <;> linarith only [(hθrange x).1, (hθrange x).2]
  have hθd := hθ.differentiable (by simp)
  have hud := hu.differentiable (by simp)
  have hχd := hχ.differentiable (by simp)
  have hχgrad (x) : gradient χ x = -gradient θ x := by
    simpa only [χ, Pi.sub_def, gradient_fun_const, zero_sub] using
      TauCeti.gradient_sub (f := fun _ => (1 : ℝ)) (g := θ)
        (differentiableAt_const 1) (hθd x)
  have hwgrad (x) : gradient w x = χ x • gradient u x - u x • gradient θ x := by
    simpa only [hχgrad, RCLike.conj_to_real, smul_neg, sub_eq_add_neg] using
      TauCeti.gradient_fun_mul (hχd x) (hud x)
  have hui : Integrable (fun x => u x ^ 2) (gibbs V ε) :=
    hu.continuous.integrable_sq_of_hasCompactSupport hc
  have hwi : Integrable (fun x => w x ^ 2) (gibbs V ε) :=
    hw.continuous.integrable_sq_of_hasCompactSupport hwc
  have hguc : Continuous (gradient u) :=
    (hu.of_le (by simp) : ContDiff ℝ 1 u).continuous_gradient one_ne_zero
  have hgwc : Continuous (gradient w) :=
    (hw.of_le (by simp) : ContDiff ℝ 1 w).continuous_gradient one_ne_zero
  have hgθc : Continuous (gradient θ) :=
    (hθ.of_le (by simp) : ContDiff ℝ 1 θ).continuous_gradient one_ne_zero
  have hgui : Integrable (fun x => ‖gradient u x‖ ^ 2) (gibbs V ε) :=
    hguc.integrable_norm_sq_of_hasCompactSupport hc.gradient
  have hgwi : Integrable (fun x => ‖gradient w x‖ ^ 2) (gibbs V ε) :=
    hgwc.integrable_norm_sq_of_hasCompactSupport hwc.gradient
  have hJi : Integrable (fun x => u x ^ 2 * ‖gradient θ x‖ ^ 2) (gibbs V ε) :=
    hu.continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport hgθc hθc.gradient
  -- Confinement makes the square-identity coefficient at least one wherever `w` is nonzero.
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ‖gradient V.U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ V.U x / 2
  have hU2 : ContDiff ℝ 2 V.U := (potential_assumptions V).smooth.of_le (by simp)
  have hqc : Continuous q := by
    exact (((hU2.of_le (by norm_num)).continuous_gradient one_ne_zero).norm.pow 2).div_const
      _ |>.sub (hU2.continuous_laplacian.div_const 2)
  have hqi : Integrable (fun x => q x * w x ^ 2) (gibbs V ε) :=
    (hqc.mul (hw.continuous.pow 2)).integrable_of_hasCompactSupport
      (hwc.mono fun x hx hwzero => hx (by simp [hwzero]))
  have hqbound (x) : w x ^ 2 ≤ q x * w x ^ 2 := by
    by_cases hx : ‖x‖ ≤ R
    · have hχzero : χ x = 0 := by simp only [χ, hθone x hx, sub_self]
      simp only [w, hχzero, zero_mul, zero_pow two_ne_zero, mul_zero, le_refl]
    · have hxK : x ∉ K := fun h => hx (le_of_lt (mem_ball_zero_iff.mp (hKR h)))
      have hden : 4 * (ε : ℝ) ≤ 4 := by linarith only [noise_le_one ε]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖gradient V.U x‖)
        (mul_pos (by norm_num) (noise_pos ε)) hden
      have hqx : 1 ≤ q x := by dsimp only [q]; linarith only [hconf x hxK, hdiv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqx (sq_nonneg (w x))
  have hcoerc : (∫ x, w x ^ 2 ∂gibbs V ε) ≤
      energyForm V ε (gradient w) (gradient w) := by
    have hi := integral_mono hwi hqi hqbound
    have hs := weighted_square_identity V ε w hw hwc
    have hn : 0 ≤ (ε : ℝ) * ∫ x,
        ‖gradient w x - (w x / (2 * (ε : ℝ))) • gradient V.U x‖ ^ 2 ∂gibbs V ε :=
      mul_nonneg (noise_pos ε).le (integral_nonneg fun x => sq_nonneg _)
    change energyForm V ε (gradient w) (gradient w) -
      (∫ x, q x * w x ^ 2 ∂gibbs V ε) = _ at hs
    linarith only [hi, hs, hn]
  -- The product rule costs at most twice the original gradient energy.
  have hgradbound (x) : ‖gradient w x‖ ^ 2 ≤
      2 * ‖gradient u x‖ ^ 2 + 2 * (u x ^ 2 * ‖gradient θ x‖ ^ 2) := by
    rw [hwgrad]
    have hs :
        ‖χ x • gradient u x - u x • gradient θ x‖ ^ 2 ≤
          2 * (‖χ x • gradient u x‖ ^ 2 + ‖u x • gradient θ x‖ ^ 2) := by
      simpa only [sub_zero] using
        TauCeti.norm_sub_sq_le_two_mul (χ x • gradient u x) (u x • gradient θ x) 0
    have hχnorm : ‖χ x • gradient u x‖ ^ 2 ≤ ‖gradient u x‖ ^ 2 := by
      have hχabs : ‖χ x‖ ≤ 1 := by
        simpa only [Real.norm_of_nonneg (hχrange x).1] using (hχrange x).2
      exact pow_le_pow_left₀ (norm_nonneg _)
        (TauCeti.norm_smul_le_of_norm_le_one hχabs (gradient u x)) 2
    have hunorm : ‖u x • gradient θ x‖ ^ 2 = u x ^ 2 * ‖gradient θ x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hunorm] at hs
    linarith only [hs, hχnorm]
  have henergy : energyForm V ε (gradient w) (gradient w) ≤
      2 * energyForm V ε (gradient u) (gradient u) +
        2 * (ε : ℝ) * (∫ x, u x ^ 2 * ‖gradient θ x‖ ^ 2 ∂gibbs V ε) := by
    have hi := integral_mono hgwi ((hgui.const_mul 2).add (hJi.const_mul 2)) hgradbound
    simp only [Pi.add_apply] at hi
    rw [integral_add (hgui.const_mul 2) (hJi.const_mul 2), integral_const_mul,
      integral_const_mul] at hi
    have hm := mul_le_mul_of_nonneg_left hi (noise_pos ε).le
    simp only [energyForm, real_inner_self_eq_norm_sq]
    linarith only [hm]
  -- The cutoff derivative vanishes outside the closed ball.
  have hJball : (∫ x, u x ^ 2 * ‖gradient θ x‖ ^ 2 ∂gibbs V ε) ≤
      M ^ 2 * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
        u x ^ 2 ∂gibbs V ε) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 (R + 1))
      (fun x hx => by
        have hg : gradient θ x = 0 :=
          TauCeti.gradient_of_notMem_tsupport (fun h => hx (hθsupp h))
        simp only [hg, norm_zero, zero_pow two_ne_zero, mul_zero])]
    simpa only [abs_sq] using
      (setIntegral_mul_le_mul_setIntegral_abs
        (V := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
        (f := fun x => u x ^ 2) (g := fun x => ‖gradient θ x‖ ^ 2)
        Subset.rfl hui.integrableOn (sq_nonneg M)
        (Eventually.of_forall fun x => by
          rw [abs_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2))
  have htail : (∫ x in {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖},
      u x ^ 2 ∂gibbs V ε) ≤ ∫ x, w x ^ 2 ∂gibbs V ε := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖} :=
      isClosed_le continuous_const continuous_norm |>.measurableSet
    calc
      _ = ∫ x in {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖},
          w x ^ 2 ∂gibbs V ε := by
        apply setIntegral_congr_fun hset
        intro x hx
        simp only [w, χ, hθzero x hx, sub_zero, one_mul]
      _ ≤ _ := setIntegral_le_integral hwi (Eventually.of_forall fun x => sq_nonneg _)
  have hmass : 0 ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      u x ^ 2 ∂gibbs V ε := integral_nonneg fun x => sq_nonneg _
  have hJ := mul_le_mul_of_nonneg_left hJball
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (noise_pos ε).le)
  calc
    _ ≤ energyForm V ε (gradient w) (gradient w) := htail.trans hcoerc
    _ ≤ _ := by
      nlinarith only [henergy, hJ, mul_nonneg (noise_pos ε).le hmass]

/-- There are positive `R` and `C` such that, uniformly for `ε ∈ (0, 1]`, the Gibbs-weighted
`L²` mass on `{x | R + 1 ≤ ‖x‖}` is at most twice the energy plus `C ε` times the mass on
the closed ball of radius `R + 1`. The same bound holds for smooth compactly supported tests and
for every `MemVB` pair, using its weak gradient in the energy. -/
theorem sobolev_tail_bound {d : ℕ} (V : EKPotential d) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      (∀ ε : Ioc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖},
          (u x) ^ 2 ∂gibbs V ε) ≤
          2 * energyForm V ε (gradient u) (gradient u) +
            C * (ε : ℝ) * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
              (u x) ^ 2 ∂gibbs V ε)) ∧
      ∀ (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1),
        ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVB Tm ε u g →
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖},
          (u x) ^ 2 ∂gibbs V ε) ≤
          2 * energyForm V ε g g +
            C * (ε : ℝ) * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
              (u x) ^ 2 ∂gibbs V ε) := by
  obtain ⟨R, C, hR, hC, htail⟩ := smooth_tail_bound V
  refine ⟨R, C, hR, hC, htail, ?_⟩
  intro Tm ε u g hu
  obtain ⟨φ, hφ, hlim⟩ := zero_trace_smooth_density V Tm ε Tm.B (Or.inr rfl)
    u g hu.1 hu.2
  let instFiniteGibbsForSobolevTail : IsFiniteMeasure (gibbs V ε) := ⟨gibbs_mass_finite V ε⟩
  have hval : Tendsto (fun n => eLpNorm (φ n - u) 2 (gibbs V ε)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) (.of_forall fun _ => le_self_add)
  have hgrad : Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 (gibbs V ε))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) (.of_forall fun _ => le_add_self)
  have hsq := tendsto_eLpNorm_norm_sq_sub hu.1.2.1 hval
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hsqgrad := tendsto_eLpNorm_norm_sq_sub hu.1.2.2 hgrad
  have hφi (n : ℕ) : Integrable (fun x => φ n x ^ 2) (gibbs V ε) :=
    (hφ n).1.continuous.integrable_sq_of_hasCompactSupport (hφ n).2.1
  have hφgi (n : ℕ) : Integrable (fun x => ‖gradient (φ n) x‖ ^ 2) (gibbs V ε) := by
    have hc : Continuous (gradient (φ n)) :=
      ((hφ n).1.of_le (by simp) : ContDiff ℝ 1 (φ n)).continuous_gradient one_ne_zero
    exact hc.integrable_norm_sq_of_hasCompactSupport (hφ n).2.1.gradient
  have hball_lim := tendsto_setIntegral_of_L1' (fun x => u x ^ 2)
    (.of_forall hφi) hsq (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
  have henergy_lim : Tendsto (fun n => energyForm V ε (gradient (φ n)) (gradient (φ n)))
      atTop (𝓝 (energyForm V ε g g)) := by
    simp only [energyForm, real_inner_self_eq_norm_sq]
    exact (tendsto_integral_of_L1' (fun x => ‖g x‖ ^ 2)
      (.of_forall hφgi) hsqgrad).const_mul (ε : ℝ)
  -- Pass to an almost-everywhere convergent subsequence on the tail and apply Fatou.
  let μ := (gibbs V ε).restrict {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖}
  let rhs (n : ℕ) := 2 * energyForm V ε (gradient (φ n)) (gradient (φ n)) +
    C * (ε : ℝ) * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      (φ n x) ^ 2 ∂gibbs V ε)
  let bound := 2 * energyForm V ε g g +
    C * (ε : ℝ) * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      (u x) ^ 2 ∂gibbs V ε)
  have hRhs : Tendsto rhs atTop (𝓝 bound) :=
    (henergy_lim.const_mul 2).add (hball_lim.const_mul (C * (ε : ℝ)))
  have hest (n : ℕ) : (∫ x, φ n x ^ 2 ∂μ) ≤ rhs n :=
    htail ε (φ n) (hφ n).1 (hφ n).2.1
  have hbound : 0 ≤ bound := le_of_tendsto_of_tendsto' tendsto_const_nhds hRhs
    (fun n => (integral_nonneg fun x => sq_nonneg (φ n x)).trans (hest n))
  obtain ⟨k, hk, hkae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hval).exists_seq_tendsto_ae
  let f (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (φ (k n) x ^ 2)
  have hliminf : (fun x => liminf (fun n => f n x) atTop) =ᵐ[μ]
      (fun x => ENNReal.ofReal (u x ^ 2)) := by
    filter_upwards [ae_restrict_of_ae hkae] with x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 2)).liminf_eq
  have hFatou := fatou_lintegral μ f (fun n =>
    (ENNReal.continuous_ofReal.comp ((hφ (k n)).1.continuous.pow 2)).aemeasurable)
  have hFn (n : ℕ) : (∫⁻ x, f n x ∂μ) = ENNReal.ofReal (∫ x, φ (k n) x ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hφi (k n)).restrict
      (.of_forall fun x => sq_nonneg (φ (k n) x))).symm
  have hFu : ENNReal.ofReal (∫ x, u x ^ 2 ∂μ) = ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hu.1.2.1.integrable_sq.restrict
      (.of_forall fun x => sq_nonneg (u x))
  apply (ENNReal.ofReal_le_ofReal_iff hbound).mp
  calc
    ENNReal.ofReal (∫ x, u x ^ 2 ∂μ) =
        ∫⁻ x, liminf (fun n => f n x) atTop ∂μ :=
      hFu.trans (lintegral_congr_ae hliminf.symm)
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := hFatou
    _ ≤ liminf (fun n => ENNReal.ofReal (rhs (k n))) atTop :=
      liminf_le_liminf (.of_forall fun n =>
        (hFn n).trans_le (ENNReal.ofReal_le_ofReal (hest _)))
    _ = ENNReal.ofReal bound :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hRhs.comp hk.tendsto_atTop)).liminf_eq

private theorem integral_le_closedBall_add_tail
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (r : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ (∫ x in closedBall 0 r, f x ∂μ) +
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x‖}, f x ∂μ) := by
  rw [← integral_add_compl (s := closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
    isClosed_closedBall.measurableSet hf]
  refine add_le_add le_rfl (setIntegral_mono_set hf.integrableOn (.of_forall hnonneg) ?_)
  exact Filter.Eventually.of_forall fun x hx =>
    (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le

/-- For each `η > 0`, the Gibbs-weighted `L²` norm squared of a `MemVD` function is
at most `C ε⁻¹ exp(η / ε)` times its energy, with `C > 0` independent of `ε ∈ (0, 1]`
and of the function. -/
theorem two_terminal_coercivity {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε u g → (∫ x, (u x) ^ 2 ∂gibbs V ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)) * energyForm V ε g g := by
  obtain ⟨R, Ctail, _hR, hCtail, _hsmooth, htail⟩ := sobolev_tail_bound V
  obtain ⟨Cball, hCball, hcompact⟩ :=
    compact_two_terminal_bound V Tm 0 (R + 1) (2 * η) (mul_pos (by norm_num) hη)
  refine ⟨(1 + Ctail) * Cball + 2, by positivity, ?_⟩
  intro ε u g hu
  let A := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1), u x ^ 2 ∂gibbs V ε
  let G := ∫ x, ‖g x‖ ^ 2 ∂gibbs V ε
  let F := Real.exp (η / (ε : ℝ))
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (u x)
  have hG : 0 ≤ G := integral_nonneg fun x => sq_nonneg ‖g x‖
  have hF : 1 ≤ F := Real.one_le_exp (div_nonneg hη.le (noise_pos ε).le)
  have hball : A ≤ Cball * F * G := by
    simpa only [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      using hcompact ε u g hu
  have henergy : energyForm V ε g g = (ε : ℝ) * G := by
    simp only [energyForm, real_inner_self_eq_norm_sq, G]
  have hglobal := integral_le_closedBall_add_tail (R + 1)
    hu.1.2.1.integrable_sq (fun x => sq_nonneg (u x))
  have htail' := htail Tm ε u g hu.memVB
  change _ ≤ 2 * energyForm V ε g g + Ctail * (ε : ℝ) * A at htail'
  rw [henergy] at htail'
  have heG : (ε : ℝ) * G ≤ G := mul_le_of_le_one_left hG (noise_le_one ε)
  have heA : Ctail * (ε : ℝ) * A ≤ Ctail * A := by
    calc
      _ = Ctail * ((ε : ℝ) * A) := mul_assoc _ _ _
      _ ≤ Ctail * A := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hA (noise_le_one ε)) hCtail.le
  calc
    _ ≤ (1 + Ctail) * A + 2 * G := by
      linarith only [hglobal, htail', heG, heA]
    _ ≤ (1 + Ctail) * (Cball * F * G) + 2 * (F * G) :=
      add_le_add (mul_le_mul_of_nonneg_left hball (by positivity))
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG hF) (by norm_num))
    _ = ((1 + Ctail) * Cball + 2) * (ε : ℝ)⁻¹ * F * energyForm V ε g g := by
      rw [henergy]
      field_simp [(noise_pos ε).ne']

/-- At fixed noise `ε ∈ (0, 1]`, there is `M > 0` such that the Gibbs-weighted `L²`
norm squared of every `MemVB` function is at most `M` times its energy. -/
theorem target_coercivity {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemVB Tm ε u g → (∫ x, (u x) ^ 2 ∂gibbs V ε) ≤ M * energyForm V ε g g := by
  obtain ⟨R, Ctail, _hR, hCtail, _hsmooth, htail⟩ := sobolev_tail_bound V
  obtain ⟨Cball, H, hCball, hcompact⟩ := compact_target_bound V Tm 0 (R + 1)
  have hε := noise_pos ε
  refine ⟨(1 + Ctail * (ε : ℝ)) * Cball * Real.exp (H / (ε : ℝ)) *
    (ε : ℝ)⁻¹ + 2, by positivity, ?_⟩
  intro u g hu
  let A := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1), u x ^ 2 ∂gibbs V ε
  let G := ∫ x, ‖g x‖ ^ 2 ∂gibbs V ε
  have hball : A ≤ Cball * Real.exp (H / (ε : ℝ)) * G := hcompact ε u g hu
  have henergy : energyForm V ε g g = (ε : ℝ) * G := by
    simp only [energyForm, real_inner_self_eq_norm_sq, G]
  have hglobal := integral_le_closedBall_add_tail (R + 1)
    hu.1.2.1.integrable_sq (fun x => sq_nonneg (u x))
  have htail' := htail Tm ε u g hu
  change _ ≤ 2 * energyForm V ε g g + Ctail * (ε : ℝ) * A at htail'
  have hcoeff : 0 ≤ 1 + Ctail * (ε : ℝ) := by positivity
  calc
    _ ≤ A + (2 * energyForm V ε g g + Ctail * (ε : ℝ) * A) :=
      hglobal.trans (add_le_add le_rfl htail')
    _ = (1 + Ctail * (ε : ℝ)) * A + 2 * energyForm V ε g g := by ring
    _ ≤ (1 + Ctail * (ε : ℝ)) * (Cball * Real.exp (H / (ε : ℝ)) * G) +
        2 * energyForm V ε g g :=
      add_le_add (mul_le_mul_of_nonneg_left hball hcoeff) le_rfl
    _ = _ := by
      rw [henergy]
      field_simp [hε.ne']

end EyringKramer.Poisson
