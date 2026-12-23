module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import EyringKramer.Multiwell.Analytic.Coercivity
import EyringKramer.Multiwell.Hierarchy.Analytic.PinnedEnergySpace
import EyringKramer.Multiwell.Spectral.Analytic.GaussianBounds
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Setting.HessianTests
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Spectral.Analytic.AnnularTail
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Gibbs gradient square bounds

Weighted integration by parts and smooth approximation give a directional square identity
for weighted Sobolev pairs whose function has compact support. Radial exhaustion extends
the effective-potential bound to arbitrary weighted Sobolev pairs. -/

set_option autoImplicit false

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise ScalarL2 VectorL2)

/-- The effective scalar potential in the Gibbs gradient square bound. -/
def effectivePotential {d : ℕ} (U : MorsePotential d) (ε : Noise) (x : Point d) : ℝ :=
  ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U.U x / 2

/-- The Hessian evaluated twice in the same ambient direction. -/
def directionalCurvature {d : ℕ} (U : MorsePotential d) (e x : Point d) : ℝ :=
  iteratedFDeriv ℝ 2 U.U x (fun _ => e)

private theorem tendsto_eLpNorm_mul_sub {d : ℕ} {μ : Measure (Point d)} {p : ℝ≥0∞}
    {c : Point d → ℝ} (hc : MemLp c ∞ μ)
    {v : ℕ → Point d → ℝ} {u : Point d → ℝ}
    (hv : Tendsto (fun n => eLpNorm (fun x => v n x - u x) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => c x * v n x - c x * u x) p μ) atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul hv (Or.inr hc.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) (fun _ => bot_le) fun n => ?_
  simp_rw [← mul_sub]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hc.aestronglyMeasurable

private theorem tendsto_integral_mul_sq {d : ℕ} {μ : Measure (Point d)}
    {b f : Point d → ℝ} {w : ℕ → Point d → ℝ} (hb : MemLp b ∞ μ) (hf : MemLp f 2 μ)
    (hw : ∀ n, MemLp (w n) 2 μ)
    (hv : Tendsto (fun n => eLpNorm (fun x => w n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, b x * w n x ^ 2 ∂μ) atTop (𝓝 (∫ x, b x * f x ^ 2 ∂μ)) := by
  have hsq : Tendsto (fun n => eLpNorm (fun x => w n x ^ 2 - f x ^ 2) 1 μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, sq_abs] using tendsto_eLpNorm_norm_sq_sub hf hv
  have hbint (n : ℕ) : Integrable (fun x => b x * w n x ^ 2) μ :=
    memLp_one_iff_integrable.mp (hb.mul (memLp_one_iff_integrable.mpr (hw n).integrable_sq))
  exact tendsto_integral_of_L1' _ (.of_forall hbint) (tendsto_eLpNorm_mul_sub hb hsq)

/-- If the function's topological support lies inside a relatively compact open set, smooth
approximants supported in one compact subset converge in Gibbs `L²` for both the function
and its gradient. The Gibbs integral of the effective potential times the squared function
is bounded by the Gibbs energy of its weak gradient. -/
theorem compact_weighted_gradient_square_bound {d : ℕ} (U : MorsePotential d) (ε : Noise)
    (O : Set (Point d)) (hO : IsOpen O) (hrel : IsCompact (closure O))
    (f : Point d → ℝ) (g : Point d → Point d) (hf : MemWeightedH1 U.U ε f g)
    (hs : tsupport f ⊆ O) :
    ∃ (K : Set (Point d)) (w : ℕ → Point d → ℝ), IsCompact K ∧ K ⊆ O ∧
      tsupport f ⊆ K ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n) ∧ tsupport (w n) ⊆ K) ∧
      Tendsto (fun n => ∫ x, (w n x - f x) ^ 2 ∂gibbs U.U ε) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, ‖gradient (w n) x - g x‖ ^ 2 ∂gibbs U.U ε) atTop (𝓝 0) ∧
      (∫ x, effectivePotential U ε x * (f x) ^ 2 ∂gibbs U.U ε) ≤
        gibbsEnergy U.U ε g g := by
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hfc : IsCompact (tsupport f) :=
    hrel.of_isClosed_subset isClosed_closure (hs.trans subset_closure)
  obtain ⟨w, K₀, hK₀, hK₀O, hw, hv, hg⟩ :=
    Spectral.exists_common_compact_smooth_approximation U.U U.smooth ε ε.property.1 f g
      hf.1
      (Spectral.gibbs_eq_withDensity_exp U ε ▸ hf.2.1)
      (Spectral.gibbs_eq_withDensity_exp U ε ▸ hf.2.2)
      (tsupport f) O hfc hO hrel hs Subset.rfl
  change Tendsto (fun n => eLpNorm (fun x => w n x - f x) 2 μ) atTop (𝓝 0) at hv
  change Tendsto (fun n => eLpNorm (fun x => gradient (w n) x - g x) 2 μ) atTop (𝓝 0) at hg
  let K := K₀ ∪ tsupport f
  have hK : IsCompact K := hK₀.union hfc
  have hwc (n : ℕ) : HasCompactSupport (w n) :=
    hK₀.of_isClosed_subset isClosed_closure (hw n).2
  have hwL (n : ℕ) : MemLp (w n) 2 μ :=
    (hw n).1.continuous.memLp_of_hasCompactSupport (hwc n)
  have hgwL (n : ℕ) : MemLp (gradient (w n)) 2 μ :=
    ((hw n).1.continuous_gradient (by simp)).memLp_of_hasCompactSupport (hwc n).gradient
  have hvint : Tendsto (fun n => ∫ x, (w n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs,
      norm_zero, zero_pow two_ne_zero, integral_zero] using
      (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
        (f := (0 : Point d → ℝ)) (g := fun n => w n - f) MemLp.zero
        (fun n => (hwL n).sub hf.2.1) (by simpa only [sub_zero] using! hv))
  have hgint : Tendsto (fun n => ∫ x, ‖gradient (w n) x - g x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, norm_zero,
      zero_pow two_ne_zero, integral_zero] using
      (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
        (f := (0 : Point d → Point d)) (g := fun n => gradient (w n) - g) MemLp.zero
        (fun n => (hgwL n).sub hf.2.2) (by simpa only [sub_zero] using! hg))
  refine ⟨K, w, hK, union_subset hK₀O hs, subset_union_right, fun n =>
    ⟨(hw n).1, (hw n).2.trans subset_union_left⟩, hvint, hgint, ?_⟩
  have hU₂ : ContDiff ℝ 2 U.U := U.smooth.of_le (by norm_num)
  have hΨ : Continuous (effectivePotential U ε) :=
    (((hU₂.of_le (by norm_num)).continuous_gradient one_ne_zero).norm.pow 2).div_const _
      |>.sub (hU₂.continuous_laplacian.div_const 2)
  let b := K.indicator (effectivePotential U ε)
  have hb : MemLp b ∞ μ :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
      (hΨ.continuousOn.memLp_top_restrict_of_subset_isCompact hK hK.measurableSet Subset.rfl)
  have hpot := tendsto_integral_mul_sq hb hf.2.1 hwL hv
  have hcoeff (v : Point d → ℝ) (hv' : tsupport v ⊆ K) (x : Point d) :
      b x * v x ^ 2 = effectivePotential U ε x * v x ^ 2 := by
    by_cases hx : x ∈ K
    · rw [show b x = effectivePotential U ε x from indicator_of_mem hx _]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv' h)), zero_pow two_ne_zero,
        mul_zero, mul_zero]
  simp only [hcoeff f subset_union_right,
    hcoeff (w _) ((hw _).2.trans subset_union_left)] at hpot
  have henergy : Tendsto (fun n => gibbsEnergy U.U ε (gradient (w n)) (gradient (w n)))
      atTop (𝓝 (gibbsEnergy U.U ε g g)) := by
    simpa only [gibbsEnergy, real_inner_self_eq_norm_sq] using
      (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hf.2.2 hgwL hg).const_mul (ε : ℝ)
  exact le_of_tendsto_of_tendsto' hpot henergy fun n =>
    Analytic.gibbs_gradient_square_bound U.U U.smooth ε (w n) (hw n).1 (hwc n)

/-- A critical point with a positive definite Hessian is a strict local minimum. -/
theorem critical_posDef_strict_minimum {d : ℕ} (U : MorsePotential d) (x : Point d)
    (hx : fderiv ℝ U.U x = 0) (hp : (hessianMatrix U.U U.smooth x).PosDef) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, y ≠ x → U.U x < U.U y := by
  have hess (v : Point d) (hv : v ≠ 0) :
      0 < iteratedFDeriv ℝ 2 U.U x (fun _ => v) := by
    rw [iteratedFDeriv_two_apply,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth x v v]
    simpa only [star_trivial] using hp.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hv)
  obtain ⟨r, κ, hr, hκ, hlower⟩ :=
    Spectral.Analytic.taylor_lower_at_minimum U.dim_pos U.U
      (U.smooth.of_le (by norm_num)) x hx hess
  refine ⟨r, hr, fun y hy hne => ?_⟩
  have hpos : 0 < κ * ‖y - x‖ ^ 2 :=
    mul_pos hκ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  exact (lt_add_of_pos_right _ hpos).trans_le (hlower y (Metric.ball_subset_closedBall hy))

/-- A nonminimum critical point has a fixed negative direction on a neighbourhood. -/
theorem nonminimum_negative_direction {d : ℕ} (U : MorsePotential d) (x : Point d)
    (hx : fderiv ℝ U.U x = 0) (hm : x ∉ minima U) :
    ∃ (e : Point d) (γ : ℝ) (O : Set (Point d)),
      ‖e‖ = 1 ∧ 0 < γ ∧ IsOpen O ∧ x ∈ O ∧
        ∀ y ∈ O, directionalCurvature U e y ≤ -γ := by
  classical
  let H := hessianMatrix U.U U.smooth x
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth x
  have hnot : ¬ H.PosDef := by
    intro hp
    obtain ⟨r, hr, hmin⟩ := critical_posDef_strict_minimum U x hx hp
    apply hm
    simp only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    apply Filter.Eventually.mono (Metric.ball_mem_nhds x hr)
    intro y hy
    by_cases heq : y = x
    · exact heq ▸ le_rfl
    · exact (hmin y hy heq).le
  obtain ⟨i, hi⟩ := not_forall.mp (hnot.comp hH.posDef_iff_eigenvalues_pos.mpr)
  have hdet : (∏ j, hH.eigenvalues j) ≠ 0 := by
    have heq : H.det = ∏ j, hH.eigenvalues j := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.det_eq_prod_eigenvalues
    rw [← heq]
    exact U.morse x hx
  have hne : hH.eigenvalues i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)
  have hneg : hH.eigenvalues i < 0 := lt_of_le_of_ne (le_of_not_gt hi) hne
  let e : Point d := hH.eigenvectorBasis i
  have he : ‖e‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hcurv : directionalCurvature U e x = hH.eigenvalues i := by
    rw [directionalCurvature, iteratedFDeriv_two_apply,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth x e e]
    simpa only [star_trivial, RCLike.re_to_real] using (hH.eigenvalues_eq i).symm
  have hcont : Continuous (directionalCurvature U e) :=
    (U.smooth.continuous_iteratedFDeriv (m := 2) (by norm_num)).eval_const _
  refine ⟨e, -(hH.eigenvalues i) / 2,
    {y | directionalCurvature U e y < hH.eigenvalues i / 2}, he, ?_, ?_, ?_, ?_⟩
  · linarith only [hneg]
  · exact isOpen_lt hcont continuous_const
  · change directionalCurvature U e x < hH.eigenvalues i / 2
    rw [hcurv]
    linarith only [hneg]
  · intro y hy
    change directionalCurvature U e y < hH.eigenvalues i / 2 at hy
    linarith only [hy]

/-- Integrating the directional derivative of the weighted product gives the smooth identity. -/
private theorem directional_square_smooth {d : ℕ} (U : MorsePotential d) (e : Point d)
    (ε : Noise) (w : Point d → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hs : HasCompactSupport w) :
    (ε : ℝ) * (∫ x, (fderiv ℝ w x e - (ε : ℝ)⁻¹ * fderiv ℝ U.U x e * w x) ^ 2
      ∂gibbs U.U ε) =
    (ε : ℝ) * (∫ x, (fderiv ℝ w x e) ^ 2 ∂gibbs U.U ε) +
      ∫ x, directionalCurvature U e x * (w x) ^ 2 ∂gibbs U.U ε := by
  let ρ (x : Point d) := Real.exp (-U.U x / ε)
  let a (x : Point d) := fderiv ℝ U.U x e
  let D (x : Point d) := fderiv ℝ w x e
  let P (x : Point d) := ρ x * a x * w x ^ 2
  have hU₂ : ContDiff ℝ 2 U.U := U.smooth.of_le (by norm_num)
  have hU' : ContDiff ℝ 1 (fderiv ℝ U.U) := hU₂.fderiv_right (by norm_num)
  have ha : ContDiff ℝ 1 a := hU'.clm_apply contDiff_const
  have hU₁ : ContDiff ℝ 1 U.U := hU₂.of_le (by norm_num)
  have hρ : ContDiff ℝ 1 ρ := (hU₁.neg.div_const _).exp
  have hw₁ : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hP : ContDiff ℝ 1 P := (hρ.mul ha).mul (hw₁.pow 2)
  have hws : HasCompactSupport (w ^ 2) := by simpa only [pow_two] using hs.mul_left (f := w)
  have hPs : HasCompactSupport P := hws.mul_left (f := ρ * a)
  have hD : Continuous D := (hw₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hB : Continuous (directionalCurvature U e) :=
    (hU₂.continuous_iteratedFDeriv (m := 2) le_rfl).eval_const _
  have hε : (ε : ℝ) ≠ 0 := ε.property.1.ne'
  have hderiv (x : Point d) : fderiv ℝ P x e =
      ρ x * (directionalCurvature U e x * w x ^ 2 + 2 * a x * w x * D x -
        (ε : ℝ)⁻¹ * a x ^ 2 * w x ^ 2) := by
    have hu := hU₂.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x
    have hv := hw₁.differentiable one_ne_zero x
    have hr : fderiv ℝ ρ x e = ρ x * (-(a x) / ε) := by
      change fderiv ℝ (fun y => Real.exp (-U.U y / ε)) x e = _
      simp only [div_eq_inv_mul]
      have h := ((hu.hasFDerivAt.neg.const_mul (ε : ℝ)⁻¹).exp).fderiv
      simp only [Pi.neg_apply] at h
      rw [h]
      simp only [smul_apply, smul_eq_mul, neg_apply, a, ρ, div_eq_inv_mul]
    have ha' : fderiv ℝ a x e = directionalCurvature U e x := by
      rw [directionalCurvature, iteratedFDeriv_two_apply]
      exact TauCeti.fderiv_clm_apply_const_apply (hU'.differentiable one_ne_zero x) e e
    dsimp only [P]
    rw [fderiv_fun_mul ((hρ.mul ha).differentiable one_ne_zero x)
      ((hw₁.pow 2).differentiable one_ne_zero x),
      fderiv_fun_mul (hρ.differentiable one_ne_zero x) (ha.differentiable one_ne_zero x),
      fderiv_fun_pow 2 hv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hr, ha', Nat.reduceSub, pow_one, div_eq_inv_mul, D]
    ring
  have hconv (v : Point d → ℝ) : ∫ x, v x ∂gibbs U.U ε = ∫ x, ρ x * v x := by
    rw [Spectral.gibbs_eq_withDensity_exp]
    exact TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.continuous.aemeasurable
      (.of_forall fun x => (Real.exp_pos (-U.U x / ε)).le) v
  have hDs : HasCompactSupport D := hs.fderiv_apply (𝕜 := ℝ) e
  have hDsq : HasCompactSupport (D ^ 2) := by simpa only [pow_two] using hDs.mul_left (f := D)
  have hI : Integrable (fun x => (ε : ℝ) * (ρ x * D x ^ 2)) :=
    ((hρ.continuous.mul (hD.pow 2)).integrable_of_hasCompactSupport
      (hDsq.mul_left (f := ρ))).const_mul _
  have hJ : Integrable (fun x => ρ x * (directionalCurvature U e x * w x ^ 2)) :=
    (hρ.continuous.mul (hB.mul (hw.continuous.pow 2))).integrable_of_hasCompactSupport
      ((hws.mul_left (f := directionalCurvature U e)).mul_left (f := ρ))
  have hkey (x : Point d) :
      (ε : ℝ) * (ρ x * (D x - (ε : ℝ)⁻¹ * a x * w x) ^ 2) =
        (ε : ℝ) * (ρ x * D x ^ 2) + ρ x * (directionalCurvature U e x * w x ^ 2) -
          fderiv ℝ P x e := by
    rw [hderiv]
    field_simp [hε]
    ring
  rw [hconv, hconv, hconv, ← integral_const_mul, ← integral_const_mul]
  refine (integral_congr_ae (μ := volume) (.of_forall hkey)).trans ?_
  rw [integral_sub
      (f := fun x => (ε : ℝ) * (ρ x * D x ^ 2) + ρ x * (directionalCurvature U e x * w x ^ 2))
      (hI.add hJ) (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hP hPs e),
    integral_add hI hJ, TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hP hPs e,
    sub_zero]

/-- For a weighted Sobolev pair whose function has compact support in the open set and a unit
direction, the directional square identity has the Hessian curvature term in that direction.
Both gradient-square integrals carry the noise prefactor `ε`. -/
theorem weighted_directional_square_identity {d : ℕ} (U : MorsePotential d)
    (O : Set (Point d)) (hO : IsOpen O) (e : Point d) (he : ‖e‖ = 1) (ε : Noise)
    (f : Point d → ℝ) (g : Point d → Point d) (hf : MemWeightedH1 U.U ε f g)
    (hs : HasCompactSupport f) (hsub : tsupport f ⊆ O) :
    (ε : ℝ) *
      (∫ x, (⟪g x, e⟫ - (ε : ℝ)⁻¹ * fderiv ℝ U.U x e * f x) ^ 2 ∂gibbs U.U ε) =
    (ε : ℝ) * (∫ x, (⟪g x, e⟫ : ℝ) ^ 2 ∂gibbs U.U ε) +
      ∫ x, directionalCurvature U e x * (f x) ^ 2 ∂gibbs U.U ε := by
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  obtain ⟨_, hU, _, _, hnoise⟩ := standing_potential_and_noise U
  obtain ⟨V, hV, hfV, _, hVc⟩ := exists_open_between_and_isCompact_closure hs hO hsub
  obtain ⟨w, K, hK, _, hw, hv, hg⟩ :=
    Spectral.exists_common_compact_smooth_approximation U.U hU ε (hnoise ε).1 f g hf.1
      (Spectral.gibbs_eq_withDensity_exp U ε ▸ hf.2.1)
      (Spectral.gibbs_eq_withDensity_exp U ε ▸ hf.2.2)
      (tsupport f) V hs hV hVc hfV Subset.rfl
  change Tendsto (fun n => eLpNorm (fun x => w n x - f x) 2 μ) atTop (𝓝 0) at hv
  change Tendsto (fun n => eLpNorm (fun x => gradient (w n) x - g x) 2 μ) atTop (𝓝 0) at hg
  have hwc (n : ℕ) : HasCompactSupport (w n) := hK.of_isClosed_subset isClosed_closure (hw n).2
  have hwL (n : ℕ) : MemLp (w n) 2 μ :=
    (hw n).1.continuous.memLp_of_hasCompactSupport (hwc n)
  have hgwL (n : ℕ) : MemLp (gradient (w n)) 2 μ :=
    ((hw n).1.continuous_gradient (by simp)).memLp_of_hasCompactSupport (hwc n).gradient
  let S := K ∪ tsupport f
  have hS : IsCompact S := hK.union hs
  have hw0 (n : ℕ) {x : Point d} (hx : x ∉ S) : w n x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl ((hw n).2 h)))
  have hf0 {x : Point d} (hx : x ∉ S) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))
  -- Truncate the coefficients on the common support to obtain bounded multipliers.
  let a (x : Point d) := (ε : ℝ)⁻¹ * fderiv ℝ U.U x e
  let b := directionalCurvature U e
  have ha : Continuous a :=
    ((hU.continuous_fderiv (by simp)).clm_apply continuous_const).const_mul _
  have hb : Continuous b :=
    (hU.continuous_iteratedFDeriv (m := 2) (by norm_num)).eval_const _
  have hmult (c : Point d → ℝ) (hc : Continuous c) : MemLp (S.indicator c) ∞ μ :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr
      (hc.continuousOn.memLp_top_restrict_of_subset_isCompact hS hS.measurableSet Subset.rfl)
  have haL := hmult a ha
  have hbL := hmult b hb
  let T (v : Point d → Point d) (x : Point d) : ℝ := ⟪v x, e⟫
  have hT : Tendsto (fun k => eLpNorm (T (gradient (w k)) - T g) 2 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => bot_le) fun k => ?_
    refine eLpNorm_mono (((hgwL k).inner_const e).sub (hf.2.2.inner_const e)).aestronglyMeasurable
      (fun x => ?_)
    simpa only [T, Pi.sub_apply, ← inner_sub_left, he, mul_one] using
      (norm_inner_le_norm (𝕜 := ℝ) (gradient (w k) x - g x) e)
  let Q (v : Point d → ℝ) (z : Point d → Point d) :=
    T z - fun x => S.indicator a x * v x
  have hQ (v : Point d → ℝ) (z : Point d → Point d)
      (vL : MemLp v 2 μ) (zL : MemLp z 2 μ) : MemLp (Q v z) 2 μ :=
    (zL.inner_const e).sub (haL.mul vL)
  have hQlim : Tendsto (fun n => eLpNorm (Q (w n) (gradient (w n)) - Q f g) 2 μ)
      atTop (𝓝 0) := by
    have hM := tendsto_eLpNorm_mul_sub haL hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hT.add hM) (fun _ => bot_le) fun n => ?_
    rw [show Q (w n) (gradient (w n)) - Q f g =
        (T (gradient (w n)) - T g) -
          (fun x => S.indicator a x * w n x - S.indicator a x * f x) by
        ext x
        dsimp only [Q, Pi.sub_apply]
        ring]
    exact eLpNorm_sub_le (by norm_num)
  have hL := (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hQ f g hf.2.1 hf.2.2)
    (fun n => hQ (w n) (gradient (w n)) (hwL n) (hgwL n)) hQlim).const_mul (ε : ℝ)
  have hR := (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hf.2.2.inner_const e)
    (fun n => (hgwL n).inner_const e) hT).const_mul (ε : ℝ)
  have hB := tendsto_integral_mul_sq hbL hf.2.1 hwL hv
  have hcoeff (c : Point d → ℝ) (v : Point d → ℝ) (hv' : ∀ x ∉ S, v x = 0)
      (x : Point d) : S.indicator c x * v x = c x * v x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [hv' x hx, mul_zero, mul_zero]
  have hQw (n : ℕ) (x : Point d) : Q (w n) (gradient (w n)) x =
      fderiv ℝ (w n) x e - a x * w n x := by
    simp only [Q, T, Pi.sub_apply, hcoeff a (w n) (fun _ => hw0 n), inner_gradient_left]
  have hQf (x : Point d) : Q f g x = ⟪g x, e⟫ - a x * f x := by
    simp only [Q, T, Pi.sub_apply, hcoeff a f (fun _ => hf0)]
  have hBcoeff (v : Point d → ℝ) (hv' : ∀ x ∉ S, v x = 0) (x : Point d) :
      S.indicator b x * v x ^ 2 = b x * v x ^ 2 :=
    hcoeff b (fun y => v y ^ 2) (fun y hy => by rw [hv' y hy, zero_pow (by decide)]) x
  simp only [hQw, hQf, Real.norm_eq_abs, sq_abs] at hL
  have hBw (n : ℕ) (x : Point d) : S.indicator b x * w n x ^ 2 = b x * w n x ^ 2 :=
    hBcoeff (w n) (fun _ => hw0 n) x
  simp only [Real.norm_eq_abs, sq_abs, T, inner_gradient_left] at hR
  simp only [hBw, hBcoeff f (fun _ => hf0)] at hB
  apply tendsto_nhds_unique hL
  refine (hR.add hB).congr fun n => ?_
  exact (directional_square_smooth U e ε (w n) (hw n).1 (hwc n)).symm

/-- Rescaled radial cutoffs approximate a weighted Sobolev pair in both Gibbs L² norms. -/
theorem weighted_pair_radial_exhaustion {d : ℕ} (U : MorsePotential d) (ε : Noise)
    (f : Point d → ℝ) (g : Point d → Point d) (hf : MemWeightedH1 U.U ε f g) :
    ∃ (χ : Point d → ℝ) (C : ℝ),
      0 < C ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc 0 1 ∧ ‖gradient χ x‖ ≤ C) ∧ EqOn χ 1 (Metric.ball 0 1) ∧
      let χn : ℕ → Point d → ℝ := fun n x => χ (((n : ℝ) + 1)⁻¹ • x);
      let w : ℕ → Point d → ℝ := fun n x => χn n x * f x;
      let wg : ℕ → Point d → Point d :=
        fun n x => χn n x • g x + f x • gradient (χn n) x;
      (∀ n, HasCompactSupport (w n) ∧ MemWeightedH1 U.U ε (w n) (wg n) ∧
        ∀ x, ‖gradient (χn n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
      Filter.Tendsto (fun n => ∫ x, (w n x - f x) ^ 2 ∂gibbs U.U ε) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n => ∫ x, ‖wg n x - g x‖ ^ 2 ∂gibbs U.U ε)
        Filter.atTop (𝓝 0) := by
  obtain ⟨ζ, hζ, hrange, hgrad, hzero, _, _, hcompact, _⟩ :=
    Spectral.exists_smooth_radial_cutoff U.dim_pos 1 le_rfl
  let χ : Point d → ℝ := fun x => 1 - ζ x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub hζ
  have hχrange (x : Point d) : χ x ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (hrange x).2, sub_le_self _ (hrange x).1⟩
  have hχgrad (x : Point d) : ‖gradient χ x‖ ≤ 2 := by
    change ‖gradient ((fun _ : Point d => (1 : ℝ)) - ζ) x‖ ≤ 2
    rw [TauCeti.gradient_sub (differentiableAt_const 1) (hζ.differentiable (by simp) x),
      gradient_fun_const, zero_sub, norm_neg]
    exact hgrad x
  have hχone : EqOn χ 1 (Metric.ball 0 1) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    change 1 - ζ x = 1
    rw [(hzero x hx.le).eq_of_nhds, Pi.zero_apply, sub_zero]
  refine ⟨χ, 2, by norm_num, hχ, hcompact, fun x => ⟨hχrange x, hχgrad x⟩, hχone, ?_⟩
  intro χn w wg
  let μ := gibbs U.U ε
  have hscale (n : ℕ) : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpos (n : ℕ) : 0 < (n : ℝ) + 1 := zero_lt_one.trans_le (hscale n)
  have hsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χn n) := hχ.comp (contDiff_const_smul _)
  have hbound (n : ℕ) (x : Point d) : ‖gradient (χn n) x‖ ≤ 2 / ((n : ℝ) + 1) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    change ‖fderiv ℝ (fun y => χ (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ _
    rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le),
      ← TauCeti.norm_gradient_eq_norm_fderiv, div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hχgrad _) (inv_nonneg.mpr (hpos n).le)
  have hgrad₂ (n : ℕ) (x : Point d) : ‖gradient (χn n) x‖ ≤ 2 :=
    (hbound n x).trans (div_le_self (by norm_num) (hscale n))
  have hmem (n : ℕ) : MemWeightedH1 U.U ε (w n) (wg n) :=
    weightedPair_smoothMultiplier U ε (χn n) f g hf (hsmooth n) ⟨2, fun x => by
      have hx : χn n x ∈ Icc 0 1 := hχrange _
      exact ⟨(abs_of_nonneg hx.1).trans_le (hx.2.trans (by norm_num)), hgrad₂ n x⟩⟩
  have hplateau (x : Point d) : ∀ᶠ n in atTop, χn n =ᶠ[𝓝 x] 1 := by
    have htoTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hx₀ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_smul] using
        (tendsto_inv_atTop_zero.comp htoTop).smul_const x
    filter_upwards [hx₀.eventually (Metric.ball_mem_nhds (0 : Point d) zero_lt_one)]
      with n hn
    refine ((continuous_const_smul (((n : ℝ) + 1)⁻¹)).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hn)).mono fun y hy => hχone hy
  have herr (n : ℕ) (x : Point d) : ‖χn n x - 1‖ ≤ 1 := by
    have hx : χn n x ∈ Icc 0 1 := hχrange _
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    exact sub_le_self _ hx.1
  refine ⟨fun n => ⟨?_, hmem n, hbound n⟩, ?_, ?_⟩
  · have hc : HasCompactSupport (χn n) :=
      hcompact.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero (hpos n).ne'))
    exact hc.mul_right (f' := f)
  · suffices Tendsto (fun n => ∫ x, (w n x - f x) ^ 2 ∂μ) atTop
        (𝓝 (∫ _ : Point d, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using this
    refine
      tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
        (fun n => ((hmem n).2.1.aestronglyMeasurable.sub hf.2.1.aestronglyMeasurable).pow 2)
        hf.2.1.integrable_sq (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · have h : ‖w n x - f x‖ ≤ ‖f x‖ := by
        change ‖χn n x * f x - f x‖ ≤ _
        rw [← sub_one_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_right (herr n x) (norm_nonneg _)).trans_eq (one_mul _)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs, sq_abs] using (pow_le_pow_left₀ (norm_nonneg _) h 2)
    · apply tendsto_const_nhds.congr'
      filter_upwards [hplateau x] with n hn
      change 0 = (χn n x * f x - f x) ^ 2
      rw [hn.eq_of_nhds, Pi.one_apply, one_mul, sub_self, zero_pow two_ne_zero]
  · have hD : Integrable (fun x => (‖g x‖ + 2 * ‖f x‖) ^ 2) μ :=
      (hf.2.2.norm.add (hf.2.1.norm.const_mul 2)).integrable_sq
    suffices Tendsto (fun n => ∫ x, ‖wg n x - g x‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ _ : Point d, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using this
    refine
      tendsto_integral_of_dominated_convergence _ (fun n =>
        ((hmem n).2.2.aestronglyMeasurable.sub hf.2.2.aestronglyMeasurable).norm.pow 2)
        hD (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · have hsplit : wg n x - g x = (χn n x - 1) • g x + f x • gradient (χn n) x := by
        change (χn n x • g x + f x • gradient (χn n) x) - g x = _
        rw [add_sub_right_comm]
        exact congrArg (fun v => v + f x • gradient (χn n) x) (by
          simpa only [one_smul] using (sub_smul (χn n x) (1 : ℝ) (g x)).symm)
      have h : ‖wg n x - g x‖ ≤ ‖g x‖ + 2 * ‖f x‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, mul_comm 2]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right (herr n x) (norm_nonneg _)).trans_eq (one_mul _))
          (mul_le_mul_of_nonneg_left (hgrad₂ n x) (norm_nonneg _))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · apply tendsto_const_nhds.congr'
      filter_upwards [hplateau x] with n hn
      have h₀ : gradient (χn n) x = 0 := hn.gradient_eq.trans (gradient_fun_const _ _)
      change 0 = ‖χn n x • g x + f x • gradient (χn n) x - g x‖ ^ 2
      rw [hn.eq_of_nhds, Pi.one_apply, h₀, one_smul, smul_zero, add_zero, sub_self,
        norm_zero, zero_pow two_ne_zero]


/-- One radius works for every allowed noise outside which the effective potential is at
least one. At each noise it is bounded below globally. For every weighted Sobolev pair the
effective potential times the value squared is Gibbs integrable, with integral bounded by
the Gibbs energy. If the function is supported in the exterior, the energy also bounds its
squared Gibbs `L²` norm. -/
theorem weighted_gradient_square_bound {d : ℕ} (U : MorsePotential d) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : Noise,
      (∀ x, R ≤ ‖x‖ → 1 ≤ effectivePotential U ε x) ∧
      (∃ b : ℝ, ∀ x, b ≤ effectivePotential U ε x) ∧
      ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
        Integrable (fun x => effectivePotential U ε x * (f x) ^ 2) (gibbs U.U ε) ∧
        (∫ x, effectivePotential U ε x * (f x) ^ 2 ∂gibbs U.U ε) ≤
          gibbsEnergy U.U ε g g ∧
        (tsupport f ⊆ {x | R ≤ ‖x‖} →
          (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤ gibbsEnergy U.U ε g g) := by
  obtain ⟨_, _, _, ⟨_, _, _, R₀, _, _, hconf⟩, _⟩ := standing_potential_and_noise U
  let R := max 1 R₀
  refine ⟨R, le_max_left _ _, fun ε => ?_⟩
  have hext (x : Point d) (hx : R ≤ ‖x‖) : 1 ≤ effectivePotential U ε x := by
    refine (hconf x ((le_max_right _ _).trans hx)).trans (sub_le_sub_right ?_ _)
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (by norm_num) ε.property.1)
      (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ε.property.2 (by norm_num : (0 : ℝ) ≤ 4))
  have hU₂ : ContDiff ℝ 2 U.U := U.smooth.of_le (by norm_num)
  have hΨ : Continuous (effectivePotential U ε) :=
    ((hU₂.continuous_gradient (by norm_num)).norm.pow 2 |>.div_const _).sub
      (hU₂.continuous_laplacian.div_const _)
  obtain ⟨b₀, hb₀⟩ := (isCompact_closedBall (0 : Point d) R).bddBelow_image hΨ.continuousOn
  have hb (x : Point d) : min b₀ 1 ≤ effectivePotential U ε x := by
    by_cases hx : ‖x‖ ≤ R
    · exact (min_le_left _ _).trans (hb₀ (mem_image_of_mem _ (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx)))
    · exact (min_le_right _ _).trans (hext x (le_of_not_ge hx))
  refine ⟨hext, ⟨min b₀ 1, hb⟩, fun f g hf => ?_⟩
  let μ := gibbs U.U ε
  let b := min b₀ 1
  let A (v : Point d → ℝ) (x : Point d) := (effectivePotential U ε x - b) * v x ^ 2
  have hA₀ (v : Point d → ℝ) (x : Point d) : 0 ≤ A v x :=
    mul_nonneg (sub_nonneg.mpr (hb x)) (sq_nonneg _)
  obtain ⟨χ, C, _, hχ, _, hχrange, hχone, hexhaust⟩ :=
    weighted_pair_radial_exhaustion U ε f g hf
  let χn : ℕ → Point d → ℝ := fun n x => χ (((n : ℝ) + 1)⁻¹ • x)
  let w : ℕ → Point d → ℝ := fun n x => χn n x * f x
  let wg : ℕ → Point d → Point d :=
    fun n x => χn n x • g x + f x • gradient (χn n) x
  obtain ⟨hw, _, hg⟩ := hexhaust
  change (∀ n, HasCompactSupport (w n) ∧ MemWeightedH1 U.U ε (w n) (wg n) ∧
    ∀ x, ‖gradient (χn n) x‖ ≤ C / ((n : ℝ) + 1)) at hw
  change Tendsto (fun n => ∫ x, ‖wg n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) at hg
  have hpoint (x : Point d) : Tendsto (fun n => w n x) atTop (𝓝 (f x)) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hz : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_smul] using
        (tendsto_inv_atTop_zero.comp ht).smul_const x
    have hχ₀ : χ 0 = 1 := hχone (by simp only [Metric.mem_ball, dist_self, zero_lt_one])
    simpa only [hχ₀, one_mul, Function.comp_apply] using
      (hχ.continuous.tendsto 0 |>.comp hz).mul_const (f x)
  have hmass : Tendsto (fun n => ∫ x, w n x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun n => (hw n).2.1.2.1.aestronglyMeasurable.pow 2)
      hf.2.1.integrable_sq (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => (hpoint x).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx := (hχrange (((n : ℝ) + 1)⁻¹ • x)).1
    have hc : χn n x ^ 2 ≤ 1 := by
      dsimp only [χn]
      nlinarith only [hx.1, hx.2]
    simpa only [w, mul_pow] using
      (mul_le_mul_of_nonneg_right hc (sq_nonneg (f x))).trans_eq (one_mul _)
  have hgLp : Tendsto (fun n => eLpNorm (wg n - g) 2 μ) atTop (𝓝 0) := by
    have hlim := ENNReal.tendsto_ofReal (Real.continuous_sqrt.tendsto 0 |>.comp hg)
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hlim
    convert hlim using 1
    ext n
    exact ((hw n).2.1.2.2.sub hf.2.2).eLpNorm_two_eq_ofReal_sqrt_integral
  have henergy : Tendsto (fun n => gibbsEnergy U.U ε (wg n) (wg n)) atTop
      (𝓝 (gibbsEnergy U.U ε g g)) := by
    simpa only [gibbsEnergy, real_inner_self_eq_norm_sq] using
      (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hf.2.2
        (fun n => (hw n).2.1.2.2) hgLp).const_mul (ε : ℝ)
  have hpotInt (n : ℕ) : Integrable
      (fun x => effectivePotential U ε x * w n x ^ 2) μ := by
    let K := tsupport (w n)
    have hK : IsCompact K := (hw n).1
    have hcoeff : MemLp (K.indicator (effectivePotential U ε)) ∞ μ :=
      (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
        (hΨ.continuousOn.memLp_top_restrict_of_subset_isCompact hK
          hK.measurableSet Subset.rfl)
    have hi := memLp_one_iff_integrable.mp
      (hcoeff.mul (memLp_one_iff_integrable.mpr (hw n).2.1.2.1.integrable_sq))
    refine hi.congr (.of_forall fun x => ?_)
    change K.indicator (effectivePotential U ε) x * w n x ^ 2 =
      effectivePotential U ε x * w n x ^ 2
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hAi (n : ℕ) : Integrable (A (w n)) μ := by
    convert (hpotInt n).sub ((hw n).2.1.2.1.integrable_sq.const_mul b) using 1
    ext x
    exact sub_mul _ _ _
  have hest (n : ℕ) : (∫ x, A (w n) x ∂μ) ≤
      gibbsEnergy U.U ε (wg n) (wg n) - b * ∫ x, w n x ^ 2 ∂μ := by
    obtain ⟨O, hO, hsub, hc⟩ := exists_isOpen_superset_and_isCompact_closure (hw n).1
    obtain ⟨_, _, _, _, _, _, _, _, hbound⟩ :=
      compact_weighted_gradient_square_bound U ε O hO hc (w n) (wg n) (hw n).2.1 hsub
    have heq : A (w n) = fun x =>
        effectivePotential U ε x * w n x ^ 2 - b * w n x ^ 2 := by
      ext x
      exact sub_mul _ _ _
    rw [heq, integral_sub (hpotInt n) ((hw n).2.1.2.1.integrable_sq.const_mul b),
      integral_const_mul]
    exact sub_le_sub_right hbound _
  have hB := henergy.sub (hmass.const_mul b)
  have hB₀ : 0 ≤ gibbsEnergy U.U ε g g - b * ∫ x, f x ^ 2 ∂μ :=
    ge_of_tendsto hB (.of_forall fun n => (integral_nonneg (hA₀ (w n))).trans (hest n))
  let B (n : ℕ) (x : Point d) := ENNReal.ofReal (A (w n) x)
  have hlim (x : Point d) : Tendsto (fun n => B n x) atTop
      (𝓝 (ENNReal.ofReal (A f x))) :=
    ENNReal.tendsto_ofReal (((hpoint x).pow 2).const_mul _)
  have hbound : (∫⁻ x, ENNReal.ofReal (A f x) ∂μ) ≤
      ENNReal.ofReal (gibbsEnergy U.U ε g g - b * ∫ x, f x ^ 2 ∂μ) := calc
    _ = ∫⁻ x, liminf (fun n => B n x) atTop ∂μ :=
      lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, B n x ∂μ) atTop :=
      Analytic.fatou_lintegral μ B (fun n => (hAi n).aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun n => ENNReal.ofReal
        (gibbsEnergy U.U ε (wg n) (wg n) - b * ∫ x, w n x ^ 2 ∂μ)) atTop := by
      refine liminf_le_liminf (.of_forall fun n => ?_)
      rw [show (∫⁻ x, B n x ∂μ) = ENNReal.ofReal (∫ x, A (w n) x ∂μ) from
        (ofReal_integral_eq_lintegral_ofReal (hAi n) (.of_forall (hA₀ _))).symm]
      exact ENNReal.ofReal_le_ofReal (hest n)
    _ = _ := (ENNReal.tendsto_ofReal hB).liminf_eq
  have hAf : Integrable (A f) μ :=
    ⟨(hΨ.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
        (hf.2.1.aestronglyMeasurable.pow 2),
      (hasFiniteIntegral_iff_ofReal (.of_forall (hA₀ f))).2
        (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hfull : Integrable (fun x => effectivePotential U ε x * f x ^ 2) μ := by
    convert hAf.add (hf.2.1.integrable_sq.const_mul b) using 1
    ext x
    dsimp only [A, Pi.add_apply]
    ring
  have hreal : (∫ x, A f x ∂μ) ≤
      gibbsEnergy U.U ε g g - b * ∫ x, f x ^ 2 ∂μ := by
    apply (ENNReal.ofReal_le_ofReal_iff hB₀).mp
    rw [ofReal_integral_eq_lintegral_ofReal hAf (.of_forall (hA₀ f))]
    exact hbound
  have hfullBound : (∫ x, effectivePotential U ε x * f x ^ 2 ∂μ) ≤
      gibbsEnergy U.U ε g g := by
    have heq : A f = fun x => effectivePotential U ε x * f x ^ 2 - b * f x ^ 2 := by
      ext x
      exact sub_mul _ _ _
    rw [heq, integral_sub hfull (hf.2.1.integrable_sq.const_mul b),
      integral_const_mul] at hreal
    exact (sub_le_sub_iff_right _).mp hreal
  refine ⟨hfull, hfullBound, fun hs => ?_⟩
  refine (integral_mono hf.2.1.integrable_sq hfull fun x => ?_).trans hfullBound
  by_cases hx : x ∈ tsupport f
  · exact (one_mul (f x ^ 2)).symm.trans_le
      (mul_le_mul_of_nonneg_right (hext x (hs hx)) (sq_nonneg _))
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero, mul_zero]

end EyringKramer.Multiwell.Hierarchy

end
