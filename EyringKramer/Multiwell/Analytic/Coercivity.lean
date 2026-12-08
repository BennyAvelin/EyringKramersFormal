/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import EyringKramer.Multiwell.Foundations.Gibbs
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Geometry.Sublevels
import TauCeti.Topology.ConnectedComponents
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.BoundedVariation.Weighted.Basic
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import EyringKramer.Multiwell.Analytic.ExteriorCutoff
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Integral.Bochner.Set
import EyringKramer.Poisson.Integration
import EyringKramer.Poisson.CubeChains
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Analytic.WeightedCubeChainBounds
import EyringKramer.Multiwell.Analytic.WeightedDensity
import EyringKramer.Poisson.Topology

/-!
# Coercivity estimates

Square completion controls the potential term by the Gibbs energy for smooth compactly
supported functions. The calculation is adapted from
`EyringKramer.Poisson.weighted_square_identity` (Benny Avelin, Apache-2.0), using the
weighted divergence theorem from Tau Ceti for integration by parts.
Fatou's lemma passes the nonnegative cutoff integrals to the limit.
Adding the compact and tail estimates gives coercivity on the exterior.
-/

public section

open MeasureTheory Filter Set Metric TopologicalSpace
open EyringKramer.Poisson (CubeChain)
open scoped ENNReal Laplacian RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Analytic

/-- Every point reaches a local minimum in `interior F` with arbitrarily small height loss. -/
theorem has_height_increment_all_balls {d : ℕ} (U : MorsePotential d)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : ∀ m : EuclideanSpace ℝ (Fin d), IsLocalMin U.U m → m ∈ interior F) :
    HasHeightIncrement U.U F 0 := by
  intro x η hη
  let t := U.U x + η / 4
  have hx : U.U x < t := lt_add_of_pos_right _ (div_pos hη (by norm_num))
  obtain ⟨_, _, ⟨m, hm, hmin, _⟩, _⟩ :=
    Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U) t x hx
  refine ⟨m, hF m hmin, ?_⟩
  have hS : IsOpen {z | U.U z < t} := isOpen_lt U.smooth.continuous continuous_const
  apply (hS.joinedIn_of_mem_connectedComponentIn hm).mono
  intro z hz
  have hzlt : U.U z < t := connectedComponentIn_subset {z | U.U z < t} x hz
  change U.U z < U.U x + 0 + η
  dsimp only [t] at hzlt
  linarith only [hzlt, hη]

/-- Fatou's lemma for a sequence of almost-everywhere measurable nonnegative functions. -/
theorem fatou_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) μ) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  EyringKramer.Poisson.fatou_lintegral μ f hf

/-- For smooth compactly supported `w`, the energy minus the Gibbs integral of
`(|∇U|² / (4ε) - ΔU / 2) w²` equals `ε ∫ |∇w - w ∇U / (2ε)|² dμ_ε`,
where `U` is the potential and `μ_ε` is the Gibbs measure. -/
private theorem weighted_square_identity {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (ε : Ioc (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hc : HasCompactSupport w) :
    gibbsEnergy U ε (gradient w) (gradient w) -
        (∫ x, (‖gradient U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U x / 2) * w x ^ 2
          ∂gibbs U ε) =
      (ε : ℝ) * ∫ x, ‖gradient w x - (w x / (2 * (ε : ℝ))) • gradient U x‖ ^ 2
        ∂gibbs U ε := by
  set ρ := gibbsDensity U ε with hρdef
  have hε : (ε : ℝ) ≠ 0 := ne_of_gt ε.property.1
  have hU2 : ContDiff ℝ 2 U := hU.of_le
    (WithTop.coe_le_coe.2 le_top)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hUd : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw1.differentiable (by norm_num)
  have hρc : Continuous ρ := continuous_gibbsDensity hU.continuous ε
  -- Gibbs integrals as Lebesgue integrals against `ρ`
  have hconv : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ x, f x ∂gibbs U ε = ∫ x, ρ x * f x := by
    intro f
    rw [gibbs_eq_withDensity]
    simpa only [smul_eq_mul, ρ] using
      TauCeti.MeasureTheory.integral_withDensity_ofReal hρc.aemeasurable
        (Eventually.of_forall fun x => (gibbsDensity_pos U ε x).le) f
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
  -- Expand the weighted divergence of `w² ∇U`.
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y => U y / ε
  let X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => (w y ^ 2) • gradient U y
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    ρ x * (w x ^ 2 * Δ U x - w x ^ 2 / ε * ‖gradient U x‖ ^ 2 +
      2 * w x * ⟪gradient w x, gradient U x⟫)
  have hW : ContDiff ℝ 1 W := (hU2.of_le (by norm_num)).div_const _
  have hX : ContDiff ℝ 1 X := (hw1.pow 2).smul hgU1
  have hdiv : ∀ x, A x =
      (LinearMap.trace ℝ _ (fderiv ℝ X x).toLinearMap - fderiv ℝ W x (X x)) *
        Real.exp (-W x) := by
    intro x
    have hΔ : LinearMap.trace ℝ _ (fderiv ℝ (gradient U) x).toLinearMap = Δ U x := by
      rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
        TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
    have hW' : fderiv ℝ W x = (ε : ℝ)⁻¹ • fderiv ℝ U x := by
      change fderiv ℝ (fun y => U y / (ε : ℝ)) x = _
      simp_rw [div_eq_inv_mul]
      exact fderiv_const_mul (hUd x) _
    have hexp : Real.exp (-W x) = ρ x := by simp only [W, ρ, gibbsDensity, neg_div]
    rw [hexp]
    dsimp only [X]
    rw [TauCeti.trace_fderiv_smul (χ := fun y => w y ^ 2) ((hwd x).pow 2)
      (hgU1.differentiable one_ne_zero x), hΔ, hW', fderiv_fun_pow 2 (hwd x)]
    simp only [A, Nat.reduceSub, pow_one, smul_apply, smul_eq_mul,
      map_smul, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    ring
  have hAc : Continuous A := by dsimp only [A]; fun_prop
  have hXc : HasCompactSupport X := by
    have hwc : HasCompactSupport (fun y => w y ^ 2) :=
      hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact hwc.smul_right
  have hS0 : ∫ x, A x = 0 :=
    (integral_congr_ae (Eventually.of_forall hdiv)).trans
      (TauCeti.integral_trace_fderiv_sub_fderiv_mul_exp_neg_eq_zero hW hX hXc)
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
  rw [(gibbs_form_eq U hU ε w w (gradient w) (gradient w)).2.2.1,
    hconv, hconv, hconv, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hF1 hF2, integral_congr_ae (Eventually.of_forall hkey),
    integral_sub (f := fun x => (ε : ℝ) * (ρ x * ⟪gradient w x, gradient w x⟫) -
        ρ x * ((‖gradient U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U x / 2) * w x ^ 2))
      (hF1.sub hF2) hF3, integral_div, hS0, zero_div, sub_zero]

/-- Square completion bounds the potential term by the Gibbs energy. -/
theorem gibbs_gradient_square_bound {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hc : HasCompactSupport w) :
    (∫ x, (‖gradient U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U x / 2) * (w x) ^ 2
      ∂gibbs U ε) ≤ gibbsEnergy U ε (gradient w) (gradient w) := by
  have hs := weighted_square_identity U hU ε w hw hc
  have hn : 0 ≤ (ε : ℝ) *
      ∫ x, ‖gradient w x - (w x / (2 * (ε : ℝ))) • gradient U x‖ ^ 2 ∂gibbs U ε :=
    mul_nonneg ε.property.1.le (integral_nonneg fun x => sq_nonneg _)
  exact sub_nonneg.mp (hs.symm ▸ hn)

/-- A height-increment path yields a chain ending inside the zero set. -/
private theorem compact_low_chain {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Continuous U) (F : Set (EuclideanSpace ℝ (Fin d))) (J : ℝ)
    (hpath : HasHeightIncrement U F J) (x : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (hη : 0 < η) :
    ∃ Q : CubeChain d, x ∈ (Q.cube 0).set ∧
      (Q.cube (Fin.last Q.length)).set ⊆ F ∧
      sSup (U '' Q.set) - sInf (U '' (Q.cube 0).set) ≤ J + η := by
  obtain ⟨y, hy, γ, hγ⟩ := hpath x (η / 8) (by positivity)
  let W := {z | U z < U x + J + η / 8}
  have hW : IsOpen W := isOpen_lt hU continuous_const
  have hx : x ∈ W := by simpa only [γ.source] using hγ 0
  have hyC : y ∈ connectedComponentIn W x :=
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
      γ.source_mem_range (range_subset_iff.mpr hγ) γ.target_mem_range
  obtain ⟨n, p, hp0, hpn, hpx, hp⟩ := Poisson.open_connected_polygonally_joined
    (connectedComponentIn W x) hW.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) x y (mem_connectedComponentIn hx) hyC
  obtain ⟨Q, hQ, hlast, hosc⟩ := Poisson.low_chain_of_path_height hU isOpen_interior hy hη J
    ⟨n, p, hp0, hpn, connectedComponentIn_subset W x hpx,
      fun i t ht => connectedComponentIn_subset W x (hp i t ht)⟩
  refine ⟨Q, hQ, hlast.trans interior_subset, ?_⟩
  exact (sub_lt_iff_lt_add'.mpr hosc).le.trans (by linarith only [hη])

/-- Convert the prescribed weighted pair on a chain using the compact measure comparison
from the zero-ball-space predecessor. The singleton ball is inscribed in the terminal cube. -/
private theorem compact_weighted_chain_bound {d : ℕ} (U : MorsePotential d)
    (Q : CubeChain d) (H : ℝ)
    (hH : sSup (U.U '' Q.set) - sInf (U.U '' (Q.cube 0).set) ≤ H) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1 U.U ε u g →
      (∀ᵐ x ∂volume.restrict (Q.cube (Fin.last Q.length)).set, u x = 0) →
      (∫ x in (Q.cube 0).set, u x ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε) := by
  obtain ⟨C, hC, h⟩ := weighted_cube_chain_bound_of_local U.dim_pos
    U.U U.smooth.continuous Q H hH
  refine ⟨C, hC, fun ε u g hu hz => ?_⟩
  have hb : Bornology.IsBounded Q.set :=
    Bornology.isBounded_iUnion.mpr fun i =>
      isBounded_closedBall.subset (Poisson.cube_subset_closedBall (Q.cube i))
  have hmeas : MeasurableSet Q.set :=
    (isOpen_iUnion fun i => (Q.cube i).isOpen_set).measurableSet
  let P := Q.cube (Fin.last Q.length)
  obtain ⟨a, _, ha, _, hlo, _⟩ :=
    (weighted_zero_ball_space U.U U.smooth (fun _ : Unit => P.center)
      (fun _ : Unit => P.radius) (fun _ => P.radius_pos)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) ε).2 Q.set hb hmeas
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hle : volume.restrict Q.set ≤ (ENNReal.ofReal a)⁻¹ • gibbs U.U ε := by
    calc
      _ = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a • volume.restrict Q.set) := by
        rw [← mul_smul, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_smul]
      _ ≤ (ENNReal.ofReal a)⁻¹ • (gibbs U.U ε).restrict Q.set :=
        _root_.smul_le_smul_left _ hlo
      _ ≤ _ := _root_.smul_le_smul_left _ Measure.restrict_le_self
  have hk := ENNReal.inv_ne_top.mpr ha0
  exact h ε u g hu.1 (hu.2.1.of_measure_le_smul hk hle)
    (hu.2.2.of_measure_le_smul hk hle) hu.2.2 hz

/-- Sum the uniform single-chain estimates over a finite cover of the observation set.
The terminal cubes lie in the prescribed zero set; the supplied chain estimates
have a common exponential height loss and constants chosen before the noise. -/
private theorem finite_chain_cover_energy_bound {d : ℕ} {ι : Type*} [Finite ι]
    (U : MorsePotential d) (Q : ι → CubeChain d) (H : ℝ)
    {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : S ⊆ ⋃ i, ((Q i).cube 0).set)
    (hend : ∀ i, ((Q i).cube (Fin.last (Q i).length)).set ⊆ F)
    (hchain : ∀ i, ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
      (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1 U.U ε w g →
      (∀ᵐ x ∂volume.restrict ((Q i).cube (Fin.last (Q i).length)).set, w x = 0) →
      (∫ x in ((Q i).cube 0).set, w x ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε)) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1ZeroOn U.U ε F w g →
      (∫ x in S, (w x)^2 ∂gibbs U.U ε) ≤
        C * (ε : ℝ)⁻¹ * Real.exp (H / ε) * gibbsEnergy U.U ε g g := by
  classical
  let := Fintype.ofFinite ι
  choose C hC hbound using hchain
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ i, C i) + 1, add_pos_of_nonneg_of_pos hsum one_pos, ?_⟩
  intro ε w g hw
  let μ := gibbs U.U ε
  let O (i : ι) := ((Q i).cube 0).set
  have hf : Integrable (fun x => w x ^ 2) (Measure.sum fun i => μ.restrict (O i)) :=
    integrable_sum_measure (fun _ => hw.1.2.1.integrable_sq.integrableOn) Summable.of_finite
  have hle : μ.restrict S ≤ Measure.sum (fun i => μ.restrict (O i)) :=
    (Measure.restrict_mono hcover le_rfl).trans Measure.restrict_iUnion_le
  have hzero (i : ι) :
      ∀ᵐ x ∂volume.restrict ((Q i).cube (Fin.last (Q i).length)).set, w x = 0 := by
    filter_upwards [ae_restrict_mem ((Q i).cube (Fin.last (Q i).length)).isOpen_set.measurableSet,
      ae_restrict_of_ae hw.2] with x hx hz
    exact hz (hend i hx)
  calc
    _ ≤ ∫ x, w x ^ 2 ∂Measure.sum (fun i => μ.restrict (O i)) :=
      integral_mono_measure hle (.of_forall fun x => sq_nonneg (w x)) hf
    _ = ∑ i, ∫ x in O i, w x ^ 2 ∂μ := by rw [integral_sum_measure hf, tsum_fintype]
    _ ≤ ∑ i, C i * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂μ) :=
      Finset.sum_le_sum fun i _ => hbound i ε w g hw.1 (hzero i)
    _ ≤ ((∑ i, C i) + 1) * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _))
        (integral_nonneg fun x => sq_nonneg ‖g x‖)
    _ = _ := by
      dsimp only [μ]
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
      field_simp [ε.property.1.ne']

-- Nonnegativity of `J` is retained in the statement.
set_option linter.unusedVariables false in
/-- The compact part of the height-increment coercivity estimate.
The constant is fixed before the noise and the weak Sobolev pair. -/
theorem compact_energy_bound {d : ℕ} (U : MorsePotential d)
    (F : Set (EuclideanSpace ℝ (Fin d))) (J : ℝ) (hJ : 0 ≤ J)
    (hpath : HasHeightIncrement U.U F J) (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    let S := Metric.closedBall c R
    ∀ (η : ℝ), 0 < η → ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
      (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1ZeroOn U.U ε F w g →
        (∫ x in S, (w x)^2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * gibbsEnergy U.U ε g g := by
  dsimp only
  intro η hη
  classical
  choose Q hstart hend hosc using fun x : EuclideanSpace ℝ (Fin d) =>
    compact_low_chain U.smooth.continuous F J hpath x η hη
  let O (x : EuclideanSpace ℝ (Fin d)) := ((Q x).cube 0).set
  obtain ⟨s, hs⟩ := Poisson.compact_finite_subcover (closedBall c R) (isCompact_closedBall c R)
    O (fun x => ((Q x).cube 0).isOpen_set) (fun x _ => mem_iUnion.mpr ⟨x, hstart x⟩)
  have hcover : closedBall c R ⊆ ⋃ i : s, ((Q i.val).cube 0).set := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  exact finite_chain_cover_energy_bound U (fun i : s => Q i.val) (J + η) hcover
    (fun i => hend i.val)
    (fun i => compact_weighted_chain_bound U (Q i.val) (J + η) (hosc i.val))

/-- A nonempty target interior gives a finite-loss estimate on each compact ball.
The covering chains and their common height loss are chosen before the positive slack
and the noise. The cover construction and summation are adapted from
`Poisson.target_cube_cover` and `Poisson.compact_target_bound` (Benny Avelin, Apache-2.0). -/
theorem compact_target_energy_bound {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : (interior B).Nonempty)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    let F := B
    let S := Metric.closedBall c R
    ∃ J : ℝ, 0 ≤ J ∧
      (∃ (n : ℕ) (Q : Fin n → CubeChain d),
        S ⊆ ⋃ i, ((Q i).cube 0).set ∧
        ∀ i, ((Q i).cube (Fin.last (Q i).length)).set ⊆ interior B ∧
          ∀ x ∈ (Q i).set, ∀ y ∈ ((Q i).cube 0).set, U.U x < U.U y + J) ∧
      ∀ (η : ℝ), 0 < η → ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
        (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemWeightedH1ZeroOn U.U ε F w g →
        (∫ x in S, (w x)^2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * gibbsEnergy U.U ε g g := by
  dsimp only
  classical
  obtain ⟨b, hb⟩ := hB
  let r := max R (dist b c) + 1
  have hr : 0 < r :=
    (dist_nonneg.trans (le_max_right R (dist b c))).trans_lt (lt_add_one _)
  have htarget : b ∈ ball c r :=
    mem_ball.mpr ((le_max_right R (dist b c)).trans_lt (lt_add_one _))
  have hsub : closedBall c R ⊆ ball c r :=
    closedBall_subset_ball ((le_max_left R (dist b c)).trans_lt (lt_add_one _))
  obtain ⟨u, hu, v, _, hbounds, _⟩ := Poisson.compact_extrema (closedBall c r)
    (isCompact_closedBall c r) ⟨c, mem_closedBall_self hr.le⟩ U.U U.smooth.continuous.continuousOn
  let δ := 8 * (U.U v - U.U u + 1)
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith only [(hbounds u hu).2]
  have hchain (x : closedBall c R) :
      ∃ Q : CubeChain d, (x : EuclideanSpace ℝ (Fin d)) ∈ (Q.cube 0).set ∧
        (Q.cube (Fin.last Q.length)).set ⊆ interior B ∧
        sSup (U.U '' Q.set) - sInf (U.U '' (Q.cube 0).set) < δ / 2 := by
    have hx : (x : EuclideanSpace ℝ (Fin d)) ∈ ball c r := hsub x.property
    have hheight : ball c r ⊆ {y | U.U y < U.U x + 0 + δ / 8} := by
      intro y hy
      change U.U y < U.U x + 0 + 8 * (U.U v - U.U u + 1) / 8
      linarith only [(hbounds x (ball_subset_closedBall hx)).1,
        (hbounds y (ball_subset_closedBall hy)).2]
    obtain ⟨n, p, hzero, hlast, hstart, hseg⟩ :=
      Poisson.open_connected_polygonally_joined (ball c r) isOpen_ball (isConnected_ball hr)
        x b hx htarget
    obtain ⟨Q, hxQ, hend, hosc⟩ := Poisson.low_chain_of_path_height
      U.smooth.continuous isOpen_interior hb hδ 0
      ⟨n, p, hzero, hlast, hheight hstart, fun i t ht => hheight (hseg i t ht)⟩
    refine ⟨Q, hxQ, hend, ?_⟩
    simpa only [zero_add] using sub_lt_iff_lt_add'.mpr hosc
  choose Q hstart hend hosc using hchain
  have hcover : closedBall c R ⊆ ⋃ x, ((Q x).cube 0).set := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hstart ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := Poisson.compact_finite_subcover (closedBall c R)
    (isCompact_closedBall c R) (fun x => ((Q x).cube 0).set)
    (fun x => ((Q x).cube 0).isOpen_set) hcover
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let P (i : Fin (Fintype.card s)) := Q (e.symm i)
  have hPcover : closedBall c R ⊆ ⋃ i, ((P i).cube 0).set := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨e ⟨j, hj⟩, ?_⟩
    exact (congrArg (fun k : s => x ∈ ((Q k).cube 0).set)
      (e.symm_apply_apply ⟨j, hj⟩)).mpr hxj
  refine ⟨δ / 2, (div_pos hδ (by norm_num)).le, ⟨Fintype.card s, P, hPcover, ?_⟩, ?_⟩
  · intro i
    refine ⟨hend (e.symm i), ?_⟩
    have hbounded : Bornology.IsBounded (P i).set :=
      Bornology.isBounded_iUnion.mpr fun j =>
        isBounded_closedBall.subset (Poisson.cube_subset_closedBall ((P i).cube j))
    have hsup : BddAbove (U.U '' (P i).set) :=
      (hbounded.isCompact_closure.image U.smooth.continuous).bddAbove.mono
        (image_mono subset_closure)
    have hinf : BddBelow (U.U '' ((P i).cube 0).set) :=
      (hbounded.isCompact_closure.image U.smooth.continuous).bddBelow.mono
        (image_mono ((subset_iUnion (fun j => ((P i).cube j).set) 0).trans subset_closure))
    intro x hx y hy
    have hxU := le_csSup hsup ⟨x, hx, rfl⟩
    have hyU := csInf_le hinf ⟨y, hy, rfl⟩
    have hoscP := hosc (e.symm i)
    change sSup (U.U '' (P i).set) - sInf (U.U '' ((P i).cube 0).set) < δ / 2 at hoscP
    linarith only [hxU, hyU, hoscP]
  · intro η hη
    exact finite_chain_cover_energy_bound U P (δ / 2 + η) hPcover
      (fun i => (hend (e.symm i)).trans interior_subset)
      (fun i => weighted_cube_chain_bound U.dim_pos U.U U.smooth.continuous (P i) (δ / 2 + η)
        ((hosc (e.symm i)).le.trans (le_add_of_nonneg_right hη.le)))

/-- The prescribed confinement radius gives a uniform smooth tail estimate.
The value and gradient bounds use the potential-independent exterior cutoff API. -/
private theorem smooth_tail_energy_bound {d : ℕ} (U : MorsePotential d)
    (R : ℝ) (hR : 0 ≤ R)
    (hconf : ∀ x : EuclideanSpace ℝ (Fin d), R < ‖x‖ →
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | R + 1 ≤ ‖x‖}, u x ^ 2 ∂gibbs U.U ε) ≤
        2 * gibbsEnergy U.U ε (gradient u) (gradient u) +
          C * (ε : ℝ) * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
            u x ^ 2 ∂gibbs U.U ε := by
  obtain ⟨χ, hχ, hχzero, _, C, hC, hcut⟩ :=
    exists_exterior_cutoff_integral_bounds (d := d) (R + 1 / 2) (R + 1)
      (by linarith only [hR]) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro ε u hu hc
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ x * u x
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hχ.mul hu
  have hwc : HasCompactSupport w := hc.mul_left
  have hwi : Integrable (fun x => w x ^ 2) (gibbs U.U ε) :=
    hw.continuous.integrable_sq_of_hasCompactSupport hwc
  -- Confinement makes the square-identity coefficient at least one wherever `w` is nonzero.
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U.U x / 2
  have hU2 : ContDiff ℝ 2 U.U := U.smooth.of_le (by simp)
  have hqc : Continuous q := by
    exact (((hU2.of_le (by norm_num)).continuous_gradient one_ne_zero).norm.pow 2).div_const
      _ |>.sub (hU2.continuous_laplacian.div_const 2)
  have hqi : Integrable (fun x => q x * w x ^ 2) (gibbs U.U ε) :=
    (hqc.mul (hw.continuous.pow 2)).integrable_of_hasCompactSupport
      (hwc.mono fun x hx hwzero => hx (by simp [hwzero]))
  have hqbound (x) : w x ^ 2 ≤ q x * w x ^ 2 := by
    by_cases hx : ‖x‖ ≤ R
    · have hz : χ x = 0 := hχzero x (by linarith only [hx])
      simp only [w, hz, zero_mul, zero_pow two_ne_zero, mul_zero, le_refl]
    · have hden : 4 * (ε : ℝ) ≤ 4 := by linarith only [ε.property.2]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖gradient U.U x‖)
        (mul_pos (by norm_num) (ε.property.1)) hden
      have hqx : 1 ≤ q x := by dsimp only [q]; linarith only [hconf x (lt_of_not_ge hx), hdiv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqx (sq_nonneg (w x))
  have hcoerc : (∫ x, w x ^ 2 ∂gibbs U.U ε) ≤
      gibbsEnergy U.U ε (gradient w) (gradient w) := by
    have hi := integral_mono hwi hqi hqbound
    exact hi.trans (gibbs_gradient_square_bound U.U U.smooth ε w hw hwc)
  obtain ⟨htail, hgrad⟩ := hcut (gibbs U.U ε) u hu hc
  have henergy := mul_le_mul_of_nonneg_left hgrad ε.property.1.le
  calc
    _ ≤ gibbsEnergy U.U ε (gradient w) (gradient w) := htail.trans hcoerc
    _ ≤ _ := by
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
      linarith only [henergy]

/-- The Gibbs energy controls the exterior mass, uniformly in the noise and zero set.
The cutoff and its constant are chosen before the noise. -/
theorem gibbs_tail_energy_bound {d : ℕ} (U : MorsePotential d) (R : ℝ) (hR : 0 ≤ R)
    (hconf : ∀ x : EuclideanSpace ℝ (Fin d), R < ‖x‖ →
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (F : Set (EuclideanSpace ℝ (Fin d)))
      (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1ZeroOn U.U ε F w g →
        (∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))ᶜ,
          w x ^ 2 ∂gibbs U.U ε) ≤
        2 * gibbsEnergy U.U ε g g + C * (ε : ℝ) *
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
            w x ^ 2 ∂gibbs U.U ε := by
  obtain ⟨C, hC, htail⟩ := smooth_tail_energy_bound U R hR hconf
  refine ⟨C, hC, ?_⟩
  intro ε F w g hw
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  -- The tail estimate has no boundary condition, so use density for the empty ball family.
  obtain ⟨φ, hφ, hlim⟩ := exists_smooth_tests_tendsto U.U U.smooth
    (fun i : Empty => i.elim) (fun _ : Empty => (1 : ℝ)) (fun i => i.elim)
    (fun i => i.elim) ε w g ⟨hw.1, by simp [closedBallUnion]⟩
  have hval : Tendsto (fun n => eLpNorm (φ n - w) 2 (gibbs U.U ε)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) (.of_forall fun _ => le_self_add)
  have hgrad : Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 (gibbs U.U ε))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) (.of_forall fun _ => le_add_self)
  have hsq := tendsto_eLpNorm_norm_sq_sub hw.1.2.1 hval
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hsqgrad := tendsto_eLpNorm_norm_sq_sub hw.1.2.2 hgrad
  have hφi (n : ℕ) : Integrable (fun x => φ n x ^ 2) (gibbs U.U ε) :=
    (hφ n).1.continuous.integrable_sq_of_hasCompactSupport (hφ n).2.1
  have hφgi (n : ℕ) : Integrable (fun x => ‖gradient (φ n) x‖ ^ 2) (gibbs U.U ε) :=
    ((hφ n).1.continuous_gradient (by simp)).integrable_norm_sq_of_hasCompactSupport
      (hφ n).2.1.gradient
  have hball := tendsto_setIntegral_of_L1' (fun x => w x ^ 2)
    (.of_forall hφi) hsq (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
  have henergy : Tendsto (fun n => gibbsEnergy U.U ε (gradient (φ n)) (gradient (φ n)))
      atTop (𝓝 (gibbsEnergy U.U ε g g)) := by
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
    exact (tendsto_integral_of_L1' (fun x => ‖g x‖ ^ 2)
      (.of_forall hφgi) hsqgrad).const_mul (ε : ℝ)
  let μ := (gibbs U.U ε).restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))ᶜ
  let rhs (n : ℕ) := 2 * gibbsEnergy U.U ε (gradient (φ n)) (gradient (φ n)) +
    C * (ε : ℝ) * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      φ n x ^ 2 ∂gibbs U.U ε)
  let bound := 2 * gibbsEnergy U.U ε g g + C * (ε : ℝ) *
    (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1), w x ^ 2 ∂gibbs U.U ε)
  have hrhs : Tendsto rhs atTop (𝓝 bound) :=
    (henergy.const_mul 2).add (hball.const_mul (C * (ε : ℝ)))
  have hsubset : (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))ᶜ ⊆
      {x | R + 1 ≤ ‖x‖} := by
    intro x hx
    exact (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le
  have hest (n : ℕ) : (∫ x, φ n x ^ 2 ∂μ) ≤ rhs n :=
    (setIntegral_mono_set (hφi n).integrableOn
      (.of_forall fun x => sq_nonneg (φ n x)) (.of_forall hsubset)).trans
      (htail ε (φ n) (hφ n).1 (hφ n).2.1)
  have hbound : 0 ≤ bound := le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs
    (fun n => (integral_nonneg fun x => sq_nonneg (φ n x)).trans (hest n))
  -- Fatou passes the exterior integral along an almost-everywhere convergent subsequence.
  obtain ⟨k, hk, hkae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hval).exists_seq_tendsto_ae
  let f (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (φ (k n) x ^ 2)
  have hliminf : (fun x => liminf (fun n => f n x) atTop) =ᵐ[μ]
      (fun x => ENNReal.ofReal (w x ^ 2)) := by
    filter_upwards [ae_restrict_of_ae hkae] with x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 2)).liminf_eq
  have hFatou := fatou_lintegral μ f (fun n =>
    (ENNReal.continuous_ofReal.comp ((hφ (k n)).1.continuous.pow 2)).aemeasurable)
  have hFn (n : ℕ) : (∫⁻ x, f n x ∂μ) = ENNReal.ofReal (∫ x, φ (k n) x ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hφi (k n)).restrict
      (.of_forall fun x => sq_nonneg (φ (k n) x))).symm
  have hFw : ENNReal.ofReal (∫ x, w x ^ 2 ∂μ) = ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hw.1.2.1.integrable_sq.restrict
      (.of_forall fun x => sq_nonneg (w x))
  apply (ENNReal.ofReal_le_ofReal_iff hbound).mp
  calc
    ENNReal.ofReal (∫ x, w x ^ 2 ∂μ) =
        ∫⁻ x, liminf (fun n => f n x) atTop ∂μ :=
      hFw.trans (lintegral_congr_ae hliminf.symm)
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := hFatou
    _ ≤ liminf (fun n => ENNReal.ofReal (rhs (k n))) atTop :=
      liminf_le_liminf (.of_forall fun n =>
        (hFn n).trans_le (ENNReal.ofReal_le_ofReal (hest _)))
    _ = ENNReal.ofReal bound :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hrhs.comp hk.tendsto_atTop)).liminf_eq

/-- Combine the compact and tail estimates with the same exponential loss as the compact
bound. The calculation follows `Poisson.two_terminal_coercivity` and
`Poisson.target_coercivity` (Benny Avelin, Apache-2.0). -/
private theorem exterior_energy_bound_of_compact {d : ℕ} (U : MorsePotential d)
    (F : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) (hR : 0 ≤ R)
    (hconf : ∀ x : EuclideanSpace ℝ (Fin d), R < ‖x‖ →
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2)
    (H : ℝ) (hH : 0 ≤ H)
    (hcompact : ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
      (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1ZeroOn U.U ε F w g →
      (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1), w x ^ 2 ∂gibbs U.U ε) ≤
        C * (ε : ℝ)⁻¹ * Real.exp (H / ε) * gibbsEnergy U.U ε g g) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1ZeroOn U.U ε F w g →
      (∫ x, w x ^ 2 ∂exteriorGibbs U.U ε F) ≤
        C * (ε : ℝ)⁻¹ * Real.exp (H / ε) * gibbsEnergy U.U ε g g := by
  obtain ⟨Ctail, hCtail, htail⟩ := gibbs_tail_energy_bound U R hR hconf
  obtain ⟨Cball, hCball, hball⟩ := hcompact
  refine ⟨(1 + Ctail) * Cball + 2, by positivity, ?_⟩
  intro ε w g hw
  let S := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
  let A := ∫ x in S, w x ^ 2 ∂gibbs U.U ε
  let E := gibbsEnergy U.U ε g g
  let L := (ε : ℝ)⁻¹ * Real.exp (H / ε)
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (w x)
  have hE : 0 ≤ E := by
    simp only [E, gibbsEnergy, real_inner_self_eq_norm_sq]
    exact mul_nonneg ε.property.1.le (integral_nonneg fun x => sq_nonneg ‖g x‖)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    ((one_le_inv₀ ε.property.1).2 ε.property.2)
    (Real.one_le_exp (div_nonneg hH ε.property.1.le))
  have hball' : A ≤ Cball * L * E := by
    simpa only [A, S, L, E, ← mul_assoc] using hball ε w g hw
  have htail' : (∫ x in Sᶜ, w x ^ 2 ∂gibbs U.U ε) ≤ 2 * E + Ctail * A := by
    refine (htail ε F w g hw).trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA ε.property.2) hCtail.le
  have hint := hw.1.2.1.integrable_sq
  calc
    _ ≤ ∫ x, w x ^ 2 ∂gibbs U.U ε :=
      integral_mono_measure Measure.restrict_le_self (.of_forall fun x => sq_nonneg (w x)) hint
    _ = A + ∫ x in Sᶜ, w x ^ 2 ∂gibbs U.U ε :=
      (integral_add_compl isClosed_closedBall.measurableSet hint).symm
    _ ≤ A + (2 * E + Ctail * A) := add_le_add le_rfl htail'
    _ = (1 + Ctail) * A + 2 * E := by ring
    _ ≤ (1 + Ctail) * (Cball * L * E) + 2 * (L * E) :=
      add_le_add (mul_le_mul_of_nonneg_left hball' (by positivity))
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE hL) (by norm_num))
    _ = ((1 + Ctail) * Cball + 2) * L * E := by ring
    _ = _ := by simp only [L, E, mul_assoc]

/-- Gibbs Dirichlet coercivity with a prescribed height increment, zero loss at the union
of all minimum balls, and a finite height loss for any minimum-ball target.
The coercivity constant is chosen before the noise and the Sobolev pair. -/
theorem gibbs_dirichlet_coercivity {d : ℕ} (U : MorsePotential d) :
    (∀ (F : Set (EuclideanSpace ℝ (Fin d))) (J : ℝ),
      (∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ),
        (∀ m, 0 < r m) ∧
        (Pairwise fun m n : ↥M =>
          Disjoint (Metric.ball m.val (r m)) (Metric.ball n.val (r n))) ∧
        F = closedBallUnion Subtype.val r univ) →
      0 ≤ J → HasHeightIncrement U.U F J →
      ∀ (η : ℝ), 0 < η → ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
        (w : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
        MemWeightedH1ZeroOn U.U ε F w g →
        (∫ x, (w x)^2 ∂exteriorGibbs U.U ε F) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * gibbsEnergy U.U ε g g) ∧
    (∀ (L : CommonHeight U) (A : MinimumBalls L),
      let F := A.allBalls;
      let J : ℝ := 0;
      ∀ (η : ℝ), 0 < η → ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
        (w : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
        MemWeightedH1ZeroOn U.U ε F w g →
        (∫ x, (w x)^2 ∂exteriorGibbs U.U ε F) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * gibbsEnergy U.U ε g g) ∧
    ∀ (B : Set (EuclideanSpace ℝ (Fin d))), IsMinimumBallTarget U B →
      ∃ J : ℝ, 0 ≤ J ∧
        (let F := B;
         ∀ (η : ℝ), 0 < η → ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
           (w : (EuclideanSpace ℝ (Fin d)) → ℝ)
           (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
           MemWeightedH1ZeroOn U.U ε F w g →
           (∫ x, (w x)^2 ∂exteriorGibbs U.U ε F) ≤
             C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * gibbsEnergy U.U ε g g) := by
  obtain ⟨K, hK, hconf⟩ := U.confinement
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hconfR (x : EuclideanSpace ℝ (Fin d)) (hx : R < ‖x‖) :
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2 :=
    hconf x fun hxK => (not_lt_of_ge (mem_closedBall_zero_iff.mp (hr hxK)))
      ((le_max_left r 0).trans_lt hx)
  have hpathBound (F : Set (EuclideanSpace ℝ (Fin d))) (J : ℝ) (hJ : 0 ≤ J)
      (hpath : HasHeightIncrement U.U F J) (η : ℝ) (hη : 0 < η) :=
    exterior_energy_bound_of_compact U F R hR hconfR (J + η) (add_nonneg hJ hη.le)
      (compact_energy_bound U F J hJ hpath 0 (R + 1) η hη)
  refine ⟨fun F J _ hJ hpath => hpathBound F J hJ hpath, ?_, ?_⟩
  · intro L A
    have hmin (m : EuclideanSpace ℝ (Fin d)) (hm : IsLocalMin U.U m) :
        m ∈ interior A.allBalls := by
      have hm' : m ∈ (A.minima : Set (EuclideanSpace ℝ (Fin d))) :=
        (Geometry.local_minima_eq_finset A).1 ▸ (show m ∈ {x | IsLocalMin U.U x} from hm)
      let i : ↥A.minima := ⟨m, hm'⟩
      have hsub : Metric.ball m (A.radius i) ⊆ A.allBalls :=
        fun _ hx => MinimumBalls.mem_allBalls.mpr ⟨i, ball_subset_closedBall hx⟩
      exact (isOpen_ball.subset_interior_iff.mpr hsub) (mem_ball_self (A.radius_pos i))
    exact hpathBound A.allBalls 0 le_rfl (has_height_increment_all_balls U A.allBalls hmin)
  · intro B hB
    have hBint : (interior B).Nonempty := by
      obtain ⟨M, rB, ⟨m, hm⟩, hpos, _, hEq⟩ := hB
      let i : ↥M := ⟨m, hm⟩
      have hsub : Metric.ball m (rB i) ⊆ B := by
        rw [hEq]
        exact fun _ hx => mem_iUnion.mpr ⟨i, ball_subset_closedBall hx⟩
      exact ⟨m, (isOpen_ball.subset_interior_iff.mpr hsub) (mem_ball_self (hpos i).2)⟩
    obtain ⟨J, hJ, _, hcompact⟩ := compact_target_energy_bound U B hBint 0 (R + 1)
    exact ⟨J, hJ, fun η hη =>
      exterior_energy_bound_of_compact U B R hR hconfR (J + η) (add_nonneg hJ hη.le)
        (hcompact η hη)⟩

end EyringKramer.Multiwell.Analytic

end
