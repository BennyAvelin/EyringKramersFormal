/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import EyringKramer.Setting.SaddleTaylor
import Mathlib.Data.Set.Card

/-! # Standing assumptions, minimum curvature, and strict sublevel components -/

public section

open Filter
open scoped Laplacian Matrix Topology

namespace EyringKramer.Multiwell.Hierarchy

/-- The standing potential and noise assumptions, with confinement outside a positive radius. -/
theorem standing_potential_and_noise {d : ℕ} (U : MorsePotential d) :
    0 < d ∧ ContDiff ℝ (⊤ : ℕ∞) U.U ∧
      (∀ x, fderiv ℝ U.U x = 0 → (hessianMatrix U.U U.smooth x).det ≠ 0) ∧
      (∃ a > (0 : ℝ), ∃ b₀ R₀ : ℝ, 0 < R₀ ∧
        (∀ x, a * ‖x‖ ^ 2 - b₀ ≤ U.U x) ∧
        ∀ x, R₀ ≤ ‖x‖ → 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) ∧
      ∀ ε : Spectral.Noise, 0 < ε.val ∧ ε.val ≤ 1 := by
  obtain ⟨hd, hsmooth, ⟨a, ha, b₀, hlower⟩, ⟨K, hK, hconf⟩, hmorse⟩ :=
    Geometry.potential_assumptions U
  obtain ⟨R₀, hR₀, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  refine ⟨hd, hsmooth, hmorse, ⟨a, ha, b₀, R₀, hR₀, hlower, ?_⟩, fun ε => ε.property⟩
  intro x hx
  exact hconf x (fun hxK => (not_lt_of_ge hx) (hbound x hxK))

/-- The finite minimum carrier contains a global minimizer of the potential. -/
theorem exists_global_minimum {d : ℕ} (U : MorsePotential d) :
    ∃ m : Minimum U, ∀ x : Spectral.Point d, U.U m.val ≤ U.U x := by
  obtain ⟨_, hsmooth, _, ⟨a, ha, b₀, _, _, hlower, _⟩, _⟩ :=
    standing_potential_and_noise U
  obtain ⟨m, _, hmin⟩ := Spectral.Interfaces.coercive_exists_min U.U hsmooth.continuous
    a b₀ ha hlower Set.univ isClosed_univ Set.univ_nonempty
  have hlocal : IsLocalMin U.U m :=
    (show IsMinOn U.U Set.univ m from hmin).isLocalMin Filter.univ_mem
  have hmem : m ∈ minima U := by
    simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hlocal
  exact ⟨⟨m, hmem⟩, fun x => hmin x (Set.mem_univ x)⟩

/-- At a hierarchy minimum the Hessian is positive definite, with a uniform lower bound
on a sufficiently small closed ball about the minimum. -/
theorem minimum_curvature_and_local_bound {d : ℕ} {U : MorsePotential d} (m : Minimum U) :
    (hessianMatrix U.U U.smooth m.val).PosDef ∧
      ∃ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall m.val r,
        ∀ v : Fin d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix U.U U.smooth x *ᵥ v) := by
  obtain ⟨hd, hsmooth, _⟩ := standing_potential_and_noise U
  have hm : IsLocalMin U.U m.val := by
    simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.val_mem_minima
  have hpos := Geometry.hessian_posDef_of_isLocalMin U m.val hm
  refine ⟨hpos, ?_⟩
  let Q : Spectral.Point d × Spectral.Point d → ℝ := fun (x, w) =>
    WithLp.ofLp w ⬝ᵥ (hessianMatrix U.U U.smooth x *ᵥ WithLp.ofLp w)
  have hQ : Continuous Q := by
    have hD : ContDiff ℝ 1 (fderiv ℝ U.U) := hsmooth.fderiv_right (by norm_num)
    have hD₂ := hD.continuous_fderiv (by norm_num)
    change Continuous (fun p : Spectral.Point d × Spectral.Point d =>
      WithLp.ofLp p.2 ⬝ᵥ (hessianMatrix U.U U.smooth p.1 *ᵥ WithLp.ofLp p.2))
    simp only [← fderiv_fderiv_apply_eq_dotProduct_hessianMatrix]
    exact ((hD₂.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  let S := Metric.sphere (0 : Spectral.Point d) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hSne : S.Nonempty := by
    refine ⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1, ?_⟩
    simp [S, EuclideanSpace.single, PiLp.norm_single]
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hSne
    (hQ.comp (continuous_const.prodMk continuous_id)).continuousOn
  have huNorm : ‖u‖ = 1 := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hu
  have huNe : WithLp.ofLp u ≠ 0 := by
    rw [ne_eq, WithLp.ofLp_eq_zero, ← norm_eq_zero, huNorm]
    exact one_ne_zero
  have hQu : 0 < Q (m.val, u) := by
    simpa only [Q, star_trivial] using hpos.dotProduct_mulVec_pos huNe
  let c := Q (m.val, u) / 2
  have hc : 0 < c := half_pos hQu
  have hnear : {p | c < Q p} ∈ 𝓝 m.val ×ˢ 𝓝ˢ S := by
    apply hS.mem_prod_nhdsSet_of_forall
    intro w hw
    rw [← nhds_prod_eq]
    exact (isOpen_lt continuous_const hQ).mem_nhds
      ((half_lt_self hQu).trans_le (hmin hw))
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hnear
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨c, hc, r, hr, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  let y : Spectral.Point d := WithLp.toLp 2 v
  let a := ‖y‖
  have ha : a ≠ 0 := by
    simpa only [a, ne_eq, norm_eq_zero, y, WithLp.toLp_eq_zero] using hv
  let w := a⁻¹ • y
  have hwNorm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg y), inv_mul_cancel₀ ha]
  have hw : w ∈ S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hwNorm
  have hww : WithLp.ofLp w ⬝ᵥ WithLp.ofLp w = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hwNorm, one_pow]
      using real_inner_self_eq_norm_sq w
  have hbound : c ≤ Q (x, w) :=
    (hVW (Set.mk_mem_prod (hrV hx) (subset_of_mem_nhdsSet hW hw)) : c < Q (x, w)).le
  have hvScale : a • WithLp.ofLp w = v := by
    rw [← WithLp.ofLp_smul, smul_inv_smul₀ ha]
  rw [← hvScale]
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hww, mul_one]
  change c * (a * a) ≤ a * (a * Q (x, w))
  rw [mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (norm_nonneg y))
    (norm_nonneg y)

/-- Every strict sublevel component contains a lowest original minimum, so there are at most
as many components as original minima. -/
theorem strict_sublevel_components {d : ℕ} (U : MorsePotential d) (t : ℝ) :
    let V : Set (Spectral.Point d) := {x | U.U x < t}
    let components := Set.range fun x : V => connectedComponentIn V x.val
    (∀ x ∈ V, let C := connectedComponentIn V x
      IsOpen C ∧ Bornology.IsBounded C ∧
        (∀ y ∈ C, ∀ z ∈ C, EyringKramer.Poisson.PolygonallyJoinedIn C y z) ∧
        ∃ m : Minimum U, m.val ∈ C ∧ ∀ y ∈ C, U.U m.val ≤ U.U y) ∧
      components.Finite ∧ components.ncard ≤ (minima U).card := by
  classical
  dsimp only
  let V : Set (Spectral.Point d) := {x | U.U x < t}
  have hgeometry (x : Spectral.Point d) (hx : x ∈ V) :
      IsOpen (connectedComponentIn V x) ∧ Bornology.IsBounded (connectedComponentIn V x) ∧
        (∀ y ∈ connectedComponentIn V x, ∀ z ∈ connectedComponentIn V x,
          EyringKramer.Poisson.PolygonallyJoinedIn (connectedComponentIn V x) y z) ∧
        ∃ m : Minimum U, m.val ∈ connectedComponentIn V x ∧
          ∀ y ∈ connectedComponentIn V x, U.U m.val ≤ U.U y := by
    obtain ⟨hopen, hbounded, hpaths, m, hm, hlocal, hmin⟩ :=
      (Spectral.Interfaces.sublevel_components U t).1 x hx
    have hmem : m ∈ minima U := by
      simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hlocal
    exact ⟨hopen, hbounded, hpaths, ⟨m, hmem⟩, hm, hmin⟩
  have hcover : (Set.range fun x : V => connectedComponentIn V x.val) ⊆
      connectedComponentIn V '' (minima U : Set (Spectral.Point d)) := by
    rintro C ⟨x, rfl⟩
    obtain ⟨m, hm, _⟩ := (hgeometry x.val x.property).2.2.2
    exact ⟨m.val, m.property, (connectedComponentIn_eq hm).symm⟩
  refine ⟨hgeometry, ?_, ?_⟩
  · exact ((minima U).finite_toSet.image (connectedComponentIn V)).subset hcover
  · calc
      (Set.range fun x : V => connectedComponentIn V x.val).ncard ≤
          (connectedComponentIn V '' (minima U : Set (Spectral.Point d))).ncard :=
        Set.ncard_le_ncard hcover ((minima U).finite_toSet.image (connectedComponentIn V))
      _ ≤ (minima U : Set (Spectral.Point d)).ncard :=
        Set.ncard_image_le (minima U).finite_toSet
      _ = (minima U).card := Set.ncard_coe_finset (minima U)

end EyringKramer.Multiwell.Hierarchy

end
