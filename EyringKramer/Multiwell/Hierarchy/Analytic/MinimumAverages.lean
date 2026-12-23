/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Analytic.PinnedEnergySpace
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Analytic.LowCubeChains

/-! # Averages on shrinking minimum cubes

The volume means on these cubes define a linear map on the Gibbs form domain
at sufficiently small noise, with zero coordinates at pinned minima. -/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point)

-- Make the noise carrier available to clients stating the cube bound in this namespace.
export Spectral (Noise)

/-- The shrinking cube about a minimum, with half-side length L √ε. -/
def minimumCube {d : ℕ} {U : MorsePotential d} (m : Minimum U) (L : ℝ)
    (hL : 0 < L) (ε : Noise) : Poisson.Cube d :=
  ⟨m.val, L * Real.sqrt (ε : ℝ), mul_pos hL (Real.sqrt_pos.2 ε.property.1)⟩

/-- The volume average of the given function on the shrinking cube centered at `m`. -/
def minimumAverages {d : ℕ} {U : MorsePotential d} (L : ℝ) (hL : 0 < L) (ε : Noise)
    (f : Point d → ℝ) (m : Minimum U) : ℝ :=
  Multiwell.Comparison.referenceMean (minimumCube m L hL ε).set f

/-- One noise window puts every closed shrinking cube inside its original open ball. -/
theorem minimum_cubes_fit {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (L : ℝ) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ m : Minimum U,
      closure (minimumCube m L hL ε).set ⊆ Metric.ball m.val (A.radius m) := by
  classical
  let s : Finset ℝ := insert 1 (Finset.univ.image A.radius)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r : ℝ := s.inf' hs id
  have hr : 0 < r := by
    apply (Finset.lt_inf'_iff hs).2
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact zero_lt_one
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha
      exact A.radius_pos m
  have hrm (m : Minimum U) : r ≤ A.radius m :=
    Finset.inf'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩))
  let c : ℝ := ((d : ℝ) + 1) * L
  have hc : 0 < c := mul_pos (by positivity) hL
  let t : ℝ := r / (2 * c)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) hc)
  refine ⟨min 1 (t ^ 2), lt_min zero_lt_one (sq_pos_of_pos ht), min_le_left _ _, ?_⟩
  intro ε hε m
  have hsqrt : Real.sqrt (ε : ℝ) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨ht.le, hε.trans (min_le_right _ _)⟩
  have hrad : ((d : ℝ) + 1) * (L * Real.sqrt (ε : ℝ)) < A.radius m := by
    calc
      _ = c * Real.sqrt (ε : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ c * t := mul_le_mul_of_nonneg_left hsqrt hc.le
      _ = r / 2 := by dsimp only [t]; field_simp
      _ < r := half_lt_self hr
      _ ≤ A.radius m := hrm m
  apply (closure_minimal (Poisson.cube_subset_closedBall (minimumCube m L hL ε))
    Metric.isClosed_closedBall).trans
  intro x hx
  exact (Metric.mem_closedBall.mp hx).trans_lt hrad

/-- The volume averages are linear on the Gibbs form domain and vanish at pinned minima. -/
theorem exists_minimum_average_linearMap {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (L : ℝ) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      ∃ T : pinnedFormDomain U ε ∅ →ₗ[ℝ] (Minimum U → ℝ),
        (∀ f, T f = minimumAverages (U := U) L hL ε f.val) ∧
        ∀ (D : Pins U) (f : pinnedFormDomain U ε ∅),
          f.val ∈ pinnedFormDomain U ε (pinnedBalls A D) → ∀ m ∈ D, T f m = 0 := by
  obtain ⟨δ, hδ, hδ₁, hfit⟩ := minimum_cubes_fit A L hL
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro ε hε
  have hsub (m : Minimum U) :
      (minimumCube m L hL ε).set ⊆ Metric.closedBall m.val (A.radius m) :=
    subset_closure.trans ((hfit ε hε m).trans Metric.ball_subset_closedBall)
  obtain ⟨hae, hrep, _⟩ := weighted_ae_and_pinned_representatives U ε ∅
  obtain ⟨G, ⟨hG, _⟩, _⟩ := pinnedFormDomain_gradient U ε ∅
  have hint (f : pinnedFormDomain U ε ∅) (m : Minimum U) :
      IntegrableOn f.val (minimumCube m L hL ε).set volume := by
    have hpair := (hrep f.val (G f)).mp ((hG f (G f)).mpr rfl)
    have hloc := (weightedPair_volumeLocalH1 U ε f.val (G f) hpair.1).2
    have hK := isCompact_closedBall m.val (A.radius m)
    have h₂ := (hloc.2 _ hK (subset_univ _)).1
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall m.val (A.radius m))) :=
      isFiniteMeasure_restrict.mpr hK.measure_ne_top
    exact IntegrableOn.mono_set (h₂.integrable (by norm_num)) (hsub m)
  let T : pinnedFormDomain U ε ∅ →ₗ[ℝ] (Minimum U → ℝ) :=
    { toFun := fun f => minimumAverages (U := U) L hL ε f.val
      map_add' := by
        intro f g
        funext m
        have hfg : ⇑(f.val + g.val) =ᵐ[volume] ⇑f.val + ⇑g.val :=
          (hae _).mp (Lp.coeFn_add f.val g.val)
        simp only [Submodule.coe_add, Pi.add_apply, minimumAverages,
          Multiwell.Comparison.referenceMean]
        rw [integral_congr_ae (ae_restrict_of_ae hfg), integral_add' (hint f m) (hint g m),
          mul_add]
      map_smul' := by
        intro a f
        funext m
        have haf : ⇑(a • f.val) =ᵐ[volume] a • ⇑f.val :=
          (hae _).mp (Lp.coeFn_smul a f.val)
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
          minimumAverages, Multiwell.Comparison.referenceMean]
        rw [integral_congr_ae (ae_restrict_of_ae haf)]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm a] }
  refine ⟨T, fun _ => rfl, ?_⟩
  intro D f hf m hm
  obtain ⟨g, hg⟩ := hf
  have hz : ∀ᵐ x ∂volume, x ∈ (minimumCube m L hL ε).set → f.val x = 0 :=
    hg.2.mono fun _ hx hxQ => hx (mem_pinnedBalls.mpr ⟨m, hm, hsub m hxQ⟩)
  change minimumAverages (U := U) L hL ε f.val m = 0
  rw [minimumAverages, Multiwell.Comparison.referenceMean,
    setIntegral_eq_zero_of_ae_eq_zero hz, mul_zero]

end EyringKramer.Multiwell.Hierarchy

end
