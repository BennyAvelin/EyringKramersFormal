/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.MinimumMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
import EyringKramer.Multiwell.Hierarchy.Geometry.MinimumFlow
import EyringKramer.Multiwell.Spectral.Foundations.MinmaxBridge
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Interval.Set.Infinite

/-! # A regular auxiliary level above the original minimum balls -/

public section

open Set

namespace EyringKramer.Multiwell.Hierarchy

/-- The original minimum balls lie strictly below one regular auxiliary level. -/
theorem exists_regular_level_above_minimum_balls {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    ∃ t : ℝ, (∀ x, U.U x = t → fderiv ℝ U.U x ≠ 0) ∧
      ∀ m : Minimum U, Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < t} := by
  classical
  let K := ⋃ m : Minimum U, Metric.closedBall m.val (A.radius m)
  have hK : IsCompact K := isCompact_iUnion fun m => isCompact_closedBall _ _
  obtain ⟨b, hb⟩ := hK.bddAbove_image U.smooth.continuous.continuousOn
  have hfinite := (Geometry.finite_critical_sublevel U (b + 1)).image U.U
  obtain ⟨t, ht, havoid⟩ :=
    (Set.Ioo_infinite (lt_add_one b)).exists_notMem_finite hfinite
  refine ⟨t, ?_, ?_⟩
  · intro x hx hcrit
    exact havoid ⟨x, ⟨hcrit, hx ▸ ht.2.le⟩, hx⟩
  · intro m x hx
    exact lt_of_le_of_lt (hb ⟨x, mem_iUnion.mpr ⟨m, hx⟩, rfl⟩) ht.1

open Filter Topology in
/-- At a regular level there is a minimum-ball family with the same minima and radii. Each ball
lies in the strict sublevel component of its center. -/
theorem exists_minimum_balls_same_radii {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    ∃ (L : CommonHeight U) (A' : MinimumBalls L) (h : A'.minima = minima U),
      (∀ x, U.U x = L.H → fderiv ℝ U.U x ≠ 0) ∧
      (∀ m : Minimum U, Metric.closedBall m.val (A.radius m) ⊆
        connectedComponentIn {x | U.U x < L.H} m.val) ∧
      ∀ m : Minimum U, A'.radius ⟨m.val, h.symm ▸ m.property⟩ = A.radius m := by
  obtain ⟨t, hregular, hball⟩ := exists_regular_level_above_minimum_balls A
  let L : CommonHeight U :=
    { H := t
      index_one := fun x hcrit hx => (hregular x hx hcrit).elim }
  have hmem (x : Spectral.Point d) : x ∈ minima U ↔ IsLocalMin U.U x := by
    simp only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hcenter (m : Minimum U) : m.val ∈ Metric.closedBall m.val (A.radius m) :=
    Metric.mem_closedBall_self (A.radius_pos m).le
  have hcomponent (m : Minimum U) : Metric.closedBall m.val (A.radius m) ⊆
      connectedComponentIn {x | U.U x < L.H} m.val :=
    Metric.isPreconnected_closedBall.subset_connectedComponentIn (hcenter m) (hball m)
  have hflow (m : Minimum U) (x : Spectral.Point d)
      (hx : x ∈ Metric.closedBall m.val (A.radius m)) :
      (∀ s ≥ (0 : ℝ), TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ s x ∈
        Metric.closedBall m.val (A.radius m)) ∧
      Tendsto (fun s => TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ s x)
        atTop (𝓝 m.val) := by
    obtain ⟨c, hc, hessianBound⟩ := A.convex m
    exact negative_gradient_traps_and_attracts U.U U.smooth m.val
      ((hmem m.val).mp m.property) (A.radius m) c (A.radius_pos m) hc hessianBound x hx
  let A' : MinimumBalls L :=
    { minima := minima U
      mem_minima := hmem
      radius := A.radius
      radius_pos := A.radius_pos
      disjoint := A.disjoint
      below := fun m _ => hcomponent m
      above := fun m hm => ((hball m (hcenter m)).not_gt hm).elim
      invariant := fun m x hx => (hflow m x hx).1
      attracts := fun m x hx => (hflow m x hx).2 }
  exact ⟨L, A', rfl, hregular, hcomponent, fun m => rfl⟩

/-- Transporting a minimum index preserves the leading Gibbs mass factor. -/
theorem minimum_mass_leading_at_original_minimum {d : ℕ} {U : MorsePotential d}
    (L : CommonHeight U) (A' : MinimumBalls L) (h : A'.minima = minima U) (m : Minimum U) :
    minimumMassLeading A' ⟨m.val, h.symm ▸ m.property⟩ =
      (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det := by
  rfl

/-- Singleton labels select the original pinned balls and preserve every min–max value. -/
theorem minmax_value_eq_of_same_minimum_balls {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (L : CommonHeight U) (A' : MinimumBalls L)
    (h : A'.minima = minima U)
    (hr : ∀ m : Minimum U, A'.radius ⟨m.val, h.symm ▸ m.property⟩ = A.radius m) :
    ∀ (D : Pins U) (ε : Spectral.Noise) (k : ℕ+),
      minmaxValue A D ε k =
        Spectral.minmaxValue A' (D.image fun m => ({m.val} : Set (Spectral.Point d))) ε k := by
  intro D ε k
  have htarget : Spectral.targetSet A' (D.image fun m => ({m.val} : Set (Spectral.Point d))) =
      pinnedBalls A D := by
    ext x
    rw [Spectral.targetSet_eq_closedBallUnion, mem_closedBallUnion, mem_pinnedBalls]
    simp only [Set.mem_ofPred_eq, Finset.exists_mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, ⟨n, hn, hmn⟩, hx⟩
      have hm : m = (⟨n.val, h.symm ▸ n.property⟩ : ↥A'.minima) := Subtype.ext hmn
      exact ⟨n, hn, by rwa [hm, hr n] at hx⟩
    · rintro ⟨m, hm, hx⟩
      refine ⟨⟨m.val, h.symm ▸ m.property⟩, ⟨m, hm, rfl⟩, ?_⟩
      rwa [hr m]
  rw [Spectral.minmaxValue_eq_rayleighValue, htarget, pinnedBalls_eq_iUnion]
  rfl

end EyringKramer.Multiwell.Hierarchy

end
