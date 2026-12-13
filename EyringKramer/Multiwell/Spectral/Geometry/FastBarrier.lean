/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Multiwell.Comparison.ReferenceBounds
import EyringKramer.Multiwell.Geometry.ConnectingLevels
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.Compact

/-! # Reference heights and bounds for the fast barrier -/

public section

open Set

namespace EyringKramer.Multiwell.Spectral

/-- In a slow cluster the lowest reference has height `h`, and its internal climb
is nonnegative and bounded by the fast barrier. -/
theorem slow_reference_height_and_climb {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (h : ℝ) (N : SaddleNeighborhoods A h)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D h) :
    ∀ v : SlowVertex G A D h, U.U (ref v.val.val).val.val = h ∧
      (∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val.val.val,
        EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val m (ref v.val.val) < N.s) ∧
      0 ≤ EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val) ∧
      EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val) ≤
        fastBarrier G A D hD hne h ref href := by
  classical
  intro v
  let w := v.val.val
  let r := ref w
  have hw := G.vertex_cluster w.val w.property
  have hslow : ∃ m : ↥A.minima, m.val ∈ w.val ∧ U.U m.val = h := by
    simpa only [slowVertices, Finset.mem_filter, Finset.mem_univ, true_and] using v.property
  have houtside : ∀ a ∈ D, r.val.val ∉ a := by
    intro a ha hra
    obtain ⟨x, _, hwC⟩ := hw
    obtain ⟨y, _, haC⟩ := G.vertex_cluster a (hD ha)
    have hwa : w.val = a :=
      (hwC.trans (connectedComponentIn_eq (hwC ▸ r.property))).trans
        (haC.trans (connectedComponentIn_eq (haC ▸ hra))).symm
    exact v.val.property (hwa.symm ▸ ha)
  have hheight : U.U r.val.val = h := by
    obtain ⟨m, hm, hmh⟩ := hslow
    exact le_antisymm ((href w ⟨m, hm⟩).trans_eq hmh) (h₁ r.val houtside).1
  have hpaths (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A w.val) :
      U.U m.val.val ≤ EyringKramer.Multiwell.Comparison.referencePathHeight w m r ∧
        EyringKramer.Multiwell.Comparison.referencePathHeight w m r < N.s := by
    obtain ⟨p, hp⟩ := (Geometry.connecting_level_of_neighborhoods N w.val hw).2
      m.val m.property r.val r.property
    let height (q : Path m.val.val r.val.val) := sSup (U.U '' range q)
    let paths : Set (Path m.val.val r.val.val) := {q | MapsTo q univ w.val}
    have hpheight : height p ∈ height '' paths :=
      mem_image_of_mem height (mapsTo_univ_iff_range_subset.mpr (hp.trans inter_subset_left))
    have hbelow : U.U m.val.val ∈ lowerBounds (height '' paths) := by
      rintro _ ⟨q, _, rfl⟩
      exact le_csSup ((isCompact_range q.continuous).image U.smooth.continuous).bddAbove
        (mem_image_of_mem U.U q.source_mem_range)
    have hp_lt : height p < N.s :=
      ((isCompact_range p.continuous).sSup_lt_iff_of_continuous
        (range_nonempty p) U.smooth.continuous.continuousOn N.s).mpr fun _ hx => (hp hx).2
    exact ⟨le_csInf ⟨_, hpheight⟩ hbelow, (csInf_le ⟨_, hbelow⟩ hpheight).trans_lt hp_lt⟩
  refine ⟨hheight, fun m => (hpaths m).2, ?_, ?_⟩
  · have hr_le : EyringKramer.Multiwell.Comparison.referencePathHeight w r r - U.U r.val.val ≤
        EyringKramer.Multiwell.Comparison.referenceClimb w r :=
      le_csSup (finite_range _).bddAbove (mem_range_self r)
    exact (sub_nonneg.mpr (hpaths r).1).trans hr_le
  · let climb (u : SlowVertex G A D h) :=
      EyringKramer.Multiwell.Comparison.referenceClimb u.val.val (ref u.val.val)
    have hbounded : BddAbove ({0} ∪ range climb) :=
      ((finite_singleton 0).union (finite_range climb)).bddAbove
    have hle : climb v ≤ sSup ({0} ∪ range climb) :=
      le_csSup hbounded (Or.inr (mem_range_self v))
    exact hle.trans (le_max_left _ _)

/-- The fast barrier is nonnegative and strictly below the slow barrier `L.H - h`. -/
theorem fastBarrier_nonneg_lt {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (h : ℝ) (N : SaddleNeighborhoods A h)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D h) (h₂ : PathCondition G A D hD hne h) :
    0 ≤ fastBarrier G A D hD hne h ref href ∧
      fastBarrier G A D hD hne h ref href < L.H - h := by
  let slowClimb (v : SlowVertex G A D h) :=
    EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val)
  let targetClimb (m : ↥A.minima) := targetBarrier G A D hD hne m - U.U m.val
  let fastClimbs : Set ℝ := {r | ∃ m ∈ fastMinima G A D h,
    (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧ r = targetClimb m}
  have hslow (v : SlowVertex G A D h) : slowClimb v ≤ N.s - h := by
    have hheight := (slow_reference_height_and_climb G A D hD hne h N ref href h₁ v).1
    exact EyringKramer.Multiwell.Comparison.reference_climb_le_sub_of_minimum_heights
      N v.val.val (ref v.val.val) (fun m => hheight.symm.le.trans (href v.val.val m))
  have hfastFinite : fastClimbs.Finite := (finite_range targetClimb).subset (by
    rintro r ⟨m, _, _, rfl⟩
    exact mem_range_self m)
  have hfinite : ({0} ∪ fastClimbs).Finite := (finite_singleton 0).union hfastFinite
  have hzeroSlow : (0 : ℝ) ∈ {0} ∪ range slowClimb := Or.inl (mem_singleton 0)
  have hzeroFast : (0 : ℝ) ∈ {0} ∪ fastClimbs := Or.inl (mem_singleton 0)
  have hslowSup : sSup ({0} ∪ range slowClimb) ≤ N.s - h := by
    refine csSup_le ⟨0, hzeroSlow⟩ ?_
    rintro r (hr | ⟨v, rfl⟩)
    · rw [mem_singleton_iff.mp hr]
      exact sub_nonneg.mpr N.above_h.le
    · exact hslow v
  have hfastSup : sSup ({0} ∪ fastClimbs) < L.H - h := by
    refine (hfinite.csSup_lt_iff ⟨0, hzeroFast⟩).mpr ?_
    rintro r (hr | ⟨m, hm, _, rfl⟩)
    · rw [mem_singleton_iff.mp hr]
      exact sub_pos.mpr (N.above_h.trans N.below_H)
    · exact h₂ m hm
  exact ⟨(le_csSup hfinite.bddAbove hzeroFast).trans (le_max_right _ _),
    max_lt (hslowSup.trans_lt (sub_lt_sub_right N.below_H h)) hfastSup⟩

end EyringKramer.Multiwell.Spectral

end
