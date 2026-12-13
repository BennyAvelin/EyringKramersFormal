/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import EyringKramer.Multiwell.Comparison.ReferenceCubes
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels

/-! # Reference minima for the spectral estimates -/

public section

open Set

namespace EyringKramer.Multiwell.Spectral.Interfaces

/-- Choose a lowest local minimum in each vertex cluster. -/
theorem exists_lowest_references {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) :
    ∃ ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
      ∀ v m, U.U (ref v).val.val ≤
        U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val := by
  have hexists (v : ↥G.V) :
      ∃ ref : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
        ∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
          U.U ref.val.val ≤ U.U m.val.val := by
    obtain ⟨x, hx, hv⟩ := G.vertex_cluster v.val v.property
    obtain ⟨m, hm, hlocal, hmin⟩ := ((sublevel_components U L.H).1 x hx).2.2.2
    exact ⟨⟨⟨m, (A.mem_minima m).mpr hlocal⟩, hv.symm ▸ hm⟩,
      fun n => hmin n.val.val (hv ▸ n.property)⟩
  choose ref hmin using hexists
  exact ⟨ref, hmin⟩

/-- Choose cubes centered at the supplied lowest reference minima. -/
theorem reference_cubes_for_given_family {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (η : ℝ) (hη : 0 < η) :
    Nonempty (∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val η) := by
  exact ⟨fun v =>
    (EyringKramer.Multiwell.Comparison.exists_reference_cube (ref v).val η hη).some⟩

/-- The internal climb maximizes, over minima in a cluster, the least rise along paths to
its reference minimum. These maxima are attained, and the fast barrier combines the
slow-cluster climbs with the target climbs. -/
theorem referenceClimb_eq_sSup_path_climbs {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (h : ℝ)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val) :
    (∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.referenceClimb v (ref v) =
      sSup (Set.range fun m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val =>
        sInf ((fun γ : Path m.val.val (ref v).val.val => sSup (U.U '' Set.range γ)) ''
          {γ | MapsTo γ univ v.val}) - U.U m.val.val)) ∧
    fastBarrier G A D hD hne h ref href =
      max (sSup ({0} ∪ Set.range fun v : ↥(slowVertices G A D h) =>
        EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val)))
        (sSup ({0} ∪ {r : ℝ | ∃ m ∈ fastMinima G A D h,
          (∀ v : ↥(slowVertices G A D h), m.val ∉ v.val.val.val) ∧
            r = targetBarrier G A D hD hne m - U.U m.val})) ∧
    ∀ v : ↥G.V,
      (∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
        EyringKramer.Multiwell.Comparison.referencePathHeight v m (ref v) - U.U m.val.val ≤
          EyringKramer.Multiwell.Comparison.referenceClimb v (ref v)) ∧
      ∃ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
        EyringKramer.Multiwell.Comparison.referencePathHeight v m (ref v) - U.U m.val.val =
          EyringKramer.Multiwell.Comparison.referenceClimb v (ref v) := by
  refine ⟨fun _ => rfl, rfl, fun v => ?_⟩
  let climb (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val) : ℝ :=
    EyringKramer.Multiwell.Comparison.referencePathHeight v m (ref v) - U.U m.val.val
  have hfinite : (Set.range climb).Finite := Set.finite_range climb
  have hnonempty : (Set.range climb).Nonempty := ⟨climb (ref v), ref v, rfl⟩
  constructor
  · intro m
    exact le_csSup hfinite.bddAbove (Set.mem_range_self m)
  · exact hnonempty.csSup_mem hfinite

end EyringKramer.Multiwell.Spectral.Interfaces

end
