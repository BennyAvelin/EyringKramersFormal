/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.Variational
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Comparison.TargetSeparation
import EyringKramer.Multiwell.Comparison.ReferenceBounds
import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Geometry.Targets
import EyringKramer.Multiwell.Comparison.ReferenceMeanBounds

/-! # Reference minima and the climb bound -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

/-- Every cluster admits a lowest reference minimum, with the given minimum at the start.
The connecting level bounds the climb and gives a strict margin at non-target vertices. -/
theorem exists_reference_minima {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) :
    ∃ ref : ∀ v : ↥G.V, ClusterMinimum A v.val,
      (∀ v m, U.U (ref v).val.val ≤ U.U (m : ClusterMinimum A v.val).val.val) ∧
      (ref P.u.val).val = P.m ∧ ∀ v,
        referenceClimb v (ref v) ≤ N.s - U.U (ref v).val.val ∧
          (v.val ∉ P.D → referenceClimb v (ref v) < L.H - P.h) := by
  classical
  obtain ⟨_, _, _, hstartFree, hstartMem, hstartHeight, _, _⟩ :=
    Geometry.cluster_start_assumptions P
  have hexists (v : ↥G.V) :
      ∃ ref : ClusterMinimum A v.val,
        (∀ m : ClusterMinimum A v.val, U.U ref.val.val ≤ U.U m.val.val) ∧
          (v = P.u.val → ref.val = P.m) := by
    by_cases hv : v = P.u.val
    · subst v
      refine ⟨⟨P.m, hstartMem⟩, fun m => ?_, fun _ => rfl⟩
      exact hstartHeight.le.trans (cluster_minimum_depth_of_nontarget P P.u.val hstartFree m)
    · obtain ⟨x, hx, hvC⟩ := G.vertex_cluster v.val v.property
      obtain ⟨m, hm, hlocal, hmin⟩ :=
        (Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U)
          L.H x hx).2.2.1
      refine ⟨⟨⟨m, (A.mem_minima m).mpr hlocal⟩, hvC.symm ▸ hm⟩, ?_, ?_⟩
      · intro n
        exact hmin n.val.val (subset_closure (hvC ▸ n.property))
      · exact fun h => (hv h).elim
  choose ref hmin hstart using hexists
  refine ⟨ref, hmin, hstart P.u.val rfl, ?_⟩
  intro v
  have hclimb : referenceClimb v (ref v) ≤ N.s - U.U (ref v).val.val :=
    reference_climb_le_sub_of_minimum_heights N v (ref v) (hmin v)
  refine ⟨hclimb, fun hv => ?_⟩
  calc
    referenceClimb v (ref v) ≤ N.s - U.U (ref v).val.val := hclimb
    _ ≤ N.s - P.h := sub_le_sub_left
      (cluster_minimum_depth_of_nontarget P v hv (ref v)) N.s
    _ < L.H - P.h := sub_lt_sub_right N.below_H P.h

/-- The reference averages of a continuum committor have the prescribed network data. -/
theorem reference_means_mem_Icc_and_terminals {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (hstart : (ref P.u.val).val = P.m) (η : ℝ)
    (Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) q gq) :
    let c := fun v : ↥G.V => referenceMean ((Q v).cube.set) q;
    (∀ v, c v ∈ Icc 0 1) ∧ c P.u.val = 1 ∧ (∀ v, v.val ∈ P.D → c v = 0) := by
  have hdisj := Geometry.starting_ball_disjoint_absorbingSet P
  have hbounds := Analytic.committor_ae_mem_unit_interval U P.m.val (A.radius P.m)
    (A.radius_pos P.m) (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P)
    hdisj ε q gq hq
  refine ⟨fun v => reference_mean_mem_Icc (Q v) q hbounds, ?_, ?_⟩
  · apply reference_mean_eq_of_ae_const (Q P.u.val) q 1
    filter_upwards [hq.isBallCommittorAdmissible.2.1] with x hx hxQ
    apply hx
    rw [← hstart]
    exact (Q P.u.val).inside_ball (subset_closure hxQ)
  · intro v hv
    apply reference_mean_eq_of_ae_const (Q v) q 0
    filter_upwards [hq.isBallCommittorAdmissible.2.2] with x hx hxQ
    apply hx
    rw [absorbingSet_eq_closedBallUnion]
    exact mem_closedBallUnion.mpr
      ⟨(ref v).val, ⟨v.val, hv, (ref v).property⟩,
        (Q v).inside_ball (subset_closure hxQ)⟩

end EyringKramer.Multiwell.Comparison

end
