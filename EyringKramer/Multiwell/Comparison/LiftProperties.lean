/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Foundations.BallUnions

/-! # Properties of exterior lifts for an arbitrary cluster bump family

Extracted from `Comparison.Labels` so the bump construction and its consumers share the
same smoothness, support, range, and prescribed-value proofs.
-/

public noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
  {A : MinimumBalls L} {h : ℝ}

/-- The finite exterior lift is smooth for any supplied cluster bump family. -/
theorem exteriorLift_contDiff {N : SaddleNeighborhoods A h} (B : ClusterBumps N)
    (G : ClusterGraph L) (c : ↥G.V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (exteriorLift B G c) := by
  apply ContDiff.sum
  intro v _
  exact contDiff_const.mul (B.smooth v.val (G.vertex_cluster _ v.property))

/-- The finite exterior lift has compact support for any supplied cluster bump family. -/
theorem exteriorLift_hasCompactSupport {N : SaddleNeighborhoods A h} (B : ClusterBumps N)
    (G : ClusterGraph L) (c : ↥G.V → ℝ) : HasCompactSupport (exteriorLift B G c) := by
  classical
  change HasCompactSupport (fun x => ∑ v : ↥G.V, c v * B.bump v.val x)
  simpa only [Finset.sum_fn, Pi.mul_apply] using
    HasCompactSupport.finset_sum (s := Finset.univ) (fun (v : ↥G.V) _ =>
      (B.compact v.val (G.vertex_cluster _ v.property)).mul_left (f := fun _ => c v))

/-- Disjoint cluster bumps preserve the unit range of the vertex values. -/
theorem exteriorLift_mem_Icc {N : SaddleNeighborhoods A h} (B : ClusterBumps N)
    (G : ClusterGraph L) (c : ↥G.V → ℝ) (hc : ∀ v, c v ∈ Icc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) : exteriorLift B G c x ∈ Icc 0 1 := by
  classical
  by_cases hx : ∃ v : ↥G.V, B.bump v.val x ≠ 0
  · obtain ⟨v, hv⟩ := hx
    have heq : exteriorLift B G c x = c v * B.bump v.val x := by
      apply Finset.sum_eq_single v
      · intro w _ hw
        have hz : B.bump w.val x = 0 := by
          by_contra hz
          exact Set.disjoint_left.mp
            (B.disjoint (G.vertex_cluster _ w.property) (G.vertex_cluster _ v.property)
              (fun heq => hw (Subtype.ext heq))) (subset_closure hz) (subset_closure hv)
        rw [hz, mul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    rw [heq]
    have hb := B.range v.val (G.vertex_cluster _ v.property) x
    exact ⟨mul_nonneg (hc v).1 hb.1,
      (mul_le_mul_of_nonneg_right (hc v).2 hb.1).trans (by simpa using hb.2)⟩
  · have hz : exteriorLift B G c x = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [not_not.mp (not_exists.mp hx v), mul_zero]
    rw [hz]
    exact ⟨le_rfl, zero_le_one⟩

/-- Minimum balls belong to their cluster label fiber. -/
theorem clusterBalls_subset_labeledPiece {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v) :
    A.clusterBalls v ⊆ labeledPiece N v := by
  intro x hx
  obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hx
  have hsub : v ⊆ {y | U.U y < L.H} := by
    obtain ⟨q, _, rfl⟩ := hv
    exact connectedComponentIn_subset _ _
  have heq : connectedComponentIn {y | U.U y < L.H} m.val = v := by
    obtain ⟨q, _, rfl⟩ := hv
    exact (connectedComponentIn_eq hm).symm
  have hxv : x ∈ v := heq ▸ A.below m (hsub hm) hxm
  refine ⟨⟨(show U.U x < L.H from hsub hxv).le, ?_⟩, subset_closure hxv⟩
  intro hxbox
  obtain ⟨z, hz⟩ := mem_iUnion.mp hxbox
  have hr := (N.box z).radius_pos
  have hxdom : x ∈ (N.box z).domain := by
    exact ⟨lt_trans hz.1 (by linarith), lt_trans hz.2 (by linarith)⟩
  exact Set.disjoint_left.mp (N.avoids_balls z m) (subset_closure hxdom) hxm

/-- The exterior lift is locally its assigned cluster value near a label fiber. -/
theorem exteriorLift_eq_near_label {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ} {N : SaddleNeighborhoods A h}
    (B : ClusterBumps N) (G : ClusterGraph L) (c : ↥G.V → ℝ)
    {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ labeledPiece N v) :
    exteriorLift B G c =ᶠ[𝓝 x] fun _ => clusterValue G c v := by
  classical
  filter_upwards [B.one_near v hv x hx] with y hy
  have hother (w : ↥G.V) (hw : w.val ≠ v) : B.bump w.val y = 0 := by
    by_contra hwzero
    apply Set.disjoint_left.mp (B.disjoint (G.vertex_cluster _ w.property) hv hw)
      (subset_closure hwzero)
    apply subset_closure
    change B.bump v y ≠ 0
    rw [hy]
    exact one_ne_zero
  by_cases hvG : v ∈ G.V
  · rw [clusterValue, dite_eq_left hvG]
    unfold exteriorLift
    rw [Finset.sum_eq_single (⟨v, hvG⟩ : ↥G.V)]
    · rw [hy, mul_one]
    · intro w _ hw
      rw [hother w (fun heq => hw (Subtype.ext heq)), mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · rw [clusterValue, dite_eq_right hvG]
    apply Finset.sum_eq_zero
    intro w _
    rw [hother w (fun heq => hvG (heq ▸ w.property)), mul_zero]

end EyringKramer.Multiwell.Comparison
