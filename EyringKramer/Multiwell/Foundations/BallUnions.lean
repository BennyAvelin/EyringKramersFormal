/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet

/-!
# Unions of minimum balls

One indexed ball union handles all minimum balls, the balls of a cluster and the
absorbing set. The last is identified with `absorbingSet`.
-/

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell

/-- The union of the closed balls at the selected indices. -/
def closedBallUnion {α ι : Type*} [PseudoMetricSpace α] (c : ι → α) (r : ι → ℝ)
    (s : Set ι) : Set α :=
  ⋃ i, ⋃ _ : i ∈ s, Metric.closedBall (c i) (r i)

theorem mem_closedBallUnion {α ι : Type*} [PseudoMetricSpace α] {c : ι → α} {r : ι → ℝ}
    {s : Set ι} {x : α} :
    x ∈ closedBallUnion c r s ↔ ∃ i ∈ s, x ∈ Metric.closedBall (c i) (r i) := by
  simp only [closedBallUnion, mem_iUnion, exists_prop]

/-- A union of finitely many closed balls in a proper metric space is compact. -/
theorem isCompact_closedBallUnion {α ι : Type*} [PseudoMetricSpace α] [ProperSpace α]
    [Finite ι] (c : ι → α) (r : ι → ℝ) (s : Set ι) : IsCompact (closedBallUnion c r s) :=
  isCompact_iUnion fun i => isCompact_iUnion fun _ => isCompact_closedBall (c i) (r i)

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The fixed closed ball about one supplied local minimum. -/
def MinimumBalls.ball (A : MinimumBalls L) (m : ↥A.minima) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall m.val (A.radius m)

/-- The union of the balls about all local minima. -/
def MinimumBalls.allBalls (A : MinimumBalls L) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedBallUnion Subtype.val A.radius univ

/-- The union of the minimum balls indexed by centers in `v`. -/
def MinimumBalls.clusterBalls (A : MinimumBalls L) (v : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closedBallUnion Subtype.val A.radius {m | m.val ∈ v}

theorem MinimumBalls.mem_allBalls {A : MinimumBalls L} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ A.allBalls ↔ ∃ m : ↥A.minima, x ∈ A.ball m := by
  simp only [allBalls, mem_closedBallUnion, mem_univ, true_and, ball]

theorem MinimumBalls.mem_clusterBalls {A : MinimumBalls L} {v : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ A.clusterBalls v ↔ ∃ m : ↥A.minima, m.val ∈ v ∧ x ∈ A.ball m :=
  mem_closedBallUnion

theorem MinimumBalls.isCompact_allBalls (A : MinimumBalls L) : IsCompact A.allBalls :=
  isCompact_closedBallUnion Subtype.val A.radius univ

theorem MinimumBalls.isClosed_allBalls (A : MinimumBalls L) : IsClosed A.allBalls :=
  A.isCompact_allBalls.isClosed

theorem MinimumBalls.measurableSet_allBalls (A : MinimumBalls L) : MeasurableSet A.allBalls :=
  A.isClosed_allBalls.measurableSet

theorem MinimumBalls.isCompact_clusterBalls (A : MinimumBalls L)
    (v : Set (EuclideanSpace ℝ (Fin d))) : IsCompact (A.clusterBalls v) :=
  isCompact_closedBallUnion Subtype.val A.radius _

theorem MinimumBalls.isClosed_clusterBalls (A : MinimumBalls L)
    (v : Set (EuclideanSpace ℝ (Fin d))) : IsClosed (A.clusterBalls v) :=
  (A.isCompact_clusterBalls v).isClosed

theorem MinimumBalls.measurableSet_clusterBalls (A : MinimumBalls L)
    (v : Set (EuclideanSpace ℝ (Fin d))) : MeasurableSet (A.clusterBalls v) :=
  (A.isClosed_clusterBalls v).measurableSet

/-- The absorbing set is the union of the supplied balls with centers in target clusters. -/
theorem absorbingSet_eq_closedBallUnion {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) :
    absorbingSet P = closedBallUnion Subtype.val A.radius {m | ∃ v ∈ P.D, m.val ∈ v} :=
  rfl

theorem isCompact_absorbingSet {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) : IsCompact (absorbingSet P) := by
  rw [absorbingSet_eq_closedBallUnion]
  exact isCompact_closedBallUnion Subtype.val A.radius _

theorem isClosed_absorbingSet {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) : IsClosed (absorbingSet P) :=
  (isCompact_absorbingSet P).isClosed

end EyringKramer.Multiwell

end
