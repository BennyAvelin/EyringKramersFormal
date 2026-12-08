/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.Gibbs

/-!
# Ball unions and Gibbs formulas in the frozen definitions
-/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell

variable {d : ℕ} {U : MorsePotential d}

theorem clusterMass_eq_integral {L : CommonHeight U} (A : MinimumBalls L)
    {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v) (ε : Ioc (0 : ℝ) 1) :
    clusterMass A hv ε = ∫ x in A.clusterBalls v, gibbsDensity U.U ε x :=
  rfl

theorem isMinimumBallTarget_iff {B : Set (EuclideanSpace ℝ (Fin d))} :
    IsMinimumBallTarget U B ↔
      ∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ), M.Nonempty ∧
        (∀ m : ↥M, IsLocalMin U.U m.val ∧ 0 < r m) ∧
        (Pairwise fun m n : ↥M => Disjoint (Metric.closedBall m.val (r m))
          (Metric.closedBall n.val (r n))) ∧ B = closedBallUnion Subtype.val r univ := by
  simp only [IsMinimumBallTarget, closedBallUnion, mem_univ, iUnion_true]

theorem isNetworkMeanHittingTime_iff {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsMinimumBallTarget U B) (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNetworkMeanHittingTime U hB ε T ↔
      let solution := fun (f : EuclideanSpace ℝ (Fin d) → ℝ) =>
        Continuous f ∧ (∀ x ∈ B, f x = 0) ∧ ContDiffOn ℝ 2 f Bᶜ ∧
          (∀ x ∈ Bᶜ, gibbsGenerator U.U ε f x = -1) ∧ ∀ x, 0 ≤ f x
      solution T ∧ ∀ f, solution f → ∀ x, T x ≤ f x :=
  Iff.rfl

end EyringKramer.Multiwell

end
