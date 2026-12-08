/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Multiwell.Foundations.BallUnions

/-!
# Regions in the Gibbs load decomposition

Use the whole perforated target region, including all its components.
-/

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The target cluster cut at the regular level t. -/
def targetCut (U : MorsePotential d) (v : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  v ∩ {x | U.U x < t}

/-- The target cut after removing the full closed union of its minimum balls. -/
def perforatedTarget (A : MinimumBalls L) (v : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  targetCut U v t \ A.clusterBalls v

/-- The closed remainder after the target cuts and the interiors of free balls are removed. -/
def loadRemainder {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ((⋃ v ∈ P.D, targetCut U v t) ∪
    (⋃ v : {v : ↥G.V // v.val ∉ P.D}, interior (A.clusterBalls v.val.val)))ᶜ

end EyringKramer.Multiwell.Comparison
