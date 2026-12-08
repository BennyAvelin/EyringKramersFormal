/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Poisson.Objects

/-!
# Reference means and climbs

A reference is an actual minimum of its cluster. The climb uses the infimum of path heights
inside that cluster.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}

/-- Minimum indices whose centers are in the specified cluster. -/
abbrev ClusterMinimum (A : MinimumBalls L) (v : Set (EuclideanSpace ℝ (Fin d))) :=
  {m : ↥A.minima // m.val ∈ v}

/-- The least path height from one minimum to the reference within its cluster. -/
def referencePathHeight {G : ClusterGraph L} (v : ↥G.V)
    (m ref : ClusterMinimum A v.val) : ℝ :=
  sInf ((fun γ : Path m.val.val ref.val.val => sSup (U.U '' range γ)) ''
    {γ | MapsTo γ univ v.val})

/-- The largest climb to the reference over the minima of its cluster. -/
def referenceClimb {G : ClusterGraph L} (v : ↥G.V) (ref : ClusterMinimum A v.val) : ℝ :=
  sSup (range fun m : ClusterMinimum A v.val =>
    referencePathHeight v m ref - U.U m.val.val)

/-- The unweighted mean used to read a vertex value from the continuum. -/
def referenceMean (Q : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (volume Q).toReal⁻¹ * ∫ x in Q, q x

/-- Cubes about one reference minimum, fixed before the noise and Sobolev data. -/
structure ReferenceCube (ref : ↥A.minima) (η : ℝ) where
  cube : Poisson.Cube d
  center : cube.center = ref.val
  inside_ball : closure cube.set ⊆ A.ball ref
  height : sSup (U.U '' cube.set) < U.U ref.val + η / 8

open Classical in
/-- The height loss on the anchor compact, allowing zero climb above the internal level. -/
def anchorClimb {G : ClusterGraph L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (v : ↥G.V) (ref : ClusterMinimum A v.val) (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if K ⊆ {x | N.s ≤ U.U x} then 0 else referenceClimb v ref

end EyringKramer.Multiwell.Comparison
