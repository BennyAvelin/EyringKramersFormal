/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods

/-!
# Labeled sublevel pieces and comparison trials

The trial uses one exterior lift and one signed interpolation in every saddle box.
-/

@[expose] public noncomputable section

open Set
open scoped BigOperators RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ}

/-- The compact cut at height H, with the open inner boxes removed at all height saddles. -/
def cutSublevel (N : SaddleNeighborhoods A h) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | U.U x ≤ L.H} \ ⋃ z : HeightSaddle L,
    {x | (saddleQuadratics z x).1 < (N.box z).r ∧
      (saddleQuadratics z x).2 < (N.box z).r / 4}

/-- A label fiber on the cut. At a regular height-H point the lower side is read by closure. -/
def labeledPiece (N : SaddleNeighborhoods A h) (v : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  cutSublevel N ∩ closure v

/-- Smooth bumps for the labeled compact pieces, with geometry fixed before the vertex values. -/
structure ClusterBumps (N : SaddleNeighborhoods A h) where
  bump : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ
  smooth : ∀ v, IsCluster L v → ContDiff ℝ (⊤ : ℕ∞) (bump v)
  compact : ∀ v, IsCluster L v → HasCompactSupport (bump v)
  range : ∀ v, IsCluster L v → ∀ x, bump v x ∈ Icc 0 1
  one_near : ∀ v, IsCluster L v → ∀ x ∈ labeledPiece N v, bump v =ᶠ[𝓝 x] fun _ => 1
  disjoint : {v | IsCluster L v}.PairwiseDisjoint (fun v => tsupport (bump v))

/-- The extension of a full vertex vector by zero off the retained graph. -/
def clusterValue (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (v : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hv : v ∈ G.V then c ⟨v, hv⟩ else 0

/-- The exterior lift of a full vertex vector by the fixed bumps. -/
def exteriorLift {N : SaddleNeighborhoods A h} (B : ClusterBumps N)
    (G : ClusterGraph L) (c : ↥G.V → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ v : ↥G.V, c v * B.bump v.val x

/-- A canonical profile expressed in the incidence orientation. -/
def orientProfile (G : ClusterGraph L) (z : HeightSaddle L) (q : ℝ) : ℝ :=
  if (G.orientation z).val = 1 then q else 1 - q

/-- The sign change on a weak gradient under the incidence orientation. -/
def orientGradient (G : ClusterGraph L) (z : HeightSaddle L)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (G.orientation z).val • g

/-- The head-minus-tail difference of a full vertex vector at any saddle. -/
def clusterDifference (G : ClusterGraph L) (c : ↥G.V → ℝ) (z : HeightSaddle L) : ℝ :=
  clusterValue G c (G.head z) - clusterValue G c (G.tail z)

/-- The affine interpolation using a given canonical profile in one saddle box. -/
def localInterpolation (G : ClusterGraph L) (c : ↥G.V → ℝ) (z : HeightSaddle L)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  clusterValue G c (G.tail z) + clusterDifference G c z * orientProfile G z (q x)

open Classical in
/-- Use the local minimizer on an active edge and the common endpoint value otherwise. -/
def boxInterpolation (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (q : ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ) (z : HeightSaddle L)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hz : z ∈ G.E then localInterpolation G c z (q ⟨z, hz⟩) x
  else clusterValue G c (G.tail z)

/-- Patch the exterior lift inside the disjoint saddle boxes. The sum is finite for a
confining Morse potential. -/
def gluedTrial (N : SaddleNeighborhoods A h) (B : ClusterBumps N) (G : ClusterGraph L)
    (c : ↥G.V → ℝ) (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  exteriorLift B G c x + ∑ᶠ z : HeightSaddle L,
    (N.box z).domain.indicator
      (fun y => χ z y * (boxInterpolation G c q z y - exteriorLift B G c y)) x

/-- Extend free-vertex data by zero to the full retained vertex set. -/
def extendGrounded (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (c : {v : ↥G.V // v.val ∉ D} → ℝ) (v : ↥G.V) : ℝ :=
  if hv : v.val ∉ D then c ⟨v, hv⟩ else 0

end EyringKramer.Multiwell.Comparison
