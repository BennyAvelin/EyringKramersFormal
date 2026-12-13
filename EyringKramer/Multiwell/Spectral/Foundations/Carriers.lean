/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.RelayVertices
public import EyringKramer.Multiwell.Foundations.Gibbs

/-! # Spectral carriers

The free vertices split into slow and relay vertices, each carrying a Euclidean coordinate
space. The scalar and vector L² spaces use the unnormalized Gibbs measure with density
`exp (-U(x) / ε)` with respect to Lebesgue measure.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Spectral

/-- The ambient Euclidean space, with its L² norm. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The positive noise parameters at most one. -/
abbrev Noise := Ioc (0 : ℝ) 1

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- A retained vertex outside the grounded set. -/
abbrev FreeVertex (G : ClusterGraph L) (D : Finset (Set (Point d))) :=
  {v : ↥G.V // v.val ∉ D}

/-- A free vertex containing a minimum at height `h`. -/
abbrev SlowVertex (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) := ↥(slowVertices G A D h)

/-- A free vertex outside the slow set. The relay set may be empty. -/
abbrev RelayVertex (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) := ↥(relayVertices G A D h)

/-- Euclidean free-vertex data. -/
abbrev FreeVector (G : ClusterGraph L) (D : Finset (Set (Point d))) :=
  EuclideanSpace ℝ (FreeVertex G D)

/-- Euclidean slow-vertex data. -/
abbrev SlowVector (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) := EuclideanSpace ℝ (SlowVertex G A D h)

/-- Euclidean relay-vertex data. -/
abbrev RelayVector (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) := EuclideanSpace ℝ (RelayVertex G A D h)

/-- Real square matrices indexed by the free vertices. -/
abbrev FreeMatrix (G : ClusterGraph L) (D : Finset (Set (Point d))) :=
  Matrix (FreeVertex G D) (FreeVertex G D) ℝ

/-- Real-valued L² classes for the Gibbs measure. -/
abbrev ScalarL2 (U : MorsePotential d) (ε : Noise) :=
  Lp ℝ 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε)))

/-- Euclidean-vector-valued L² classes for the Gibbs measure. -/
abbrev VectorL2 (U : MorsePotential d) (ε : Noise) :=
  Lp (Point d) 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε)))

/-- The Gibbs measure is Lebesgue measure weighted by the exponential of `-U.U / ε`. -/
theorem gibbs_eq_withDensity_exp (U : MorsePotential d) (ε : Noise) :
    EyringKramer.Multiwell.gibbs U.U ε =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))) := rfl

end EyringKramer.Multiwell.Spectral

end
