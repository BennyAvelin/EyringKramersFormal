/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.RelayVertices

/-!
# Kron reduction
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The Schur complement on the slow vertices for a matrix with an invertible relay block. -/
def kronReduction {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ)
    (X : Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ)
    (_hR : IsUnit (X.submatrix
      (fun v : ↥(relayVertices G A D h) => v.val)
      (fun v : ↥(relayVertices G A D h) => v.val)).det) :
    Matrix ↥(slowVertices G A D h) ↥(slowVertices G A D h) ℝ :=
  let hh := X.submatrix
    (fun v : ↥(slowVertices G A D h) => v.val)
    (fun v : ↥(slowVertices G A D h) => v.val)
  let hr := X.submatrix
    (fun v : ↥(slowVertices G A D h) => v.val)
    (fun v : ↥(relayVertices G A D h) => v.val)
  let rh := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(slowVertices G A D h) => v.val)
  let rr := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(relayVertices G A D h) => v.val)
  hh - hr * rr⁻¹ * rh

end EyringKramer.Multiwell.Spectral

end
