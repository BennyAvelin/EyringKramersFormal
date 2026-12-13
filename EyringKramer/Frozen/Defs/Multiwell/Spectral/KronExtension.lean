/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronReduction

/-!
# Kron extension
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

open Classical in
/-- Extend a slow vector `φ` to the free vertices using `-Xᵣᵣ⁻¹ Xᵣₕ φ` on the relay
vertices, where `Xᵣᵣ` is the invertible relay block and `Xᵣₕ` is the block with relay
rows and slow columns. -/
def kronExtension {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ)
    (X : Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ)
    (_hR : IsUnit (X.submatrix
      (fun v : ↥(relayVertices G A D h) => v.val)
      (fun v : ↥(relayVertices G A D h) => v.val)).det)
    (φ : ↥(slowVertices G A D h) → ℝ) : {v : ↥G.V // v.val ∉ D} → ℝ :=
  let rr := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(relayVertices G A D h) => v.val)
  let rh := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(slowVertices G A D h) => v.val)
  fun v => if hv : v ∈ slowVertices G A D h then φ ⟨v, hv⟩
    else -(rr⁻¹ *ᵥ (rh *ᵥ φ)) ⟨v, by
      simp only [relayVertices, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hv⟩

end EyringKramer.Multiwell.Spectral

end
