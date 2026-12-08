/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
/-!
# `EyringKramer.Multiwell.CommonHeight`

A level whose critical points all have Morse index one.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- A level whose critical points all have Morse index one. -/
structure CommonHeight {d : ℕ} (U : MorsePotential d) where
  H : ℝ
  index_one : ∀ x, fderiv ℝ U.U x = 0 → U.U x = H →
    ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (fun r => r < 0)).card = 1

end EyringKramer.Multiwell

end
