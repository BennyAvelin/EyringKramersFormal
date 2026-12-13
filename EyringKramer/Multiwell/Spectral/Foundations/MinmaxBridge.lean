/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Multiwell.Spectral.Foundations.Forms

/-! # The continuum min–max formula

The Dirichlet min–max infimum uses the shared target set and takes the supremum of
`rayleighValue` over nonzero vectors in each admissible subspace.
-/

public noncomputable section

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The min–max value is the infimum of the Rayleigh suprema over admissible subspaces of
dimension `k`. -/
theorem minmaxValue_eq_rayleighValue (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (ε : Noise) (k : ℕ+) :
    minmaxValue A D ε k =
      sInf {r : ℝ | ∃ W : Submodule ℝ (ScalarL2 U ε),
        Module.finrank ℝ W = (k : ℕ) ∧
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) ∧
        r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
          DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}} := rfl

end EyringKramer.Multiwell.Spectral

end
