/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue

/-!
# The singular-pencil recursion
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The coefficient recursion for a generalized eigenpair, with prescribed zeroth
coefficients and higher vector coefficients orthogonal to `ψ₀` under `M 0`. -/
def EigenvalueRecursion {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ν₀ : ℝ) (ψ₀ : I → ℝ)
    (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ) : Prop :=
  ν 0 = ν₀ ∧ ψ 0 = ψ₀ ∧ ∀ n : ℕ, 0 < n →
    ν n = (∑ j ∈ Finset.Icc 1 n, ∑ v, ψ₀ v * (C j *ᵥ ψ (n - j)) v) -
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
          ν i * ∑ v, ψ₀ v * (M j *ᵥ ψ l) v ∧
    (C 0 - ν₀ • M 0) *ᵥ ψ n =
      -(∑ j ∈ Finset.Icc 1 n, C j *ᵥ ψ (n - j)) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
            ν i • (M j *ᵥ ψ l) ∧
    (∑ v, ψ₀ v * (M 0 *ᵥ ψ n) v) = 0

end EyringKramer.Multiwell.Spectral

end
