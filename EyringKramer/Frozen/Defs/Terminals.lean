/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.WellA
public import EyringKramer.Frozen.Defs.WellB
public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain

/-!
# `EyringKramer.Terminals`

Disjoint compact terminal neighborhoods of the two minima, contained in their respective wells,
with connected complement of the second terminal.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- Terminals `A`, `B`: disjoint closures of bounded smooth domains with `mA ∈ int A`,
`A ⋐ Ω_a`, `mB ∈ int B`, `B ⋐ Ω_b` (the sets are compact, so `⋐` is `⊆`), and `ℝ^d \ B`
connected. -/
structure Terminals {d : ℕ} (V : EKPotential d) where
  A : Set (EuclideanSpace ℝ (Fin d))
  B : Set (EuclideanSpace ℝ (Fin d))
  exists_domain_A : ∃ D, IsSmoothBoundedDomain D ∧ A = closure D
  exists_domain_B : ∃ D, IsSmoothBoundedDomain D ∧ B = closure D
  disjoint : Disjoint A B
  mA_mem_interior : V.mA ∈ interior A
  subset_wellA : A ⊆ wellA V
  mB_mem_interior : V.mB ∈ interior B
  subset_wellB : B ⊆ wellB V
  isConnected_compl_B : IsConnected Bᶜ

end EyringKramer

end
