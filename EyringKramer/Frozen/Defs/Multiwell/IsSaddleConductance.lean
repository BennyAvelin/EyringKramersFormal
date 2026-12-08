/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleBoxDomain
public import EyringKramer.Frozen.Defs.IsWeakGradient
/-!
# `EyringKramer.Multiwell.IsSaddleConductance`

The attained local energy minimum. The zero extensions of the variations represent
H¹₀ of the Lipschitz box. The lifting is the given profile on the whole boundary.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The attained local energy minimum. The zero extensions of the variations represent
H¹₀ of the Lipschitz box. The lifting is the given profile on the whole boundary. -/
def IsSaddleConductance {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z)
    (ε : Ioc (0 : ℝ) 1) (κ : ℝ) : Prop :=
  let admissible := fun (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =>
    IsWeakGradient v g ∧ MemLp v 2 volume ∧ MemLp g 2 volume ∧
      ∀ᵐ x ∂volume, x ∉ N.domain → v x = 0
  let lifting := fun x => N.p (⟪x - z.val, z.axis⟫)
  let energy := fun (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =>
    (ε : ℝ) * ∫ x in N.domain, ‖gradient lifting x + g x‖ ^ 2 * Real.exp (-U.U x / ε)
  (∃ v g, admissible v g ∧ κ = energy g) ∧ ∀ v g, admissible v g → κ ≤ energy g

end EyringKramer.Multiwell

end
