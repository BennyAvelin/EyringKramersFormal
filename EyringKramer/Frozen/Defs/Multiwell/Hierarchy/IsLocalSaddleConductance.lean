/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-! # `EyringKramer.Multiwell.Hierarchy.IsLocalSaddleConductance` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The minimizing function in the affine zero-trace space and its energy. -/
def IsLocalSaddleConductance {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ) : Prop :=
  ∃ hN : IsOpen N.domain,
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    let energy := fun (v : TauCeti.W1p0 volume Ω 2) =>
      (ε : ℝ) * ∫ x in N.domain,
        ‖gradient lifting x + TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          Real.exp (-U.U x / ε)
    ∃ v : TauCeti.W1p0 volume Ω 2,
      (∀ᵐ x ∂(volume.restrict N.domain),
        q x = lifting x + TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) ∧
      κ = energy v ∧ ∀ w : TauCeti.W1p0 volume Ω 2, κ ≤ energy w

end EyringKramer.Multiwell.Hierarchy

end
