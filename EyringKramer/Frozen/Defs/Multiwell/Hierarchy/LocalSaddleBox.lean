/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleQuadratics

/-! # `EyringKramer.Multiwell.Hierarchy.LocalSaddleBox` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The radius and profile of the physical box, with the original-potential bounds. -/
structure LocalSaddleBox {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) where
  r : ℝ
  radius_pos : 0 < r
  p : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) p
  monotone : Monotone p
  bounds : ∀ s, p s ∈ Icc (0 : ℝ) 1
  step : ∀ s, r / 256 ≤ (saddleGeometry z).2.1 * s ^ 2 / 2 → p s = if 0 < s then 1 else 0
  taylor : ∀ x, (localSaddleQuadratics z x).1 ≤ 4 * r → (localSaddleQuadratics z x).2 ≤ r →
    |U.U x - (U.U z.val - (localSaddleQuadratics z x).1 +
      (localSaddleQuadratics z x).2)| ≤
        ((localSaddleQuadratics z x).1 + (localSaddleQuadratics z x).2) / 8
  derivative : ∀ x, r / 256 ≤ (localSaddleQuadratics z x).1 →
    (localSaddleQuadratics z x).1 ≤ 4 * r → (localSaddleQuadratics z x).2 ≤ r →
    let (e, lam, _) := saddleGeometry z
    let u : ℝ := ⟪x - z.val, e⟫
    SignType.sign u * fderiv ℝ U.U x e ≤ -(7 / 8) * lam * |u|


end EyringKramer.Multiwell.Hierarchy

end
