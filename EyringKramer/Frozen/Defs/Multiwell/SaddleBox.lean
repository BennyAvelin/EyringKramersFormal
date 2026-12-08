/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleQuadratics
/-!
# `EyringKramer.Multiwell.SaddleBox`

A fixed radius and boundary profile of the admissible local Dirichlet box,
with the profile increasing in the canonical saddle coordinate.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- A fixed radius and boundary profile of the admissible local Dirichlet box,
with the profile increasing in the canonical saddle coordinate. -/
structure SaddleBox {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) where
  r : ℝ
  radius_pos : 0 < r
  p : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) p
  monotone : Monotone p
  bounds : ∀ s, p s ∈ Icc (0 : ℝ) 1
  step : ∀ s, r / 256 ≤ z.lam * s ^ 2 / 2 → p s = if 0 < s then 1 else 0
  taylor : ∀ x, (saddleQuadratics z x).1 ≤ 4 * r → (saddleQuadratics z x).2 ≤ r →
    |U.U x - (L.H - (saddleQuadratics z x).1 + (saddleQuadratics z x).2)| ≤
      ((saddleQuadratics z x).1 + (saddleQuadratics z x).2) / 8
  derivative : ∀ x, r / 256 ≤ (saddleQuadratics z x).1 →
    (saddleQuadratics z x).1 ≤ 4 * r → (saddleQuadratics z x).2 ≤ r →
    let s : ℝ := ⟪x - z.val, z.axis⟫
    SignType.sign s * fderiv ℝ U.U x z.axis ≤ -(7 / 8) * z.lam * |s|

end EyringKramer.Multiwell

end
