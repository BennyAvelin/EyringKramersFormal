/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Multiwell.Foundations.WeightedSobolev

/-! # Local Dirichlet variations, lifting and collars

These are the supported variation class and the collar sets of the local saddle box.
No minimizer or cutoff is selected here.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

/-- Whole-space weak `H¹` pairs supported in a specified open region. -/
def MemSupportedH1 (D : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsWeakGradient v g ∧ MemLp v 2 volume ∧ MemLp g 2 volume ∧
    ∀ᵐ x ∂volume, x ∉ D → v x = 0

/-- The whole-space weak `H¹` variations supported in the local box. -/
def MemVariation (N : SaddleBox z) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemSupportedH1 N.domain v g

/-- The fixed boundary lifting, in physical coordinates. -/
def lifting (N : SaddleBox z) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  N.p ⟪x - z.val, z.axis⟫

/-- The outer collar `W`, relative to the open box. -/
def collar (N : SaddleBox z) : Set (EuclideanSpace ℝ (Fin d)) :=
  N.domain ∩ {x | N.r ≤ (saddleQuadratics z x).1 ∨ N.r / 4 ≤ (saddleQuadratics z x).2}

/-- The smaller collar `W'`, containing the patch support. -/
def innerCollar (N : SaddleBox z) : Set (EuclideanSpace ℝ (Fin d)) :=
  N.domain ∩ {x | 2 * N.r ≤ (saddleQuadratics z x).1 ∨ N.r / 2 ≤ (saddleQuadratics z x).2}

/-- The prescribed smooth product cutoff. The transverse factor is one in dimension one. -/
def IsBoxCutoff (N : SaddleBox z) (χ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
    tsupport χ ⊆ N.domain ∧ HasCompactSupport χ ∧
    (∀ x, (saddleQuadratics z x).1 ≤ 2 * N.r →
      (saddleQuadratics z x).2 ≤ N.r / 2 → χ x = 1) ∧
    (∀ x, 3 * N.r ≤ (saddleQuadratics z x).1 ∨
      3 * N.r / 4 ≤ (saddleQuadratics z x).2 → χ x = 0) ∧
    ∃ a b : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
      (d = 1 → b = 1) ∧
      ∀ x, χ x = a (saddleQuadratics z x).1 * b (saddleQuadratics z x).2

/-- The explicit axial exponential supersolution, without capping. -/
def barrier (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-3 * ((saddleQuadratics z x).1 - N.r / 256) / (4 * (ε : ℝ)))

theorem memVariation_iff (N : SaddleBox z) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    MemVariation N v g ↔ IsWeakGradient v g ∧ MemLp v 2 volume ∧ MemLp g 2 volume ∧
      ∀ᵐ x ∂volume, x ∉ N.domain → v x = 0 := Iff.rfl

theorem lifting_apply (N : SaddleBox z) (x : EuclideanSpace ℝ (Fin d)) :
    lifting N x = N.p ⟪x - z.val, z.axis⟫ := rfl

end EyringKramer.Multiwell.LocalSaddle

end
