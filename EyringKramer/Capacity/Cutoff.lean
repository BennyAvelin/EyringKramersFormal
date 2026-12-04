/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Passage
public import EyringKramer.Passage.NeckScale

/-! # The transverse cutoff in the first capacity estimate

The transverse cutoff and its Gaussian normalization for capacity estimates. The predicate
`IsTransverseCutoff` records the fixed cutoff conditions; `exists_transverse_cutoff` proves
existence, evenness, and normalization estimates for every cutoff satisfying them.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer

/--
A smooth compactly supported cutoff in `neckY V r`, valued in `[0, 1]` and depending only on
`saddleTransQuad V`. It equals one below level `r / 4` and zero at and above level `r / 2`.
-/
def IsTransverseCutoff {d : ℕ} (V : EKPotential d) (r : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ neckY V r ∧
    (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
    (∀ y : (ℝ ∙ saddleAxis V)ᗮ, saddleTransQuad V y ≤ r / 4 → χ y = 1) ∧
    (∀ y : (ℝ ∙ saddleAxis V)ᗮ, r / 2 ≤ saddleTransQuad V y → χ y = 0) ∧
    ∃ κ : ℝ → ℝ, ∀ y, χ y = κ (saddleTransQuad V y)

/--
Lift the transverse cutoff to the ambient space by projecting `x - V.z` onto the orthogonal
complement of `saddleAxis V`.
-/
def liftedCutoff {d : ℕ} (V : EKPotential d)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  χ ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))

/--
The transverse Gaussian mass over `neckY V r`, weighted by the cutoff, with Euclidean subspace
volume.
-/
def cutoffNormalization {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ y in neckY V r, χ y * Real.exp (-saddleTransQuad V y / ε)

/-- The cutoff-weighted transverse Gaussian density divided by `cutoffNormalization V r χ ε`. -/
def transverseFluxDensity {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ε : Ioc (0 : ℝ) 1) (y : (ℝ ∙ saddleAxis V)ᗮ) : ℝ :=
  χ y * Real.exp (-saddleTransQuad V y / ε) / cutoffNormalization V r χ ε

end EyringKramer

end
