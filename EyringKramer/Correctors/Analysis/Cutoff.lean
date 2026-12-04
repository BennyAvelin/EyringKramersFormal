/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.NeckScale
public import EyringKramer.Foundations.Passage

/-! # The two fixed cutoffs of the global corrector

Lift the longitudinal and transverse cutoffs to physical space and take their product. A cutoff
pair prescribes the regions where each factor equals one or vanishes.
-/

@[expose] public noncomputable section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- The longitudinal cutoff evaluated at the saddle coordinate `saddleS V x`. Evenness makes this
value independent of the well orientation. -/
def longitudinalCutoff (V : EKPotential d) (χs : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  χs (saddleS V x)

/-- The transverse cutoff evaluated on the orthogonal projection of `x - V.z` onto the complement
of the saddle axis. -/
def transverseCutoff (V : EKPotential d) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  χy ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))

/-- The product of `longitudinalCutoff` and `transverseCutoff` in physical coordinates. -/
def cutoff (V : EKPotential d) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  longitudinalCutoff V χs x * transverseCutoff V χy x

/-- The two cutoffs are smooth, even and `[0, 1]`-valued. The longitudinal cutoff equals one for
`|s| ≤ neckj V r` and vanishes for `2 * neckj V r ≤ |s|`. The transverse cutoff equals one where
`saddleTransQuad V y ≤ r / 2` and vanishes where `3 * r / 4 ≤ saddleTransQuad V y`. -/
def IsCutoffPair (V : EKPotential d) (r : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χs ∧ ContDiff ℝ (⊤ : ℕ∞) χy ∧
    (∀ s, χs (-s) = χs s) ∧ (∀ y, χy (-y) = χy y) ∧
    (∀ s, χs s ∈ Icc (0 : ℝ) 1) ∧ (∀ y, χy y ∈ Icc (0 : ℝ) 1) ∧
    (∀ s, |s| ≤ neckj V r → χs s = 1) ∧
    (∀ s, 2 * neckj V r ≤ |s| → χs s = 0) ∧
    (∀ y : (ℝ ∙ saddleAxis V)ᗮ, saddleTransQuad V y ≤ r / 2 → χy y = 1) ∧
    (∀ y : (ℝ ∙ saddleAxis V)ᗮ, 3 * r / 4 ≤ saddleTransQuad V y → χy y = 0)

end EyringKramer.CorrectorAnalysis

end
