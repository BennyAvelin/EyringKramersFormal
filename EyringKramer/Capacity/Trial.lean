/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Cutoff
public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Frozen.Defs.SaddleK

/-! # The truncated profile and patched capacity competitor

The truncated longitudinal profile and patched capacity competitor, together with their
prescribed gradient fields. The slope is the almost-everywhere derivative; the profile need not
be differentiable at the two truncation points.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The longitudinal Gaussian mass over the inner interval `neckJ V r`. -/
def truncatedNormalization (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r})
    (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ s in neckJ V r, Real.exp (-saddleLongQuad V s / ε)

/--
The normalized longitudinal Gaussian tail on `neckJ V r`, extended constantly by one to the left
of `-neckj V r` and by zero to the right of `neckj V r`.
-/
def truncatedProfile (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r})
    (ε : Ioc (0 : ℝ) 1) (s : ℝ) : ℝ :=
  if s ≤ -neckj V r then 1 else if neckj V r ≤ s then 0 else
    (∫ t in Icc s (neckj V r), Real.exp (-saddleLongQuad V t / ε)) /
      truncatedNormalization V r ε

/--
The negative normalized longitudinal Gaussian density on `neckJ V r`, set to zero outside that
interval; endpoint values do not affect the weak derivative.
-/
def truncatedSlope (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r})
    (ε : Ioc (0 : ℝ) 1) (s : ℝ) : ℝ :=
  (neckJ V r).indicator
    (fun t => -Real.exp (-saddleLongQuad V t / ε) / truncatedNormalization V r ε) s

/-- The patched trial potential, equal to the separator off the neck. -/
def trialPotential {V : EKPotential d} {Tm : Terminals V}
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (p : ℝ → ℝ)
    (Z : Separator V Tm r ς p) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x ∈ neck V r then
    p (ς * saddleS V x) + liftedCutoff V χ x *
      (truncatedProfile V r ε (ς * saddleS V x) - p (ς * saddleS V x))
  else Z.ζ x

/--
The cutoff-weighted truncated slope along the oriented saddle axis, extended by zero outside
`neck V r`.
-/
def longitudinalField (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r})
    (ς : ℝ) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (neck V r).indicator
    (fun x => (liftedCutoff V χ x * truncatedSlope V r ε (ς * saddleS V x)) •
      (ς • saddleAxis V)) x

/--
The remaining gradient terms from patching the truncated profile to `p` inside the neck, and
`gradient Z.ζ` outside the neck.
-/
def patchField {V : EKPotential d} {Tm : Terminals V}
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (p : ℝ → ℝ)
    (Z : Separator V Tm r ς p) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if x ∈ neck V r then
    ((1 - liftedCutoff V χ x) * deriv p (ς * saddleS V x)) • (ς • saddleAxis V) +
      (truncatedProfile V r ε (ς * saddleS V x) - p (ς * saddleS V x)) •
        gradient (liftedCutoff V χ) x
  else gradient Z.ζ x

/-- The sum of the longitudinal and patch fields, prescribing the weak gradient. -/
def trialGradient {V : EKPotential d} {Tm : Terminals V}
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (p : ℝ → ℝ)
    (Z : Separator V Tm r ς p) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ε : Ioc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  longitudinalField V r ς χ ε + patchField r ς p Z χ ε

end EyringKramer

end
