/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
public import EyringKramer.Capacity.Trial
public import EyringKramer.Capacity.Flow

/-!
# Capacity competitors with the exact quartic profile

These formulas use the exact quartic longitudinal phase. The tube current is the existing
`tubeCurrent`: its transverse density and pushforward are unchanged.
The following exact-profile modules establish admissibility and the energy estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The normalized integral of `exp(-neckPhase / ε)` from `s` to `ℓ`, extended
by one for `s ≤ -ℓ` and by zero for `ℓ ≤ s`. -/
def profile (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) (s : ℝ) : ℝ :=
  if s ≤ -(ℓ : ℝ) then 1 else if (ℓ : ℝ) ≤ s then 0 else
    (∫ t in Icc s (ℓ : ℝ), Real.exp ((well t - 1 / 4) / ε)) / saddleIntegral ℓ ε

/-- The weak longitudinal slope, extended by zero off the truncation interval. -/
def slope (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) (s : ℝ) : ℝ :=
  (Ioo (-(ℓ : ℝ)) ℓ).indicator
    (fun t => -Real.exp ((well t - 1 / 4) / ε) / saddleIntegral ℓ ε) s

variable {d : ℕ} {V : EKPotential d} {Tm : Terminals V}

/-- The trial potential with the exact profile in place of its quadratic analogue. -/
def trialPotential (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (p : ℝ → ℝ)
    (Z : Separator V Tm r ς p) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x ∈ neck V r then
    p (ς * saddleS V x) + liftedCutoff V χ x *
      (profile ℓ ε (ς * saddleS V x) - p (ς * saddleS V x))
  else Z.ζ x

/-- The longitudinal part of the specified weak gradient. -/
def longitudinalField (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (ℓ : Ioo (0 : ℝ) (1 / 2))
    (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (neck V r).indicator
    (fun x => (liftedCutoff V χ x * slope ℓ ε (ς * saddleS V x)) • (ς • saddleAxis V)) x

/-- The exact-profile patch field, equal to `gradient Z.ζ` off the neck. -/
def patchField (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (p : ℝ → ℝ)
    (Z : Separator V Tm r ς p) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if x ∈ neck V r then
    ((1 - liftedCutoff V χ x) * deriv p (ς * saddleS V x)) • (ς • saddleAxis V) +
      (profile ℓ ε (ς * saddleS V x) - p (ς * saddleS V x)) • gradient (liftedCutoff V χ) x
  else gradient Z.ζ x

/-- The specified weak gradient of the exact-profile trial potential. -/
def trialGradient (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (p : ℝ → ℝ)
    (Z : Separator V Tm r ς p) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  longitudinalField r ς χ ℓ ε + patchField r ς p Z χ ℓ ε

end EyringKramer.Quartic

end
