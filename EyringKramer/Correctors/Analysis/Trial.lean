/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
public import EyringKramer.Correctors.Analysis.Cutoff
public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Frozen.Defs.SaddleK

/-! # The global corrector, patch and pairing formulas

The well orientation changes the profile to `(1 - ς) / 2 + ς Q_M`. Its gradient is `ς ∇Q_M`, so the
energy coefficients are independent of this sign. The trial equals the separator outside the neck,
where the main field vanishes and the patch is the separator gradient.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- The displacement `x - V.z` rescaled by the inverse of `√ε`. -/
def scaledPoint (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (ε : ℝ))⁻¹ • (x - V.z)

/-- The finite profile in the physical orientation is `(1 - ς) / 2 + ς Q_M`, where `Q_M` is
`profileSum`. -/
def orientedProfile (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (M : ℕ) (ς t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ς) / 2 + ς * profileSum D p M t ξ

/-- In the neck, add to `Z.ζ` the product cutoff times the difference between `orientedProfile` and
`q (ς * saddleS V x)`. Outside the neck, use `Z.ζ`. -/
def trial {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ} {q : ℝ → ℝ}
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x ∈ neck V r then Z.ζ x + cutoff V χs χy x *
    (orientedProfile D p M ς (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) -
      q (ς * saddleS V x)) else Z.ζ x

/-- The gradient of the finite profile in rescaled coordinates, evaluated at `scaledPoint` and
multiplied by `ς * cutoff / √ε`. The field vanishes outside the neck. -/
def mainField (V : EKPotential d) (r ς : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (neck V r).indicator (fun x => (ς * cutoff V χs χy x / Real.sqrt (ε : ℝ)) •
    gradient (profileSum D p M (Real.sqrt (ε : ℝ))) (scaledPoint V ε x)) x

/-- The gradient of the transverse cutoff multiplied by the longitudinal cutoff and the mismatch
between the oriented corrector and the separator profile. -/
def transversePatch (V : EKPotential d) (ς : ℝ) (q : ℝ → ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (longitudinalCutoff V χs x *
    (orientedProfile D p M ς (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) -
      q (ς * saddleS V x))) • gradient (transverseCutoff V χy) x

/-- In the neck, the patch sums the separator-profile gradient weighted by `1 - cutoff` and the
cutoff gradient weighted by the profile mismatch. It equals `gradient Z.ζ` outside the neck. -/
def patch {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ} {q : ℝ → ℝ}
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if x ∈ neck V r then
    ((1 - cutoff V χs χy x) * deriv q (ς * saddleS V x)) • (ς • saddleAxis V) +
      (orientedProfile D p M ς (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) -
        q (ς * saddleS V x)) • gradient (cutoff V χs χy) x
  else gradient Z.ζ x

/-- The prescribed trial gradient is the sum of `mainField` and `patch`. -/
def trialGradient {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ} {q : ℝ → ℝ}
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (ε : Ioc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  mainField V r ς χs χy D p M ε + patch Z χs χy D p M ε

/-- The negative pairing of the truncated current with the cutoff gradient, scaled by the
orientation times `√ε` and divided by the saddle weight. The source vanishes outside the neck. -/
def cutoffSource (V : EKPotential d) (r ς : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (neck V r).indicator (fun x =>
    -(ς * Real.sqrt (ε : ℝ)) / weight V (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) *
      ⟪∑ l ∈ Finset.range (M + 1), (Real.sqrt (ε : ℝ)) ^ l •
        current D p l (scaledPoint V ε x), gradient (cutoff V χs χy) x⟫) x

/-- The Gibbs pairing on the neck of the truncated current with `g`, weighted by `cutoff / weight`
and scaled by the orientation times `√ε`. -/
def currentPairing (V : EKPotential d) (r ς : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ς * Real.sqrt (ε : ℝ)) * ∫ x in neck V r,
    cutoff V χs χy x / weight V (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) *
      ⟪∑ l ∈ Finset.range (M + 1), (Real.sqrt (ε : ℝ)) ^ l •
        current D p l (scaledPoint V ε x), g x⟫ ∂gibbs V ε

/-- The Gibbs pairing on the neck of `vectorRemainder` with `g`, weighted by `cutoff / weight` and
scaled by the orientation times `√ε`. -/
def remainderPairing (V : EKPotential d) (r ς : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ς * Real.sqrt (ε : ℝ)) * ∫ x in neck V r,
    cutoff V χs χy x / weight V (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) *
      ⟪vectorRemainder V D p M (Real.sqrt (ε : ℝ)) (scaledPoint V ε x), g x⟫ ∂gibbs V ε

/-- The integral of the squared profile gradient on the rescaled neck against the model Gibbs
density, the exact weight and the squared cutoff, divided by `modelMass V`. -/
def scaledEnergy (V : EKPotential d) (r : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  (modelMass V)⁻¹ * ∫ ξ in {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
    cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
      Real.exp (-modelPotential V ξ) * weight V (Real.sqrt (ε : ℝ)) ξ *
        ‖gradient (profileSum D p M (Real.sqrt (ε : ℝ))) ξ‖ ^ 2

/-- The integral `scaledEnergy` with the exact weight replaced by its degree `L` Taylor polynomial.
The squared profile gradient is kept in full. -/
def taylorEnergy (V : EKPotential d) (r : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M L : ℕ) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  (modelMass V)⁻¹ * ∫ ξ in {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
    cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
      Real.exp (-modelPotential V ξ) *
        (∑ j ∈ Finset.range (L + 1), (Real.sqrt (ε : ℝ)) ^ j *
          MvPolynomial.eval (WithLp.ofLp ξ) (weightPoly D.P j)) *
            ‖gradient (profileSum D p M (Real.sqrt (ε : ℝ))) ξ‖ ^ 2

end EyringKramer.CorrectorAnalysis

end
