/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Cutoff

/-! # The pushed transverse flux and its resistance

The pushed transverse flux, its zero extension, and its resistance. The inverse chart is the
inverse of an injective map onto its range, so every point used has a unique preimage.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ} {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ}

/-- The closed parameter product of the access tube. -/
def tubeParameterSet (T : AccessTube V Tm r ς) : Set (ℝ × (ℝ ∙ saddleAxis V)ᗮ) :=
  Icc T.tMinus T.tPlus ×ˢ closure (neckY V r)

/-- The restriction of the tube map to its injective closed parameter product. -/
def tubeEmbedding (T : AccessTube V Tm r ς) :
    tubeParameterSet T ↪ EuclideanSpace ℝ (Fin d) where
  toFun q := T.Ψ q
  inj' := by
    obtain ⟨W, _, hQ, _, hinj, _⟩ := T.exists_open_diffeo
    intro q q' h
    exact Subtype.ext (hinj (hQ q.property) (hQ q'.property) h)

/--
The image of the closed tube parameter product, on which the current is defined before zero
extension.
-/
def tubeImage (T : AccessTube V Tm r ς) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (tubeEmbedding T)

/--
Coordinates of a centered vector in the oriented longitudinal/transverse frame. This linear map
is inverse to the straight displacement map when the axis is unit and `ς = ±1`.
-/
def tubeCoordinateLinear (V : EKPotential d) (ς : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (ℝ × (ℝ ∙ saddleAxis V)ᗮ) :=
  (ς • innerSL ℝ (saddleAxis V)).prod (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto

/--
Absolute determinant in an orthonormal ambient frame. Composing with the straight coordinate map
avoids taking a determinant between different spaces.
-/
def tubeJacobian (T : AccessTube V Tm r ς) (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) : ℝ :=
  |((fderiv ℝ T.Ψ q).comp (tubeCoordinateLinear V ς)).det|

/--
Push the normalized transverse flux along the longitudinal derivative of the tube chart, divide
by the absolute Jacobian, and extend by zero outside `tubeImage T`.
-/
def tubeCurrent (r : {r : ℝ // IsNeckScale V r})
    (T : AccessTube V Tm r ς) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hx : x ∈ tubeImage T then
    let q := (Equiv.ofInjective (tubeEmbedding T) (tubeEmbedding T).injective).symm ⟨x, hx⟩
    (transverseFluxDensity V r χ ε q.val.2 / tubeJacobian T q) •
      fderiv ℝ T.Ψ q (1, 0)
  else 0

/--
The resistance of `j` on `D`: the integral of `exp (V.U x / ε) * ‖j x‖²` divided by `ε`, valued
in `ℝ≥0∞` so that infinite resistance is retained.
-/
def flowResistance (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (j : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (ENNReal.ofReal (ε : ℝ))⁻¹ *
    ∫⁻ x in D, ENNReal.ofReal (Real.exp (V.U x / ε)) * ‖j x‖ₑ ^ 2

/-- Parameters of the two access portions; end faces have zero volume. -/
def accessParameterSet (T : AccessTube V Tm r ς) : Set (ℝ × (ℝ ∙ saddleAxis V)ᗮ) :=
  {q ∈ tubeParameterSet T | q.1 ∉ neckI V r}

end EyringKramer

end
