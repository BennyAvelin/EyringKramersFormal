/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Setting.FrameCoordinates
public import EyringKramer.Lib.Geometry.Hypersurface

/-!
# The tube projection in transverse frame coordinates

`IsTubeProjection T O π` states that `π(T.Ψ(t,y)) = frameTransverseCoords O y`
on the open tube parameters.
It assumes no smoothness or Jacobian bound. An ambient function represents this local
map for use with Mathlib's ambient derivative; its values outside the open tube are
unconstrained. No inverse or default extension is chosen by a definition.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

variable {d : ℕ}

/-- The open tube parameter product `(T.tMinus, T.tPlus) × neckY V r`. -/
def openTubeParameters {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ}
    (T : AccessTube V Tm r ς) : Set (ℝ × (ℝ ∙ saddleAxis V)ᗮ) :=
  Ioo T.tMinus T.tPlus ×ˢ neckY V r

/-- The image of the open tube parameter product under `T.Ψ`. -/
def openTube {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ}
    (T : AccessTube V Tm r ς) : Set (EuclideanSpace ℝ (Fin d)) :=
  T.Ψ '' openTubeParameters T

/-- Transverse coordinates of an ambient vector in the orthonormal frame `O`. -/
def frameTransverseCoords
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 (fun j => (O.symm y) (transverseIdx j))

/-- The transverse disk `{y | saddleTransQuad V (frameTransverse O y) < r}`
in frame coordinates. -/
def frameNeckY (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {y | saddleTransQuad V (frameTransverse O y) < r}

/-- The local tube projection in transverse frame coordinates, represented by an ambient function.
There is no assertion about values outside `openTube T`. -/
def IsTubeProjection {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ}
    (T : AccessTube V Tm r ς)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1))) : Prop :=
  ∀ q ∈ openTubeParameters T, π (T.Ψ q) = frameTransverseCoords O q.2

/-- The transverse envelope weight pulled back by `π`, multiplied by its tangential Jacobian,
integrated over `S ∩ D` against `(d - 1)`-dimensional Hausdorff measure. -/
def projectedWeightedArea (V : EKPotential d) (C : ℝ)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)))
    (ε : Ioc (0 : ℝ) 1) (S D : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ x in S ∩ D,
    ENNReal.ofReal (Real.exp (-transverseEnvelope V C (frameTransverse O (π x)) / ε)) *
      ENNReal.ofReal (tangentialJacobian S π x) ∂μHE[d - 1]

end EyringKramer

end
