/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Foundations.SaddleCoordinates

/-!
# Corrector data in a source saddle frame

The chart `x = z + Oξ` pulls the potential back to `ξ ↦ U(z + Oξ)`. The source axis
`e_s` is its first coordinate vector. The source precision is the Hessian of the pulled-back
potential at zero plus `2λ e_s e_sᵀ`. These data and the Taylor jets determine the
corrector recursion in this frame.
-/

@[expose] public noncomputable section

open Matrix MvPolynomial

namespace EyringKramer

variable {d : ℕ}

/-- The orientation sign of a saddle frame has square one. -/
theorem IsSaddleFrame.sign_mul_self {V : EKPotential d}
    {O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} {ς : ℝ}
    (hO : IsSaddleFrame V O ς) : ς * ς = 1 := by
  rcases hO.1 with h | h <;> rw [h] <;> norm_num

/-- The potential `ξ ↦ U(z + Oξ)` in the source frame. -/
def sourcePotential (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun ξ => V.U (V.z + O ξ)

/-- The potential pulled back by `ξ ↦ z + Oξ` is smooth for any linear isometry `O`. -/
theorem contDiff_sourcePotential (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (sourcePotential V O) :=
  V.isEKPotential.smooth.comp (contDiff_const.add O.contDiff)

/-- The source longitudinal axis `e_s` is the standard basis vector at index `saddleIdx V`. -/
def sourceAxis (V : EKPotential d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (saddleIdx V) 1

/-- The source precision is `D²(U(z + O·))(0) + 2λ e_s e_sᵀ`. In a saddle frame it has
longitudinal block `λ` and transverse block given by the transverse Hessian. -/
def sourcePrecision (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix (sourcePotential V O) (contDiff_sourcePotential V O) 0 +
    (2 * saddleLam V) • vecMulVec (WithLp.ofLp (sourceAxis V)) (WithLp.ofLp (sourceAxis V))

/-- Given a positive saddle eigenvalue and positive definite source precision, the chart
`x = z + Oξ` defines corrector data from `λ`, the source axis, the source precision,
and the Taylor jets of `U(z + O·)` at zero. -/
def sourceCorrectorData (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (h : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef) : CorrectorData d where
  lam := saddleLam V
  e := sourceAxis V
  S := sourcePrecision V O
  P := jet (sourcePotential V O) (contDiff_sourcePotential V O) 0
  lam_pos := h.1
  norm_e := by simp only [sourceAxis, PiLp.norm_single, norm_one]
  posDef := h.2

end EyringKramer

end
