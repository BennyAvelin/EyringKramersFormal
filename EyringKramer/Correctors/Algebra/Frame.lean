/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# Polynomials and polynomial vector fields in an orthogonal frame

For a linear isometry `O`, `frameMatrix O` is its standard-basis matrix and
`polyComp O q` is the pullback of a polynomial `q` along `O`. The map `evalVec`
evaluates each component of a polynomial vector field.
-/

@[expose] public noncomputable section

open Matrix MvPolynomial

open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The standard-basis matrix of a linear isometry `O` of `ℝ^d`. Its column `j` is
`O e_j`, so `(O ξ)_i = ∑_j O_{ij} ξ_j`. -/
def frameMatrix (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => O (EuclideanSpace.single j 1) i

/-- The polynomial `q ∘ O : ξ ↦ q(Oξ)`, obtained by substituting `X_i ↦ ∑_j O_{ij} X_j`. -/
def polyComp (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  aeval (fun i => ∑ j, C (frameMatrix O i j) * X j) q

/-- The value at `ξ` of a vector polynomial `r = (r_i)_i`, as a vector of `ℝ^d`. -/
def evalVec (r : Fin d → MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => eval (WithLp.ofLp ξ) (r i)

/-- Multiplying by the frame matrix applies the isometry in standard coordinates. -/
theorem frameMatrix_mulVec (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    frameMatrix O *ᵥ WithLp.ofLp ξ = WithLp.ofLp (O ξ) := by
  have hξ : ξ = ∑ j, ξ j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hξ]
  ext i
  simp [frameMatrix, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]

/-- Evaluating the linear polynomial with coefficient vector `e` at `x` gives `⟪e, x⟫`. -/
theorem eval_sum_C_mul_X (e x : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp x) (∑ j, C (e j) * X j) = ⟪e, x⟫ := by
  simp only [map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply, RCLike.inner_apply,
    Real.ringHom_apply, mul_comm]

/-- The columns of the frame matrix are orthonormal. -/
theorem transpose_frameMatrix_mul_self
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (frameMatrix O)ᵀ * frameMatrix O = 1 := by
  ext i j
  have hi := O.inner_map_map (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_left] at hi
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    frameMatrix, of_apply, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
    PiLp.single_apply, Pi.single_apply, Function.swap_def, map_one, one_mul, eq_comm] using hi

/-- Evaluating `q ∘ O` at `ξ` evaluates `q` at `Oξ`. -/
theorem eval_polyComp (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp ξ) (polyComp O q) = eval (WithLp.ofLp (O ξ)) q := by
  rw [← frameMatrix_mulVec, polyComp]
  induction q using MvPolynomial.induction_on with
  | C a => simp only [algHom_C, algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, map_sum, eval_C, eval_X, mulVec, dotProduct]

end EyringKramer

end
