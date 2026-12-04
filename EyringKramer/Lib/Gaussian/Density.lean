/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-! # Quadratic Gaussian formulas

The quadratic phase `xᵀ S x / 2` defines a Gibbs density at scale `ε`.
The determinant normalization is positive for positive definite `S` and positive `ε`.
-/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace EyringKramer

/-- The quadratic phase `xᵀ S x / 2` for a real matrix `S`. -/
def quadraticPhase {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i, ∑ j, x i * S i j * x j) / 2

variable {d : ℕ}

/-- The quadratic phase `quadraticPhase S` is continuous. -/
theorem continuous_quadraticPhase (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (quadraticPhase S) := by
  unfold quadraticPhase
  fun_prop

/-- The quadratic phase `quadraticPhase S` is homogeneous of degree two. -/
theorem quadraticPhase_smul (S : Matrix (Fin d) (Fin d) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticPhase S (r • x) = r ^ 2 * quadraticPhase S x := by
  unfold quadraticPhase
  simp only [PiLp.smul_apply, smul_eq_mul]
  simp_rw [show ∀ i j, r * x i * S i j * (r * x j) = r ^ 2 * (x i * S i j * x j)
    from fun i j => by ring]
  simp only [← Finset.mul_sum]
  ring

/-- A positive definite precision has positive phase away from zero. -/
theorem quadraticPhase_pos (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : 0 < quadraticPhase S x := by
  have hx' : WithLp.ofLp x ≠ 0 := by
    intro h
    apply hx
    exact WithLp.ofLp_injective 2 h
  have h := hS.dotProduct_mulVec_pos hx'
  simpa [quadraticPhase, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using
    half_pos h

/-- For positive definite `S`, the phase `quadraticPhase S x` is bounded below
by a positive constant times `‖x‖ ^ 2` for every `x`. -/
theorem exists_pos_mul_norm_sq_le_quadraticPhase (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin d), c * ‖x‖ ^ 2 ≤ quadraticPhase S x := by
  obtain ⟨c, hc, hbound⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_forall_le'
      (continuous_quadraticPhase S).continuousOn (a := 0) (by
        intro x hx
        apply quadraticPhase_pos S hS
        have hn : ‖x‖ = 1 := by simpa using hx
        intro h
        simp [h] at hn)
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, quadraticPhase]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hunit : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  have h := hbound ((‖x‖⁻¹ : ℝ) • x) (by simpa using hunit)
  rw [quadraticPhase_smul] at h
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)
  simpa only [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul, mul_comm c] using h'

/-- The quadratic phase `quadraticPhase S` is even. -/
theorem quadraticPhase_neg (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : quadraticPhase S (-x) = quadraticPhase S x := by
  simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using quadraticPhase_smul S (-1) x

/-- The quadratic phase is half the matrix quadratic form. -/
theorem quadraticPhase_eq_dotProduct (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadraticPhase S x = (WithLp.ofLp x ⬝ᵥ S *ᵥ WithLp.ofLp x) / 2 := by
  simp only [quadraticPhase, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The unnormalized Gibbs density `exp (-quadraticPhase S x / ε)`. -/
def quadraticDensity {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-quadraticPhase S x / ε)

/-- The determinant normalization `(2π ε) ^ (d / 2) / √(det S)` in dimension `d`. -/
def quadraticNormalization {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ ((d : ℝ) / 2) / Real.sqrt S.det

/-- The determinant normalization is positive at positive noise for a positive definite
precision matrix. -/
theorem quadraticNormalization_pos {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) {ε : ℝ} (hε : 0 < ε) : 0 < quadraticNormalization S ε := by
  unfold quadraticNormalization
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hS.det_pos)

/-- The radial Gaussian `x ↦ exp (-b * ‖x‖ ^ 2)` is integrable against Euclidean volume
for `b > 0`. -/
theorem integrable_isotropic_gaussian {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) hb 0 (0 : EuclideanSpace ℝ (Fin d))).re
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, RCLike.re_to_complex, Complex.exp_ofReal_re] using h

end EyringKramer

end
