/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.GaussMean
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Coefficients.FirstProfile

/-!
# The finite Gaussian eigenmode formula for the first corrector

Expand the directional derivative of the cubic jet into constant and quadratic modes
in an orthonormal eigenbasis of the precision matrix. Gaussian orthogonality gives
a finite sum for its pairing with the inverse shifted OU operator.
-/

@[expose] public noncomputable section

open Matrix MvPolynomial MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

private def coord (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) : Poly d := ∑ k, C (v i k) * X k

private theorem eval_coord
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp x) (coord v i) = ⟪v i, x⟫ := by
  simp [coord, PiLp.inner_apply, mul_comm]

private theorem deriv_coord
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i k : Fin d) :
    pderiv k (coord v i) = C (v i k) := by
  simp [coord, pderiv_X, Pi.single_apply, apply_ite]

private theorem mean_one (D : CorrectorData d) : gaussMean D.S D.posDef 1 = 1 := by
  simp [gaussMean]

/-- Gaussian even moments in the chosen orthonormal eigenbasis. -/
private theorem mean_coord_even (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (i : Fin d) (n : ℕ) :
    gaussMean D.S D.posDef (coord v i ^ (2 * n)) =
      (Nat.factorial (2 * n) : ℝ) * (ν i)⁻¹ ^ n /
        (2 ^ n * (n.factorial : ℝ)) := by
  have hrot := (gaussian_polynomial_moments D.S D.posDef).2.2.2.2 v.repr.symm ν
    (by intro j; rw [v.repr_symm_single j, hv j]; rfl)
  simpa only [gaussMean_eq_integral, map_pow, eval_coord, ← v.repr_apply_apply,
    LinearIsometryEquiv.symm_symm] using hrot.2 i n

private theorem mean_coord_odd (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) (n : ℕ) (hn : Odd n) :
    gaussMean D.S D.posDef (coord v i ^ n) = 0 := by
  apply (gaussian_polynomial_moments D.S D.posDef).2.1
  intro x
  simp only [map_pow, eval_coord, inner_neg_right, hn.neg_pow]

/-- Restrict rotated factorization to the coordinates occurring in a mode product. -/
private theorem mean_coord_product (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : Finset (Fin d)) (n : Fin d → ℕ) :
    gaussMean D.S D.posDef (∏ i ∈ s, coord v i ^ n i) =
      ∏ i ∈ s, gaussMean D.S D.posDef (coord v i ^ n i) := by
  classical
  have hrot := (gaussian_polynomial_moments D.S D.posDef).2.2.2.2 v.repr.symm ν
    (by intro j; rw [v.repr_symm_single j, hv j]; rfl)
  have h := hrot.1 (fun i => if i ∈ s then n i else 0)
  simp only [LinearIsometryEquiv.symm_symm] at h
  have hi (i : Fin d) :
      (∫ x : EuclideanSpace ℝ (Fin d), (v.repr x i) ^
        (if i ∈ s then n i else 0) ∂gaussianOfPrecision D.S D.posDef) =
        if i ∈ s then ∫ x : EuclideanSpace ℝ (Fin d),
          (v.repr x i) ^ n i ∂gaussianOfPrecision D.S D.posDef else 1 := by
    split_ifs <;> simp
  simp_rw [hi] at h
  simp only [apply_ite, pow_zero, Finset.prod_ite_mem_eq] at h
  simpa only [gaussMean_eq_integral, map_prod, map_pow, eval_coord,
    ← v.repr_apply_apply] using h

private theorem mean_two (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) (i j : Fin d) :
    gaussMean D.S D.posDef (coord v i * coord v j) = if i = j then (ν i)⁻¹ else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simpa [pow_two] using mean_coord_even D v ν hv i 1
  · have h := mean_coord_product D v ν hv {i, j} (fun _ => 1)
    have hodd (t : Fin d) : gaussMean D.S D.posDef (coord v t) = 0 := by
      simpa only [pow_one] using mean_coord_odd D v t 1 (by decide)
    simpa [hij, hodd] using h

private theorem mean_four (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (i j k l : Fin d) :
    gaussMean D.S D.posDef (coord v i * coord v j * coord v k * coord v l) =
      (if i = j then (ν i)⁻¹ else 0) * (if k = l then (ν k)⁻¹ else 0) +
      (if i = k then (ν i)⁻¹ else 0) * (if j = l then (ν j)⁻¹ else 0) +
      (if i = l then (ν i)⁻¹ else 0) * (if j = k then (ν j)⁻¹ else 0) := by
  classical
  let n (t : Fin d) := (if t = i then 1 else 0) + (if t = j then 1 else 0) +
    (if t = k then 1 else 0) + (if t = l then 1 else 0)
  have h := mean_coord_product D v ν hv {i, j, k, l} n
  have hpoly : (∏ t ∈ ({i, j, k, l} : Finset (Fin d)), coord v t ^ n t) =
      coord v i * coord v j * coord v k * coord v l := by
    simp only [n, pow_add, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq', mul_assoc]
  rw [hpoly] at h
  rw [h]
  have htwo (t : Fin d) : gaussMean D.S D.posDef (coord v t ^ 2) = (ν t)⁻¹ := by
    simpa using mean_coord_even D v ν hv t 1
  have hfour (t : Fin d) : gaussMean D.S D.posDef (coord v t ^ 4) = 3 * (ν t)⁻¹ ^ 2 := by
    convert mean_coord_even D v ν hv t 2 using 1; norm_num; ring
  have hodd (t : Fin d) : gaussMean D.S D.posDef (coord v t) = 0 := by
    simpa only [pow_one] using mean_coord_odd D v t 1 (by decide)
  have hthree (t : Fin d) : gaussMean D.S D.posDef (coord v t ^ 3) = 0 :=
    mean_coord_odd D v t 3 (by decide)
  clear hpoly h hv
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    simp_all [n, @eq_comm (Fin d)] <;> ring

private theorem operator_one (D : CorrectorData d) :
    ouLinear D.lam D.S 1 = C D.lam * 1 := by
  simp [ouLinear_apply, ouOperator]

private theorem operator_coord (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) (k : Fin d) :
    ouLinear D.lam D.S (coord v k) = C (D.lam + ν k) * coord v k := by
  classical
  obtain ⟨c, hc, heq⟩ :=
    ((ouOperator_triangular_existsUnique_correctorSeq D).1 v ν hv).2
      (Finsupp.single k 1)
  have hsingle : basisMonomial v (Finsupp.single k 1) = coord v k := by
    simp [basisMonomial, Finsupp.single_apply, coord]
  have hweight : (∑ i, ν i * ((Finsupp.single k 1 : Fin d →₀ ℕ) i : ℝ)) = ν k := by
    simp [Finsupp.single_apply]
  have hzero (β : Fin d →₀ ℕ) (hβ : β ∈ c.support) : β = 0 := by
    have hsum : ∑ i, (Finsupp.single k 1 : Fin d →₀ ℕ) i = 1 := by
      simp [Finsupp.single_apply]
    have hb : ∑ i, β i = 0 := Nat.lt_one_iff.mp (hsum ▸ hc β hβ)
    ext i
    exact Finset.sum_eq_zero_iff.mp hb i (Finset.mem_univ i)
  have hconstant : c.sum (fun β a => C a * basisMonomial v β) =
      C (c.sum fun _ a => a) := by
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [hzero β hβ]
    simp [basisMonomial]
  rw [hsingle, hweight, hconstant] at heq
  have hz := congrArg (eval (0 : Fin d → ℝ)) heq
  have hvanish : eval (0 : Fin d → ℝ) (coord v k) = 0 := by simp [coord]
  simp only [ouOperator, deriv_coord, pderiv_C, map_add, map_sub, map_neg, map_mul, map_sum,
    eval_C, eval_X, Pi.zero_apply, hvanish, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_sub, zero_add] at hz
  simpa only [← ouLinear_apply, ← hz, neg_zero, C_0, add_zero] using heq

private theorem operator_product (D : CorrectorData d) (p q : Poly d) :
    ouLinear D.lam D.S (p * q) = ouLinear D.lam D.S p * q + p * ouLinear D.lam D.S q -
      C D.lam * p * q - 2 * ∑ i, pderiv i p * pderiv i q := by
  have hdd (i : Fin d) : pderiv i (pderiv i (p * q)) =
      pderiv i (pderiv i p) * q + 2 * (pderiv i p * pderiv i q) +
        p * pderiv i (pderiv i q) := by
    simp only [pderiv_mul, map_add]
    ring
  have hd (i j : Fin d) : C (D.S i j) * X j * pderiv i (p * q) =
      C (D.S i j) * X j * pderiv i p * q +
        p * (C (D.S i j) * X j * pderiv i q) := by
    rw [pderiv_mul]
    ring
  simp only [ouLinear_apply, ouOperator, hdd, hd, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem coord_gradient_inner
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    (∑ k, pderiv k (coord v i) * pderiv k (coord v j)) =
      if i = j then 1 else 0 := by
  have h := v.inner_eq_ite i j
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
  simp_rw [mul_comm] at h
  simp only [deriv_coord, ← map_mul, ← map_sum, h, apply_ite, C_1, C_0]
  split_ifs <;> rfl

private def squareMode
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (i : Fin d) : Poly d := coord v i ^ 2 - C (ν i)⁻¹

private theorem operator_square (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) (i : Fin d) :
    ouLinear D.lam D.S (squareMode v ν i) =
      C (D.lam + 2 * ν i) * squareMode v ν i := by
  have hc : ouLinear D.lam D.S (C (ν i)⁻¹) = C (D.lam * (ν i)⁻¹) := by
    simp [ouLinear_apply, ouOperator, map_mul]
  simp only [squareMode, map_sub, pow_two, operator_product,
    operator_coord D v ν hv, coord_gradient_inner, ite_true, hc]
  have he : ν i * (ν i)⁻¹ = 1 := mul_inv_cancel₀ (D.eigenvalues_pos v ν hv i).ne'
  have he' : C (ν i) * C (ν i)⁻¹ = (1 : Poly d) := by rw [← map_mul, he, C_1]
  simp only [map_add, map_mul, map_ofNat]
  linear_combination 2 * he'

private theorem operator_cross (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (i j : Fin d) (hij : i < j) :
    ouLinear D.lam D.S (coord v i * coord v j) =
      C (D.lam + ν i + ν j) * (coord v i * coord v j) := by
  rw [operator_product, operator_coord D v ν hv, operator_coord D v ν hv,
    coord_gradient_inner, ite_eq_right (ne_of_lt hij)]
  simp only [map_add]
  ring

private theorem mean_scale (D : CorrectorData d) (r : ℝ) (p : Poly d) :
    gaussMean D.S D.posDef (C r * p) = r * gaussMean D.S D.posDef p := by
  simp only [gaussMean_eq_integral, map_mul, eval_C]
  exact integral_const_mul r _

private theorem mean_constant (D : CorrectorData d) (r : ℝ) :
    gaussMean D.S D.posDef (C r) = r := by
  simpa only [mul_one, mean_one] using mean_scale D r 1

private theorem mean_square (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) (i : Fin d) :
    gaussMean D.S D.posDef (squareMode v ν i) = 0 := by
  simp only [squareMode, pow_two]
  simp only [gaussMean_eq_integral, map_sub]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_sub]
  simp only [← gaussMean_eq_integral]
  simp only [mean_two D v ν hv, ite_true, mean_constant, sub_self]

private theorem mean_square_square (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) (i j : Fin d) :
    gaussMean D.S D.posDef (squareMode v ν i * squareMode v ν j) =
      if i = j then 2 / ν i ^ 2 else 0 := by
  have h : squareMode v ν i * squareMode v ν j =
      coord v i * coord v i * coord v j * coord v j -
      C (ν j)⁻¹ * (coord v i * coord v i) -
      C (ν i)⁻¹ * (coord v j * coord v j) + C ((ν i)⁻¹ * (ν j)⁻¹) := by
    simp only [squareMode, map_mul]
    ring
  rw [h]
  simp only [gaussMean_eq_integral, map_add, map_sub]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_add, integral_sub]
  simp only [← gaussMean_eq_integral]
  simp only [mean_four D v ν hv, mean_scale,
    mean_two D v ν hv, mean_constant, ite_true]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, div_eq_mul_inv]
    ring
  · simp only [hij, ite_false]
    ring

private theorem mean_square_cross (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (i j k : Fin d) (hjk : j < k) :
    gaussMean D.S D.posDef (squareMode v ν i * (coord v j * coord v k)) = 0 := by
  have h : squareMode v ν i * (coord v j * coord v k) =
      coord v i * coord v i * coord v j * coord v k -
      C (ν i)⁻¹ * (coord v j * coord v k) := by
    simp only [squareMode]
    ring
  rw [h]
  simp only [gaussMean_eq_integral, map_sub]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_sub]
  simp only [← gaussMean_eq_integral]
  rw [mean_four D v ν hv, mean_scale, mean_two D v ν hv]
  by_cases hij : i = j
  · subst j
    simp [ne_of_lt hjk]
  · simp [hij, ne_of_lt hjk]

private theorem mean_cross_cross (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (i j k l : Fin d) (hij : i < j) (hkl : k < l) :
    gaussMean D.S D.posDef ((coord v i * coord v j) * (coord v k * coord v l)) =
      if i = k ∧ j = l then 1 / (ν i * ν j) else 0 := by
  rw [← mul_assoc, mean_four D v ν hv]
  have hn : ¬ (i = l ∧ j = k) := by omega
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all [ne_of_lt hij, ne_of_lt hkl, div_eq_mul_inv, _root_.mul_inv_rev, mul_comm]

private def spectralSum
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) : Poly d :=
  C s + ∑ i, C (a i) * squareMode v ν i +
    ∑ i, ∑ j, if i < j then C (b i j) * (coord v i * coord v j) else 0

private theorem mean_spectralSum (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) :
    gaussMean D.S D.posDef (spectralSum v ν s a b) = s := by
  have hcross (i j : Fin d) :
      gaussMean D.S D.posDef
        (if i < j then C (b i j) * (coord v i * coord v j) else 0) = 0 := by
    split_ifs with hij
    · rw [mean_scale, mean_two D v ν hv, ite_eq_right (ne_of_lt hij), mul_zero]
    · simp [gaussMean_eq_integral]
  simp only [spectralSum]
  simp only [gaussMean_eq_integral, map_add, map_sum]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_add, integral_finsetSum]
  simp only [← gaussMean_eq_integral]
  simp only [mean_constant, mean_scale,
    mean_square D v ν hv, mul_zero, hcross, Finset.sum_const_zero, add_zero]

private theorem mean_spectralSum_square (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (k : Fin d) :
    gaussMean D.S D.posDef (spectralSum v ν s a b * squareMode v ν k) =
      a k * (2 / ν k ^ 2) := by
  have hcross (i j : Fin d) : gaussMean D.S D.posDef
      ((if i < j then C (b i j) * (coord v i * coord v j) else 0) *
        squareMode v ν k) = 0 := by
    split_ifs with hij
    · rw [mul_assoc, mean_scale, mul_comm (coord v i * coord v j),
        mean_square_cross D v ν hv k i j hij, mul_zero]
    · simp [gaussMean_eq_integral]
  simp only [spectralSum, add_mul, Finset.sum_mul]
  simp only [gaussMean_eq_integral, map_add, map_sum]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_add, integral_finsetSum]
  simp only [← gaussMean_eq_integral]
  simp only [hcross,
    Finset.sum_const_zero, add_zero, mean_scale, mean_square D v ν hv, mul_zero,
    zero_add, mul_assoc, mean_square_square D v ν hv]
  simp [mul_ite]

private theorem mean_spectralSum_cross (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (k l : Fin d) (hkl : k < l) :
    gaussMean D.S D.posDef (spectralSum v ν s a b * (coord v k * coord v l)) =
      b k l / (ν k * ν l) := by
  have hcross (i j : Fin d) : gaussMean D.S D.posDef
      ((if i < j then C (b i j) * (coord v i * coord v j) else 0) *
        (coord v k * coord v l)) =
      if i = k ∧ j = l then b k l / (ν k * ν l) else 0 := by
    by_cases hij : i < j
    · rw [ite_eq_left hij, mul_assoc, mean_scale,
        mean_cross_cross D v ν hv i j k l hij hkl]
      by_cases h : i = k ∧ j = l
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        ring
      · simp only [ite_eq_right h, mul_zero]
    · have h : ¬ (i = k ∧ j = l) := by rintro ⟨rfl, rfl⟩; exact hij hkl
      simp [hij, h, gaussMean_eq_integral]
  have hsquare (i : Fin d) : gaussMean D.S D.posDef
      ((C (a i) * squareMode v ν i) * (coord v k * coord v l)) = 0 := by
    rw [mul_assoc, mean_scale, mean_square_cross D v ν hv i k l hkl, mul_zero]
  have hc : gaussMean D.S D.posDef (C s * (coord v k * coord v l)) = 0 := by
    rw [mean_scale, mean_two D v ν hv, ite_eq_right (ne_of_lt hkl), mul_zero]
  simp only [spectralSum, add_mul, Finset.sum_mul]
  simp only [gaussMean_eq_integral, map_add, map_sum]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_add, integral_finsetSum]
  simp only [← gaussMean_eq_integral]
  simp only [hc, hsquare, hcross, Finset.sum_const_zero, zero_add]
  simp [ite_and]

private theorem operator_scale (D : CorrectorData d) (r : ℝ) (p : Poly d) :
    ouLinear D.lam D.S (C r * p) = C r * ouLinear D.lam D.S p := by
  simpa only [smul_eq_C_mul] using (ouLinear D.lam D.S).map_smul r p

private theorem operator_constant (D : CorrectorData d) (r : ℝ) :
    ouLinear D.lam D.S (C r) = C (r * D.lam) := by
  simpa only [operator_one, mul_one, map_mul] using operator_scale D r 1

private def inverseSum (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) : Poly d :=
  spectralSum v ν (s / D.lam) (fun i => a i / (D.lam + 2 * ν i))
    (fun i j => b i j / (D.lam + ν i + ν j))

private theorem operator_inverseSum (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) :
    ouLinear D.lam D.S (inverseSum D v ν s a b) = spectralSum v ν s a b := by
  have hν := D.eigenvalues_pos v ν hv
  have hs : s / D.lam * D.lam = s := div_mul_cancel₀ _ D.lam_pos.ne'
  have ha (i : Fin d) : a i / (D.lam + 2 * ν i) * (D.lam + 2 * ν i) = a i :=
    div_mul_cancel₀ _ (add_pos D.lam_pos (mul_pos (by norm_num) (hν i))).ne'
  have hb (i j : Fin d) :
      b i j / (D.lam + ν i + ν j) * (D.lam + ν i + ν j) = b i j :=
    div_mul_cancel₀ _ (add_pos (add_pos D.lam_pos (hν i)) (hν j)).ne'
  have hcross (i j : Fin d) : ouLinear D.lam D.S
      (if i < j then C (b i j / (D.lam + ν i + ν j)) * (coord v i * coord v j)
        else 0) = if i < j then C (b i j) * (coord v i * coord v j) else 0 := by
    split_ifs with hij
    · rw [operator_scale, operator_cross D v ν hv i j hij, ← mul_assoc, ← map_mul, hb]
    · exact map_zero _
  simp only [inverseSum, spectralSum, map_add, map_sum]
  simp only [operator_constant, hs, operator_scale, operator_square D v ν hv, hcross]
  simp only [← mul_assoc, ← map_mul, ha]

private theorem mean_right_scale (D : CorrectorData d) (p q : Poly d) (r : ℝ) :
    gaussMean D.S D.posDef (p * (C r * q)) = r * gaussMean D.S D.posDef (p * q) := by
  rw [← mul_assoc, mul_comm p (C r), mul_assoc, mean_scale]

private theorem mean_inverseSum (D : CorrectorData d)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) :
    gaussMean D.S D.posDef (spectralSum v ν s a b * inverseSum D v ν s a b) =
      s ^ 2 / D.lam + ∑ i, 2 * a i ^ 2 / (ν i ^ 2 * (D.lam + 2 * ν i)) +
        ∑ i, ∑ j, if i < j then
          b i j ^ 2 / (ν i * ν j * (D.lam + ν i + ν j)) else 0 := by
  let source := spectralSum v ν s a b
  have hc : gaussMean D.S D.posDef (source * C (s / D.lam)) = s ^ 2 / D.lam := by
    rw [mul_comm, mean_scale, mean_spectralSum D v ν hv]
    ring
  have ha (i : Fin d) : gaussMean D.S D.posDef
      (source * (C (a i / (D.lam + 2 * ν i)) * squareMode v ν i)) =
        2 * a i ^ 2 / (ν i ^ 2 * (D.lam + 2 * ν i)) := by
    rw [mean_right_scale, mean_spectralSum_square D v ν hv]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hb (i j : Fin d) : gaussMean D.S D.posDef
      (source * (if i < j then
        C (b i j / (D.lam + ν i + ν j)) * (coord v i * coord v j) else 0)) =
      if i < j then b i j ^ 2 / (ν i * ν j * (D.lam + ν i + ν j)) else 0 := by
    split_ifs with hij
    · rw [mean_right_scale, mean_spectralSum_cross D v ν hv s a b i j hij]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    · simp [gaussMean_eq_integral]
  change gaussMean D.S D.posDef (source * (C (s / D.lam) +
    ∑ i, C (a i / (D.lam + 2 * ν i)) * squareMode v ν i +
    ∑ i, ∑ j, if i < j then
      C (b i j / (D.lam + ν i + ν j)) * (coord v i * coord v j) else 0)) = _
  simp only [mul_add, Finset.mul_sum]
  simp only [gaussMean_eq_integral, map_add, map_sum]
  simp (disch :=
    intros
    try simp only [← eval_add, ← eval_sub, ← eval_sum]
    exact (gaussian_polynomial_moments D.S D.posDef).1 _) only
      [integral_add, integral_finsetSum]
  simp only [← gaussMean_eq_integral]
  simp only [hc, ha, hb, mul_add]

private theorem first_corrector_inverseSum (D : CorrectorData d)
    (p : ℕ → Poly d) (hp : IsCorrectorSeq D p)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hdecomp : (∑ i, C (D.e i) * pderiv i (D.P 3)) = spectralSum v ν s a b) :
    -p 1 = inverseSum D v ν s a b := by
  symm
  apply (correctorSeq_one_eq_neg_inverse D p hp).2
  rw [← ouLinear_apply, operator_inverseSum D v ν hv, ← hdecomp]

/-- The constant, centered squares and cross products form Gaussian-orthogonal eigenmodes.
Their finite inverse sum computes the quadratic form of the first corrector source. -/
theorem gaussMean_firstSource_inverse_eigenmodes {d : ℕ} (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq D p)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s₀ : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hdecomp : ∑ i, C (D.e i) * pderiv i (D.P 3) =
      C s₀ + ∑ i, C (a i) * ((∑ k, C (v i k) * X k) ^ 2 - C (ν i)⁻¹) +
        ∑ i, ∑ j, if i < j then
          C (b i j) * (∑ k, C (v i k) * X k) * (∑ k, C (v j k) * X k) else 0) :
    let ℓ : Fin d → MvPolynomial (Fin d) ℝ := fun i => ∑ k, C (v i k) * X k;
    (∀ i, 0 < ν i) ∧ ouOperator D.lam D.S 1 = C D.lam * 1 ∧
      (∀ i, ouOperator D.lam D.S (ℓ i ^ 2 - C (ν i)⁻¹) =
        C (D.lam + 2 * ν i) * (ℓ i ^ 2 - C (ν i)⁻¹)) ∧
      (∀ i j, i < j → ouOperator D.lam D.S (ℓ i * ℓ j) =
        C (D.lam + ν i + ν j) * (ℓ i * ℓ j)) ∧
      gaussMean D.S D.posDef (1 * 1) = 1 ∧
      (∀ i, gaussMean D.S D.posDef (1 * (ℓ i ^ 2 - C (ν i)⁻¹)) = 0) ∧
      (∀ i j, i < j → gaussMean D.S D.posDef (1 * (ℓ i * ℓ j)) = 0) ∧
      (∀ i j, gaussMean D.S D.posDef
        ((ℓ i ^ 2 - C (ν i)⁻¹) * (ℓ j ^ 2 - C (ν j)⁻¹)) =
          if i = j then 2 / ν i ^ 2 else 0) ∧
      (∀ i j k, j < k → gaussMean D.S D.posDef
        ((ℓ i ^ 2 - C (ν i)⁻¹) * (ℓ j * ℓ k)) = 0) ∧
      (∀ i j k l, i < j → k < l → gaussMean D.S D.posDef
        ((ℓ i * ℓ j) * (ℓ k * ℓ l)) =
          if i = k ∧ j = l then 1 / (ν i * ν j) else 0) ∧
      gaussMean D.S D.posDef ((∑ i, C (D.e i) * pderiv i (D.P 3)) * -p 1) =
        s₀ ^ 2 / D.lam + ∑ i, 2 * a i ^ 2 / (ν i ^ 2 * (D.lam + 2 * ν i)) +
          ∑ i, ∑ j, if i < j then
            b i j ^ 2 / (ν i * ν j * (D.lam + ν i + ν j)) else 0 := by
  classical
  dsimp only
  refine ⟨D.eigenvalues_pos v ν hv, ?_, ?_, ?_, ?_, ?_, ?_,
    mean_square_square D v ν hv,
    mean_square_cross D v ν hv, mean_cross_cross D v ν hv, ?_⟩
  · simpa only [ouLinear_apply] using operator_one D
  · simpa only [ouLinear_apply, squareMode, coord] using operator_square D v ν hv
  · simpa only [ouLinear_apply, coord] using operator_cross D v ν hv
  · simpa only [one_mul] using mean_one D
  · intro i
    simpa only [one_mul, squareMode, coord] using mean_square D v ν hv i
  · intro i j hij
    simpa only [one_mul, coord, ite_eq_right (ne_of_lt hij)] using
      mean_two D v ν hv i j
  · have hd : (∑ i, C (D.e i) * pderiv i (D.P 3)) = spectralSum v ν s₀ a b := by
      simpa only [spectralSum, squareMode, coord, mul_assoc] using hdecomp
    rw [first_corrector_inverseSum D p hp v ν hv s₀ a b hd, hd]
    exact mean_inverseSum D v ν hv s₀ a b

end EyringKramer

end
