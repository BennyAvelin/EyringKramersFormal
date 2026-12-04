/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Coefficients.CorrectedField
public import EyringKramer.Frozen.Defs.GaussMean
public import EyringKramer.Frozen.Defs.OuOperator
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.WeightPoly
import EyringKramer.Coefficients.FirstProfile
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Lib.Gaussian.IntegrationByParts
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Normalization

/-!
# Gaussian energy identities for the corrected gradient

Gaussian integration by parts relates the corrected field to the shifted OU operator.
Completing the square identifies the first corrector as the unique energy minimizer.
-/

public noncomputable section

open Matrix MeasureTheory MvPolynomial

namespace EyringKramer

/-- Gaussian integration by parts gives the energy and directional means of the corrected field
when the corrector axis is an eigenvector of the precision matrix. -/
theorem gaussMean_correctorFieldOf_identities {d : ℕ} (D : CorrectorData d)
    (hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e)
    (q : MvPolynomial (Fin d) ℝ) :
    gaussMean D.S D.posDef (∑ i, correctorFieldOf D q i ^ 2) =
      gaussMean D.S D.posDef ((∑ i, pderiv i q ^ 2) + C D.lam * q ^ 2) ∧
    gaussMean D.S D.posDef ((∑ i, pderiv i q ^ 2) + C D.lam * q ^ 2) =
      gaussMean D.S D.posDef (q * ouOperator D.lam D.S q) ∧
    gaussMean D.S D.posDef (D.P 3 * ∑ i, C (D.e i) * correctorFieldOf D q i) =
      -gaussMean D.S D.posDef ((∑ i, C (D.e i) * pderiv i (D.P 3)) * q) ∧
    gaussMean D.S D.posDef (∑ i, C (D.e i) * correctorFieldOf D q i) = 0 := by
  let c (i : Fin d) : MvPolynomial (Fin d) ℝ := C (D.e i)
  let a := C D.lam * ∑ j, c j * X j
  let drift (i : Fin d) : MvPolynomial (Fin d) ℝ := ∑ j, C (D.S i j) * X j
  let axisDer (p : MvPolynomial (Fin d) ℝ) := ∑ i, c i * pderiv i p
  let r := correctorFieldOf D q
  let axisField := ∑ i, c i * r i
  have hnorm : ∑ i, c i ^ 2 = 1 := by
    simpa only [c, pow_two] using D.sum_axis_mul_self
  let M := gaussMeanLinear D.S D.posDef
  have hIBP (g : Fin d → MvPolynomial (Fin d) ℝ) :
      M (∑ i, pderiv i q * g i) = M (q * ∑ i, (drift i * g i - pderiv i (g i))) := by
    rw [Finset.mul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (gaussMean_pderiv_mul D.S D.posDef q (g i) i).2
  have hscore : ∑ i, c i * drift i = a := by
    have hcoeff (j : Fin d) : (∑ i, D.e i * D.S i j) = D.lam * D.e j := by
      have hj := congrFun hSe j
      change (∑ i, D.S j i * D.e i) = D.lam * D.e j at hj
      rw [← hj]
      apply Finset.sum_congr rfl
      intro i _
      have hsym : D.S i j = D.S j i := D.posDef.isHermitian.apply j i
      rw [hsym, mul_comm]
    simp only [c, drift, a, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← map_sum, hcoeff]
  have hproject : axisField = axisDer q - a * q := by
    change (∑ i, c i * (pderiv i q - a * q * c i)) = axisDer q - a * q
    simp only [mul_sub, Finset.sum_sub_distrib, axisDer]
    have hterm (i : Fin d) : c i * (a * q * c i) = (a * q) * c i ^ 2 := by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hnorm, mul_one]
  -- The axis component of the corrected field is adjoint to minus the axis derivative.
  have haxis (g : MvPolynomial (Fin d) ℝ) : M (g * axisField) = -M (axisDer g * q) := by
    have hleft : g * axisDer q = ∑ i, pderiv i q * (c i * g) := by
      change g * (∑ i, c i * pderiv i q) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hright : (∑ i, (drift i * (c i * g) - pderiv i (c i * g))) =
        a * g - axisDer g := by
      have hterm (i : Fin d) : drift i * (c i * g) = (c i * drift i) * g := by ring
      have hderiv (i : Fin d) : pderiv i (c i * g) = c i * pderiv i g :=
        pderiv_C_mul
      simp_rw [hterm, hderiv]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hscore]
    have h := hIBP (fun i => c i * g)
    rw [← hleft, hright] at h
    rw [hproject, mul_sub, map_sub, h]
    rw [show q * (a * g - axisDer g) = g * (a * q) - axisDer g * q by ring, map_sub]
    ring
  change M (∑ i, r i ^ 2) = M ((∑ i, pderiv i q ^ 2) + C D.lam * q ^ 2) ∧
    M ((∑ i, pderiv i q ^ 2) + C D.lam * q ^ 2) = M (q * ouOperator D.lam D.S q) ∧
    M (D.P 3 * axisField) = -M (axisDer (D.P 3) * q) ∧ M axisField = 0
  refine ⟨?_, ?_, haxis (D.P 3), ?_⟩
  · -- Move one factor of the correction onto the differentiated test polynomial.
    let w := a * q
    have hexpand : (∑ i, r i ^ 2) =
        (∑ i, pderiv i q ^ 2) - w * axisField - w * axisDer q := by
      simp only [axisField, axisDer, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (pderiv i q - w * c i) ^ 2 =
        pderiv i q ^ 2 - w * (c i * (pderiv i q - w * c i)) - w * (c i * pderiv i q)
      ring
    have ha (i : Fin d) : pderiv i a = C D.lam * c i := by
      simp [a, c, pderiv_X, Pi.single_apply, apply_ite]
    have hw : axisDer w = C D.lam * q + a * axisDer q := by
      change (∑ i, c i * pderiv i (a * q)) = _
      simp only [pderiv_mul, ha]
      calc
        _ = ∑ i, ((C D.lam * q) * c i ^ 2 + a * (c i * pderiv i q)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, mul_one]
    have hprod : axisDer w * q = C D.lam * q ^ 2 + w * axisDer q := by
      rw [hw]
      dsimp only [w]
      ring
    rw [hexpand, map_sub, map_sub, haxis w, hprod, map_add, map_add]
    ring
  · have hou : q * ouOperator D.lam D.S q =
        C D.lam * q ^ 2 + q * ∑ i, (drift i * pderiv i q - pderiv i (pderiv i q)) := by
      simp only [ouOperator, drift, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hou, map_add, map_add, ← hIBP]
    simp only [pow_two, add_comm]
  · simpa only [one_mul, axisDer, pderiv_one, mul_zero, Finset.sum_const_zero, zero_mul,
      map_zero, neg_zero] using haxis 1

/-- Gaussian integration by parts writes the `L²(γ)` pairing with the shifted OU operator as the
symmetric Dirichlet form `E[∇f · ∇g + λ f g]`. -/
private theorem gaussMean_mul_ouOperator {d : ℕ} (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (f g : MvPolynomial (Fin d) ℝ) :
    gaussMean S hS (f * ouOperator lam S g) =
      gaussMean S hS ((∑ i, pderiv i f * pderiv i g) + C lam * (f * g)) := by
  have hou : f * ouOperator lam S g = C lam * (f * g) +
      ∑ i, f * ((∑ j, C (S i j) * X j) * pderiv i g - pderiv i (pderiv i g)) := by
    simp only [ouOperator, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    ring
  let M := gaussMeanLinear S hS
  change M (f * ouOperator lam S g) = M ((∑ i, pderiv i f * pderiv i g) + C lam * (f * g))
  rw [hou, map_add, map_add, add_comm, map_sum, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (gaussMean_pderiv_mul S hS f (pderiv i g) i).2.symm

/-- The Gaussian mean of a pointwise nonnegative polynomial is nonnegative. -/
private theorem gaussMean_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (f : MvPolynomial (Fin d) ℝ) (hf : ∀ x : Fin d → ℝ, 0 ≤ eval x f) :
    0 ≤ gaussMean S hS f :=
  integral_nonneg fun _ => hf _

/-- A polynomial square with zero Gaussian mean vanishes: the positive Gaussian density charges
every nonempty open set and polynomials are continuous. -/
private theorem eq_zero_of_gaussMean_sq_eq_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (v : MvPolynomial (Fin d) ℝ) (h : gaussMean S hS (v ^ 2) = 0) :
    v = 0 := by
  have hint := (gaussian_polynomial_moments S hS).1 (v ^ 2)
  have hnonneg : 0 ≤ fun ξ : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp ξ) (v ^ 2) :=
    fun ξ => by
      simp only [Pi.zero_apply, map_pow]
      positivity
  rw [gaussMean_eq_integral, integral_eq_zero_iff_of_nonneg hnonneg hint] at h
  -- The normalized Gaussian density is positive, so vanishing a.e. transfers to Lebesgue measure.
  obtain ⟨-, hZ, -, hdensity, -⟩ := gaussian_precision_density S hS
  rw [hdensity] at h
  have hmeas : Measurable (fun x =>
      ENNReal.ofReal (quadraticDensity S 1 x / quadraticNormalization S 1)) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  have hvol : (fun ξ : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp ξ) (v ^ 2)) =ᵐ[volume] 0 :=
    ((ae_withDensity_iff hmeas).mp h).mono fun x hx =>
      hx (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ)).ne'
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp ξ) (v ^ 2) :=
    (MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)
  have hzero := (hcont.ae_eq_iff_eq _ continuous_const).mp hvol
  apply MvPolynomial.funext
  intro x
  have hx : eval x v ^ 2 = 0 := by
    have h := congrFun hzero (WithLp.toLp 2 x)
    simp only [map_pow] at h
    exact h
  simpa using (pow_eq_zero_iff two_ne_zero).mp hx

/-- Completing the square in the `δ²` coefficient of the trial energy around the first
corrector: the coefficient equals `E w₂ + E[q 𝓐 q + 2 S q]`, which is
`E w₂ - E[S 𝓐⁻¹ S] + E[(q - p₁) 𝓐 (q - p₁)]`, and the last term is nonnegative and vanishes
exactly at `q = p₁`. -/
theorem gaussMean_trialEnergy_completed_square {d : ℕ} (D : CorrectorData d)
    (hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq D p) (q : MvPolynomial (Fin d) ℝ) :
    gaussMean D.S D.posDef (weightPoly D.P 2 +
        2 * weightPoly D.P 1 * (∑ i, C (D.e i) * correctorFieldOf D q i) +
        ∑ i, correctorFieldOf D q i ^ 2) =
      gaussMean D.S D.posDef (weightPoly D.P 2) +
        gaussMean D.S D.posDef (q * ouOperator D.lam D.S q +
          2 * (∑ i, C (D.e i) * pderiv i (D.P 3)) * q) ∧
    gaussMean D.S D.posDef (weightPoly D.P 2) +
        gaussMean D.S D.posDef (q * ouOperator D.lam D.S q +
          2 * (∑ i, C (D.e i) * pderiv i (D.P 3)) * q) =
      gaussMean D.S D.posDef (weightPoly D.P 2) -
        gaussMean D.S D.posDef ((∑ i, C (D.e i) * pderiv i (D.P 3)) * -p 1) +
        gaussMean D.S D.posDef ((q - p 1) * ouOperator D.lam D.S (q - p 1)) ∧
    0 ≤ gaussMean D.S D.posDef ((q - p 1) * ouOperator D.lam D.S (q - p 1)) ∧
    (gaussMean D.S D.posDef ((q - p 1) * ouOperator D.lam D.S (q - p 1)) = 0 ↔ q = p 1) := by
  obtain ⟨hE1, hE2, hE3, -⟩ := gaussMean_correctorFieldOf_identities D hSe q
  set s := ∑ i, C (D.e i) * pderiv i (D.P 3) with hs
  set A := ouOperator D.lam D.S with hA
  let M := gaussMeanLinear D.S D.posDef
  have hadd (f g : MvPolynomial (Fin d) ℝ) : gaussMean D.S D.posDef (f + g) =
      gaussMean D.S D.posDef f + gaussMean D.S D.posDef g :=
    map_add M f g
  have hCmul (c : ℝ) (f : MvPolynomial (Fin d) ℝ) :
      gaussMean D.S D.posDef (C c * f) = c * gaussMean D.S D.posDef f := by
    rw [← smul_eq_C_mul]
    exact map_smul M c f
  have hw1 : weightPoly D.P 1 = -D.P 3 := (weightPoly_first_five D.P).2.1
  have hAu : A (-p 1) = s := (correctorSeq_one_eq_neg_inverse D p hp).1
  have hA_add (f g : MvPolynomial (Fin d) ℝ) : A (f + g) = A f + A g := by
    simp only [A, ← ouLinear_apply, map_add]
  have h2s : 2 * s * q = C 2 * (s * q) := by
    simp only [map_ofNat]
    ring
  have hsymm (f g : MvPolynomial (Fin d) ℝ) :
      gaussMean D.S D.posDef (f * A g) = gaussMean D.S D.posDef (g * A f) := by
    rw [gaussMean_mul_ouOperator, gaussMean_mul_ouOperator, mul_comm f g]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- The Dirichlet form is nonnegative and controls `λ E[v²]`.
  have hform (v : MvPolynomial (Fin d) ℝ) :
      gaussMean D.S D.posDef (v * A v) = gaussMean D.S D.posDef (∑ i, pderiv i v ^ 2) +
        D.lam * gaussMean D.S D.posDef (v ^ 2) := by
    rw [gaussMean_mul_ouOperator, hadd, hCmul]
    simp only [pow_two]
  have hgrad (v : MvPolynomial (Fin d) ℝ) :
      0 ≤ gaussMean D.S D.posDef (∑ i, pderiv i v ^ 2) :=
    gaussMean_nonneg D.S D.posDef _ fun x => by
      simp only [map_sum, map_pow]
      positivity
  have hsq (v : MvPolynomial (Fin d) ℝ) : 0 ≤ gaussMean D.S D.posDef (v ^ 2) :=
    gaussMean_nonneg D.S D.posDef _ fun x => by
      simp only [map_pow]
      positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw1, show 2 * -D.P 3 * (∑ i, C (D.e i) * correctorFieldOf D q i) =
      C (-2) * (D.P 3 * ∑ i, C (D.e i) * correctorFieldOf D q i) by
        simp only [map_neg, map_ofNat]
        ring, h2s]
    simp only [hadd, hCmul]
    rw [hE3, hE1, hE2]
    ring
  · have hexp : (q - p 1) * A (q - p 1) = q * A q + q * s + (-p 1 * A q + -p 1 * s) := by
      rw [sub_eq_add_neg, hA_add, hAu]
      ring
    have hcross : gaussMean D.S D.posDef (-p 1 * A q) = gaussMean D.S D.posDef (q * s) := by
      rw [hsymm, hAu]
    rw [hexp, h2s]
    simp only [hadd, hCmul]
    rw [hcross, mul_comm (-p 1) s, mul_comm q s]
    ring
  · rw [hform]
    exact add_nonneg (hgrad _) (mul_nonneg D.lam_pos.le (hsq _))
  · constructor
    · intro h
      rw [hform] at h
      have h2 : gaussMean D.S D.posDef ((q - p 1) ^ 2) = 0 := by
        have := hgrad (q - p 1)
        have := hsq (q - p 1)
        have := D.lam_pos
        nlinarith
      exact sub_eq_zero.mp (eq_zero_of_gaussMean_sq_eq_zero D.S D.posDef _ h2)
    · intro h
      rw [h, sub_self, zero_mul]
      exact integral_zero _ _

end EyringKramer

end
