/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Central
import EyringKramer.Examples.Quartic.MinimumChange
import EyringKramer.Lib.Calculus.ScalarTaylor
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Lib.Gaussian.Normalization

/-!
# The Jacobian coefficients at the quartic minimum

The inverse Jacobian's even Taylor coefficients and their Gaussian moments yield
the normalized minimum coefficients `minimumCoefficient`.
-/

public section

open MeasureTheory Set

namespace EyringKramer.Quartic

local notation "J" => (fun u : ℝ => (Real.sqrt (1 - 2 * u))⁻¹)
local notation "Ω" => (Ioo (-(1 / 8 : ℝ)) (1 / 8))

-- The finite integral remainder identifies the primitive furnished by the
-- minimum substitution. Its algebraic branch equation then gives this equation.
private theorem minimum_jacobian_integral_equation :
    EqOn (fun u : ℝ => (1 - 2 * u) * J u)
      (fun u : ℝ => 1 - ∫ v in (0 : ℝ)..u, J v) Ω := by
  let ℓ : Ioo (0 : ℝ) (1 / 2) := ⟨1 / 4, by constructor <;> norm_num⟩
  let ψ := fun u : ℝ => 1 - Real.sqrt (1 - 2 * u)
  have hrad (u : ℝ) (hu : u ∈ Ω) : 0 < 1 - 2 * u := by
    linarith only [hu.2]
  have hψ : ContDiffOn ℝ (1 : ℕ) ψ Ω := by
    apply contDiffOn_const.sub
    exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt
      fun u hu => (hrad u hu).ne'
  have hderiv (u : ℝ) (hu : u ∈ Ω) : HasDerivAt ψ (J u) u := by
    apply (minimum_change_of_variables ℓ).2.1 u
    dsimp [minimumChange, ℓ]
    constructor <;> linarith only [hu.1, hu.2]
  intro u hu
  change (1 - 2 * u) * J u = 1 - ∫ v in (0 : ℝ)..u, J v
  have hzero : (0 : ℝ) ∈ Ω := by constructor <;> norm_num
  have hseg : uIcc (0 : ℝ) u ⊆ Ω := (ordConnected_Ioo).uIcc_subset hzero hu
  obtain ⟨C, hC, hTaylor⟩ := finite_scalar_taylor_and_exp_remainder.1
    ψ 0 Ω isOpen_Ioo hψ 0 {u} hzero (isCompact_singleton) (by simpa only [singleton_subset_iff])
  have hprimitive := ((hTaylor u (mem_singleton u)).2 hseg)
  have htv : taylorValue ψ 0 0 (u - 0) = ψ 0 := by
    simp [taylorValue, iteratedFDeriv_zero_apply]
  rw [htv] at hprimitive
  have hzeroψ : ψ 0 = 0 := by norm_num [ψ]
  rw [hzeroψ, sub_zero] at hprimitive
  have hintegral : (∫ t in (0 : ℝ)..u, deriv ψ t) = ∫ t in (0 : ℝ)..u, J t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hderiv t (hseg ht)).deriv
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    show 0 + 1 = 1 by rfl, iteratedDeriv_one] at hprimitive
  rw [hintegral] at hprimitive
  rw [← hprimitive]
  dsimp only [ψ]
  have hsqrt : Real.sqrt (1 - 2 * u) ≠ 0 := (Real.sqrt_pos.mpr (hrad u hu)).ne'
  have hsq := Real.sq_sqrt (hrad u hu).le
  field_simp
  nlinarith only [hsq]

private theorem minimum_jacobian_derivative_recurrence (k : ℕ) :
    EqOn (fun u : ℝ => (1 - 2 * u) * iteratedDerivWithin (k + 1) J Ω u)
      (fun u : ℝ => (2 * (k : ℝ) + 1) * iteratedDerivWithin k J Ω u) Ω := by
  have hrad (u : ℝ) (hu : u ∈ Ω) : 0 < 1 - 2 * u := by
    linarith only [hu.2]
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J Ω := by
    exact ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt
      (fun u hu => (hrad u hu).ne')).inv
      (fun u hu => (Real.sqrt_pos.mpr (hrad u hu)).ne')
  have hd (m : ℕ) (u : ℝ) (hu : u ∈ Ω) :
      HasDerivAt (iteratedDerivWithin m J Ω) (iteratedDerivWithin (m + 1) J Ω u) u := by
    rw [iteratedDerivWithin_succ, derivWithin_of_isOpen isOpen_Ioo hu]
    have hm : (m : WithTop ℕ∞) < (⊤ : ℕ∞) := by
      exact_mod_cast (ENat.natCast_lt_top m)
    exact ((hJ.differentiableOn_iteratedDerivWithin hm isOpen_Ioo.uniqueDiffOn)
      u hu).differentiableAt (isOpen_Ioo.mem_nhds hu) |>.hasDerivAt
  have hlin (u : ℝ) : HasDerivAt (fun v : ℝ => 1 - 2 * v) (-2) u := by
    simpa only [zero_sub, mul_one] using
      ((hasDerivAt_id' u).const_mul (2 : ℝ)).const_sub 1
  induction k with
  | zero =>
    intro u hu
    have hzero : (0 : ℝ) ∈ Ω := by constructor <;> norm_num
    have hi : IntervalIntegrable J volume 0 u :=
      (hJ.continuousOn.mono ((ordConnected_Ioo).uIcc_subset hzero hu)).intervalIntegrable
    have hm : Measurable J := by fun_prop
    have hI := intervalIntegral.integral_hasDerivAt_right hi
      hm.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hJ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu))
    have heq := (minimum_jacobian_integral_equation.deriv isOpen_Ioo) hu
    have hprod := ((hlin u).fun_mul (hd 0 u hu)).deriv
    simp only [iteratedDerivWithin_zero] at hprod
    rw [hprod, (hI.const_sub 1).deriv] at heq
    simp only [iteratedDerivWithin_zero, Nat.cast_zero, mul_zero, zero_add, one_mul] at *
    linarith only [heq]
  | succ k ih =>
    intro u hu
    have heq := (ih.deriv isOpen_Ioo) hu
    have hprod := ((hlin u).fun_mul (hd (k + 1) u hu)).deriv
    rw [hprod, ((hd k u hu).const_mul _).deriv] at heq
    push_cast
    linarith only [heq]

private theorem minimum_jacobian_derivatives_zero (k : ℕ) :
    iteratedDerivWithin k J Ω 0 = (k.centralBinom : ℝ) * (k.factorial : ℝ) / 2 ^ k := by
  have hzero : (0 : ℝ) ∈ Ω := by constructor <;> norm_num
  induction k with
  | zero => norm_num [iteratedDerivWithin_zero]
  | succ k ih =>
    have hrec := minimum_jacobian_derivative_recurrence k hzero
    simp only [mul_zero, sub_zero, one_mul, ih] at hrec
    rw [hrec]
    have hcentral : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, ← mul_assoc,
      mul_comm ((k + 1).centralBinom : ℝ), hcentral]
    ring

/-- The even Jacobian coefficients and their normalized Gaussian moments. -/
theorem jacobian_even_coefficients (n : ℕ) :
    jacobianCoefficient (2 * n) = (Nat.choose (4 * n) (2 * n) : ℝ) / 2 ^ (2 * n) ∧
      ∀ ε : Ioc (0 : ℝ) 1,
        (∫ u : ℝ, u ^ (2 * n) * Real.exp (-u ^ 2 / ε)) / Real.sqrt (Real.pi * ε) =
          ((2 * n).factorial : ℝ) * (ε : ℝ) ^ n / (4 ^ n * (n.factorial : ℝ)) := by
  constructor
  · have hzero : (0 : ℝ) ∈ Iio (1 / 2 : ℝ) := by norm_num
    rw [jacobianCoefficient, iteratedDerivWithin_of_isOpen isOpen_Iio hzero,
      ← iteratedDerivWithin_of_isOpen isOpen_Ioo (by constructor <;> norm_num : (0 : ℝ) ∈ Ω),
      minimum_jacobian_derivatives_zero]
    simp only [Nat.centralBinom_eq_two_mul_choose,
      show 2 * (2 * n) = 4 * n by omega]
    have hfact : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · intro ε
    have hε : 0 < (ε : ℝ) := ε.property.1
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => 2 / (ε : ℝ))
    have hS : S.PosDef := Matrix.PosDef.diagonal (fun _ => div_pos two_pos hε)
    let Z := quadraticNormalization S 1
    obtain ⟨_, hZ, hquad⟩ :=
      (quadratic_gaussian_integral_and_l2_bound S hS).1 1 zero_lt_one
    have hkernel (x : EuclideanSpace ℝ (Fin 1)) :
        quadraticDensity S 1 x = Real.exp (-(x 0) ^ 2 / (ε : ℝ)) := by
      dsimp [quadraticDensity, quadraticPhase, S]
      simp only [Fin.sum_univ_one, Matrix.diagonal_apply_eq, div_one]
      congr 1
      field_simp
    have heval : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
        volume volume := by
      exact (volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)).measurableEmbedding
    -- Identify the quadratic normalization with the scalar Gaussian mass.
    have hnormal : Z = Real.sqrt (Real.pi * (ε : ℝ)) := by
      calc
        Z = ∫ x : EuclideanSpace ℝ (Fin 1), quadraticDensity S 1 x := hquad.symm
        _ = ∫ u : ℝ, Real.exp (-u ^ 2 / (ε : ℝ)) := by
          simp_rw [hkernel]
          exact heval.integral_comp hemb (fun u : ℝ => Real.exp (-u ^ 2 / (ε : ℝ)))
        _ = Real.sqrt (Real.pi * (ε : ℝ)) := by
          have h := integral_gaussian (ε : ℝ)⁻¹
          simp only [neg_mul, ← div_eq_inv_mul, ← neg_div, div_inv_eq_mul] at h
          exact h
    have hdensity := (gaussian_precision_density S hS).2.2.2.1
    have hnonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ quadraticDensity S 1 x / Z :=
      div_nonneg (Real.exp_nonneg _) hZ.le
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal (quadraticDensity S 1 x / Z)) := by
      dsimp [quadraticDensity, quadraticPhase]
      fun_prop
    have hweighted :
        (∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ (2 * n) ∂gaussianOfPrecision S hS) =
          (∫ u : ℝ, u ^ (2 * n) * Real.exp (-u ^ 2 / (ε : ℝ))) / Z := by
      calc
        _ = ∫ x : EuclideanSpace ℝ (Fin 1),
            (quadraticDensity S 1 x / Z) * (x 0) ^ (2 * n) := by
          rw [hdensity, integral_withDensity_eq_integral_toReal_smul hmeas
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]
        _ = (∫ x : EuclideanSpace ℝ (Fin 1),
            (x 0) ^ (2 * n) * Real.exp (-(x 0) ^ 2 / (ε : ℝ))) / Z := by
          rw [← integral_div]
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun x => ?_
          dsimp only
          rw [hkernel]
          ring
        _ = _ := by
          rw [heval.integral_comp hemb (fun u : ℝ =>
            u ^ (2 * n) * Real.exp (-u ^ 2 / (ε : ℝ)))]
    have hmoment := (gaussian_polynomial_moments S hS).2.2.1 (0 : Fin 1) n
    have hinverse : S⁻¹ 0 0 = (ε : ℝ) / 2 := by
      simp [S]
    rw [hweighted, hnormal, hinverse] at hmoment
    rw [hmoment, div_pow]
    have hfour : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [hfour]
    ring

end EyringKramer.Quartic

end
