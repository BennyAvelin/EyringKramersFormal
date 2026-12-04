/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import EyringKramer.Lib.Calculus.ScalarTaylor
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Tails
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Integrated quartic weight remainders

Expand the exponential after the Gaussian rescaling. On the rescaled interval the
Gaussian absorbs the exponential Taylor bound. Outside it, six powers of the
rescaled cutoff suffice to bound the omitted polynomial integrals.
-/

public noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace EyringKramer.Quartic

private def weightCoefficient (u v : ℝ) (k : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (k / 2 + 1),
    u ^ (k - 2 * b) * v ^ b / (((k - 2 * b).factorial : ℝ) * (b.factorial : ℝ))

private def weightTaylor (u v δ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, weightCoefficient u v k * δ ^ k

private def expTerm (u v δ : ℝ) (n b : ℕ) : ℝ :=
  u ^ (n - b) * v ^ b * δ ^ (n + b) / (((n - b).factorial : ℝ) * (b.factorial : ℝ))

-- In the n-th power of the phase, b quadratic factors give total degree n + b.
private theorem weightTaylor_eq_sum (u v δ : ℝ) :
    weightTaylor u v δ =
      ∑ n ∈ Finset.range 6, ∑ b ∈ Finset.range (n + 1),
        if n + b < 6 then expTerm u v δ n b else 0 := by
  norm_num [weightTaylor, weightCoefficient, expTerm, Finset.sum_range_succ]
  ring

private theorem exp_sum_sub_weightTaylor (u v δ : ℝ) :
    (∑ n ∈ Finset.range 6, (δ * u + δ ^ 2 * v) ^ n / (n.factorial : ℝ)) -
      weightTaylor u v δ =
      ∑ n ∈ Finset.range 6, ∑ b ∈ Finset.range (n + 1),
        if 6 ≤ n + b then expTerm u v δ n b else 0 := by
  norm_num [weightTaylor, weightCoefficient, expTerm, Finset.sum_range_succ]
  ring

private theorem abs_expTerm_sum_le {u v δ M : ℝ} (hM : 1 ≤ M) (hu : |u| ≤ M)
    (hv : |v| ≤ M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (m : ℕ) (s : ℕ → ℕ → Prop)
    [DecidableRel s] (hs : ∀ n b, s n b → m ≤ n + b) :
    |∑ n ∈ Finset.range 6, ∑ b ∈ Finset.range (n + 1),
      if s n b then expTerm u v δ n b else 0| ≤ 36 * (δ ^ m * M ^ 5) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hB : 0 ≤ δ ^ m * M ^ 5 := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.range 6, ∑ b ∈ Finset.range (n + 1),
        |if s n b then expTerm u v δ n b else 0| := by
      exact (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ n ∈ Finset.range 6, (6 : ℝ) * (δ ^ m * M ^ 5) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_range.mp hn
      calc
        _ ≤ ∑ b ∈ Finset.range (n + 1), δ ^ m * M ^ 5 := by
          apply Finset.sum_le_sum
          intro b hb
          have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          split_ifs with h
          · have hd : (1 : ℝ) ≤ ((n - b).factorial : ℝ) * (b.factorial : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos _)
                (Nat.factorial_pos _))
            rw [expTerm, abs_div, abs_of_nonneg (zero_le_one.trans hd), abs_mul, abs_mul,
              abs_pow, abs_pow, abs_pow, abs_of_nonneg hδ]
            apply (div_le_self (by positivity) hd).trans
            calc
              _ ≤ M ^ (n - b) * M ^ b * δ ^ m :=
                mul_le_mul
                  (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _)
                    (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity))
                  (pow_le_pow_of_le_one hδ hδ₁ (hs n b h))
                  (by positivity) (by positivity)
              _ = M ^ n * δ ^ m := by rw [← pow_add, Nat.sub_add_cancel hbn]
              _ ≤ _ := by
                rw [mul_comm (δ ^ m)]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega)) (by positivity)
          · simpa only [abs_zero] using hB
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

-- Cast the existing complex estimate to the real phase used in the weights.
private theorem exp_degree_five_remainder (z : ℝ) :
    |Real.exp z - ∑ n ∈ Finset.range 6, z ^ n / (n.factorial : ℝ)| ≤
      |z| ^ 6 * Real.exp |z| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 6
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using h

private theorem abs_exp_sub_weightTaylor :
    ∃ C > 0, ∀ {u v δ M : ℝ},
      1 ≤ M → |u| ≤ M → |v| ≤ M → 0 ≤ δ → δ ≤ 1 →
      |Real.exp (δ * u + δ ^ 2 * v) - weightTaylor u v δ| ≤
        C * δ ^ 6 * M ^ 6 * Real.exp |δ * u + δ ^ 2 * v| := by
  obtain ⟨Ct, hCt, hTaylor⟩ :=
    finite_scalar_taylor_and_exp_remainder.1 Real.exp 5 univ isOpen_univ
      Real.contDiff_exp.contDiffOn 0 (Icc (-1) 1) (mem_univ _) isCompact_Icc
      (subset_univ _)
  let B := max Ct 1
  have hB : 0 < B := hCt.trans_le (le_max_left _ _)
  refine ⟨64 * B + 36, by positivity, ?_⟩
  intro u v δ M hM hu hv hδ hδ₁
  let z := δ * u + δ ^ 2 * v
  let T := ∑ n ∈ Finset.range 6, z ^ n / (n.factorial : ℝ)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hz : |z| ≤ δ * (2 * M) := calc
    |z| ≤ |δ * u| + |δ ^ 2 * v| := abs_add_le _ _
    _ ≤ δ * M + δ * M := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hδ]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hδ)
        (mul_le_mul (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)])
          hv (abs_nonneg _) hδ)
    _ = _ := by ring
  have hexp : |Real.exp z - T| ≤ B * (|z| ^ 6 * Real.exp |z|) := by
    by_cases hz₁ : |z| ≤ 1
    · have hpoly : taylorValue Real.exp 0 5 z = T := by
        simp only [taylorValue, T, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
          iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero, smul_eq_mul, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h := (hTaylor z (abs_le.mp hz₁)).1
      rw [sub_zero, hpoly] at h
      calc
        _ ≤ Ct * |z| ^ 6 := h
        _ ≤ B * |z| ^ 6 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ B * |z| ^ 6 * Real.exp |z| :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg _))
        _ = _ := mul_assoc _ _ _
    · exact (exp_degree_five_remainder z).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right Ct 1))
  have htail : |T - weightTaylor u v δ| ≤ 36 * (δ ^ 6 * M ^ 5) := by
    change |(∑ n ∈ Finset.range 6, (δ * u + δ ^ 2 * v) ^ n / (n.factorial : ℝ)) -
      weightTaylor u v δ| ≤ _
    rw [exp_sum_sub_weightTaylor]
    exact abs_expTerm_sum_le hM hu hv hδ hδ₁ 6 _ (fun _ _ h => h)
  have he : 1 ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg _)
  have htail' : 36 * (δ ^ 6 * M ^ 5) ≤ 36 * δ ^ 6 * M ^ 6 * Real.exp |z| := calc
    _ ≤ 36 * (δ ^ 6 * M ^ 6) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide : 5 ≤ 6))
          (by positivity)) (by norm_num)
    _ = 36 * δ ^ 6 * M ^ 6 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ |Real.exp z - T| + |T - weightTaylor u v δ| := abs_sub_le _ _ _
    _ ≤ B * (|z| ^ 6 * Real.exp |z|) + 36 * (δ ^ 6 * M ^ 5) :=
      add_le_add hexp htail
    _ ≤ B * ((δ * (2 * M)) ^ 6 * Real.exp |z|) +
        36 * δ ^ 6 * M ^ 6 * Real.exp |z| :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz _)
          (Real.exp_pos _).le) hB.le) htail'
    _ = _ := by change _ = (64 * B + 36) * δ ^ 6 * M ^ 6 * Real.exp |z|; ring

private theorem integrable_pow_mul_gaussian {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-q * x ^ 2)) := by
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq hq (s := (n : ℝ))
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)))

-- The zero perturbation on the whole line specializes the uniform moment bound.
private theorem integrable_remainder_majorant :
    Integrable (fun x : ℝ => (1 + |x|) ^ 26 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => 1 / 2)
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr (fun _ => by norm_num)
  obtain ⟨_, _, _, _, htails⟩ := quadratic_gaussian_polynomial_tails S hS
    univ MeasurableSet.univ (Filter.univ_mem) 26 0 (by norm_num)
  have hi := ((htails ⟨1, by norm_num⟩).2 (fun _ => 0) measurable_const
    (fun _ _ => by simp)).1
  simp only [integrableOn_univ, Real.sqrt_one, div_one, abs_zero, Real.exp_zero,
    mul_one] at hi
  have hZ : quadraticNormalization S 1 ≠ 0 := by
    unfold quadraticNormalization
    exact div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
      (Real.sqrt_ne_zero'.mpr hS.det_pos)
  have hi' := hi.mul_const (quadraticNormalization S 1)
  simp only [div_mul_cancel₀ _ hZ] at hi'
  have hphase (x : EuclideanSpace ℝ (Fin 1)) :
      quadraticPhase S x = (1 / 4 : ℝ) * (x 0) ^ 2 := by
    simp only [quadraticPhase, S, Fin.sum_univ_one, Matrix.diagonal_apply_eq]
    ring
  have hnorm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
    exact (PiLp.norm_apply_eq_norm (by norm_num : (2 : ENNReal) ≠ 0) x 0).symm
  have hproj := TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
  rw [← hproj.integrable_comp_emb (TauCeti.measurableEmbedding_euclideanSpace_proj 0)]
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, quadraticDensity,
    div_one, hphase, hnorm, neg_mul] using hi'

private theorem integrable_weightCoefficient_mul_gaussian (a b : ℝ) {q : ℝ}
    (hq : 0 < q) (k : ℕ) :
    Integrable (fun x : ℝ =>
      Real.exp (-q * x ^ 2) * weightCoefficient (a * x ^ 3) (b * x ^ 4) k) := by
  simp only [weightCoefficient, Finset.mul_sum]
  apply integrable_finsetSum
  intro j hj
  let i := k - 2 * j
  change Integrable (fun x : ℝ =>
    Real.exp (-q * x ^ 2) * ((a * x ^ 3) ^ i * (b * x ^ 4) ^ j /
      ((i.factorial : ℝ) * (j.factorial : ℝ))))
  convert ((integrable_pow_mul_gaussian hq (3 * i + 4 * j)).const_mul
    (a ^ i * b ^ j / ((i.factorial : ℝ) * (j.factorial : ℝ)))) using 1
  ext x
  simp only [mul_pow, ← pow_mul, pow_add]
  ring

private theorem abs_rescaled_integral_sub_taylor (ℓ a b q : ℝ) (hℓ : 0 < ℓ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hq : 1 / 4 ≤ q)
    (hphase : |a| * ℓ + |b| * ℓ ^ 2 ≤ q - 1 / 4) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |(∫ x in Ioo (-(ℓ / δ)) (ℓ / δ),
          Real.exp (-q * x ^ 2 + (δ * (a * x ^ 3) + δ ^ 2 * (b * x ^ 4)))) -
        (∫ x : ℝ, Real.exp (-q * x ^ 2) * weightTaylor (a * x ^ 3) (b * x ^ 4) δ)|
          ≤ C * δ ^ 6 := by
  obtain ⟨B, hB, hweight⟩ := abs_exp_sub_weightTaylor
  let G : ℝ → ℝ := fun x => (1 + |x|) ^ 26 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
  have hG : Integrable G := integrable_remainder_majorant
  have hG₀ : 0 ≤ ∫ x, G x := integral_nonneg (fun _ => by dsimp [G]; positivity)
  let K := B + 36 / ℓ ^ 6
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * (∫ x, G x) + 1, by positivity, fun δ hδ hδ₁ => ?_⟩
  let D := Ioo (-(ℓ / δ)) (ℓ / δ)
  let f : ℝ → ℝ := fun x =>
    Real.exp (-q * x ^ 2 + (δ * (a * x ^ 3) + δ ^ 2 * (b * x ^ 4)))
  let p : ℝ → ℝ := fun x => Real.exp (-q * x ^ 2) * weightTaylor (a * x ^ 3) (b * x ^ 4) δ
  have hp : Integrable p := by
    dsimp only [p, weightTaylor]
    simp only [Finset.mul_sum, ← mul_assoc]
    exact integrable_finsetSum _ (fun k _ =>
      (integrable_weightCoefficient_mul_gaussian a b (by linarith only [hq]) k).mul_const _)
  have hfcont : Continuous f := by dsimp [f]; fun_prop
  have hf : Integrable (D.indicator f) := IntegrableOn.integrable_indicator (s := D)
    (hfcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
  rw [← integral_indicator measurableSet_Ioo, ← integral_sub hf hp]
  have hbound (x : ℝ) : |D.indicator f x - p x| ≤ (K * δ ^ 6) * G x := by
    let W := 1 + |x|
    let M := W ^ 4
    have hW : 1 ≤ W := le_add_of_nonneg_right (abs_nonneg _)
    have hW₀ : 0 ≤ W := zero_le_one.trans hW
    have hM : 1 ≤ M := one_le_pow₀ hW
    have hxW : |x| ≤ W := le_add_of_nonneg_left zero_le_one
    have hu : |a * x ^ 3| ≤ M := calc
      _ = |a| * |x| ^ 3 := by rw [abs_mul, abs_pow]
      _ ≤ 1 * W ^ 3 :=
        mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg x) hxW _) (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ hW (by decide : 3 ≤ 4)
    have hv : |b * x ^ 4| ≤ M := calc
      _ = |b| * |x| ^ 4 := by rw [abs_mul, abs_pow]
      _ ≤ 1 * W ^ 4 :=
        mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg x) hxW _) (by positivity) zero_le_one
      _ = _ := one_mul _
    by_cases hx : x ∈ D
    · have hδx : δ * |x| ≤ ℓ := by
        apply le_of_lt
        rw [mul_comm, ← lt_div_iff₀ hδ, abs_lt]
        exact hx
      let z := δ * (a * x ^ 3) + δ ^ 2 * (b * x ^ 4)
      -- On the cutoff interval the perturbation uses at most q - 1/4 of the phase.
      have hz : |z| ≤ (q - 1 / 4) * x ^ 2 := calc
        _ ≤ |δ * (a * x ^ 3)| + |δ ^ 2 * (b * x ^ 4)| := abs_add_le _ _
        _ = (|a| * (δ * |x|) + |b| * (δ * |x|) ^ 2) * x ^ 2 := by
          simp only [abs_mul, abs_pow, abs_of_nonneg hδ.le]
          rw [show |x| ^ 3 = |x| * x ^ 2 by rw [← sq_abs x]; ring,
            show |x| ^ 4 = |x| ^ 2 * x ^ 2 by rw [← sq_abs x]; ring]
          ring
        _ ≤ (|a| * ℓ + |b| * ℓ ^ 2) * x ^ 2 := by
          exact mul_le_mul_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left hδx (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδx 2)
              (abs_nonneg _))) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hphase (sq_nonneg x)
      have he : Real.exp (-q * x ^ 2 + |z|) ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
        Real.exp_le_exp.mpr (by linarith only [hz])
      rw [indicator_of_mem hx]
      change |Real.exp (-q * x ^ 2 + z) -
        Real.exp (-q * x ^ 2) * weightTaylor (a * x ^ 3) (b * x ^ 4) δ| ≤ _
      rw [Real.exp_add, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-q * x ^ 2) * (B * δ ^ 6 * M ^ 6 * Real.exp |z|) :=
          mul_le_mul_of_nonneg_left (hweight hM hu hv hδ.le hδ₁)
            (Real.exp_pos _).le
        _ = (B * δ ^ 6 * W ^ 24) * Real.exp (-q * x ^ 2 + |z|) := by
          rw [Real.exp_add]
          dsimp only [M]
          ring
        _ ≤ (K * δ ^ 6) * G x := by
          change _ ≤ (K * δ ^ 6) * (W ^ 26 * _)
          rw [← mul_assoc]
          refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity : 0 ≤ 36 / ℓ ^ 6)) (by positivity))
            (pow_le_pow_right₀ hW (by decide : 24 ≤ 26)) (by positivity) (by positivity)
    · have hδx : ℓ ≤ δ * W := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hxW hδ.le)
        rw [mul_comm, ← div_le_iff₀ hδ]
        exact le_of_not_gt (fun h => hx (abs_lt.mp h))
      have hcut : (1 : ℝ) ≤ δ ^ 6 * W ^ 6 / ℓ ^ 6 := by
        rw [le_div_iff₀ (pow_pos hℓ _), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hℓ.le hδx _
      have hpoly : |weightTaylor (a * x ^ 3) (b * x ^ 4) δ| ≤ 36 * M ^ 5 := by
        rw [weightTaylor_eq_sum]
        simpa only [pow_zero, one_mul] using
          (abs_expTerm_sum_le hM hu hv hδ.le hδ₁ 0 (fun n b => n + b < 6)
            (fun n b _ => Nat.zero_le (n + b)))
      have he : Real.exp (-q * x ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg x)])
      rw [indicator_of_notMem hx, zero_sub, abs_neg]
      change |Real.exp (-q * x ^ 2) * weightTaylor (a * x ^ 3) (b * x ^ 4) δ| ≤ _
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-q * x ^ 2) * (36 * M ^ 5) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        _ ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) * (36 * M ^ 5) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) * (36 * M ^ 5) *
            (δ ^ 6 * W ^ 6 / ℓ ^ 6) := le_mul_of_one_le_right (by positivity) hcut
        _ = (36 / ℓ ^ 6 * δ ^ 6) * G x := by dsimp only [G, M, W]; ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le)
              (by positivity)) (by dsimp [G]; positivity)
  calc
    _ ≤ ∫ x, (K * δ ^ 6) * G x := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le (f := fun x => D.indicator f x - p x)
          (hG.const_mul (K * δ ^ 6))
          (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x))
    _ = (K * (∫ x, G x)) * δ ^ 6 := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem setIntegral_div_sqrt_rescale (f : ℝ → ℝ) (ℓ A : ℝ) (hA : 0 ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ y in Ioo (-ℓ) ℓ, f y) / Real.sqrt (A * ε) =
      (∫ x in Ioo (-(ℓ / Real.sqrt ε)) (ℓ / Real.sqrt ε), f (Real.sqrt ε * x)) /
        Real.sqrt A := by
  let δ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  have h := Measure.setIntegral_comp_smul_of_pos volume f (Ioo (-(ℓ / δ)) (ℓ / δ)) hδ
  rw [LinearOrderedField.smul_Ioo hδ, Module.finrank_self, pow_one] at h
  simp only [smul_eq_mul, mul_neg, mul_div_cancel₀ _ hδ.ne'] at h
  rw [h, Real.sqrt_mul hA]
  change _ / (Real.sqrt A * δ) = (δ⁻¹ * _) / Real.sqrt A
  ring

private theorem integral_weightTaylor_div (a b q : ℝ) (hq : 0 < q) (δ : ℝ)
    (v : ℝ≥0) (hv : v ≠ 0) (hqv : q = (2 * (v : ℝ))⁻¹) :
    (∫ x : ℝ, Real.exp (-q * x ^ 2) * weightTaylor (a * x ^ 3) (b * x ^ 4) δ) /
        Real.sqrt (2 * Real.pi * v) =
      ∑ k ∈ Finset.range 6,
        (∫ x : ℝ, weightCoefficient (a * x ^ 3) (b * x ^ 4) k ∂gaussianReal 0 v) *
          δ ^ k := by
  simp only [weightTaylor, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun k _ =>
    (integrable_weightCoefficient_mul_gaussian a b hq k).mul_const _), Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, mul_div_right_comm, ← integral_div,
    integral_gaussianReal_eq_integral_smul hv]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [gaussianPDFReal, sub_zero, smul_eq_mul, hqv]
  rw [show -(2 * (v : ℝ))⁻¹ * x ^ 2 = -x ^ 2 / (2 * (v : ℝ)) by ring]
  ring

private theorem integral_quartic_remainder (ℓ a b q : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hqv : q = (2 * (v : ℝ))⁻¹) (hℓ : 0 < ℓ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hq : 1 / 4 ≤ q) (hphase : |a| * ℓ + |b| * ℓ ^ 2 ≤ q - 1 / 4) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |(∫ y in Ioo (-ℓ) ℓ, Real.exp ((-q * y ^ 2 + a * y ^ 3 + b * y ^ 4) / ε)) /
          Real.sqrt (2 * Real.pi * v * ε) -
        ∑ k ∈ Finset.range 6,
          (∫ x : ℝ, weightCoefficient (a * x ^ 3) (b * x ^ 4) k ∂gaussianReal 0 v) *
            (Real.sqrt (ε : ℝ)) ^ k| ≤ C * (ε : ℝ) ^ 3 := by
  obtain ⟨C, hC, hrem⟩ := abs_rescaled_integral_sub_taylor ℓ a b q hℓ ha hb hq hphase
  let A := 2 * Real.pi * (v : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hZ : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine ⟨C / Real.sqrt A, div_pos hC hZ, fun ε => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  have hε : 0 < (ε : ℝ) := ε.property.1
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  have hδ₁ : δ ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt hε.le
  have hδsix : δ ^ 6 = (ε : ℝ) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hδsq]
  have hscaled :
      (∫ x in Ioo (-(ℓ / δ)) (ℓ / δ),
        Real.exp ((-q * (δ * x) ^ 2 + a * (δ * x) ^ 3 + b * (δ * x) ^ 4) / ε)) =
      ∫ x in Ioo (-(ℓ / δ)) (ℓ / δ),
        Real.exp (-q * x ^ 2 + (δ * (a * x ^ 3) + δ ^ 2 * (b * x ^ 4))) := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => congrArg Real.exp ?_
    rw [div_eq_iff hε.ne', ← hδsq]
    ring
  rw [setIntegral_div_sqrt_rescale _ ℓ A hA.le hε, hscaled,
    ← integral_weightTaylor_div a b q (by linarith only [hq]) δ v hv.ne' hqv, ← sub_div,
    abs_div, abs_of_nonneg hZ.le, ← mul_div_right_comm, ← hδsix]
  exact div_le_div_of_nonneg_right (hrem δ hδ hδ₁) hZ.le

private theorem minimumWeightCoefficient_odd {k : ℕ} (hk : Odd k) :
    Function.Odd (minimumWeightCoefficient k) := by
  intro x
  simp only [minimumWeightCoefficient, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hodd : Odd (3 * (k - 2 * b)) := by
    rw [Nat.odd_iff] at hk ⊢
    omega
  rw [hodd.neg_pow, (by decide : Even (4 : ℕ)).neg_pow, neg_mul, neg_div]

private theorem minimumWeightCoefficient_integral_odd {k : ℕ} (hk : Odd k) :
    (∫ x : ℝ, minimumWeightCoefficient k x ∂gaussianReal 0 (1 / 2)) = 0 := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => 2)
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr (fun _ => by norm_num)
  let p : MvPolynomial (Fin 1) ℝ :=
    ∑ b ∈ Finset.range (k / 2 + 1),
      MvPolynomial.X 0 ^ (3 * (k - 2 * b)) *
        (MvPolynomial.C (-1 / 4) * MvPolynomial.X 0 ^ 4) ^ b *
          MvPolynomial.C (1 / (((k - 2 * b).factorial : ℝ) * (b.factorial : ℝ)))
  have hp (x : EuclideanSpace ℝ (Fin 1)) :
      MvPolynomial.eval (WithLp.ofLp x) p = minimumWeightCoefficient k (x 0) := by
    simp only [p, minimumWeightCoefficient, map_sum, map_mul, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (-1 / 4 : ℝ) * (x 0) ^ 4 = -(x 0) ^ 4 / 4 by ring]
    ring
  have hodd : ∀ x : EuclideanSpace ℝ (Fin 1),
      MvPolynomial.eval (WithLp.ofLp (-x)) p = -MvPolynomial.eval (WithLp.ofLp x) p := by
    intro x
    rw [hp, hp, PiLp.neg_apply]
    exact minimumWeightCoefficient_odd hk (x 0)
  have hz := (gaussian_polynomial_moments S hS).2.1 p hodd
  rw [gaussMean_eq_integral] at hz
  have hmap : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (gaussianOfPrecision S hS) (gaussianReal 0 (1 / 2)) := by
    have h := measurePreserving_eval_multivariateGaussian hS.inv.posSemidef
      (μ := 0) (i := (0 : Fin 1))
    norm_num only [gaussianOfPrecision, S, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      PiLp.zero_apply, Ring.inverse_eq_inv, Real.toNNReal_div zero_le_one,
      Real.toNNReal_one, Real.toNNReal_ofNat] at h ⊢
    exact h
  rw [← hmap.integral_comp (by
    simpa only [EuclideanSpace.coe_proj] using
      TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1))
    (minimumWeightCoefficient k)]
  simpa only [hp] using hz

/-- Odd coefficients cancel, and both normalized integrals have a uniform
remainder of order `ε³` after the terms through degree five in `√ε`. -/
theorem integrated_weight_remainders (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    (∀ k : ℕ, Odd k →
      (∫ x : ℝ, saddleWeightCoefficient k x ∂gaussianReal 0 1) = 0 ∧
      (∫ x : ℝ, minimumWeightCoefficient k x ∂gaussianReal 0 (1 / 2)) = 0) ∧
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε) -
        ∑ k ∈ Finset.range 6, (∫ x : ℝ, saddleWeightCoefficient k x ∂gaussianReal 0 1) *
          (Real.sqrt (ε : ℝ)) ^ k| ≤ C * (ε : ℝ) ^ 3 ∧
      |minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε) -
        ∑ k ∈ Finset.range 6, (∫ x : ℝ, minimumWeightCoefficient k x
          ∂gaussianReal 0 (1 / 2)) * (Real.sqrt (ε : ℝ)) ^ k| ≤ C * (ε : ℝ) ^ 3 := by
  constructor
  · intro k hk
    have hke : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    exact ⟨by simp only [saddleWeightCoefficient, ite_eq_right hke, integral_zero],
      minimumWeightCoefficient_integral_odd hk⟩
  have hℓ : 0 < (ℓ : ℝ) := ℓ.property.1
  have hℓlt : (ℓ : ℝ) < 1 / 2 := ℓ.property.2
  have hℓ₂ : (ℓ : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hℓ.le hℓlt.le 2
  obtain ⟨Cs, hCs, hs⟩ :=
    integral_quartic_remainder ℓ 0 (1 / 4) (1 / 2) 1 (by norm_num)
      (by norm_num) hℓ (by norm_num) (by norm_num) (by norm_num)
      (by
        simp only [abs_zero, zero_mul, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        linarith only [hℓ₂])
  obtain ⟨Cm, _, hm⟩ :=
    integral_quartic_remainder ℓ 1 (-1 / 4) 1 (1 / 2) (by norm_num)
      (by norm_num) hℓ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith only [hℓlt, hℓ₂])
  refine ⟨max Cs Cm, 1, hCs.trans_le (le_max_left _ _), zero_lt_one, fun ε _ => ?_⟩
  have hsI : (∫ y in Ioo (-(ℓ : ℝ)) ℓ,
      Real.exp ((-(1 / 2 : ℝ) * y ^ 2 + 0 * y ^ 3 + 1 / 4 * y ^ 4) / ε)) =
      saddleIntegral ℓ ε := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (fun z : ℝ => Real.exp (z / ε))
      (show -(1 / 2 : ℝ) * y ^ 2 + 0 * y ^ 3 + 1 / 4 * y ^ 4 = well y - 1 / 4 by
        unfold well
        ring)
  have hmI : (∫ y in Ioo (-(ℓ : ℝ)) ℓ,
      Real.exp ((-(1 : ℝ) * y ^ 2 + 1 * y ^ 3 + (-1 / 4) * y ^ 4) / ε)) =
      minimumIntegral ℓ ε := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (fun z : ℝ => Real.exp (z / ε))
      (show -(1 : ℝ) * y ^ 2 + 1 * y ^ 3 + (-1 / 4) * y ^ 4 = -well (-1 + y) by
        unfold well
        ring)
  have hsCoeff (k : ℕ) (hk : k ∈ Finset.range 6) (x : ℝ) :
      weightCoefficient (0 * x ^ 3) (1 / 4 * x ^ 4) k = saddleWeightCoefficient k x := by
    have := Finset.mem_range.mp hk
    interval_cases k <;>
      norm_num [weightCoefficient, saddleWeightCoefficient, Finset.sum_range_succ, Nat.even_iff]
    all_goals ring
  have hmCoeff (k : ℕ) (x : ℝ) :
      weightCoefficient (1 * x ^ 3) ((-1 / 4) * x ^ 4) k = minimumWeightCoefficient k x := by
    simp only [weightCoefficient, minimumWeightCoefficient, one_mul, ← pow_mul]
    rw [show (-1 / 4 : ℝ) * x ^ 4 = -x ^ 4 / 4 by ring]
  have hs' := hs ε
  rw [hsI] at hs'
  norm_num only [NNReal.coe_one, mul_one] at hs'
  rw [Finset.sum_congr rfl (fun k hk =>
    congrArg (fun z : ℝ => z * (Real.sqrt (ε : ℝ)) ^ k)
      (integral_congr_ae (ae_of_all _ (hsCoeff k hk))))] at hs'
  have hm' := hm ε
  rw [hmI] at hm'
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, hmCoeff] at hm'
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at hm'
  have hε₃ : 0 ≤ (ε : ℝ) ^ 3 := pow_nonneg ε.property.1.le 3
  exact ⟨hs'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₃),
    hm'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε₃)⟩

end EyringKramer.Quartic

end
