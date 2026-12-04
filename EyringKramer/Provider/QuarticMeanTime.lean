/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.QuarticPotential
import EyringKramer.Examples.Quartic.Admissibility
import EyringKramer.Examples.Quartic.IntegralExpansions
import EyringKramer.Examples.Quartic.TimeProduct
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The second-order mean hitting time for the quartic double well

The two longitudinal integral expansions give the second-order correction to the
mean hitting time from the left minimum of the quartic double well.
-/

public section

open MeasureTheory Set

namespace EyringKramer.Provider

open Quartic

/-- The quartic double well has minima `(-1, 0)` and `(1, 0)` and saddle `0`. For any pair
of sufficiently small terminal neighborhoods, the mean hitting time from `(-1, 0)`,
divided by `√2 * π * exp (1 / (4ε))`, equals `1 + (3/2)ε + (57/8)ε²` up to `O(ε³)`. -/
theorem quartic_meanTime :
    ∃ V : EKPotential 2, V.U = quarticPotential ∧ V.mA = !₂[-1, 0] ∧ V.mB = !₂[1, 0] ∧
      V.z = 0 ∧
      ∃ r₀ > 0, ∀ Tm : Terminals V,
        Tm.A ⊆ Metric.ball V.mA r₀ → Tm.B ⊆ Metric.ball V.mB r₀ →
        ∀ T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (Real.sqrt 2 * Real.pi * Real.exp (1 / (4 * ε))) -
                (1 + 3 / 2 * ε + 57 / 8 * (ε : ℝ) ^ 2)| ≤ C * (ε : ℝ) ^ 3 := by
  obtain ⟨V, hU, hA⟩ := small_terminals.1
  obtain ⟨hB, hz, _⟩ := small_terminals.2 V hU hA
  obtain ⟨r₀, hr₀, hproduct⟩ := mean_time_product V hU hA
  refine ⟨V, hU, hA, hB, hz, r₀, hr₀, fun Tm hTA hTB T hT => ?_⟩
  obtain ⟨ℓ, Ct, c, εt, hCt, hc, hεt, htime⟩ := hproduct Tm hTA hTB
  obtain ⟨C, εi, hC, hεi, hintegrals⟩ := two_integral_expansions ℓ
  let D := Ct * (6 / c ^ 3)
  let K := 6 + C
  refine ⟨D * K ^ 2 + C * (K + 6) + 16, min εt εi, lt_min hεt hεi, fun ε hε => ?_⟩
  obtain ⟨hεtime, hεintegrals⟩ := le_min_iff.mp hε
  let e : ℝ := ε
  have he : 0 < e := ε.property.1
  have he₁ : e ≤ 1 := ε.property.2
  let p := 1 + 3 / 4 * e + 105 / 32 * e ^ 2
  let q := 1 + 3 / 2 * e + 57 / 8 * e ^ 2
  let S := saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * e)
  let M := minimumIntegral ℓ ε / Real.sqrt (Real.pi * e)
  let barrier := Real.exp (1 / (4 * e))
  let product := barrier * minimumIntegral ℓ ε * saddleIntegral ℓ ε / e
  let leading := Real.sqrt 2 * Real.pi * barrier
  have hS : |S - p| ≤ C * e ^ 3 := (hintegrals ε hεintegrals).1
  have hM : |M - p| ≤ C * e ^ 3 := (hintegrals ε hεintegrals).2
  have hrelative : |T ε V.mA / product - 1| ≤ D * e ^ 3 := by
    have hdecay : Real.exp (-c / e) ≤ (6 / c ^ 3) * e ^ 3 := by
      have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos hc he) 3
      rw [← neg_div, div_pow, div_div_eq_mul_div] at h
      norm_num [Nat.factorial] at h
      simpa only [div_mul_eq_mul_div, mul_comm (6 : ℝ)] using h
    calc
      _ ≤ Ct * Real.exp (-c / e) := htime ε hεtime (T ε) (hT ε)
      _ ≤ Ct * ((6 / c ^ 3) * e ^ 3) := mul_le_mul_of_nonneg_left hdecay hCt.le
      _ = D * e ^ 3 := (mul_assoc _ _ _).symm
  have hp : |p| ≤ 6 := by
    have he₂ := pow_le_one₀ he.le he₁ (n := 2)
    rw [abs_of_nonneg (show 0 ≤ p by dsimp only [p]; positivity)]
    dsimp only [p]
    linarith only [he₁, he₂]
  have hbounded {x : ℝ} (hx : |x - p| ≤ C * e ^ 3) : |x| ≤ K := by
    calc
      |x| = |(x - p) + p| := by rw [sub_add_cancel]
      _ ≤ |x - p| + |p| := abs_add_le _ _
      _ ≤ C * 1 + 6 :=
        add_le_add (hx.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ he.le he₁) hC.le)) hp
      _ = K := by dsimp only [K]; ring
  have hSbound := hbounded hS
  have hMbound := hbounded hM
  have hK : 0 ≤ K := (abs_nonneg S).trans hSbound
  -- The product denominator is positive because both integrands are positive on the interval.
  have hℓ : -(ℓ : ℝ) < ℓ := neg_lt_self ℓ.property.1
  have hexpIntegral (f : ℝ → ℝ) (hf : Continuous f) :
      0 < ∫ s in Ioo (-(ℓ : ℝ)) ℓ, Real.exp (f s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hℓ.le]
    exact intervalIntegral.integral_pos hℓ hf.rexp.continuousOn
      (fun _ _ => (Real.exp_pos _).le) ⟨ℓ, ⟨hℓ.le, le_rfl⟩, Real.exp_pos _⟩
  have hminimum : 0 < minimumIntegral ℓ ε := by
    apply hexpIntegral
    unfold well
    fun_prop
  have hsaddle : 0 < saddleIntegral ℓ ε := by
    apply hexpIntegral
    unfold well
    fun_prop
  have hproductPos : 0 < product :=
    div_pos (mul_pos (mul_pos (Real.exp_pos _) hminimum) hsaddle) he
  have hgaussian : Real.sqrt (Real.pi * e) * Real.sqrt (2 * Real.pi * e) =
      Real.sqrt 2 * Real.pi * e := by
    rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = Real.sqrt 2 * (Real.sqrt (Real.pi * e) * Real.sqrt (Real.pi * e)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (mul_nonneg Real.pi_pos.le he.le), ← mul_assoc]
  have hratio : product / leading = M * S := by
    dsimp only [product, leading, M, S]
    rw [div_mul_div_comm, hgaussian]
    have hbarrier : barrier ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr two_pos).ne', hbarrier]
  have hnormalized : T ε V.mA / leading = (T ε V.mA / product) * (M * S) := by
    rw [← hratio, div_mul_div_cancel₀ hproductPos.ne']
  have htimeError : |T ε V.mA / leading - M * S| ≤ D * K ^ 2 * e ^ 3 := by
    rw [hnormalized, ← sub_one_mul, abs_mul, abs_mul]
    calc
      _ ≤ (D * e ^ 3) * (K * K) :=
        mul_le_mul hrelative (mul_le_mul hMbound hSbound (abs_nonneg _) hK)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hrelative)
      _ = _ := by ring
  have hintegralError : |M * S - p ^ 2| ≤ C * (K + 6) * e ^ 3 := by
    rw [show M * S - p ^ 2 = (M - p) * S + p * (S - p) by ring]
    calc
      _ ≤ |(M - p) * S| + |p * (S - p)| := abs_add_le _ _
      _ ≤ (C * e ^ 3) * K + 6 * (C * e ^ 3) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hM hSbound (abs_nonneg _) (by positivity))
          (mul_le_mul hp hS (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hpolynomialError : |p ^ 2 - q| ≤ 16 * e ^ 3 := by
    rw [show p ^ 2 - q = (315 / 64 + 11025 / 1024 * e) * e ^ 3 by dsimp only [p, q]; ring,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [he₁]) (pow_nonneg he.le _)
  change |T ε V.mA / leading - q| ≤ _
  calc
    _ ≤ |T ε V.mA / leading - M * S| + |M * S - q| := abs_sub_le _ _ _
    _ ≤ D * K ^ 2 * e ^ 3 + (C * (K + 6) * e ^ 3 + 16 * e ^ 3) :=
      add_le_add htimeError ((abs_sub_le (M * S) (p ^ 2) q).trans
        (add_le_add hintegralError hpolynomialError))
    _ = _ := by ring

end EyringKramer.Provider

end
