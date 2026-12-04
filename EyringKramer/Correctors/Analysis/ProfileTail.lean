/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Profile

/-! # Gaussian tails of the leading profile

Translate the Gaussian integral and use `(x + t)² ≥ x² + t²` for nonnegative `x` and `t`.
Reflection gives the bound on the opposite tail.
-/

public noncomputable section

open MeasureTheory Set

namespace EyringKramer.CorrectorAnalysis

private theorem leadingProfile_nonneg (lam x : ℝ) : 0 ≤ leadingProfile lam x := by
  unfold leadingProfile
  exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun _ => (Real.exp_pos _).le))

private theorem leadingProfile_le_exp {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : 0 ≤ x) :
    leadingProfile lam x ≤ Real.exp (-(lam * x ^ 2 / 2)) := by
  have hi := profile_gaussian_integrable hlam
  have hshift : (∫ t in Ioi x, Real.exp (-(lam * t ^ 2 / 2))) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * (t + x) ^ 2 / 2)) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) x).setIntegral_preimage_emb
      (Homeomorph.addRight x).measurableEmbedding
      (fun t : ℝ => Real.exp (-(lam * t ^ 2 / 2))) (Ioi x)
    have hpre : (fun t : ℝ => t + x) ⁻¹' Ioi x = Ioi 0 := by
      ext t
      simp only [mem_preimage, mem_Ioi, lt_add_iff_pos_left]
    rw [hpre] at h
    exact h.symm
  have hsi : IntegrableOn (fun t : ℝ => Real.exp (-(lam * (t + x) ^ 2 / 2)))
      (Ioi 0) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) x).integrable_comp_of_integrable hi
    exact h.integrableOn
  have hbound : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * (t + x) ^ 2 / 2))) ≤
      Real.exp (-(lam * x ^ 2 / 2)) * (∫ t in Ioi (0 : ℝ),
        Real.exp (-(lam * t ^ 2 / 2))) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hsi (hi.integrableOn.const_mul _) measurableSet_Ioi
    intro t ht
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htx : 0 ≤ lam * t * x := mul_nonneg (mul_nonneg hlam.le (le_of_lt ht)) hx
    nlinarith only [htx]
  have hwhole : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2 / 2))) ≤
      ∫ t : ℝ, Real.exp (-(lam * t ^ 2 / 2)) :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
  unfold leadingProfile
  rw [hshift]
  calc
    _ ≤ Real.sqrt (lam / (2 * Real.pi)) *
        (Real.exp (-(lam * x ^ 2 / 2)) *
          (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2 / 2)))) :=
      mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (lam / (2 * Real.pi)) *
        (Real.exp (-(lam * x ^ 2 / 2)) *
          (∫ t : ℝ, Real.exp (-(lam * t ^ 2 / 2)))) := by
      gcongr
    _ = Real.exp (-(lam * x ^ 2 / 2)) := by
      rw [mul_left_comm, profile_gaussian_mass hlam, mul_one]

private theorem leadingProfile_step_bound {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |leadingProfile lam x - (if x ≤ 0 then 1 else 0)| ≤
      Real.exp (-(lam * x ^ 2 / 2)) := by
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx]
    have heq : leadingProfile lam x - 1 = -leadingProfile lam (-x) := by
      linarith only [leadingProfile_reflect hlam x]
    rw [heq, abs_neg, abs_of_nonneg (leadingProfile_nonneg lam (-x))]
    simpa only [neg_sq] using leadingProfile_le_exp hlam (neg_nonneg.mpr hx)
  · rw [ite_eq_right hx, sub_zero, abs_of_nonneg (leadingProfile_nonneg lam x)]
    exact leadingProfile_le_exp hlam (le_of_not_ge hx)

/-- For `lam > 0` and `|s| ≥ b > 0`, the difference between `leadingProfile lam (s / √ε)` and the
step `if s ≤ 0 then 1 else 0` is bounded in absolute value by `exp(-(lam * s^2 / 2)/ε)`. The bound
has `C = 1` and `κ = 0`. -/
theorem leading_profile_tail (lam b : ℝ) (hlam : 0 < lam) (_hb : 0 < b) :
    ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ s : ℝ, b ≤ |s| →
      |leadingProfile lam (s / Real.sqrt (ε : ℝ)) - (if s ≤ 0 then 1 else 0)| ≤
        C * (ε : ℝ) ^ (-(κ : ℤ)) * Real.exp (-(lam * s ^ 2 / 2) / (ε : ℝ)) := by
  refine ⟨1, 0, ?_⟩
  intro ε s _hs
  have hroot : 0 < Real.sqrt (ε : ℝ) := Real.sqrt_pos.mpr ε.property.1
  have hsign : s / Real.sqrt (ε : ℝ) ≤ 0 ↔ s ≤ 0 := by
    rw [div_le_iff₀ hroot, zero_mul]
  have hexp : -(lam * (s / Real.sqrt (ε : ℝ)) ^ 2 / 2) =
      -(lam * s ^ 2 / 2) / (ε : ℝ) := by
    rw [div_pow, Real.sq_sqrt ε.property.1.le]
    ring
  have h := leadingProfile_step_bound hlam (s / Real.sqrt (ε : ℝ))
  simpa only [hsign, hexp, Nat.cast_zero, neg_zero, zpow_zero, mul_one, one_mul] using h

end EyringKramer.CorrectorAnalysis
