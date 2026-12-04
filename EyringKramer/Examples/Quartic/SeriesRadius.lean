/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Zero radius from ratio growth and coefficient domination

The positive lower coefficients force term norms to diverge at every nonzero real argument.
-/

public section

open Filter Topology

namespace EyringKramer.Quartic

/-- Positive coefficients with ratios tending to infinity force every dominating real power
series to diverge away from zero, including at negative arguments. -/
theorem not_summable_of_ratio_growth_and_domination (j c : ℕ → ℝ)
    (hj : ∀ n, 0 < j n)
    (hratio : Tendsto (fun n => j (n + 1) / j n) atTop atTop)
    (hc : ∀ n, j n ≤ c n) :
    ∀ x : ℝ, x ≠ 0 → ¬ Summable (fun n => c n * x ^ n) := by
  intro x hx hs
  have hxpos : 0 < |x| := abs_pos.mpr hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hratio.eventually_ge_atTop (2 / |x|))
  have hgrowth : Tendsto (fun n => j (n + N) * |x| ^ (n + N)) atTop atTop := by
    apply tendsto_atTop_of_geom_le (c := 2)
    · exact mul_pos (hj _) (pow_pos hxpos _)
    · norm_num
    · intro n
      have hr := (le_div_iff₀ (hj (n + N))).mp (hN (n + N) (Nat.le_add_left N n))
      have hmul : 2 * j (n + N) ≤ j (n + N + 1) * |x| := by
        calc
          2 * j (n + N) = (2 / |x| * j (n + N)) * |x| := by
            rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hxpos)]
          _ ≤ j (n + N + 1) * |x| := mul_le_mul_of_nonneg_right hr hxpos.le
      calc
        2 * (j (n + N) * |x| ^ (n + N)) =
            (2 * j (n + N)) * |x| ^ (n + N) := (mul_assoc _ _ _).symm
        _ ≤ (j (n + N + 1) * |x|) * |x| ^ (n + N) :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hxpos.le _)
        _ = j (n + 1 + N) * |x| ^ (n + 1 + N) := by
          rw [show n + 1 + N = n + N + 1 by omega, pow_succ]
          ac_rfl
  have hnorm : Tendsto (fun n => ‖c n * x ^ n‖) atTop atTop := by
    have hgrowth' : Tendsto (fun n => j n * |x| ^ n) atTop atTop :=
      (tendsto_add_atTop_iff_nat N).mp hgrowth
    apply tendsto_atTop_mono (fun n => ?_) hgrowth'
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ((hj n).trans_le (hc n))]
    exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hxpos.le n)
  exact not_tendsto_atTop_of_tendsto_nhds
    (tendsto_norm_zero.comp hs.tendsto_atTop_zero) hnorm

end EyringKramer.Quartic

end
