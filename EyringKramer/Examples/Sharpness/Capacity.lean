/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Capacity.Thomson
import EyringKramer.Examples.Sharpness.CompetitorCoordinates
import EyringKramer.Examples.Sharpness.Competitors
import EyringKramer.Foundations.WeightedSobolev

/-! # First-order capacity expansion for the coupled example

The Dirichlet and Thomson bounds give the same linear correction
`-c / (a * b)` to `capacity Tm ε / saddleK M.V ε` for sufficiently small terminals,
with a remainder of order `ε²`.
-/

public section

open Set

namespace EyringKramer.Sharpness

/-- The two variational bounds give the mixed-quartic capacity correction
with a quadratic error for sufficiently small terminals. -/
theorem capacity_first_order (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(capacity Tm ε).toReal / saddleK M.V ε - (1 - M.c / (M.profile.a * M.b) * ε)| ≤
          C * (ε : ℝ) ^ 2 := by
  obtain ⟨r₀, hr₀, hcompetitors⟩ := exists_competitors_first_order M
  refine ⟨r₀, hr₀, fun Tm hTA hTB => ?_⟩
  obtain ⟨r, ς, hς, p, _, Z, T, χ, hχ, C, _, δ, _, ε₀, hε₀, hestimates⟩ :=
    hcompetitors Tm hTA hTB
  refine ⟨C, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨hadm, hEfinite, hRfinite, hE, hR, _, _⟩ := hestimates ε hε
  have hK := Competitor.saddleK_pos M ε
  have hcap := capacity_le_energy hadm
  have hcapFinite := ne_top_of_le_ne_top hEfinite hcap
  have hupper := div_le_div_of_nonneg_right (ENNReal.toReal_mono hEfinite hcap) hK.le
  let R := flowResistance M.V ε (tubeCurrent r T χ ε) univ
  have hThomson : R⁻¹ ≤ capacity Tm ε := capacity_thomson_lower Tm r ς hς T χ hχ ε
  have hRne := ENNReal.inv_ne_top.mp (ne_top_of_le_ne_top hcapFinite hThomson)
  let x := R.toReal * saddleK M.V ε
  have hx : 0 < x := mul_pos (ENNReal.toReal_pos hRne hRfinite) hK
  have hlower : x⁻¹ ≤ (capacity Tm ε).toReal / saddleK M.V ε := by
    simpa only [x, mul_inv, div_eq_mul_inv, ENNReal.toReal_inv] using
      div_le_div_of_nonneg_right (ENNReal.toReal_mono hcapFinite hThomson) hK.le
  have hinv : 2 - x ≤ x⁻¹ := by
    rw [← one_div, le_div_iff₀ hx]
    nlinarith only [sq_nonneg (x - 1)]
  have hRupper : x - (1 + M.c / (M.profile.a * M.b) * ε) ≤ C * (ε : ℝ) ^ 2 :=
    (abs_le.mp hR).2
  exact abs_le.mpr ⟨by linarith only [hRupper, hinv.trans hlower],
    by linarith only [(abs_le.mp hE).2, hupper]⟩

end EyringKramer.Sharpness

end
