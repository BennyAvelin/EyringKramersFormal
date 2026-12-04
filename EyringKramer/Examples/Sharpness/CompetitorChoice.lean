/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Neck
public import EyringKramer.Capacity.Flow
import EyringKramer.Capacity.PatchEnergy
import EyringKramer.Capacity.TrialAdmissibility
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Examples.Sharpness.SaddleJets
import EyringKramer.Passage.Profile
import EyringKramer.Passage.SaddlePassage

/-! # Choice of the sharpness competitors

For sufficiently small terminals, the exact rectangle can be retained as the neck scale
is reduced below any positive threshold. The resulting trial is admissible and has
finite energy for `0 < ε ≤ 1`, with an exponential bound on the patch energy from a
fixed positive potential gap.
-/

public noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- Choose an admissible trial inside an exact rectangle below any prescribed positive
scale. The rectangle is retained when the passage is chosen at the smaller scale. -/
theorem exists_exact_neck_admissible_below (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∀ R > 0, ∃ l t : ℝ, IsExactRectangle M l t ∧
        ∃ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ R ∧
          closure (neckBox M.V r) ⊆ rectangle l t ∧
          ∃ ς : ℝ, IsWellAOrientation M.V ς ∧
            ∃ p : ℝ → ℝ, IsNeckProfile (neckj M.V r) p ∧
              ∃ Z : Separator M.V Tm r ς p, ∃ _T : AccessTube M.V Tm r ς,
                ∃ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ, IsTransverseCutoff M.V r χ ∧
                  ∃ C > 0, ∃ δ > 0, ∀ ε : Ioc (0 : ℝ) 1,
                    IsCapacityAdmissible Tm ε (trialPotential r ς p Z χ ε)
                      (trialGradient r ς p Z χ ε) ∧
                    energy M.V ε (trialGradient r ς p Z χ ε) ≠ ⊤ ∧
                    energy M.V ε (patchField r ς p Z χ ε) ≤
                      ENNReal.ofReal
                        (C * (ε : ℝ) * Real.exp (-(M.V.U M.V.z + δ) / ε)) := by
  obtain ⟨r₀, hr₀, hexact⟩ := exists_exact_neck M
  refine ⟨r₀, hr₀, fun Tm hA hB R hR => ?_⟩
  obtain ⟨l, t, hrect, _, rE, hbox, _⟩ := hexact Tm hA hB
  obtain ⟨rP, hrP, hpassage⟩ := exists_saddle_passage Tm
  obtain ⟨rD, hrD, hadmissible⟩ := trial_potential_admissible Tm
  let ρ := min R (min (rE : ℝ) (min rP rD))
  have hρ : 0 < ρ := lt_min hR (lt_min rE.property.pos (lt_min hrP hrD))
  have hρR : ρ ≤ R := min_le_left _ _
  have hρE : ρ ≤ (rE : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hρP : ρ ≤ rP :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρD : ρ ≤ rD :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hr, _, ⟨ς, hς, ⟨T⟩, hseparator⟩, _⟩ := hpassage ρ ⟨hρ, hρP⟩
  let r : {r : ℝ // IsNeckScale M.V r} := ⟨ρ, hr⟩
  have hbox' : closure (neckBox M.V r) ⊆ rectangle l t := by
    apply (closure_mono (s := neckBox M.V r) (t := neckBox M.V rE) ?_).trans hbox
    intro x hx
    exact ⟨hx.1.trans_le (mul_le_mul_of_nonneg_left hρE (by norm_num)),
      hx.2.trans_le (mul_le_mul_of_nonneg_left hρE (by norm_num))⟩
  have hj : 0 < neckj M.V r := Real.sqrt_pos.mpr
    (div_pos hρ (mul_pos (by norm_num) (saddle_witness M).1))
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hseparator p hp
  obtain ⟨χ, hχ⟩ := (exists_transverse_cutoff M.V r).1
  obtain ⟨A, δ, hδ, hpatch⟩ :=
    patch_energy_exponentially_small Tm r ς hς p hp Z χ hχ
  refine ⟨l, t, hrect, r, hρR, hbox', ς, hς, p, hp, Z, T, χ, hχ,
    |A| + 1, by positivity, δ, hδ, fun ε => ?_⟩
  have hadm := (hadmissible r hρD ς hς p hp Z χ hχ ε).2.2
  refine ⟨hadm, ?_, (hpatch ε).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [energy_eq_ofReal_energyForm M.V ε hadm.1.2.2]
    exact ENNReal.ofReal_ne_top
  · have hA' : A ≤ |A| + 1 := (le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA' ε.property.1.le) (Real.exp_pos _).le

end EyringKramer.Sharpness

end
