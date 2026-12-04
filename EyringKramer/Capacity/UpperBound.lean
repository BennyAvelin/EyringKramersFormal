/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Capacity.TrialAdmissibility
import EyringKramer.Capacity.TrialEnergy

/-! # Capacity upper bound from the patched trial potential

The admissible trial potential and its energy bound give a capacity upper bound with a relative
correction of order `ε` to `saddleK V ε`.
-/

public section

open Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/--
For every fixed sufficiently small neck scale and admissible orientation, profile, separator,
and transverse cutoff, capacity is bounded above by the trial energy. For sufficiently small
positive noise, that energy is at most `ENNReal.ofReal (saddleK V ε * (1 + C * ε))`.
-/
theorem capacity_trial_upper {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p →
      ∀ Z : Separator V Tm r ς p, ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ,
        IsTransverseCutoff V r χ →
      ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        capacity Tm ε ≤ energy V ε (trialGradient r ς p Z χ ε) ∧
        energy V ε (trialGradient r ς p Z χ ε) ≤
          ENNReal.ofReal (saddleK V ε * (1 + C * ε)) := by
  obtain ⟨rA, hrA, hadmissible⟩ := trial_potential_admissible Tm
  obtain ⟨rE, hrE, henergy⟩ := trial_energy_asymptotic_upper Tm
  refine ⟨min rA rE, lt_min hrA hrE, ?_⟩
  intro r hr ς hς p hp Z χ hχ
  have hrA' : (r : ℝ) ≤ rA := hr.trans (min_le_left rA rE)
  have hrE' : (r : ℝ) ≤ rE := hr.trans (min_le_right rA rE)
  obtain ⟨C, _, ε₀, _, hε₀, hbound⟩ := henergy r hrE' ς hς p hp Z χ hχ
  refine ⟨C, ε₀, hε₀, ?_⟩
  intro ε hε
  exact ⟨capacity_le_energy (hadmissible r hrA' ς hς p hp Z χ hχ ε).2.2,
    (hbound ε hε).2.2.2⟩

end EyringKramer

end
