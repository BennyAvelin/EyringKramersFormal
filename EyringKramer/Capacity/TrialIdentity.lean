/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.Capacity.TruncatedProfile

/-! # The piecewise formula for the trial potential

The trial potential has the patched profile inside the neck and agrees with the separator
outside it.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer

/--
For admissible trial data, the trial potential equals `p` plus the cutoff-weighted difference
between `truncatedProfile` and `p` in the oriented longitudinal coordinate inside the neck, and
equals `Z.ζ` outside it.
-/
theorem trial_potential_eq {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (_hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (_hχ : IsTransverseCutoff V r χ) (ε : Ioc (0 : ℝ) 1) :
    (∀ x ∈ neck V r, trialPotential r ς p Z χ ε x = p (ς * saddleS V x) +
      liftedCutoff V χ x * (truncatedProfile V r ε (ς * saddleS V x) - p (ς * saddleS V x))) ∧
    ∀ x ∉ neck V r, trialPotential r ς p Z χ ε x = Z.ζ x := by
  obtain ⟨_, hqleft, hqright, _, _⟩ := truncated_profile_spec V r ε
  constructor
  · intro x hx
    by_cases hleft : ς * saddleS V x ≤ -neckj V r
    · have hpone := hp.2.2.2.1 (ς * saddleS V x) hleft
      have hqone := hqleft (ς * saddleS V x) hleft
      rw [hpone, hqone, sub_self, mul_zero, add_zero]
      simp only [trialPotential, ite_eq_left hx, hpone, hqone, sub_self, mul_zero, add_zero]
    by_cases hright : neckj V r ≤ ς * saddleS V x
    · have hpzero := hp.2.2.2.2.1 (ς * saddleS V x) hright
      have hqzero := hqright (ς * saddleS V x) hright
      rw [hpzero, hqzero, sub_self, mul_zero, add_zero]
      simp only [trialPotential, ite_eq_left hx, hpzero, hqzero, sub_self, mul_zero, add_zero]
    rw [trialPotential, ite_eq_left hx]
  · intro x hx
    rw [trialPotential, ite_eq_right hx]

end EyringKramer

end
