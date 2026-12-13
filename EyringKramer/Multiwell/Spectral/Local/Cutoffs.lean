/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Support

import EyringKramer.Lib.Calculus.SmoothCutoff
import EyringKramer.Localization.ScalarCutoff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Smooth cutoffs for spectral localization -/

public section

open Filter Set
open scoped Topology

namespace EyringKramer.Multiwell.Spectral

set_option linter.unusedFintypeInType false in
/-- Compact subsets of pairwise disjoint open sets admit smooth cutoffs with disjoint supports. -/
theorem disjoint_compact_bumps {d : ℕ} {ι : Type} [Fintype ι] (K O : ι → Set (Point d))
    (_hK : ∀ i, IsCompact (K i)) (_hO : ∀ i, IsOpen (O i)) (_hKO : ∀ i, K i ⊆ O i)
    (_hdisj : Pairwise fun i j => Disjoint (O i) (O j)) :
    ∃ β : ι → Point d → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (β i) ∧ HasCompactSupport (β i) ∧
        tsupport (β i) ⊆ O i ∧ (∀ x, β i x ∈ Icc (0 : ℝ) 1) ∧
        ∀ x ∈ K i, β i =ᶠ[𝓝 x] fun _ => 1) ∧
      Pairwise fun i j => Disjoint (tsupport (β i)) (tsupport (β j)) := by
  have hb (i : ι) :=
    (EyringKramer.exists_smooth_partition_cutoff_bump.{0, 0} (E := Point d)).2.1
      (K i) (O i) (_hK i) (_hO i) (_hKO i)
  choose β hsmooth hcompact hsupport hrange hone using hb
  refine ⟨β, fun i => ⟨hsmooth i, hcompact i, hsupport i, hrange i,
    eventually_nhdsSet_iff_forall.mp (hone i)⟩, ?_⟩
  intro i j hij
  exact (_hdisj hij).mono (hsupport i) (hsupport j)

/-- A smooth transition from one to zero across `[a, b]` with bounded derivatives of every order. -/
theorem smooth_interval_cutoff (a b : ℝ) (_hab : a < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ a, χ t = 1) ∧ (∀ t ≥ b, χ t = 0) ∧
      ∀ n : ℕ, ∃ M : ℝ, ∀ t, ‖iteratedDeriv n χ t‖ ≤ M := by
  obtain ⟨χ, hsmooth, hrange, hleft, c, hcb, hzero⟩ :=
    EyringKramer.Localization.exists_scalar_cutoff a b _hab
  have hright (t : ℝ) (ht : b ≤ t) : χ t = 0 := hzero t (hcb.le.trans ht)
  refine ⟨χ, hsmooth, hrange, hleft, hright, ?_⟩
  intro n
  cases n with
  | zero =>
    refine ⟨1, fun t => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_of_nonneg (hrange t).1]
    exact (hrange t).2
  | succ n =>
    have hcont := hsmooth.continuous_iteratedDeriv (n + 1) (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Icc a b) hcont.norm.continuousOn
    refine ⟨max M 0, fun t => ?_⟩
    rcases lt_or_ge t a with ht | ht
    · have h : χ =ᶠ[𝓝 t] fun _ => 1 := (eventually_le_nhds ht).mono hleft
      rw [(h.iteratedDeriv _).eq_of_nhds, iteratedDeriv_const]
      simpa only [Nat.succ_ne_zero, ite_false, norm_zero] using le_max_right M (0 : ℝ)
    rcases lt_or_ge b t with ht' | ht'
    · have h : χ =ᶠ[𝓝 t] fun _ => 0 := (eventually_ge_nhds ht').mono hright
      rw [(h.iteratedDeriv _).eq_of_nhds, iteratedDeriv_fun_const_zero, norm_zero]
      exact le_max_right M 0
    · exact (hM ⟨t, ⟨ht, ht'⟩, rfl⟩).trans (le_max_left M 0)

end EyringKramer.Multiwell.Spectral
