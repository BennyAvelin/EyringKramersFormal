/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert-space weak compactness, Lax–Milgram and the symmetric energy principle

Weak subsequential compactness follows from reflexivity and Tau Ceti's weak compactness theorem.
The solution is obtained from Mathlib's Lax–Milgram equivalence and the Riesz map.
For symmetric forms, the energy difference is half the form evaluated on the difference
of the two vectors. Coercivity gives minimality and uniqueness of the minimizer.
-/

public section

namespace EyringKramer.Poisson

open Filter Topology

/-- Every bounded sequence in a real Hilbert space has a subsequence converging against every
continuous linear functional to evaluation at a single vector. -/
theorem hilbert_weak_subsequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Bornology.IsBounded (Set.range u)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ w : H,
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (u (s n))) atTop (𝓝 (L w)) := by
  obtain ⟨w, s, hs, hw⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isBounded
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := ℝ)) hu
  refine ⟨s, hs, w, fun L => ?_⟩
  exact ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip L).tendsto
    (toWeakSpace ℝ H w)).comp hw

/-- On a real Hilbert space, a bounded coercive bilinear form `a` and a continuous linear
load `F` give a unique solution to `a u v = F v` for all `v`. If `a` is symmetric,
that solution uniquely minimizes `v ↦ a v v / 2 - F v`. -/
theorem lax_milgram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : H →L[ℝ] H →L[ℝ] ℝ) (ha : IsCoercive a) (F : H →L[ℝ] ℝ) :
    ∃ u : H, (∀ v : H, a u v = F v) ∧
      (∀ w : H, (∀ v : H, a w v = F v) → w = u) ∧
      ((∀ v w : H, a v w = a w v) →
        (∀ v : H, (1 / 2 : ℝ) * a u u - F u ≤ (1 / 2 : ℝ) * a v v - F v) ∧
        ∀ w : H,
          (∀ v : H, (1 / 2 : ℝ) * a w w - F w ≤ (1 / 2 : ℝ) * a v v - F v) →
          w = u) := by
  let u := ha.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm F)
  have hu (v : H) : a u v = F v := by
    rw [← ha.continuousLinearEquivOfBilin_apply]
    dsimp only [u]
    rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  refine ⟨u, hu, ?_, ?_⟩
  · intro w hw
    apply ha.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro v
    rw [ha.continuousLinearEquivOfBilin_apply, ha.continuousLinearEquivOfBilin_apply]
    exact (hw v).trans (hu v).symm
  · intro hsymm
    have hgap (v : H) :
        (1 / 2 : ℝ) * a v v - F v - ((1 / 2 : ℝ) * a u u - F u) =
          (1 / 2 : ℝ) * a (v - u) (v - u) := by
      simp only [map_sub, sub_apply]
      rw [hsymm v u, hu v, hu u]
      ring
    obtain ⟨C, hC, hcoercive⟩ := ha
    have hnonneg (v : H) : 0 ≤ a v v :=
      (mul_nonneg (mul_nonneg hC.le (norm_nonneg v)) (norm_nonneg v)).trans (hcoercive v)
    constructor
    · intro v
      linarith only [hgap v, hnonneg (v - u)]
    · intro w hw
      have hdiag : a (w - u) (w - u) ≤ 0 := by
        linarith only [hgap w, hw u]
      have hzero : w - u = 0 := by
        by_contra hne
        have hnorm : 0 < ‖w - u‖ := norm_pos_iff.mpr hne
        have hpos := mul_pos (mul_pos hC hnorm) hnorm
        exact (not_lt_of_ge ((hcoercive (w - u)).trans hdiag)) hpos
      exact sub_eq_zero.mp hzero

end EyringKramer.Poisson

end
