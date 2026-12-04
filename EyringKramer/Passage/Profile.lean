/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.SaddleCoordinates
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of the neck profile

Rescaling the smooth transition from `[0, 1]` to `[-j, j]` and reflecting its values
gives a decreasing profile. Its derivative is strictly negative in the open interval.
-/

public noncomputable section

open Set

namespace EyringKramer

private theorem smoothTransition_deriv_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  have hf := expNegInvGlue.hasDerivAt x
  have hg := (expNegInvGlue.hasDerivAt (1 - x)).comp x
    ((hasDerivAt_id x).const_sub 1)
  have hd : HasDerivAt Real.smoothTransition _ x :=
    hf.fun_div (hf.add hg) (Real.smoothTransition.pos_denom x).ne'
  rw [hd.deriv]
  have hnum :
      x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
          expNegInvGlue x *
            (x⁻¹ ^ 2 * expNegInvGlue x +
              (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * -1) =
        (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * expNegInvGlue x * expNegInvGlue (1 - x) := by
    ring
  rw [hnum]
  have ha := expNegInvGlue.pos_of_pos hx.1
  have hb := expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2)
  have hc : 0 < x⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hx.1)
  exact div_pos
    (mul_pos (mul_pos (add_pos_of_pos_of_nonneg hc (sq_nonneg _)) ha) hb)
    (sq_pos_of_pos (Real.smoothTransition.pos_denom x))

private theorem smoothTransition_strictMonoOn :
    StrictMonoOn Real.smoothTransition (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    Real.smoothTransition.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  exact smoothTransition_deriv_pos hx

/-- For every `j > 0`, a smooth nonincreasing profile with values in `[0, 1]`,
equal to one on `(-∞, -j]`, zero on `[j, ∞)`, strictly decreasing on `[-j, j]`,
with value `1/2` and
negative derivative at zero. -/
theorem exists_isNeckProfile {j : ℝ} (hj : 0 < j) : ∃ p : ℝ → ℝ, IsNeckProfile j p := by
  let a : ℝ → ℝ := fun s => (j - s) / (2 * j)
  have hden : 0 < 2 * j := mul_pos (by norm_num) hj
  have ha : Antitone a := by
    intro s t hst
    exact (div_le_div_iff_of_pos_right hden).mpr (sub_le_sub_left hst j)
  have hmem : ∀ s ∈ Icc (-j) j, a s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    constructor
    · exact div_nonneg (sub_nonneg.mpr hs.2) hden.le
    · apply (div_le_one hden).mpr
      linarith only [hs.1]
  have ha0 : a 0 = 1 / 2 := by
    dsimp [a]
    field_simp
    ring
  refine ⟨fun s => Real.smoothTransition (a s), ?_⟩
  refine ⟨?_, Real.smoothTransition.monotone.comp_antitone ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by dsimp [a]; fun_prop)
  · intro s
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    apply (one_le_div hden).mpr
    linarith only [hs]
  · intro s hs
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hs) hden.le)
  · intro s hs t ht hst
    apply smoothTransition_strictMonoOn (hmem t ht) (hmem s hs)
    exact (div_lt_div_iff_of_pos_right hden).mpr (sub_lt_sub_left hst j)
  · change Real.smoothTransition (a 0) = 1 / 2
    rw [ha0, Real.smoothTransition.half]
  · have harg : HasDerivAt a (-1 / (2 * j)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub j).div_const (2 * j)
    have hbase : HasDerivAt Real.smoothTransition 2 (a 0) := by
      rw [ha0]
      exact Real.smoothTransition.hasDerivAt_half
    change deriv (Real.smoothTransition ∘ a) 0 < 0
    rw [(hbase.comp 0 harg).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hden)

end EyringKramer

end
