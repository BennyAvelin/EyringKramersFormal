/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Capacity.AccessResistance
import EyringKramer.Capacity.NeckResistance
import EyringKramer.Capacity.Thomson
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.Passage.SaddlePassage
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-! # First-order lower bound for capacity

The neck and access resistance estimates, combined with Thomson’s inequality, bound capacity
from below by the saddle prefactor with a relative correction of order `ε`.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/--
The total tube-current resistance is bounded by the sum of its neck and access resistances,
since the current vanishes outside their union.
-/
private theorem flowResistance_le_neck_add_access {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) (r : {r : ℝ // IsNeckScale V r}) {ς : ℝ}
    (hς : IsWellAOrientation V ς) (T : AccessTube V Tm r ς)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ε : Ioc (0 : ℝ) 1) :
    flowResistance V ε (tubeCurrent r T χ ε) univ ≤
      flowResistance V ε (tubeCurrent r T χ ε) (neck V r) +
        flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) := by
  let j := tubeCurrent r T χ ε
  let f := fun x => ENNReal.ofReal (Real.exp (V.U x / ε)) * ‖j x‖ₑ ^ 2
  have hcurrent := (tube_current_spec Tm r ς hς T χ hχ ε).2.2
  have hsupp : f.support ⊆ neck V r ∪ T.Ψ '' accessParameterSet T := by
    refine Function.support_subset_iff'.2 fun x hx => ?_
    suffices hzero : j x = 0 by simp only [f, hzero, eNorm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero]
    by_cases hTube : x ∈ tubeImage T
    · obtain ⟨q, rfl⟩ := hTube
      have hs : q.val.1 ∈ neckI V r := by
        by_contra hs
        exact hx (Or.inr ⟨q, ⟨q.property, hs⟩, rfl⟩)
      have hy : q.val.2 ∉ neckY V r := by
        intro hy
        apply hx
        left
        change T.Ψ q.val ∈ neck V r
        rw [T.eq_saddleChart q ⟨subset_closure hs, subset_closure hy⟩]
        have hsub : saddleChart V ς q - V.z =
            (q.val.1 * ς) • saddleAxis V + (q.val.2 : EuclideanSpace ℝ (Fin d)) := by
          rw [saddleChart, add_assoc, add_sub_cancel_left]
        have hlong : saddleS V (saddleChart V ς q) = q.val.1 * ς := by
          rw [saddleS, hsub, add_comm]
          exact TauCeti.inner_add_smul _ (saddleAxis_spec V).2.1 q.val.2 (q.val.1 * ς)
        have htrans : saddleY V (saddleChart V ς q) = q.val.2 := by
          rw [saddleY, hlong, hsub, add_sub_cancel_left]
        change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 4 * (r : ℝ) ∧
          saddleTransQuad V (saddleY V (saddleChart V ς q)) < (r : ℝ)
        rw [hlong, htrans]
        refine ⟨?_, hy⟩
        have hsign : ς ^ 2 = 1 := by
          rcases hς.1 with h | h <;> norm_num [h]
        have hquad : saddleLongQuad V (q.val.1 * ς) = saddleLongQuad V q.val.1 := by
          rw [saddleLongQuad, saddleLongQuad, mul_pow, hsign, mul_one]
        rw [hquad]
        exact hs
      have hχzero : χ q.val.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2.1 h))
      change tubeCurrent r T χ ε (T.Ψ q) = 0
      simp only [hcurrent.1 q, transverseFluxDensity, hχzero, zero_mul, zero_div, zero_smul]
    · exact hcurrent.2.1 x hTube
  change (ENNReal.ofReal (ε : ℝ))⁻¹ * (∫⁻ x in univ, f x) ≤
    (ENNReal.ofReal (ε : ℝ))⁻¹ * (∫⁻ x in neck V r, f x) +
      (ENNReal.ofReal (ε : ℝ))⁻¹ * (∫⁻ x in T.Ψ '' accessParameterSet T, f x)
  rw [Measure.restrict_univ, ← setLIntegral_eq_of_support_subset hsupp, ← mul_add]
  exact mul_le_mul_right (lintegral_union_le f _ _) _

/--
For sufficiently small positive noise, `capacity Tm ε` is at least
`ENNReal.ofReal (saddleK V ε * (1 - C * ε))` for a constant `C` depending on the terminal pair
and potential.
-/
theorem capacity_first_order_lower {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ENNReal.ofReal (saddleK V ε * (1 - C * ε)) ≤ capacity Tm ε := by
  obtain ⟨rN, hrN, hneck⟩ := neck_resistance_asymptotic Tm
  obtain ⟨rA, hrA, haccess⟩ := access_resistance_exponentially_small Tm
  obtain ⟨rP, hrP, hpassage⟩ := exists_saddle_passage Tm
  let ρ := min (min rN rA) rP
  have hρ : 0 < ρ := lt_min (lt_min hrN hrA) hrP
  obtain ⟨hr, _, ⟨ς, hς, ⟨T⟩, _⟩, _⟩ := hpassage ρ ⟨hρ, min_le_right _ _⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hr⟩
  obtain ⟨χ, hχ⟩ := (exists_transverse_cutoff V r).1
  obtain ⟨hneck_eq, CN, εN, hεN, hneck_err⟩ :=
    hneck r ((min_le_left _ _).trans (min_le_left _ _)) ς hς T χ hχ
  obtain ⟨_, _, CA, c, εA, hc, hεA, haccess_err⟩ :=
    haccess r ((min_le_left _ _).trans (min_le_right _ _)) ς hς T χ hχ
  let C := |CN| + |CA| / c
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) hc.le)
  have hC' : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  refine ⟨C, min (min εN εA) (1 / (C + 1)),
    lt_min (lt_min hεN hεA) (one_div_pos.mpr hC'), fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hN := hneck_err ε (hεsmall.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hA := (haccess_err ε (hεsmall.trans ((min_le_left _ _).trans (min_le_right _ _)))).2.2
  have hK : 0 ≤ saddleK V ε := by
    unfold saddleK saddleZ saddleI
    exact div_nonneg
      (mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (integral_nonneg fun _ => by positivity))
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hneck_bound : flowResistance V ε (tubeCurrent r T χ ε) (neck V r) *
      ENNReal.ofReal (saddleK V ε) ≤ ENNReal.ofReal (1 + |CN| * ε) := by
    rw [hneck_eq ε, ← ENNReal.ofReal_mul' hK]
    apply ENNReal.ofReal_le_ofReal
    have h := (le_of_abs_le hN).trans (mul_le_mul_of_nonneg_right (le_abs_self CN) hε.le)
    linarith only [h]
  have hexp := exp_neg_div_le_div hc hε
  have haccess_bound : flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
      ENNReal.ofReal (saddleK V ε) ≤ ENNReal.ofReal ((|CA| / c) * ε) := by
    apply hA.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ |CA| * Real.exp (-c / (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |CA| * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = _ := by ring
  let R := flowResistance V ε (tubeCurrent r T χ ε) univ
  have hR : R * ENNReal.ofReal (saddleK V ε) ≤ ENNReal.ofReal (1 + C * ε) := by
    apply (mul_le_mul_left (flowResistance_le_neck_add_access Tm r hς T χ hχ ε) _).trans
    rw [add_mul]
    refine (add_le_add hneck_bound haccess_bound).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C]
    ring
  have hsmall : (ε : ℝ) ≤ 1 / (C + 1) := hεsmall.trans (min_le_right _ _)
  have hfactor : 0 ≤ 1 - C * (ε : ℝ) := by
    have h := (le_div_iff₀ hC').mp hsmall
    linarith only [h, hε]
  refine le_trans ?_ (capacity_thomson_lower Tm r ς hς T χ hχ ε)
  change ENNReal.ofReal (saddleK V ε * (1 - C * ε)) ≤ R⁻¹
  apply ENNReal.le_inv_iff_mul_le.mpr
  calc
    _ = (R * ENNReal.ofReal (saddleK V ε)) * ENNReal.ofReal (1 - C * ε) := by
      rw [ENNReal.ofReal_mul' hfactor]
      ac_rfl
    _ ≤ ENNReal.ofReal (1 + C * ε) * ENNReal.ofReal (1 - C * ε) :=
      mul_le_mul_left hR _
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_mul' hfactor, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [sq_nonneg (C * (ε : ℝ))]

end EyringKramer

end
