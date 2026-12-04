/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactNeckIntegral
public import EyringKramer.Capacity.NeckResistance
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Examples.Quartic.Admissibility

/-!
# Exact-profile resistance in the straight quartic neck

The unit-current resistance in the straight neck has the exact quartic normalization
up to exponential relative error: its product with `capacityLeading` tends to one.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The straight-neck resistance has exponential relative error in the exact scale. -/
theorem exact_neck_resistance_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
      ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      ∀ ℓ : Ioo (0 : ℝ) (1 / 2), (ℓ : ℝ) = neckj V r →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          flowResistance V ε (tubeCurrent r T χ ε) (neck V r) ≠ ⊤ ∧
          |(flowResistance V ε (tubeCurrent r T χ ε) (neck V r)).toReal *
            capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨rN, hrN, hneck⟩ := neck_resistance_asymptotic Tm
  refine ⟨min rN (1 / 64), lt_min hrN (by norm_num),
    fun r hr ς hς T χ hχ ℓ hℓ => ?_⟩
  obtain ⟨hraw, _⟩ := hneck r (hr.trans (min_le_left _ _)) ς hς T χ hχ
  obtain ⟨A, a, η, hApos, ha, hη, hlong⟩ := exact_neck_integral_relative V hU hA r
    (hr.trans (min_le_right _ _)) ℓ hℓ
  obtain ⟨_, B, b, hb, hcut⟩ := (exists_transverse_cutoff V r).2 χ hχ
  let D := A + |B| + 1
  let c := min a b
  have hD : 0 < D := by dsimp only [D]; positivity
  have hc : 0 < c := lt_min ha hb
  have hAD : A ≤ D := by dsimp only [D]; linarith only [abs_nonneg B]
  have hBD : B ≤ D := by dsimp only [D]; linarith only [le_abs_self B, hApos]
  refine ⟨24 * D, c, min η (c / (2 * D)), by positivity, hc,
    lt_min hη (by positivity), fun ε hεsmall => ?_⟩
  let K := capacityLeading ℓ ε
  let I := ∫ s in neckI V r, Real.exp ((well s - 1 / 4) / ε)
  let Q := ∫ y in neckY V r, χ y ^ 2 * Real.exp (-saddleTransQuad V y / ε)
  let N := cutoffNormalization V r χ ε
  let Z := Real.sqrt (2 * Real.pi * (ε : ℝ))
  let t := I / saddleIntegral ℓ ε
  let v := Q / Z
  let u := N / Z
  let q := Real.exp (-c / ε)
  have hε := ε.property.1
  have hZ : 0 < Z := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hε)
  have hJ := (exact_profile_spec ℓ ε).1
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hQ : 0 ≤ Q := integral_nonneg fun _ => by positivity
  have hN : 0 < N := (tube_current_spec Tm r ς hς T χ hχ ε).1
  have hK : 0 < K := capacityLeading_pos ℓ ε
  have hq : 0 < q := Real.exp_pos _
  have hwiden {X d : ℝ} (hXD : X ≤ D) (hcd : c ≤ d) :
      X * Real.exp (-d / ε) ≤ D * q := by
    exact mul_le_mul hXD
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hcd) hε.le))
      (Real.exp_pos _).le hD.le
  have ht : |t - 1| ≤ D * q := (hlong ε (hεsmall.trans (min_le_left _ _))).trans
    (hwiden hAD (min_le_left _ _))
  have hv : |v - 1| ≤ D * q := by
    have hh := (hcut ε).1 2 le_rfl
    rw [(exact_saddle_normalizations V hU hA Tm ε).2.1] at hh
    exact hh.trans (hwiden hBD (min_le_right _ _))
  have hu : |u - 1| ≤ D * q := by
    have hh := (hcut ε).1 1 (by norm_num)
    simp only [pow_one] at hh
    rw [(exact_saddle_normalizations V hU hA Tm ε).2.1] at hh
    exact hh.trans (hwiden hBD (min_le_right _ _))
  have hsmall : D * q ≤ 1 / 2 := by
    have hqε : q ≤ (ε : ℝ) / c := exp_neg_div_le_div hc hε
    have hεc := (le_div_iff₀ (mul_pos two_pos hD)).mp
      (hεsmall.trans (min_le_right _ _))
    calc
      _ ≤ D * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left hqε hD.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hc).mpr
        nlinarith only [hεc]
  have hnear (x : ℝ) (hx : |x - 1| ≤ D * q) : 1 / 2 ≤ x ∧ |x| ≤ 2 := by
    have hh := abs_le.mp (hx.trans hsmall)
    constructor
    · linarith only [hh.1]
    · rw [abs_of_nonneg (by linarith only [hh.1])]
      linarith only [hh.2]
  obtain ⟨hupos, huabs⟩ := hnear u hu
  have hvabs := (hnear v hv).2
  have hu0 : u ≠ 0 := by linarith only [hupos]
  have husq : 1 / 4 ≤ u ^ 2 := by nlinarith only [hupos]
  have husqerr : |u ^ 2 - 1| ≤ 3 * (D * q) := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul]
    have hub : |u + 1| ≤ 3 :=
      (abs_add_le u 1).trans (by rw [abs_one]; linarith only [huabs])
    exact (mul_le_mul hu hub (abs_nonneg _) (mul_nonneg hD.le hq.le)).trans_eq (by ring)
  have hphase (s : ℝ) (y : (ℝ ∙ saddleAxis V)ᗮ) :
      χ y ^ 2 * Real.exp (-(saddleLongQuad V s + saddleTransQuad V y) / ε) *
        Real.exp (saddleRemainder V (saddleChart V ς (s, y)) / ε) =
      Real.exp ((well s - 1 / 4) / ε) *
        (χ y ^ 2 * Real.exp (-saddleTransQuad V y / ε)) := by
    rw [exact_chart_remainder V hU hA ς hς.1, saddleLongQuad,
      (exact_saddle_data V hU hA).1]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    unfold well
    ring
  have hint : (∫ s in neckI V r, ∫ y in neckY V r,
      χ y ^ 2 * Real.exp (-(saddleLongQuad V s + saddleTransQuad V y) / ε) *
        Real.exp (saddleRemainder V (saddleChart V ς (s, y)) / ε)) = I * Q := by
    simp_rw [hphase, integral_const_mul]
    exact integral_mul_const _ _
  have hres : flowResistance V ε (tubeCurrent r T χ ε) (neck V r) =
      ENNReal.ofReal (Real.exp (V.U V.z / ε) / ((ε : ℝ) * N ^ 2) * (I * Q)) := by
    rw [hraw ε, hint]
  have hnonneg : 0 ≤ Real.exp (V.U V.z / ε) / ((ε : ℝ) * N ^ 2) * (I * Q) := by
    positivity
  refine ⟨hres ▸ ENNReal.ofReal_ne_top, ?_⟩
  have hratio : (flowResistance V ε (tubeCurrent r T χ ε) (neck V r)).toReal * K =
      t * v / u ^ 2 := by
    rw [hres, ENNReal.toReal_ofReal hnonneg]
    obtain ⟨_, _, _, _, _, _, _, hval, _⟩ := small_terminals.2 V hU hA
    dsimp only [K, capacityLeading, t, v, u, Z]
    rw [hval, show (1 / 4 : ℝ) / (ε : ℝ) = 1 / (4 * ε) by ring,
      neg_div, Real.exp_neg]
    field_simp [hε.ne', hN.ne', hJ.ne', hZ.ne', Real.exp_ne_zero]
  rw [hratio, show t * v / u ^ 2 - 1 =
    ((t - 1) * v + (v - 1) - (u ^ 2 - 1)) / u ^ 2 by field_simp [hu0]; ring,
    abs_div, abs_of_nonneg (sq_nonneg u)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hu0)).mpr
  calc
    _ ≤ |(t - 1) * v| + |v - 1| + |u ^ 2 - 1| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (D * q) * 2 + D * q + 3 * (D * q) := by
      rw [abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul ht hvabs (abs_nonneg _) (mul_nonneg hD.le hq.le)) hv) husqerr
    _ = (24 * D * q) * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left husq (by positivity)

end EyringKramer.Quartic

end
