/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.RelativeFlatness
import EyringKramer.Time.CenterIdentity

/-!
# The mean hitting time as well mass divided by capacity

For sufficiently small mass balls, `wellMass Ba ε / (capacity Tm ε).toReal` approximates
every characterized mean hitting time with an exponentially small relative error,
uniformly on each compact subset of the starting well.
-/

public section

open Filter MeasureTheory Set Topology

namespace EyringKramer.Time

private theorem product_quotient_error {f b a δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hf : |f - 1| ≤ δ) (hb : |b - 1| ≤ δ) (ha : |a - 1| ≤ δ) :
    |f * b / a - 1| ≤ 8 * δ := by
  have haLower : (1 / 2 : ℝ) ≤ a := by
    linarith only [(abs_le.mp ha).1, hδ]
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) haLower
  have hbBound : |b| ≤ 2 := abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp hb).1, (abs_le.mp hb).2, hδ])
  calc
    |f * b / a - 1| = |f * b - a| / a := by
      rw [div_sub_one haPos.ne', abs_div, abs_of_pos haPos]
    _ ≤ (|f - 1| * |b| + (|b - 1| + |a - 1|)) / a := by
      apply div_le_div_of_nonneg_right _ haPos.le
      calc
        |f * b - a| = |(f - 1) * b + ((b - 1) - (a - 1))| := by
          congr 1
          ring
        _ ≤ |(f - 1) * b| + |(b - 1) - (a - 1)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add le_rfl (abs_sub (b - 1) (a - 1))
    _ ≤ (δ * 2 + (δ + δ)) / a := by
      apply div_le_div_of_nonneg_right _ haPos.le
      exact add_le_add (mul_le_mul hf hbBound (abs_nonneg _)
        ((abs_nonneg _).trans hf)) (add_le_add hb ha)
    _ ≤ (δ * 2 + (δ + δ)) / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith only [(abs_nonneg _).trans hf])
        (by norm_num) haLower
    _ = 8 * δ := by ring

/-- Uniformly on a compact subset of the starting well, every characterized mean hitting
time is the local well mass divided by capacity, up to an exponentially small relative error. -/
theorem mean_time_capacity_quotient {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ →
      (∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T →
            ∀ x ∈ K, |T x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤
              C * Real.exp (-c / ε)) := by
  obtain ⟨Cf, hCf, cf, hcf, εf, hεf, hflat⟩ :=
    Localization.mean_hitting_time_relative_flatness V Tm K hK hKA
  obtain ⟨r₀, hr₀, hcenter⟩ := mean_time_center_averaging V Tm
  refine ⟨r₀, hr₀, fun Ba hBa => ?_⟩
  obtain ⟨Ca, hCa, ca, hca, cb, hcb, εa, hεa, havg⟩ := hcenter Ba hBa
  let D := max Cf Ca
  let c := min cf (min ca cb)
  have hD : 0 < D := hCf.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hcf (lt_min hca hcb)
  have hdecay : Tendsto (fun e : ℝ => D * Real.exp (-c / e)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)).const_mul D
  obtain ⟨εs, hεs, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨8 * D, c, min εf (min εa εs), mul_pos (by norm_num) hD, hc,
    lt_min hεf (lt_min hεa hεs), fun ε hε T hT x hx => ?_⟩
  have hεas : (ε : ℝ) ≤ min εa εs := hε.trans (min_le_right _ _)
  have hδ : D * Real.exp (-c / (ε : ℝ)) ≤ 1 / 2 :=
    (hsmall ⟨ε.property.1, hεas.trans (min_le_right _ _)⟩).le
  have hRate (k : ℝ) (hk : c ≤ k) :
      Real.exp (-k / (ε : ℝ)) ≤ Real.exp (-c / (ε : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hk) ε.property.1.le)
  have hf := (hflat ε T hT (hε.trans (min_le_left _ _)) x hx).trans
    (mul_le_mul (le_max_left Cf Ca) (hRate cf (min_le_left _ _))
      (Real.exp_pos _).le hD.le)
  obtain ⟨h, g, η, _, _, _, _, hAverage, ha, hb⟩ :=
    havg ε (hεas.trans (min_le_left _ _)) T hT
  rw [← hAverage] at hb
  have ha' := ha.trans (mul_le_mul (le_max_right Cf Ca)
    (hRate ca ((min_le_right _ _).trans (min_le_left _ _))) (Real.exp_pos _).le hD.le)
  have hb' := hb.trans (mul_le_mul (le_max_right Cf Ca)
    (hRate cb ((min_le_right _ _).trans (min_le_right _ _))) (Real.exp_pos _).le hD.le)
  have haPos : 0 < (∫ y, T y ∂η) / (T V.mA * (capacity Tm ε).toReal) := by
    linarith only [(abs_le.mp ha').1, hδ]
  have hI := (div_ne_zero_iff.mp haPos.ne').1
  have hTzero := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp haPos.ne').2).1
  have hRewrite : T x * (capacity Tm ε).toReal / wellMass Ba ε =
      (T x / T V.mA) * ((∫ y, T y ∂η) / wellMass Ba ε) /
        ((∫ y, T y ∂η) / (T V.mA * (capacity Tm ε).toReal)) := by
    symm
    calc
      _ = (T x / T V.mA) *
          (((∫ y, T y ∂η) / wellMass Ba ε) /
            ((∫ y, T y ∂η) / (T V.mA * (capacity Tm ε).toReal))) :=
        mul_div_assoc _ _ _
      _ = (T x / T V.mA) * ((T V.mA * (capacity Tm ε).toReal) / wellMass Ba ε) := by
        rw [div_div_div_cancel_left₀ _ _ hI]
      _ = _ := by
        rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hTzero]
  rw [hRewrite]
  calc
    _ ≤ 8 * (D * Real.exp (-c / (ε : ℝ))) := product_quotient_error hδ hf hb' ha'
    _ = _ := by ring

end EyringKramer.Time

end
