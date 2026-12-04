/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.Capacity.PatchField

/-! # Energy of the trial patch

The uniform support and potential gap of the trial patch imply an exponential bound for its
energy.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

/--
For an admissible orientation, profile, separator, and transverse cutoff, the patch energy is
bounded by `C * ε * exp (-(V.U V.z + δ) / ε)` with a positive gap `δ`, uniformly for
`0 < ε ≤ 1`. The bound uses the volume of a fixed compact support and a uniform squared norm
bound.
-/
theorem patch_energy_exponentially_small {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1,
      energy V ε (patchField r ς p Z χ ε) ≤
        ENNReal.ofReal (C * (ε : ℝ) * Real.exp (-(V.U V.z + δ) / ε)) := by
  obtain ⟨M, δ, hδ, K, hK, hgap, hpatch⟩ :=
    (trial_gradient_patch_spec Tm r ς hς p hp Z χ hχ).2
  have hvolume : ENNReal.ofReal (volume.real K) = volume K :=
    ENNReal.ofReal_toReal (hK.measure_lt_top (μ := volume)).ne
  refine ⟨M ^ 2 * volume.real K, δ, hδ, fun ε => ?_⟩
  obtain ⟨hsupport, hbound, _⟩ := hpatch ε
  let Y := patchField r ς p Z χ ε
  let w := Real.exp (-(V.U V.z + δ) / ε)
  have hsupport' : (fun x => ‖Y x‖ₑ ^ 2).support ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero : Y x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hsupport h))
    apply hx
    change ‖Y x‖ₑ ^ 2 = 0
    rw [hzero, eNorm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hmass : gibbs V ε K ≤ ENNReal.ofReal w * volume K := by
    rw [gibbs_eq_withDensity, withDensity_apply _ hK.isClosed.measurableSet,
      ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (hgap hx)) (noise_pos ε).le
  have hnorm :
      (∫⁻ x, ‖Y x‖ₑ ^ 2 ∂gibbs V ε) ≤ ENNReal.ofReal (M ^ 2) * gibbs V ε K := by
    rw [← setLIntegral_eq_of_support_subset (μ := gibbs V ε) hsupport',
      ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro x _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
  change ENNReal.ofReal (ε : ℝ) * (∫⁻ x, ‖Y x‖ₑ ^ 2 ∂gibbs V ε) ≤
    ENNReal.ofReal (M ^ 2 * volume.real K * (ε : ℝ) * w)
  calc
    _ ≤ ENNReal.ofReal (ε : ℝ) * (ENNReal.ofReal (M ^ 2) * gibbs V ε K) :=
      mul_le_mul_right hnorm _
    _ ≤ ENNReal.ofReal (ε : ℝ) * (ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal w * volume K)) :=
      mul_le_mul_right (mul_le_mul_right hmass _) _
    _ = _ := by
      rw [ENNReal.ofReal_mul' (show 0 ≤ w from (Real.exp_pos _).le),
        ENNReal.ofReal_mul' (noise_pos ε).le, ENNReal.ofReal_mul (sq_nonneg M), hvolume]
      ac_rfl

end EyringKramer

end
