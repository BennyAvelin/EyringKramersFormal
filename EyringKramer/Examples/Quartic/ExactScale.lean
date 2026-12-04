/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactCoordinates
public import EyringKramer.Examples.Quartic.ExactProfile
public import EyringKramer.Capacity.AccessResistance
import EyringKramer.Examples.Quartic.IntegralExpansions

/-!
# Comparison of the exact capacity scale with the Gaussian saddle scale

The exact capacity normalization is compared with the Gaussian saddle scale to
transfer the exponentially small access-resistance bound to `capacityLeading`.
-/

public noncomputable section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The truncated exact normalization retains a fixed fraction of the Gaussian mass. -/
theorem sqrt_div_saddleIntegral_le (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      Real.sqrt (2 * Real.pi * ε) / saddleIntegral ℓ ε ≤ 2 := by
  obtain ⟨C, η, hC, hη, h⟩ := two_integral_expansions ℓ
  refine ⟨min η (1 / (2 * C)), lt_min hη (by positivity), fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have herr := (h ε (hεsmall.trans (min_le_left _ _))).1
  have hsmall : C * (ε : ℝ) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (mul_pos two_pos hC)).mp
      (hεsmall.trans (min_le_right _ _))
    linarith only [hh]
  have hpow : (ε : ℝ) ^ 3 ≤ ε := by
    calc
      _ = (ε : ℝ) * (ε : ℝ) ^ 2 := by ring
      _ ≤ (ε : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le ε.property.2) hε.le
      _ = _ := mul_one _
  have hratio : 1 / 2 ≤ saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε) := by
    have hlo := (abs_le.mp herr).1
    have herror := (mul_le_mul_of_nonneg_left hpow hC.le).trans hsmall
    have hsq : 0 ≤ (ε : ℝ) ^ 2 := sq_nonneg _
    linarith only [hlo, herror, hε, hsq]
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hε)
  have hJ := (exact_profile_spec ℓ ε).1
  have hinv : Real.sqrt (2 * Real.pi * (ε : ℝ)) / saddleIntegral ℓ ε ≤ 2 := by
    apply (div_le_iff₀ hJ).mpr
    have hh := (le_div_iff₀ hroot).mp hratio
    linarith only [hh]
  exact hinv

/-- The exact capacity factor is bounded by twice the Gaussian factor at small noise. -/
theorem capacityLeading_le_saddleK (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      capacityLeading ℓ ε ≤ 2 * saddleK V ε := by
  obtain ⟨ε₀, hε₀, h⟩ := sqrt_div_saddleIntegral_le ℓ
  refine ⟨ε₀, hε₀, fun ε hεsmall => ?_⟩
  have hinv := h ε hεsmall
  have hε := ε.property.1
  rw [(exact_saddle_normalizations V hU hA Tm ε).2.2]
  unfold capacityLeading
  calc
    _ = ((ε : ℝ) * Real.exp (-1 / (4 * ε))) *
        (Real.sqrt (2 * Real.pi * ε) / saddleIntegral ℓ ε) := by ring
    _ ≤ ((ε : ℝ) * Real.exp (-1 / (4 * ε))) * 2 :=
      mul_le_mul_of_nonneg_left hinv (mul_nonneg hε.le (Real.exp_pos _).le)
    _ = _ := mul_comm _ _

/-- For sufficiently small neck scales and noise, the access resistance times
`capacityLeading ℓ ε` is exponentially small, for each fixed `ℓ`. -/
theorem exact_access_resistance_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
      ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      ∀ ℓ : Ioo (0 : ℝ) (1 / 2), ∃ C c ε₀ : ℝ,
        0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
            ENNReal.ofReal (capacityLeading ℓ ε) ≤
              ENNReal.ofReal (C * Real.exp (-c / ε)) := by
  obtain ⟨r₀, hr₀, h⟩ := access_resistance_exponentially_small Tm
  refine ⟨r₀, hr₀, fun r hr ς hς T χ hχ ℓ => ?_⟩
  obtain ⟨_, _, A, c, η, hc, hη, haccess⟩ := h r hr ς hς T χ hχ
  obtain ⟨η', hη', hscale⟩ := capacityLeading_le_saddleK V hU hA Tm ℓ
  refine ⟨2 * |A| + 1, c, min η η', by positivity, hc, lt_min hη hη',
    fun ε hεsmall => ?_⟩
  have hbound := (haccess ε (hεsmall.trans (min_le_left _ _))).2.2
  have hK : 0 ≤ saddleK V ε := by
    rw [(exact_saddle_normalizations V hU hA Tm ε).2.2]
    exact mul_nonneg ε.property.1.le (Real.exp_pos _).le
  calc
    _ ≤ flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
        ENNReal.ofReal (2 * saddleK V ε) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (hscale ε (hεsmall.trans (min_le_right _ _)))) _
    _ = (flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
        ENNReal.ofReal (saddleK V ε)) * ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_mul' hK]
      ac_rfl
    _ ≤ ENNReal.ofReal (A * Real.exp (-c / ε)) * ENNReal.ofReal 2 :=
      mul_le_mul_left hbound _
    _ = ENNReal.ofReal (2 * (A * Real.exp (-c / ε))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ac_rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hh : 2 * A ≤ 2 * |A| + 1 := by linarith only [le_abs_self A]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)

end EyringKramer.Quartic

end
