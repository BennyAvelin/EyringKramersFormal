/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Frozen.Defs.SaddleI
import EyringKramer.Geometry.HighPaths
import EyringKramer.Geometry.LowPathLength
import EyringKramer.Geometry.CommonNeck
import EyringKramer.Passage.Profile
import EyringKramer.Setting.SaddleTaylor

/-!
# The lower bound for weighted distance

Choose a common neck and a fixed energy threshold. A joining path either reaches
that threshold and pays the high-path cost, or stays below it and pays the
longitudinal envelope cost. Take the infimum over all joining paths.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

/-- Every joining path, and hence the weighted distance, has the saddle Gaussian
lower bound with a relative error of order temperature. -/
theorem weightedDist_lower {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ → γ 0 ∈ Tm.A →
        γ 1 ∈ Tm.B →
        ENNReal.ofReal ((Real.exp (V.U V.z / ε) * saddleI V ε) * (1 - K * ε)) ≤
          pathWeightedLength V ε γ 0 1) ∧
      ENNReal.ofReal ((Real.exp (V.U V.z / ε) * saddleI V ε) * (1 - K * ε)) ≤
        weightedDist Tm ε := by
  obtain ⟨C, _, rₗ, hrₗ, hlow⟩ := low_path_envelope_integral_lower Tm
  obtain ⟨_, _, rₙ, hrₙ, hneck⟩ := exists_common_geometry_neck Tm
  let ρ := min rₗ rₙ
  have hρ : 0 < ρ := lt_min hrₗ hrₙ
  obtain ⟨hscale, _, _, _, _, ς, hς, _, hsep⟩ :=
    hneck ρ ⟨hρ, min_le_right _ _⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hscale⟩
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr
    (div_pos hρ (mul_pos (by norm_num) (saddle_precision_posDef V).1.1))
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hsep p hp
  let δ := min Z.δs (103 * (r : ℝ) / 128) / 2
  have hδbase : 0 < min Z.δs (103 * (r : ℝ) / 128) :=
    lt_min Z.δs_pos (by positivity)
  have hδ : 0 < δ := half_pos hδbase
  have hδsmall : δ < min Z.δs (103 * (r : ℝ) / 128) := half_lt_self hδbase
  obtain ⟨Kₗ, εₗ, hεₗ, hintegral, hcross⟩ :=
    hlow r (min_le_left _ _) ς hς p hp Z δ hδ hδsmall
  obtain ⟨_, _, εₕ, hεₕ, _, hhigh⟩ := high_path_weighted_length_lower Tm δ hδ
  let K := max Kₗ 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨K, min εₗ εₕ, lt_min hεₗ hεₕ, fun ε hεsmall => ?_⟩
  have hεlow := hεsmall.trans (min_le_left _ _)
  have hεhigh := hεsmall.trans (min_le_right _ _)
  have hM : 0 ≤ Real.exp (V.U V.z / ε) * saddleI V ε :=
    mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ => Real.exp_nonneg _)
  have hpaths : ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ →
      γ 0 ∈ Tm.A → γ 1 ∈ Tm.B →
      ENNReal.ofReal ((Real.exp (V.U V.z / ε) * saddleI V ε) * (1 - K * ε)) ≤
        pathWeightedLength V ε γ 0 1 := by
    intro γ hγ hA hB
    by_cases hhit : ∃ t ∈ Icc (0 : ℝ) 1, V.U (γ t) = V.U V.z + δ
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hhigh ε hεhigh γ hγ hA hB hhit).2
      exact mul_le_of_le_one_right hM (sub_le_self _ (mul_nonneg hK ε.property.1.le))
    · have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
        simpa only [uIcc_of_le zero_le_one] using hγ.absolutelyContinuousOnInterval.continuousOn
      have hUcont := V.isEKPotential.smooth.continuous.comp_continuousOn hcont
      have hstart : V.U (γ 0) < V.U V.z + δ :=
        (connectedComponentIn_subset {x | V.U x < V.U V.z} V.mA
          (Tm.subset_wellA hA)).trans (lt_add_of_pos_right _ hδ)
      have hbelow : ∀ t ∈ Icc (0 : ℝ) 1, V.U (γ t) < V.U V.z + δ := by
        intro t ht
        by_contra! hle
        obtain ⟨s, hs, hslevel⟩ := intermediate_value_Icc ht.1
          (hUcont.mono (Icc_subset_Icc_right ht.2)) ⟨hstart.le, hle⟩
        exact hhit ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, hslevel⟩
      obtain ⟨a, b, _, _, _, _, _, _, hlength⟩ := hcross γ hγ hA hB hbelow
      obtain ⟨hab, hwhole⟩ := hlength ε hεlow
      refine (ENNReal.ofReal_le_ofReal ?_).trans ((hintegral ε hεlow).trans
        (hab.trans hwhole))
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) ε.property.1.le) 1)
        hM
  refine ⟨hpaths, ?_⟩
  rw [weightedDist_eq_iInf_pathWeightedLength]
  exact le_iInf₂ fun γ hγ => hpaths γ hγ.1 hγ.2.1 hγ.2.2

end EyringKramer

end
