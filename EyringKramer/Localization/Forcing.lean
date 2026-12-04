/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects

import EyringKramer.Localization.Cutoffs
import EyringKramer.Poisson.Coercivity
import EyringKramer.Setting.Assumptions
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Forcing bounds for the well cutoff
-/

public section

open Function MeasureTheory Set
open scoped ENNReal Laplacian RealInnerProductSpace

namespace EyringKramer.Localization

/-- The generator of the well cutoff is uniformly bounded and supported above level `b`. The Gibbs
weight on its support gives the exponentially small integral. -/
theorem cutoff_forcing_bounds {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (hU : ∀ x, 0 ≤ V.U x) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z)
    (θ : ℝ → ℝ) (hθ : IsScalarCutoff b c θ) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S ∧ S ⊆ {x | b ≤ V.U x} ∧
      ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1),
        tsupport (ekGenerator V ε (wellCutoff V c θ)) ⊆ S ∧
        (∀ x, |ekGenerator V ε (wellCutoff V c θ) x| ≤ C) ∧
        ((gibbs V ε) univ).toReal ≤ C ∧
        (∫ x, |ekGenerator V ε (wellCutoff V c θ) x| ∂gibbs V ε) ≤
          C * Real.exp (-b / (ε : ℝ)) ∧
        Real.sqrt ((gibbs V ε) univ).toReal *
          (eLpNorm (ekGenerator V ε (wellCutoff V c θ)) (2) (gibbs V ε)).toReal ≤ C := by
  let f := wellCutoff V c θ
  obtain ⟨hf, hfcompact, _, _, _, hderiv⟩ :=
    (exists_localization_cutoff V Tm b c hlevels).2 θ hθ
  have hUsmooth := (potential_assumptions V).smooth
  -- The first two derivatives vanish outside this fixed compact set.
  let S := tsupport f ∩ {x | b ≤ V.U x}
  have hcompact : IsCompact S :=
    hfcompact.inter_right (isClosed_le continuous_const hUsmooth.continuous)
  have hclosed := hcompact.isClosed
  have hderivS (n : ℕ) (hn : 0 < n) :
      support (iteratedFDeriv ℝ n f) ⊆ S :=
    fun _ hx => ⟨support_iteratedFDeriv_subset n hx, hderiv n hn hx⟩
  let drift := fun x => ⟪gradient V.U x, gradient f x⟫
  have hzero (ε : Ioc (0 : ℝ) 1) (x) (hx : x ∉ S) : ekGenerator V ε f x = 0 := by
    have h₁ := notMem_support.mp (fun h => hx (hderivS 1 Nat.one_pos h))
    have h₂ := notMem_support.mp (fun h => hx (hderivS 2 (Nat.succ_pos 1) h))
    have hgrad : gradient f x = 0 := by
      rw [TauCeti.gradient_eq_zero_iff]
      ext v
      simpa only [iteratedFDeriv_one_apply, zero_apply] using
        congrArg (fun A : EuclideanSpace ℝ (Fin d) [×1]→L[ℝ] ℝ => A (fun _ => v)) h₁
    rw [ekGenerator, TauCeti.laplacian_eq_traceL_iteratedFDeriv, h₂, map_zero, hgrad,
      inner_zero_right, mul_zero, sub_zero]
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hLap := hf₂.continuous_laplacian
  have hDrift : Continuous drift :=
    (hUsmooth.continuous_gradient (by simp)).inner (hf.continuous_gradient (by simp))
  obtain ⟨D, hD⟩ := hcompact.bddAbove_image (hLap.abs.add hDrift.abs).continuousOn
  let K := max D 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound (ε : Ioc (0 : ℝ) 1) (x) : |ekGenerator V ε f x| ≤ K := by
    by_cases hx : x ∈ S
    · have hε : |(ε : ℝ)| ≤ 1 := (abs_of_pos (noise_pos ε)).trans_le (noise_le_one ε)
      calc
        |ekGenerator V ε f x| ≤ |(ε : ℝ) * Δ f x| + |drift x| := by
          simpa only [ekGenerator, drift, Real.norm_eq_abs] using
            norm_sub_le ((ε : ℝ) * Δ f x) (drift x)
        _ ≤ |Δ f x| + |drift x| := by
          rw [abs_mul]
          exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hε) _
        _ ≤ D := hD ⟨x, hx, rfl⟩
        _ ≤ K := le_max_left _ _
    · simpa only [hzero ε x hx, abs_zero] using hK
  -- For a nonnegative potential, the Gibbs mass is largest at noise level one.
  let ε₁ : Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  have hmass₁ := Poisson.gibbs_mass_finite V ε₁
  let M := ((gibbs V ε₁) univ).toReal
  let W := (volume S).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hKW := mul_nonneg hK hW
  have hKM := mul_nonneg hK hM
  let C := 1 + K + M + K * W + K * M
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [hK, hM, hKW, hKM]
  refine ⟨S, hcompact, inter_subset_right, C, hC, ?_⟩
  intro ε
  let F := ekGenerator V ε f
  have hmassLE : (gibbs V ε) univ ≤ (gibbs V ε₁) univ := by
    have hμ : gibbs V ε ≤ gibbs V ε₁ := by
      rw [gibbs_eq_withDensity, gibbs_eq_withDensity]
      refine withDensity_mono (ae_of_all _ fun x =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      change -V.U x / (ε : ℝ) ≤ -V.U x / (1 : ℝ)
      rw [div_one, div_le_iff₀ (noise_pos ε)]
      simpa only [mul_one, neg_mul] using
        neg_le_neg (mul_le_mul_of_nonneg_left (noise_le_one ε) (hU x))
    exact hμ univ
  have hmass := ENNReal.toReal_mono hmass₁.ne hmassLE
  have hsupport : tsupport F ⊆ S := by
    refine closure_minimal (fun x hx => ?_) hclosed
    by_contra hxS
    exact hx (hzero ε x hxS)
  refine ⟨hsupport, fun x => (hbound ε x).trans ?_, hmass.trans ?_, ?_, ?_⟩
  · dsimp only [C]
    linarith only [hM, hKW, hKM]
  · dsimp only [C]
    linarith only [hK, hKW, hKM]
  · change (∫ x, |F x| ∂gibbs V ε) ≤ C * Real.exp (-b / (ε : ℝ))
    have hρmeas : Measurable (fun x => ENNReal.ofReal (gibbsDensity V ε x)) :=
      ENNReal.measurable_ofReal.comp (continuous_gibbsDensity V ε).measurable
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
          (fun x hx => abs_eq_zero.mpr (hzero ε x hx)),
      gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hρmeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hclosed.measurableSet]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul]
    calc
      (∫ x in S, gibbsDensity V ε x * |F x|) ≤
          (Real.exp (-b / (ε : ℝ)) * K) * W := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const hcompact.measure_lt_top fun x hx => ?_
        have hρpos := (gibbsDensity_pos V ε x).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρpos (abs_nonneg _))]
        have hρ : gibbsDensity V ε x ≤ Real.exp (-b / (ε : ℝ)) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.2) (noise_pos ε).le)
        exact mul_le_mul hρ (hbound ε x) (abs_nonneg _) (Real.exp_nonneg _)
      _ = (K * W) * Real.exp (-b / (ε : ℝ)) := by ring
      _ ≤ C * Real.exp (-b / (ε : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        dsimp only [C]
        linarith only [hK, hM, hKM]
  · have hF : Continuous F := (hLap.const_mul (ε : ℝ)).sub hDrift
    have hnorm := eLpNorm_le_of_ae_bound (p := 2) (μ := gibbs V ε)
      hF.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using hbound ε x)
    have hp : (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [hp] at hnorm
    have hfinite := (hmassLE.trans_lt hmass₁).ne
    have hL2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfinite)
        ENNReal.ofReal_ne_top) hnorm
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hK,
      ← Real.sqrt_eq_rpow] at hL2
    change Real.sqrt ((gibbs V ε) univ).toReal *
      (eLpNorm F 2 (gibbs V ε)).toReal ≤ C
    calc
      _ ≤ Real.sqrt ((gibbs V ε) univ).toReal *
          (Real.sqrt ((gibbs V ε) univ).toReal * K) :=
        mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _)
      _ = ((gibbs V ε) univ).toReal * K := by
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      _ ≤ M * K := mul_le_mul_of_nonneg_right hmass hK
      _ ≤ C := by
        rw [mul_comm M K]
        dsimp only [C]
        linarith only [hK, hM, hKW]

end EyringKramer.Localization

end
