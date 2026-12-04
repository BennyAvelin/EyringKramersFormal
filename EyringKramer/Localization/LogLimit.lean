/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Foundations.Gibbs
import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.Jensen
import EyringKramer.Localization.LocalEstimates
import EyringKramer.Localization.LogNormalization
import EyringKramer.Poisson.Poisson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Order.Monotone

/-! # The right limit of the logarithmic scale in the starting well
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace EyringKramer.Localization

/-- The regularized logarithmic scale converges to a positive scale as the regularization tends to
zero, and this scale normalizes the Poisson solution uniformly on the compact set. -/
theorem poisson_log_scale_limit {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) (c : ℝ) (hc : c < (b₁ - h₀) / 4) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(EuclideanSpace ℝ (Fin d), ℝ))
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_hT : IsWeakPoissonSolution Tm ε T g), (ε : ℝ) ≤ ε₀ →
      (∀ δ₁ > 0, ∀ δ₂ > 0, δ₁ ≤ δ₂ →
        poissonLogScale (wellSublevel V h₀) T δ₁ ≤ poissonLogScale (wellSublevel V h₀) T δ₂) ∧
      (∀ δ > 0, 0 < poissonLogScale (wellSublevel V h₀) T δ ∧
        poissonLogScale (wellSublevel V h₀) T δ ≤ (⨍ x in wellSublevel V h₀, T x) + δ) ∧
      ∃ k₀ > 0, Tendsto (poissonLogScale (wellSublevel V h₀) T) (𝓝[>] 0) (𝓝 k₀) ∧
        (ε : ℝ) / k₀ ≤ C * (ε : ℝ) ^ 2 * Real.exp (-(b₁ - h₀) / (ε : ℝ)) ∧
        ∀ x ∈ K, |T x / k₀ - 1| ≤ C * Real.exp (-c / (ε : ℝ)) := by
  let Δ := b₁ - h₀
  have hΔ : 0 < Δ := sub_pos.mpr hlevels.1
  obtain ⟨A, hA, hnorm⟩ :=
    poisson_log_normalization V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨B, hB, ε₁, hε₁, hflat⟩ :=
    normalized_poisson_pointwise_flatness V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ
  -- The gap between c and Δ/4 absorbs the power of the inverse noise.
  have hdecay := (isLittleO_exp_mul_rpow_of_lt ((d : ℝ) / 2)
    (show -(Δ / 4) < -c from neg_lt_neg hc)).eventuallyLE
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdecay
  let R₀ := max R 1
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
  let Q := wellSublevel V h₀
  have hQopen : IsOpen Q :=
    isOpen_wellSublevel V h₀
  have hmA : V.mA ∈ Q := hKQ (hKA (Or.inr (mem_singleton _)))
  obtain ⟨⟨θ, hθ⟩, hcutoff⟩ :=
    exists_flatness_cutoff V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨_, hχc, _, hχone, _⟩ := hcutoff θ hθ
  have hQcl : IsCompact (closure Q) :=
    isCompact_closure_wellSublevel V hχc hχone
  have hQpos : volume Q ≠ 0 := (hQopen.measure_pos volume ⟨V.mA, hmA⟩).ne'
  have hQfin : volume Q ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hQcl.measure_lt_top).ne
  let ν := ProbabilityTheory.cond volume Q
  let instConditionalProbability : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hQpos hQfin
  have havg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      (⨍ x in Q, f x) = ∫ x, f x ∂ν := setAverage_eq' volume f Q
  have hintegrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) :
      Integrable f ν :=
    ((hf.continuousOn.integrableOn_compact hQcl).mono_set subset_closure).smul_measure
      (ENNReal.inv_ne_top.mpr hQpos)
  let C := max A (B * (1 + A))
  refine ⟨C, hA.trans_le (le_max_left _ _), min ε₁ R₀⁻¹,
    lt_min hε₁ (inv_pos.mpr hR₀), ?_⟩
  intro ε T g hT hεsmall
  have hε := noise_pos ε
  have hε₁' : (ε : ℝ) ≤ ε₁ := hεsmall.trans (min_le_left _ _)
  have hεR : R ≤ (ε : ℝ)⁻¹ :=
    (le_max_left _ _).trans ((le_inv_comm₀ hε hR₀).mp (hεsmall.trans (min_le_right _ _)))
  obtain ⟨_, S, _, k, _, _, _, _, huniq, hSol, _⟩ :=
    (Poisson.poisson_variational_and_averaging V Tm).1 ε
  have hTS : (T : EuclideanSpace ℝ (Fin d) → ℝ) = S :=
    (T.continuous.ae_eq_iff_eq volume S.continuous).mp (huniq T g hT).1
  have hTnonneg : ∀ x, 0 ≤ T x := by
    rw [hTS]
    obtain ⟨_, _, _, _, hSnonneg⟩ := (isNonnegPoissonSolution_iff Tm ε S).mp hSol.1
    exact hSnonneg
  have hden (δ : ℝ) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) : 0 < T x + δ :=
    add_pos_of_nonneg_of_pos (hTnonneg x) hδ
  have hlog (δ : ℝ) (hδ : 0 < δ) : Integrable (poissonLog T δ) ν :=
    hintegrable _ ((T.continuous.add continuous_const).log fun x => (hden δ hδ x).ne')
  let scale := poissonLogScale Q T
  have hpos (δ : ℝ) : 0 < scale δ := Real.exp_pos _
  have hmono : MonotoneOn scale (Ioi 0) := by
    intro δ₁ hδ₁ δ₂ hδ₂ hle
    unfold scale poissonLogScale
    rw [havg, havg]
    exact Real.exp_le_exp.mpr <| integral_mono_ae (hlog δ₁ hδ₁) (hlog δ₂ hδ₂)
      (Eventually.of_forall fun x => Real.log_le_log (hden δ₁ hδ₁ x) (add_le_add_right hle _))
  have hupper (δ : ℝ) (hδ : 0 < δ) : scale δ ≤ (⨍ x in Q, T x) + δ := by
    have hexp (x : EuclideanSpace ℝ (Fin d)) : Real.exp (poissonLog T δ x) = T x + δ :=
      Real.exp_log (hden δ hδ x)
    have hTint := hintegrable _ T.continuous
    have hexpint : Integrable (fun x => Real.exp (poissonLog T δ x)) ν :=
      (hTint.add (integrable_const δ)).congr
        (Eventually.of_forall fun x => (Pi.add_apply _ _ x).trans (hexp x).symm)
    have hjensen := exponential_jensen ν (poissonLog T δ) (hlog δ hδ) hexpint
    rw [show scale δ = Real.exp (⨍ x in Q, poissonLog T δ x) from rfl, havg, havg]
    simpa only [hexp, integral_add hTint (integrable_const δ), integral_const,
      probReal_univ, one_smul] using hjensen
  let M := A * (ε : ℝ) * Real.exp (-Δ / (ε : ℝ))
  have hM : 0 < M := mul_pos (mul_pos hA hε) (Real.exp_pos _)
  have hinv (δ : ℝ) (hδ : 0 < δ) : (scale δ)⁻¹ ≤ M := (hnorm ε T g hT δ hδ).2
  have hlower : M⁻¹ ∈ lowerBounds (scale '' Ioi 0) := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact (inv_le_comm₀ (hpos δ) hM).mp (hinv δ hδ)
  let k₀ := sInf (scale '' Ioi 0)
  have hscale_nonempty : (scale '' Ioi 0).Nonempty :=
    (show (Ioi (0 : ℝ)).Nonempty from ⟨1, zero_lt_one⟩).image scale
  have hk₀ : 0 < k₀ :=
    (inv_pos.mpr hM).trans_le (le_csInf hscale_nonempty hlower)
  have hlim : Tendsto scale (𝓝[>] 0) (𝓝 k₀) := hmono.tendsto_nhdsGT ⟨M⁻¹, hlower⟩
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hforce : (ε : ℝ) / k₀ ≤ A * (ε : ℝ) ^ 2 * Real.exp (-Δ / (ε : ℝ)) := by
    have hkinv := le_of_tendsto (hlim.inv₀ hk₀.ne') (hδevent.mono fun δ hδ => hinv δ hδ)
    calc
      (ε : ℝ) / k₀ ≤ (ε : ℝ) * M := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hkinv hε.le
      _ = _ := by dsimp [M]; ring
  refine ⟨fun δ₁ hδ₁ δ₂ hδ₂ hle => hmono hδ₁ hδ₂ hle, fun δ hδ => ⟨hpos δ, hupper δ hδ⟩,
    k₀, hk₀, hlim, hforce.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Real.exp_nonneg _)
  have hpower : (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-Δ / (4 * (ε : ℝ))) ≤
      Real.exp (-c / (ε : ℝ)) := by
    have h := hR _ hεR
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at h
    have hscale : -(Δ / 4) * (ε : ℝ)⁻¹ = -Δ / (4 * (ε : ℝ)) := by
      field_simp
    rw [hscale, mul_comm (Real.exp _), ← neg_div, ← div_eq_mul_inv] at h
    exact h
  have hforce' : (ε : ℝ) / k₀ ≤ A * Real.exp (-c / (ε : ℝ)) := by
    have hsq : (ε : ℝ) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hε.le (noise_le_one ε) 2
    have hexp : Real.exp (-Δ / (ε : ℝ)) ≤ Real.exp (-c / (ε : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hc, hΔ]) hε.le)
    calc
      (ε : ℝ) / k₀ ≤ A * (ε : ℝ) ^ 2 * Real.exp (-Δ / (ε : ℝ)) := hforce
      _ ≤ A * Real.exp (-c / (ε : ℝ)) := by
        simpa only [mul_one] using
          mul_le_mul (mul_le_mul_of_nonneg_left hsq hA.le) hexp (Real.exp_nonneg _) (by positivity)
  intro x hx
  have hδlim : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (fun δ => |normalizedPoisson Q T δ x - 1|) (𝓝[>] 0)
      (𝓝 |T x / k₀ - 1|) := by
    simpa only [normalizedPoisson, add_zero, Pi.div_apply] using
      (((tendsto_const_nhds.add hδlim).div hlim hk₀.ne').sub tendsto_const_nhds).abs
  have hright : Tendsto (fun δ => B * ((ε : ℝ) ^ (-(d : ℝ) / 2) *
      Real.exp (-Δ / (4 * (ε : ℝ))) + (ε : ℝ) / scale δ)) (𝓝[>] 0)
      (𝓝 (B * ((ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-Δ / (4 * (ε : ℝ))) + (ε : ℝ) / k₀))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div hlim hk₀.ne')).const_mul B
  calc
    |T x / k₀ - 1| ≤ B * ((ε : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp (-Δ / (4 * (ε : ℝ))) + (ε : ℝ) / k₀) :=
      le_of_tendsto_of_tendsto hleft hright (hδevent.mono fun δ hδ =>
        hflat ε T g hT hε₁' δ hδ x hx)
    _ ≤ B * (Real.exp (-c / (ε : ℝ)) + A * Real.exp (-c / (ε : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hpower hforce') hB.le
    _ = B * (1 + A) * Real.exp (-c / (ε : ℝ)) := by ring
    _ ≤ C * Real.exp (-c / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

end EyringKramer.Localization

end
