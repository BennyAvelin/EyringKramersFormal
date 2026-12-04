/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Defs

import EyringKramer.GaussianIntegration.Ratios
import EyringKramer.GaussianIntegration.Tails
import EyringKramer.GaussianIntegration.ExpBounds
import TauCeti.Topology.Algebra.QuadraticForm.Continuity
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Gaussian integration with a fixed cutoff

Combine the normalized mean, symmetric remainder, quartic refinement and tail estimates
with one smallness threshold for the Gaussian domain.
-/

public section

open MeasureTheory Set

namespace EyringKramer

/-- The domination hypothesis makes each signed Gaussian perturbation at most one on
 the bounded domain, hence integrable there. -/
private theorem integrableOn_signed_gaussian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (D : Set E) (hD : IsGaussianDomain D)
    (R : E → ℝ) (hR : AEStronglyMeasurable R (μ.restrict D))
    (hsmall : ∀ x ∈ D, |R x| ≤ F x / 4) {σ ε : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) :
    IntegrableOn (fun x ↦ Real.exp (-F x / ε) * Real.exp (σ * R x / ε)) D μ := by
  let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have hw := (F.continuous.neg.div_const ε).rexp.aestronglyMeasurable
    (μ := μ.restrict D)
  have ht : AEMeasurable (fun x ↦ Real.exp (σ * R x / ε)) (μ.restrict D) :=
    ((aemeasurable_const.mul hR.aemeasurable).div_const ε).exp
  apply (integrableOn_const hD.isBounded.measure_lt_top.ne :
    IntegrableOn (fun _ : E ↦ (1 : ℝ)) D μ).mono' (hw.mul ht.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  change ‖Real.exp (-F x / ε) * Real.exp (σ * R x / ε)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  apply (exp_neg_div_mul_exp_le_of_abs_le hε (hsmall x hx) hσ).trans
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (hF.nonneg x))) hε.le)

/-- Gaussian integration with signed cubic remainders, fixed even cutoffs, a quartic
refinement, and an exponentially small relative domain error. -/
theorem gaussian_integration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) :
    ∃ δ : (E [×3]→L[ℝ] ℝ) → ℝ → ℝ,
      (∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ, 0 < δ P C) ∧
      ∀ D : Set E, IsGaussianDomain D →
        (∃ K c : ℝ, 0 < c ∧ ∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ,
          D ⊆ Metric.ball 0 (δ P C) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          |(∫ x in D, Real.exp (-F x / ε) ∂μ) -
            (∫ x, Real.exp (-F x / ε) ∂μ)| ≤
            K * Real.exp (-c / ε) * (∫ x, Real.exp (-F x / ε) ∂μ)) ∧
        ∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ, D ⊆ Metric.ball 0 (δ P C) →
          (∀ χ : E → ℝ, IsGaussianCutoff χ → ∃ K : ℝ,
            ∀ R : E → ℝ, AEStronglyMeasurable R (μ.restrict D) →
            (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
            (∀ x ∈ D, |R x| ≤ F x / 4) →
            ((∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
              |(∫ x in D, χ x * Real.exp (-F x / ε) *
                Real.exp (σ * R x / ε) ∂μ) /
                (∫ x in D, Real.exp (-F x / ε) ∂μ) - 1| ≤ K * ε) ∧
            (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
              |(∫ x in D, χ x * Real.exp (-F x / ε) *
                (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
                (∫ x in D, Real.exp (-F x / ε) ∂μ)| ≤ K * ε))) ∧
          (∀ χ : E → ℝ, IsGaussianCutoff χ → ∀ C₄ : ℝ, ∃ K : ℝ,
            ∀ R : E → ℝ, AEStronglyMeasurable R (μ.restrict D) →
            (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
            (∀ x ∈ D, |R x| ≤ F x / 4) →
            (∀ x ∈ D, |R x| ≤ C₄ * ‖x‖ ^ 4) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
              |(∫ x in D, χ x * Real.exp (-F x / ε) *
                (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
                (∫ x in D, Real.exp (-F x / ε) ∂μ)| ≤ K * ε ^ 2) := by
  classical
  choose δm hδm hm using gaussian_mean_ratio μ F hF
  choose δs hδs hs using gaussian_square_ratio μ F hF
  obtain ⟨δq, hδq, hq⟩ := gaussian_square_ratio_quartic μ F hF
  obtain ⟨δt, hδt, ht⟩ := gaussian_domain_tails μ F hF
  let δ := fun P C ↦ min (min (δm P C) (δs P C)) (min (δq P C) (δt P C))
  refine ⟨δ, fun P C ↦ lt_min (lt_min (hδm P C) (hδs P C))
    (lt_min (hδq P C) (hδt P C)), fun D hD ↦ ?_⟩
  obtain ⟨⟨c₀, hc₀, hlower⟩, -⟩ := gaussian_domain_moments μ F hF D hD
  have hmass (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) :
      0 < ∫ x in D, Real.exp (-F x / ε) ∂μ :=
    (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)).trans_le (hlower ε hε hεone)
  have hfull (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun x ↦ Real.exp (-F x / ε)) μ := by
    simpa only [Real.rpow_zero, one_mul] using
      (integrable_and_integral_gaussian_moment_scaled μ F hF (k := 0) le_rfl hε).1
  have hsmall_t (P : E [×3]→L[ℝ] ℝ) (C : ℝ) (hsmall : D ⊆ Metric.ball 0 (δ P C)) :
      D ⊆ Metric.ball 0 (δt P C) :=
    hsmall.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  constructor
  · obtain ⟨A, c, hc, htail⟩ := (ht D hD).1
    refine ⟨|A| / c₀, c, hc, fun P C hsmall ε hε hεone ↦ ?_⟩
    have hnonneg : 0 ≤ ∫ x in Dᶜ, Real.exp (-F x / ε) ∂μ :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hdenlower := (hlower ε hε hεone).trans
      (setIntegral_le_integral (hfull ε hε) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    have htailbound := htail P C (hsmall_t P C hsmall) ε hε hεone
    rw [abs_sub_comm, ← setIntegral_compl hD.measurableSet (hfull ε hε),
      abs_of_nonneg hnonneg]
    calc
      _ ≤ |A| * Real.exp (-c / ε) * ε ^ ((Module.finrank ℝ E : ℝ) / 2) :=
        htailbound.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
          (Real.rpow_pos_of_pos hε _).le)
      _ = (|A| / c₀ * Real.exp (-c / ε)) *
          (c₀ * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdenlower (by positivity)
  · intro P C hsmall
    have hsmall_m : D ⊆ Metric.ball 0 (δm P C) :=
      hsmall.trans (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
    have hsmall_s : D ⊆ Metric.ball 0 (δs P C) :=
      hsmall.trans (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
    have hsmall_q : D ⊆ Metric.ball 0 (δq P C) :=
      hsmall.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨Km, hmean⟩ := hm P C D hD hsmall_m
    obtain ⟨Ks, hsquare⟩ := hs P C D hD hsmall_s
    -- One domination argument serves both orders of the symmetric remainder.
    have hcut_square (χ : E → ℝ) (M : ℝ) (hM : ∀ x, |χ x| ≤ M)
        (R : E → ℝ) (hR : AEStronglyMeasurable R (μ.restrict D))
        (hRsmall : ∀ x ∈ D, |R x| ≤ F x / 4) (ε : ℝ) (hε : 0 < ε)
        (hεone : ε ≤ 1) :
        |(∫ x in D, χ x * Real.exp (-F x / ε) *
          (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
          (∫ x in D, Real.exp (-F x / ε) ∂μ)| ≤
        M * ((∫ x in D, Real.exp (-F x / ε) *
          (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
          (∫ x in D, Real.exp (-F x / ε) ∂μ)) := by
      let g := fun x ↦ Real.exp (-F x / ε) *
        (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2)
      have hg0 (x : E) : 0 ≤ g x := by
        exact mul_nonneg (Real.exp_pos _).le
          (by simpa only [neg_div] using (exp_remainder_bounds (R x / ε)).2.1)
      have hp := integrableOn_signed_gaussian μ F hF D hD R hR hRsmall (σ := 1)
        (Or.inl rfl) hε
      have hn := integrableOn_signed_gaussian μ F hF D hD R hR hRsmall (σ := -1)
        (Or.inr rfl) hε
      have hg : IntegrableOn g D μ := by
        convert (hp.add hn).sub ((hfull ε hε).integrableOn.mul_const 2) using 1
        ext x
        simp only [g, one_mul, neg_one_mul, Pi.add_apply, Pi.sub_apply]
        ring
      have hbound : |∫ x in D, χ x * g x ∂μ| ≤ M * ∫ x in D, g x ∂μ := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        apply norm_integral_le_of_norm_le (hg.const_mul M)
        exact ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
          exact mul_le_mul_of_nonneg_right (hM x) (hg0 x)
      simp only [mul_assoc] at *
      rw [abs_div, abs_of_pos (hmass ε hε hεone)]
      exact (div_le_div_of_nonneg_right hbound (hmass ε hε hεone).le).trans_eq
        (mul_div_assoc _ _ _)
    constructor
    · intro χ hχ
      obtain ⟨M, hM⟩ := hχ.bounded
      have hM0 : 0 ≤ M := (abs_nonneg (χ 0)).trans (hM 0)
      obtain ⟨A, c, hc, hcut⟩ := (ht D hD).2 χ hχ
      refine ⟨max (Km + |A| / c₀ / c) (M * Ks), fun R hR happrox hRsmall ↦ ?_⟩
      constructor
      · intro σ hσ ε hε hεone
        have hi := integrableOn_signed_gaussian μ F hF D hD R hR hRsmall hσ hε
        have hχi := hi.bdd_mul hχ.measurable.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)
        have hsplit :
            (∫ x in D, χ x * Real.exp (-F x / ε) * Real.exp (σ * R x / ε) ∂μ) =
            (∫ x in D, (χ x - 1) * Real.exp (-F x / ε) *
              Real.exp (σ * R x / ε) ∂μ) +
            (∫ x in D, Real.exp (-F x / ε) * Real.exp (σ * R x / ε) ∂μ) := by
          have heq : (fun x ↦ (χ x - 1) * Real.exp (-F x / ε) *
              Real.exp (σ * R x / ε)) =
              (fun x ↦ χ x * (Real.exp (-F x / ε) * Real.exp (σ * R x / ε))) -
              (fun x ↦ Real.exp (-F x / ε) * Real.exp (σ * R x / ε)) := by
            funext x
            simp only [Pi.sub_apply]
            ring
          rw [heq, integral_sub' hχi hi]
          simp only [mul_assoc]
          ring
        have htailbound := (hcut P C (hsmall_t P C hsmall) R hR happrox hRsmall
          ε hε hεone).1 σ hσ
        have hexp := exp_neg_div_le_div hc hε
        have herr :
            |(∫ x in D, (χ x - 1) * Real.exp (-F x / ε) *
              Real.exp (σ * R x / ε) ∂μ) /
              (∫ x in D, Real.exp (-F x / ε) ∂μ)| ≤ |A| / c₀ / c * ε := by
          rw [abs_div, abs_of_pos (hmass ε hε hεone)]
          apply (div_le_iff₀ (hmass ε hε hεone)).mpr
          calc
            _ ≤ |A| * Real.exp (-c / ε) * ε ^ ((Module.finrank ℝ E : ℝ) / 2) :=
              htailbound.trans (by gcongr; exact le_abs_self A)
            _ ≤ |A| * (ε / c) * ε ^ ((Module.finrank ℝ E : ℝ) / 2) := by
              gcongr
            _ = (|A| / c₀ / c * ε) *
                (c₀ * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (hlower ε hε hεone) (by positivity)
        rw [hsplit, add_div, add_sub_assoc]
        exact (abs_add_le _ _).trans ((add_le_add herr
          (hmean R hR happrox hRsmall σ hσ ε hε hεone)).trans (by
            rw [← add_mul, add_comm (|A| / c₀ / c) Km]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le))
      · intro ε hε hεone
        exact (hcut_square χ M hM R hR hRsmall ε hε hεone).trans
          ((mul_le_mul_of_nonneg_left (hsquare R hR happrox hRsmall ε hε hεone).2
            hM0).trans (by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le))
    · intro χ hχ C₄
      obtain ⟨M, hM⟩ := hχ.bounded
      have hM0 : 0 ≤ M := (abs_nonneg (χ 0)).trans (hM 0)
      obtain ⟨Kq, hquartic⟩ := hq D hD C₄
      refine ⟨M * Kq, fun R hR happrox hRsmall hRquartic ε hε hεone ↦ ?_⟩
      exact (hcut_square χ M hM R hR hRsmall ε hε hεone).trans
        ((mul_le_mul_of_nonneg_left
          (hquartic P C hsmall_q R hR happrox hRsmall hRquartic ε hε hεone) hM0).trans_eq
          (mul_assoc _ _ _).symm)

end EyringKramer
