/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Moments
import EyringKramer.GaussianIntegration.ExpBounds
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# Gaussian domain and cutoff tails

Bound the Gaussian mass outside a fixed neighborhood and the error of inserting a cutoff
that equals one near zero. Each error is supported away from zero, where a positive
gap in the exponent gives exponential decay in the inverse noise.
-/

public section

open MeasureTheory Filter Topology Set

namespace EyringKramer

private theorem cutoff_integral_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {D : Set E} (hD : MeasurableSet D)
    {χ f g : E → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hχbound : ∀ x, |χ x - 1| ≤ M) (hg : IntegrableOn g D μ)
    (hg0 : ∀ x, 0 ≤ g x) (hf : ∀ x ∈ D, χ x ≠ 1 → |f x| ≤ K * g x) :
    |∫ x in D, (χ x - 1) * f x ∂μ| ≤ M * K * ∫ x in D, g x ∂μ := by
  calc
    |∫ x in D, (χ x - 1) * f x ∂μ|
      ≤ ∫ x in D, M * K * g x ∂μ := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le (hg.const_mul (M * K))
        filter_upwards [ae_restrict_mem hD] with x hxD
        by_cases hxχ : χ x = 1
        · rw [hxχ, sub_self, zero_mul, norm_zero]
          exact mul_nonneg (mul_nonneg hM hK) (hg0 x)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc
            |χ x - 1| * |f x| ≤ M * (K * g x) :=
              mul_le_mul (hχbound x) (hf x hxD hxχ) (abs_nonneg _) hM
            _ = M * K * g x := (mul_assoc _ _ _).symm
    _ = M * K * ∫ x in D, g x ∂μ := integral_const_mul _ _

/-- Gaussian mass missing from a fixed neighborhood, and both cutoff errors, are
exponentially small at the Gaussian scale. -/
theorem gaussian_domain_tails
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) :
    ∃ δ : (E [×3]→L[ℝ] ℝ) → ℝ → ℝ,
      (∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ, 0 < δ P C) ∧
      ∀ D : Set E, IsGaussianDomain D →
        ((∃ A c : ℝ, 0 < c ∧ ∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ,
          D ⊆ Metric.ball 0 (δ P C) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∫ x in Dᶜ, Real.exp (-F x / ε) ∂μ ≤
            A * Real.exp (-c / ε) * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) ∧
        ∀ χ : E → ℝ, IsGaussianCutoff χ → ∃ A c : ℝ, 0 < c ∧
          ∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ, D ⊆ Metric.ball 0 (δ P C) →
          ∀ R : E → ℝ, AEStronglyMeasurable R (μ.restrict D) →
          (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
          (∀ x ∈ D, |R x| ≤ F x / 4) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
            |∫ x in D, (χ x - 1) * Real.exp (-F x / ε) *
              Real.exp (σ * R x / ε) ∂μ| ≤
              A * Real.exp (-c / ε) * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) ∧
          |∫ x in D, (χ x - 1) * Real.exp (-F x / ε) *
            (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ| ≤
              A * Real.exp (-c / ε) * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_lt_one, fun D hD ↦ ?_⟩
  constructor
  · obtain ⟨ρ, hρ, hρD⟩ := Metric.mem_nhds_iff.mp hD.mem_nhds
    have hball : Metric.closedBall (0 : E) (ρ / 2) ⊆ D :=
      (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρD
    obtain ⟨A, c, hc, htail⟩ :=
      (gaussian_integrable_moments_and_tail μ F hF).2 (ρ / 2) (half_pos hρ)
    refine ⟨A, c, hc, fun _ _ _ ε hε hεone ↦ ?_⟩
    have hi : Integrable (fun x ↦ Real.exp (-F x / ε)) μ := by
      simpa only [Real.rpow_zero, one_mul] using
        (integrable_and_integral_gaussian_moment_scaled μ F hF (k := 0) le_rfl hε).1
    exact (setIntegral_mono_set hi.integrableOn
      (ae_of_all _ (fun x ↦ (Real.exp_pos _).le))
      (ae_of_all _ (compl_subset_compl.mpr hball))).trans (htail ε hε hεone)
  · intro χ hχ
    obtain ⟨ρ, hρ, hρχ⟩ := Metric.mem_nhds_iff.mp hχ.eventually_eq_one
    obtain ⟨M, hM⟩ := hχ.bounded
    have hM0 : 0 ≤ M + 1 := (abs_nonneg (χ 0)).trans (hM 0) |>.trans
      (le_add_of_nonneg_right zero_le_one)
    have hχbound (x : E) : |χ x - 1| ≤ M + 1 := by
      calc
        |χ x - 1| ≤ |χ x| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ M + 1 := by
          rw [abs_one]
          exact add_le_add (hM x) le_rfl
    let G : QuadraticForm ℝ E := (1 / 2 : ℝ) • F
    have hG : G.PosDef := hF.smul (by norm_num)
    let H : QuadraticForm ℝ E := (3 / 4 : ℝ) • G
    have hH : H.PosDef := hG.smul (by norm_num)
    have hHx (x : E) : H x = (3 / 8 : ℝ) * F x := by
      simp only [H, G, smul_apply, smul_eq_mul]
      ring
    let B : ℝ := ∫ x, Real.exp (-H x) ∂μ
    let Q : QuadraticForm ℝ E := (3 / 4 : ℝ) • F
    have hQx (x : E) : Q x = (3 / 4 : ℝ) * F x := rfl
    have hFcont : Continuous F := by
      let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
      exact F.continuous
    have hcompact : IsCompact (closure D \ Metric.ball (0 : E) ρ) :=
      hD.isBounded.isCompact_closure.diff Metric.isOpen_ball
    obtain ⟨a, ha, hgap⟩ := hcompact.exists_forall_le' hFcont.continuousOn
      (a := 0) (by
        intro x hx
        apply hF
        intro hxzero
        exact hx.2 (hxzero ▸ Metric.mem_ball_self hρ))
    refine ⟨(M + 1) * 4 * B, a * (3 / 8), by positivity, ?_⟩
    intro P C _hsmall R _hRmeas _hRP hR ε hε _hεone
    have hscaled :
        Integrable (fun x ↦ Real.exp (-H x / ε)) μ ∧
          (∫ x, Real.exp (-H x / ε) ∂μ) = B * ε ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      have h := integrable_and_integral_gaussian_moment_scaled μ H hH (k := 0) le_rfl hε
      simpa only [B, zero_div, Real.rpow_zero, one_mul, mul_comm] using h
    have hmass : (∫ x in D, Real.exp (-H x / ε) ∂μ) ≤
        B * ε ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      (setIntegral_le_integral hscaled.1
        (ae_of_all _ fun x ↦ (Real.exp_pos (-H x / ε)).le)).trans_eq hscaled.2
    have hcut (f : E → ℝ) (hf : ∀ x ∈ D, |f x| ≤ 4 * Real.exp (-Q x / ε)) :
        |∫ x in D, (χ x - 1) * f x ∂μ| ≤
          ((M + 1) * 4 * B) * Real.exp (-(a * (3 / 8)) / ε) *
            ε ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      calc
        |∫ x in D, (χ x - 1) * f x ∂μ|
          ≤ (M + 1) * (4 * Real.exp (-(a * (3 / 8)) / ε)) *
              ∫ x in D, Real.exp (-H x / ε) ∂μ := by
            apply cutoff_integral_le μ hD.measurableSet hM0 (by positivity)
              hχbound hscaled.1.integrableOn (fun x ↦ (Real.exp_pos _).le)
            intro x hxD hxχ
            have hxgap : a ≤ F x :=
              hgap x ⟨subset_closure hxD, fun hxball ↦ hxχ (hρχ hxball)⟩
            have hpeel : Real.exp (-Q x / ε) ≤
                Real.exp (-(a * (3 / 8)) / ε) * Real.exp (-H x / ε) := by
              rw [← Real.exp_add, ← add_div]
              apply Real.exp_le_exp.mpr
              apply (div_le_div_iff_of_pos_right hε).mpr
              rw [hQx, hHx]
              linarith only [hxgap]
            calc
              |f x| ≤ 4 * Real.exp (-Q x / ε) := hf x hxD
              _ ≤ 4 * (Real.exp (-(a * (3 / 8)) / ε) * Real.exp (-H x / ε)) :=
                mul_le_mul_of_nonneg_left hpeel (by norm_num)
              _ = _ := (mul_assoc _ _ _).symm
        _ ≤ (M + 1) * (4 * Real.exp (-(a * (3 / 8)) / ε)) *
            (B * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = _ := by ring
    have hpert (x : E) (hx : x ∈ D) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        Real.exp (-F x / ε) * Real.exp (σ * R x / ε) ≤
          Real.exp (-Q x / ε) := by
      rw [hQx]
      exact exp_neg_div_mul_exp_le_of_abs_le hε (hR x hx) hσ
    constructor
    · intro σ hσ
      simpa only [mul_assoc] using hcut
        (fun x ↦ Real.exp (-F x / ε) * Real.exp (σ * R x / ε)) (by
          intro x hx
          rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          exact (hpert x hx σ hσ).trans
            (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
    · suffices h : |∫ x in D, (χ x - 1) * (Real.exp (-F x / ε) *
          (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2)) ∂μ| ≤
            ((M + 1) * 4 * B) * Real.exp (-(a * (3 / 8)) / ε) *
              ε ^ ((Module.finrank ℝ E : ℝ) / 2) by
        simpa only [mul_assoc] using h
      apply hcut
      intro x hx
      have hp := hpert x hx 1 (Or.inl rfl)
      have hn := hpert x hx (-1) (Or.inr rfl)
      simp only [one_mul, neg_one_mul] at hp hn
      have hbase : Real.exp (-F x / ε) ≤ Real.exp (-Q x / ε) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_div_iff_of_pos_right hε).mpr
        rw [hQx]
        linarith only [hF.nonneg x]
      have habs :
          |Real.exp (R x / ε) + Real.exp (-R x / ε) - 2| ≤
            Real.exp (R x / ε) + Real.exp (-R x / ε) + 2 := by
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-F x / ε) *
            |Real.exp (R x / ε) + Real.exp (-R x / ε) - 2|
          ≤ Real.exp (-F x / ε) *
              (Real.exp (R x / ε) + Real.exp (-R x / ε) + 2) :=
            mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
        _ ≤ 4 * Real.exp (-Q x / ε) := by
          rw [mul_add, mul_add]
          linarith only [hp, hn, hbase]

end EyringKramer
