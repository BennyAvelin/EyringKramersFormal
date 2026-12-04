/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Foundations.Gibbs
import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.L1Estimate
import EyringKramer.Localization.Sublevels
import EyringKramer.Poisson.Coercivity
import EyringKramer.Setting.Assumptions
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The committor error for the smooth cutoff and the closed well indicator
-/

public noncomputable section

open MeasureTheory Set Topology

namespace EyringKramer.Localization

/-- The uniform L¹ bound for the difference between the committor and the smooth well cutoff. -/
theorem committor_cutoff_l1_error {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (hU : ∀ x, 0 ≤ V.U x) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z)
    (θ : ℝ → ℝ) (hθ : IsScalarCutoff b c θ) (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_hh : IsCommittor Tm ε h g),
      (∫ x, |h x - wellCutoff V c θ x| ∂gibbs V ε) ≤
        C * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) := by
  obtain ⟨_, _, C, hC, hbound⟩ := integrated_minimum_error V Tm hU b c hlevels θ hθ η hη
  exact ⟨C, hC, fun ε h g hh => (hbound ε h g hh).2.1⟩

private theorem gibbs_superlevel_bound {d : ℕ} (V : EKPotential d) (b : ℝ)
    (ε : Ioc (0 : ℝ) 1) :
    ((gibbs V ε) {x | b ≤ V.U x}).toReal ≤
      Real.exp b * (∫ x, Real.exp (-V.U x)) * Real.exp (-b / (ε : ℝ)) := by
  let S := {x | b ≤ V.U x}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (potential_assumptions V).smooth.continuous).measurableSet
  have hdensity (t : Ioc (0 : ℝ) 1) : Integrable (gibbsDensity V t) := by
    let instFiniteGibbsAtNoise : IsFiniteMeasure (gibbs V t) := ⟨Poisson.gibbs_mass_finite V t⟩
    exact TauCeti.MeasureTheory.integrable_of_eq_withDensity (gibbs_eq_withDensity V t)
      (continuous_gibbsDensity V t).measurable.aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos V t x).le)
  have hone : Integrable (fun x => Real.exp (-V.U x)) := by
    have h := hdensity ⟨1, zero_lt_one, le_rfl⟩
    change Integrable (fun x => Real.exp (-V.U x / (1 : ℝ))) at h
    simpa only [div_one] using h
  let F := fun x => Real.exp b * Real.exp (-V.U x) * Real.exp (-b / (ε : ℝ))
  have hF : Integrable F := (hone.const_mul _).mul_const _
  change (gibbs V ε).real S ≤ _
  rw [gibbs_eq_withDensity, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ fun x => (gibbsDensity_pos V ε x).le) hS.nullMeasurableSet
    (continuous_gibbsDensity V ε).measurable.aemeasurable]
  calc
    (∫ x in S, gibbsDensity V ε x) ≤ ∫ x in S, F x := by
      refine setIntegral_mono_on (hdensity ε).integrableOn hF.integrableOn hS ?_
      intro x hx
      have hgap : V.U x - b ≤ (V.U x - b) / (ε : ℝ) :=
        (le_div_iff₀ (noise_pos ε)).2
          (mul_le_of_le_one_right (sub_nonneg.mpr hx) (noise_le_one ε))
      dsimp only [F, gibbsDensity]
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      calc
        -V.U x / (ε : ℝ) = -b / (ε : ℝ) - (V.U x - b) / (ε : ℝ) := by
          rw [← sub_div]
          congr 1
          ring
        _ ≤ b + -V.U x + -b / (ε : ℝ) := by linarith only [hgap]
    _ ≤ ∫ x, F x := setIntegral_le_integral hF (ae_of_all _ fun x => by
      dsimp only [F]
      positivity)
    _ = _ := by simp only [F, integral_mul_const, integral_const_mul]

/-- The L¹ localization estimate persists when the smooth cutoff is replaced by the indicator of the
closed starting well. -/
theorem committor_indicator_l1_error {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (hU : ∀ x, 0 ≤ V.U x) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z)
    (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_hh : IsCommittor Tm ε h g),
      (∫ x, |h x - (closedWellSublevel V b).indicator (fun _ => (1 : ℝ)) x| ∂gibbs V ε) ≤
          C * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) ∧
        ((gibbs V ε) {x | b ≤ V.U x}).toReal ≤
          Real.exp b * (∫ x, Real.exp (-V.U x)) * Real.exp (-b / (ε : ℝ)) := by
  classical
  have hcutoffs := exists_localization_cutoff V Tm b c hlevels
  obtain ⟨θ, hθ⟩ := hcutoffs.1
  obtain ⟨hfsmooth, hfcompact, hfrange, _, _, _⟩ := hcutoffs.2 θ hθ
  obtain ⟨C, hC, hcutoffError⟩ := committor_cutoff_l1_error V Tm hU b c hlevels θ hθ η hη
  obtain ⟨⟨_, _, _, hbcover⟩, ⟨_, _, hcdisj, _⟩, hclosed, _, _⟩ :=
    (exists_localization_levels V Tm).2 b c hlevels
  let f := wellCutoff V c θ
  let χ := (closedWellSublevel V b).indicator (fun _ => (1 : ℝ))
  let S := {x | b ≤ V.U x}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (potential_assumptions V).smooth.continuous).measurableSet
  have hχset : MeasurableSet (closedWellSublevel V b) := isClosed_closure.measurableSet
  have hinside : closedWellSublevel V b ⊆ wellSublevel V c := by
    rw [hclosed]
    exact connectedComponentIn_mono V.mA (fun x hx => hx.trans_lt hlevels.2.1)
  have hsub : {y | V.U y < b} ⊆ {y | V.U y < c} := fun _ hy => hy.trans hlevels.2.1
  have hagree (x) (hx : V.U x < b) : f x = χ x := by
    have hxsub : x ∈ {y | V.U y < b} := hx
    rw [hbcover] at hxsub
    change (wellSublevel V c).indicator (fun y => θ (V.U y)) x =
      (closedWellSublevel V b).indicator (fun _ => (1 : ℝ)) x
    rcases hxsub with hxA | hxB
    · have hxK : x ∈ closedWellSublevel V b := subset_closure hxA
      rw [indicator_of_mem (hinside hxK), hθ.2.2.1 _ hx.le, indicator_of_mem hxK]
    · have hxBc : x ∈ connectedComponentIn {y | V.U y < c} V.mB :=
        connectedComponentIn_mono V.mB hsub hxB
      have hxAc : x ∉ wellSublevel V c := hcdisj.notMem_of_mem_right hxBc
      have hxK : x ∉ closedWellSublevel V b := fun hy => hxAc (hinside hy)
      rw [indicator_of_notMem hxAc, indicator_of_notMem hxK]
  have hdiff (x) : |f x - χ x| ≤ S.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ S
    · have hχrange : χ x ∈ Icc (0 : ℝ) 1 := by
        by_cases hxK : x ∈ closedWellSublevel V b
        · rw [show χ x = 1 from indicator_of_mem hxK _]
          exact ⟨zero_le_one, le_rfl⟩
        · rw [show χ x = 0 from indicator_of_notMem hxK _]
          exact ⟨le_rfl, zero_le_one⟩
      rw [indicator_of_mem hx]
      exact abs_sub_le_of_nonneg_of_le (hfrange x).1 (hfrange x).2 hχrange.1 hχrange.2
    · rw [indicator_of_notMem hx, hagree x (lt_of_not_ge hx), sub_self, abs_zero]
  let D := Real.exp b * (∫ x, Real.exp (-V.U x))
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x =>
    (Real.exp_pos (-V.U x)).le)
  refine ⟨C + D, add_pos_of_pos_of_nonneg hC hD, fun ε h g hh => ?_⟩
  have htail : ((gibbs V ε) S).toReal ≤ D * Real.exp (-b / (ε : ℝ)) :=
    gibbs_superlevel_bound V b ε
  refine ⟨?_, htail⟩
  let μ := gibbs V ε
  let instFiniteGibbs : IsFiniteMeasure μ := ⟨Poisson.gibbs_mass_finite V ε⟩
  have hhInt : Integrable h μ :=
    memLp_one_iff_integrable.mp (hh.isCapacityAdmissible.1.2.1.mono_exponent one_le_two)
  have hfInt : Integrable f μ := hfsmooth.continuous.integrable_of_hasCompactSupport hfcompact
  have hχInt : Integrable χ μ := (integrable_const _).indicator hχset
  have hreplace : (∫ x, |f x - χ x| ∂μ) ≤ μ.real S := by
    rw [← integral_indicator_one hS]
    exact integral_mono (hfInt.sub hχInt).abs ((integrable_const _).indicator hS) hdiff
  have hexp : Real.exp (-b / (ε : ℝ)) ≤
      (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) := by
    calc
      Real.exp (-b / (ε : ℝ)) ≤ Real.exp (-(b - η) / (ε : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg (sub_le_self b hη.le)) (noise_pos ε).le)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_pow₀ ((one_le_inv₀ (noise_pos ε)).mpr (noise_le_one ε)))
  calc
    (∫ x, |h x - χ x| ∂μ) ≤ (∫ x, |h x - f x| ∂μ) + (∫ x, |f x - χ x| ∂μ) := by
      calc
        _ ≤ ∫ x, (|h x - f x| + |f x - χ x|) ∂μ :=
          integral_mono (hhInt.sub hχInt).abs
            ((hhInt.sub hfInt).abs.add (hfInt.sub hχInt).abs) fun x => abs_sub_le _ _ _
        _ = _ := integral_add (hhInt.sub hfInt).abs (hfInt.sub hχInt).abs
    _ ≤ C * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) +
          D * Real.exp (-b / (ε : ℝ)) :=
      add_le_add (hcutoffError ε h g hh) (hreplace.trans htail)
    _ ≤ (C + D) * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) := by
      rw [add_mul, add_mul, mul_assoc D]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hexp hD) _

end EyringKramer.Localization

end
