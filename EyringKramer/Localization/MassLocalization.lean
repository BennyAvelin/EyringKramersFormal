/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.IndicatorError
import EyringKramer.Localization.ShiftTransport
import EyringKramer.Localization.Sublevels
import EyringKramer.Localization.WellMass
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Shift
import EyringKramer.Setting.Assumptions
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Exponentially small relative errors for the local well mass
-/

public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace EyringKramer.Localization

private theorem indicator_error_without_sign {d : ℕ} (V : EKPotential d)
    (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧
      b < c ∧ c < V.U V.z) (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsCommittor Tm ε h g →
      (∫ x, |h x - (closedWellSublevel V b).indicator (fun _ => (1 : ℝ)) x|
        ∂gibbs V ε) ≤ C * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) := by
  obtain ⟨a, ha, _⟩ := Poisson.nonnegative_shift V
  obtain ⟨Da, hDa, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, hDb, hB⟩ := Tm.exists_domain_B
  have hAc : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
  have hBc : IsCompact Tm.B := hB ▸ hDb.2.2.1.isCompact_closure
  have hshift (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S)
      (hne : S.Nonempty) (hsup : sSup (V.U '' S) < b) :
      sSup ((V.addConst a).U '' S) < b + a := by
    apply (hS.sSup_lt_iff_of_continuous hne
      (potential_assumptions (V.addConst a)).smooth.continuous.continuousOn _).2
    intro x hx
    change V.U x + a < b + a
    exact add_lt_add_of_lt_of_le ((le_csSup
      (hS.image (potential_assumptions V).smooth.continuous).bddAbove
      (mem_image_of_mem V.U hx)).trans_lt hsup) le_rfl
  have hlevels' :
      max (sSup ((V.addConst a).U '' (Tm.addConst a).A))
        (sSup ((V.addConst a).U '' (Tm.addConst a).B)) < b + a ∧
        b + a < c + a ∧ c + a < (V.addConst a).U (V.addConst a).z := by
    refine ⟨max_lt ?_ ?_, add_lt_add_of_lt_of_le hlevels.2.1 le_rfl, ?_⟩
    · exact hshift Tm.A hAc ⟨V.mA, interior_subset Tm.mA_mem_interior⟩
        ((le_max_left _ _).trans_lt hlevels.1)
    · exact hshift Tm.B hBc ⟨V.mB, interior_subset Tm.mB_mem_interior⟩
        ((le_max_right _ _).trans_lt hlevels.1)
    · exact add_lt_add_of_lt_of_le hlevels.2.2 le_rfl
  obtain ⟨C, hC, hbound⟩ := committor_indicator_l1_error (V.addConst a)
    (Tm.addConst a) ha (b + a) (c + a) hlevels' η hη
  have htransport := localization_shift_transport V Tm a
  refine ⟨C, hC, fun ε h g hh => ?_⟩
  have hbound' := (hbound ε h g ((htransport.2.2 ε).2.2.1 h g |>.mpr hh)).1
  rw [(htransport.2.1 b).2.2.2.1, ((htransport.2.2 ε).2.2.2.1 _).2] at hbound'
  have hexp : Real.exp (-((b + a) - η) / (ε : ℝ)) =
      Real.exp (-a / (ε : ℝ)) * Real.exp (-(b - η) / (ε : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hbound'
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-a / (ε : ℝ)))).mp
  convert hbound' using 1
  ring

private theorem indicator_relative_error {d : ℕ} (V : EKPotential d)
    (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧
      b < c ∧ c < V.U V.z) (Ba : MassBall V) (hb : V.U V.mA < b) :
    ∃ η ∈ Ioo (0 : ℝ) (b - V.U V.mA), ∃ C > 0, ∃ k > 0, ∃ ε₀ > 0,
      ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsCommittor Tm ε h g → (ε : ℝ) ≤ ε₀ →
        (∫ x, |h x - (closedWellSublevel V b).indicator (fun _ => (1 : ℝ)) x|
          ∂gibbs V ε) / wellMass Ba ε ≤ C * Real.exp (-k / (ε : ℝ)) := by
  let η := (b - V.U V.mA) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hb)
  have hηb : η < b - V.U V.mA := half_lt_self (sub_pos.mpr hb)
  obtain ⟨A, hA, hnum⟩ := indicator_error_without_sign V Tm b c hlevels η hη
  obtain ⟨D, hD, ε₀, hε₀, hden⟩ := well_mass_lower_bound V Ba
  let q : ℝ := (d : ℝ) / 2
  let p := q + 2
  let k := (b - η - V.U V.mA) / 2
  let M := (p / k) ^ p
  have hp : 0 < p := by dsimp only [p, q]; positivity
  have hk : 0 < k := half_pos (by linarith only [hηb])
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hp hk) _
  refine ⟨η, ⟨hη, hηb⟩, A / D * M, mul_pos (div_pos hA hD) hM,
    k, hk, ε₀, hε₀, fun ε h g hh hε => ?_⟩
  have he := noise_pos ε
  have hpoly : ((ε : ℝ)⁻¹) ^ p ≤ M * Real.exp (k / (ε : ℝ)) := by
    have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs ((ε : ℝ)⁻¹)
      (p := p) (t := k) hp.le hk.ne'
    rwa [abs_of_pos hk, abs_of_nonneg (inv_nonneg.mpr he.le), ← div_eq_mul_inv] at h
  have hpower : (ε : ℝ)⁻¹ ^ 2 / (ε : ℝ) ^ q = ((ε : ℝ)⁻¹) ^ p := by
    dsimp only [p]
    rw [Real.rpow_add (inv_pos.mpr he), Real.rpow_two, Real.inv_rpow he.le]
    ring
  calc
    _ ≤ (A * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ))) /
        (D * (ε : ℝ) ^ q * Real.exp (-V.U V.mA / (ε : ℝ))) :=
      div_le_div₀ (by positivity) (hnum ε h g hh) (by positivity) (hden ε hε)
    _ = (A / D) * ((ε : ℝ)⁻¹) ^ p *
        Real.exp (-(b - η - V.U V.mA) / (ε : ℝ)) := by
      rw [← hpower, show -(b - η) / (ε : ℝ) =
        -(b - η - V.U V.mA) / (ε : ℝ) + -V.U V.mA / (ε : ℝ) by ring,
        Real.exp_add]
      field_simp
    _ ≤ (A / D) * (M * Real.exp (k / (ε : ℝ))) *
        Real.exp (-(b - η - V.U V.mA) / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (div_pos hA hD).le)
        (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, mul_assoc (A / D * M), ← Real.exp_add]
      congr 2
      dsimp only [k]
      ring

/-- The indicator error and the mass outside the ball are exponentially small relative to the ball
mass. In particular the committor integral has the same relative asymptotic. -/
theorem localization_relative_error_closure {d : ℕ} (V : EKPotential d)
    (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧
      b < c ∧ c < V.U V.z) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ →
      Metric.ball V.mA Ba.r ⊆ closedWellSublevel V b ∧
      ∃ η ∈ Ioo (0 : ℝ) (b - V.U V.mA), ∃ C > 0, ∃ c > 0, ∃ ε₀ > 0,
      ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (_hh : IsCommittor Tm ε h g), (ε : ℝ) ≤ ε₀ →
        ((∫ x, |h x - (closedWellSublevel V b).indicator (fun _ => (1 : ℝ)) x|
          ∂gibbs V ε) +
          ((gibbs V ε) (closedWellSublevel V b \ Metric.ball V.mA Ba.r)).toReal) /
            wellMass Ba ε ≤ C * Real.exp (-c / (ε : ℝ)) ∧
        |(∫ x, h x ∂gibbs V ε) / wellMass Ba ε - 1| ≤
          C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨⟨hDomA, _, _, _⟩, _, _, hsubA, _⟩ :=
    (exists_localization_levels V Tm).2 b c hlevels
  have hmA := hsubA (interior_subset Tm.mA_mem_interior)
  have hb : V.U V.mA < b := connectedComponentIn_subset _ _ hmA
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hDomA.1 V.mA hmA
  obtain ⟨r₂, hr₂, hgap⟩ := closed_well_mass_gap V Tm b c hlevels
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun Ba hBa => ?_⟩
  have hsub : Metric.ball V.mA Ba.r ⊆ closedWellSublevel V b :=
    (Metric.ball_subset_ball (hBa.trans (min_le_left _ _))).trans
      (hball.trans subset_closure)
  refine ⟨hsub, ?_⟩
  obtain ⟨_, δ, hδ, _, B, hB, k₂, hk₂, hrem⟩ :=
    hgap Ba (hBa.trans (min_le_right _ _))
  obtain ⟨η, hη, A, hA, k₁, hk₁, ε₁, hε₁, hind⟩ :=
    indicator_relative_error V Tm b c hlevels Ba hb
  obtain ⟨D, hD, ε₂, hε₂, hden⟩ := well_mass_lower_bound V Ba
  refine ⟨η, hη, A + B, add_pos hA hB, min k₁ k₂, lt_min hk₁ hk₂,
    min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h g hh hε => ?_⟩
  have he := noise_pos ε
  have hmass : 0 < wellMass Ba ε :=
    (show 0 < D * (ε : ℝ) ^ ((d : ℝ) / 2) *
      Real.exp (-V.U V.mA / (ε : ℝ)) by positivity).trans_le
        (hden ε (hε.trans (min_le_right _ _)))
  have hsum :
      ((∫ x, |h x - (closedWellSublevel V b).indicator (fun _ => (1 : ℝ)) x|
        ∂gibbs V ε) +
        ((gibbs V ε) (closedWellSublevel V b \ Metric.ball V.mA Ba.r)).toReal) /
          wellMass Ba ε ≤ (A + B) * Real.exp (-min k₁ k₂ / (ε : ℝ)) := by
    rw [add_div, add_mul]
    apply add_le_add
    · exact (hind ε h g hh (hε.trans (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) he.le)) hA.le)
    · exact (hrem ε).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) he.le)) hB.le)
  refine ⟨hsum, le_trans ?_ hsum⟩
  let μ := gibbs V ε
  let K := closedWellSublevel V b
  let χ := K.indicator (fun _ => (1 : ℝ))
  let instFiniteGibbs : IsFiniteMeasure μ := ⟨Poisson.gibbs_mass_finite V ε⟩
  have hhInt : Integrable h μ :=
    memLp_one_iff_integrable.mp (hh.isCapacityAdmissible.1.2.1.mono_exponent one_le_two)
  have hχInt : Integrable χ μ :=
    (integrable_const _).indicator isClosed_closure.measurableSet
  have hballmass : μ.real (Metric.ball V.mA Ba.r) = wellMass Ba ε := by
    rw [show μ = gibbs V ε from rfl, gibbs_eq_withDensity,
      TauCeti.MeasureTheory.measureReal_withDensity_ofReal
        (ae_of_all _ fun x => (gibbsDensity_pos V ε x).le)
        measurableSet_ball.nullMeasurableSet
        (continuous_gibbsDensity V ε).measurable.aemeasurable]
    rfl
  have hdiff : μ.real K - wellMass Ba ε = μ.real (K \ Metric.ball V.mA Ba.r) := by
    rw [← hballmass, measureReal_sdiff hsub measurableSet_ball]
  have hχmass : (∫ x, χ x ∂μ) = μ.real K :=
    integral_indicator_one isClosed_closure.measurableSet
  have herr : |(∫ x, h x ∂μ) - μ.real K| ≤ ∫ x, |h x - χ x| ∂μ := by
    rw [← hχmass, ← integral_sub hhInt hχInt]
    exact abs_integral_le_integral_abs
  have hmean : |(∫ x, h x ∂μ) - wellMass Ba ε| ≤
      (∫ x, |h x - χ x| ∂μ) + μ.real (K \ Metric.ball V.mA Ba.r) := by
    calc
      _ ≤ |(∫ x, h x ∂μ) - μ.real K| + |μ.real K - wellMass Ba ε| := abs_sub_le _ _ _
      _ = |(∫ x, h x ∂μ) - μ.real K| + μ.real (K \ Metric.ball V.mA Ba.r) := by
        rw [hdiff, abs_of_nonneg measureReal_nonneg]
      _ ≤ _ := add_le_add herr le_rfl
  change |(∫ x, h x ∂μ) / wellMass Ba ε - 1| ≤ _
  rw [show (∫ x, h x ∂μ) / wellMass Ba ε - 1 =
    ((∫ x, h x ∂μ) - wellMass Ba ε) / wellMass Ba ε by
      rw [sub_div, div_self hmass.ne'], abs_div, abs_of_pos hmass]
  exact div_le_div_of_nonneg_right hmean hmass.le

/-- On every sufficiently small fixed mass ball, the committor integral agrees with the well mass up
to an exponentially small relative error. -/
theorem committor_mass_localization {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ → ∃ C > 0, ∃ c > 0, ∃ ε₀ > 0,
      ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (_hh : IsCommittor Tm ε h g), (ε : ℝ) ≤ ε₀ →
        |(∫ x, h x ∂gibbs V ε) / wellMass Ba ε - 1| ≤ C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨b, c₁, hlevels⟩ := (exists_localization_levels V Tm).1
  obtain ⟨r₀, hr₀, hclosure⟩ := localization_relative_error_closure V Tm b c₁ hlevels
  refine ⟨r₀, hr₀, fun Ba hBa => ?_⟩
  obtain ⟨_, _, _, C, hC, c, hc, ε₀, hε₀, hbound⟩ := hclosure Ba hBa
  exact ⟨C, hC, c, hc, ε₀, hε₀, fun ε h g hh hε => (hbound ε h g hh hε).2⟩

end EyringKramer.Localization

end
