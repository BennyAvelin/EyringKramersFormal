/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.WellMass
import EyringKramer.Foundations.Gibbs
import EyringKramer.Frozen.Thm.TwoWells
import EyringKramer.Localization.WellMass
import EyringKramer.Passage.DescendingFieldConstruction
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Setting.Assumptions
import TauCeti.Topology.ConnectedComponents

/-!
# Exponential comparison of nested mass balls

A positive potential gap on the shell between nested admissible mass balls gives
an exponentially small relative difference between their local Gibbs masses.
-/

public section

open MeasureTheory Set Topology

namespace EyringKramer.Time

private theorem wellA_potential_strict_min {d : ℕ} (V : EKPotential d) :
    ∀ x ∈ wellA V, x ≠ V.mA → V.U V.mA < V.U x := by
  have hV := potential_assumptions V
  have hU := hV.smooth.continuous
  let W := {x | V.U x < V.U V.z}
  have hWA : wellA V ⊆ W := connectedComponentIn_subset _ _
  have hopen : IsOpen (wellA V) := (isOpen_lt hU continuous_const).connectedComponentIn
  have hmA : V.mA ∈ wellA V :=
    mem_connectedComponentIn ((le_max_left _ _).trans_lt hV.height)
  have hmB : V.mB ∈ wellB V :=
    mem_connectedComponentIn ((le_max_right _ _).trans_lt hV.height)
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  have hcompact : IsCompact (closure (wellA V)) :=
    (hX.forwardSemiflow_global V.z).1.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => (show V.U x < V.U V.z from hWA hx).le)
        (isClosed_le hU continuous_const))
  have hmin_eq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure (wellA V))
      (hmin : IsMinOn V.U (closure (wellA V)) x) : x = V.mA := by
    have hxW : x ∈ W := (hmin (subset_closure hmA)).trans_lt (hWA hmA)
    have hxA : x ∈ wellA V :=
      (closure_connectedComponentIn_inter_self W V.mA).subset ⟨hx, hxW⟩
    have hloc : IsLocalMin V.U x :=
      (hmin.of_subset subset_closure).isLocalMin (hopen.mem_nhds hxA)
    rcases (hV.fderiv_eq_zero_iff x).mp hloc.fderiv_eq_zero with hA | rfl | rfl
    · exact hA
    · exact (Set.disjoint_left.mp (two_wells V).2.1 hxA hmB).elim
    · exact (lt_irrefl (V.U V.z) hxW).elim
  obtain ⟨m, hm, hmin⟩ := hcompact.exists_isMinOn ⟨V.mA, subset_closure hmA⟩ hU.continuousOn
  have hminA : IsMinOn V.U (closure (wellA V)) V.mA := hmin_eq m hm hmin ▸ hmin
  intro x hx hne
  refine (hminA (subset_closure hx)).lt_of_ne fun heq => hne (hmin_eq x (subset_closure hx) ?_)
  exact fun y hy => heq ▸ hminA hy

/-- Enlarging an admissible mass ball changes its local Gibbs mass by an exponentially small
relative error. The closed shell between the radii has a positive potential gap. -/
theorem well_mass_enlargement {d : ℕ} (V : EKPotential d) (Ba Bb : MassBall V)
    (hr : Ba.r ≤ Bb.r) :
    (∃ gap > 0, ∀ x ∈ Metric.closedBall V.mA Bb.r \ Metric.ball V.mA Ba.r,
      V.U V.mA + gap ≤ V.U x) ∧
    ∃ C > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |wellMass Bb ε / wellMass Ba ε - 1| ≤ C * Real.exp (-c / (ε : ℝ)) := by
  let S := Metric.closedBall V.mA Bb.r \ Metric.ball V.mA Ba.r
  have hcompact := isCompact_closedBall V.mA Bb.r
  have hgap : ∃ gap > 0, ∀ x ∈ S, V.U V.mA + gap ≤ V.U x := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, zero_lt_one, fun x hx => (hS ▸ hx : x ∈ (∅ : Set _)).elim⟩
    obtain ⟨y, hy, hmin⟩ := (hcompact.diff Metric.isOpen_ball).exists_isMinOn hS
      (potential_assumptions V).smooth.continuous.continuousOn
    have hyne : y ≠ V.mA := fun h => hy.2 (h ▸ Metric.mem_ball_self Ba.r_pos)
    have hylt := wellA_potential_strict_min V y (Bb.closedBall_subset hy.1) hyne
    exact ⟨V.U y - V.U V.mA, sub_pos.mpr hylt, fun x hx => by
      rw [add_sub_cancel]
      exact hmin hx⟩
  obtain ⟨gap, hgap_pos, hgap⟩ := hgap
  refine ⟨⟨gap, hgap_pos, hgap⟩, ?_⟩
  obtain ⟨D, hD, ε₀, hε₀, hmass⟩ := Localization.well_mass_lower_bound V Ba
  let R := Metric.ball V.mA Bb.r \ Metric.ball V.mA Ba.r
  let v := volume.real R
  let p : ℝ := (d : ℝ) / 2
  let c := gap / 2
  let M := (p / c) ^ p
  have hc : 0 < c := half_pos hgap_pos
  have hv : 0 ≤ v := measureReal_nonneg
  refine ⟨1 + v / D * M, by positivity, c, hc, ε₀, hε₀, fun ε hε => ?_⟩
  have he := noise_pos ε
  have hden : 0 < D * (ε : ℝ) ^ p * Real.exp (-V.U V.mA / (ε : ℝ)) := by positivity
  have hmass_pos := hden.trans_le (hmass ε hε)
  have hint : IntegrableOn (gibbsDensity V ε) (Metric.ball V.mA Bb.r) :=
    ((continuous_gibbsDensity V ε).continuousOn.integrableOn_compact hcompact).mono_set
      Metric.ball_subset_closedBall
  have hdiff : ∫ x in R, gibbsDensity V ε x = wellMass Bb ε - wellMass Ba ε :=
    setIntegral_sdiff measurableSet_ball hint (Metric.ball_subset_ball hr)
  have hvol : volume R < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hnum : |wellMass Bb ε - wellMass Ba ε| ≤
      v * Real.exp (-(V.U V.mA + gap) / (ε : ℝ)) := by
    rw [← hdiff, ← Real.norm_eq_abs, mul_comm]
    refine norm_setIntegral_le_of_norm_le_const hvol fun x hx => ?_
    rw [Real.norm_of_nonneg (gibbsDensity_pos V ε x).le, gibbsDensity]
    have hxS : x ∈ S := ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (hgap x hxS)) he.le)
  have hpoly : ((ε : ℝ) ^ p)⁻¹ ≤ M * Real.exp (c / (ε : ℝ)) := by
    have hbound := ProbabilityTheory.rpow_abs_le_mul_exp_abs ((ε : ℝ)⁻¹)
      (p := p) (t := c) (by positivity) hc.ne'
    rwa [abs_of_pos hc, abs_of_nonneg (inv_nonneg.mpr he.le), Real.inv_rpow he.le,
      ← div_eq_mul_inv] at hbound
  calc
    _ = |(wellMass Bb ε - wellMass Ba ε) / wellMass Ba ε| := by
      rw [sub_div, div_self hmass_pos.ne']
    _ = |wellMass Bb ε - wellMass Ba ε| / wellMass Ba ε := by
      rw [abs_div, abs_of_pos hmass_pos]
    _ ≤ (v * Real.exp (-(V.U V.mA + gap) / (ε : ℝ))) /
        (D * (ε : ℝ) ^ p * Real.exp (-V.U V.mA / (ε : ℝ))) :=
      div_le_div₀ (mul_nonneg hv (Real.exp_pos _).le) hnum hden (hmass ε hε)
    _ = (v / D) * ((ε : ℝ) ^ p)⁻¹ * Real.exp (-gap / (ε : ℝ)) := by
      rw [show -(V.U V.mA + gap) / (ε : ℝ) =
        -gap / (ε : ℝ) + -V.U V.mA / (ε : ℝ) by ring, Real.exp_add]
      field_simp [Real.exp_ne_zero, hD.ne', (Real.rpow_pos_of_pos he p).ne']
    _ ≤ (v / D) * (M * Real.exp (c / (ε : ℝ))) * Real.exp (-gap / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (div_nonneg hv hD.le))
        (Real.exp_pos _).le
    _ = (v / D * M) * Real.exp (-c / (ε : ℝ)) := by
      rw [← mul_assoc, mul_assoc (v / D * M), ← Real.exp_add]
      congr 2
      dsimp only [c]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

end EyringKramer.Time

end
