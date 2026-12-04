/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Setting.BoundaryTrace
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SobolevTraceMatching
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Traces of capacity-admissible functions

The almost-everywhere values of a capacity-admissible function on the two terminals
determine its traces from both sides of each terminal boundary.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

private theorem memH1NearBoundary_of_memWeightedH1 {d : ℕ} {V : EKPotential d}
    {ε : Ioc (0 : ℝ) 1} {D : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g) : MemH1NearBoundary D u := by
  intro x _
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x 1, Metric.isOpen_ball⟩
  obtain ⟨c, hc, hcmp⟩ :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).exists_restrict_le_smul_withDensity_ofReal
      (isCompact_closedBall x 1) (continuous_gibbsDensity V ε).continuousOn
      (fun y _ => gibbsDensity_pos V ε y)
  rw [← gibbs_eq_withDensity] at hcmp
  have hΩ : volume.restrict Ω ≤ c • gibbs V ε :=
    (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl).trans hcmp
  have hg : LocallyIntegrable (fun y => innerSL ℝ (g y)) := by
    simpa only [Function.comp_def] using
      locallyIntegrableOn_univ.1
        ((innerSL ℝ).locallyIntegrableOn_comp (hu.1.2.1.locallyIntegrableOn univ))
  have hw : TauCeti.HasWeakFDerivOn volume Ω u (fun y => innerSL ℝ (g y)) := by
    refine TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul hu.1.1 hg ?_ Ω
    intro φ hφ hφc v
    simpa only [smul_eq_mul, innerSL_apply_apply, mul_comm] using hu.1.2.2 φ hφ hφc v
  obtain ⟨w, hw₁, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    ((hu.2.1.smul_measure hc).mono_measure hΩ) ((hu.2.2.smul_measure hc).mono_measure hΩ) hw
  exact ⟨Ω, Metric.mem_ball_self zero_lt_one, w, hw₁⟩

private theorem terminal_traces_of_ae_const {d : ℕ}
    {K D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D) (hK : K = closure D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemH1NearBoundary D u) {c : ℝ}
    (hc : ∀ᵐ x ∂volume, x ∈ interior K → u x = c) :
    HasBoundaryTrace (interior K) u (fun _ => c) ∧ HasBoundaryTrace Kᶜ u (fun _ => c) := by
  rw [hK, hD.interior_closure] at hc ⊢
  obtain ⟨t, _, hin, hout, hconst⟩ := sobolev_traces_match D hD u hu
  have ht := hconst c ((ae_restrict_iff' hD.1.measurableSet).2 hc)
  exact ⟨HasBoundaryTrace.congr_right ht hin,
    HasBoundaryTrace.congr_right (by rwa [hD.frontier_exterior]) hout⟩

/-- For `ε ∈ (0, 1]`, a capacity-admissible function has trace `1` from both the interior
and exterior of `Tm.A`, and trace `0` from both the interior and exterior of `Tm.B`. -/
theorem admissible_terminal_traces {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu : IsCapacityAdmissible Tm ε u g) :
    HasBoundaryTrace (interior Tm.A) u (fun _ => 1) ∧ HasBoundaryTrace Tm.Aᶜ u (fun _ => 1) ∧
      HasBoundaryTrace (interior Tm.B) u (fun _ => 0) ∧ HasBoundaryTrace Tm.Bᶜ u (fun _ => 0) := by
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, hDb, hB⟩, _⟩ := terminals_assumptions Tm
  obtain ⟨hinA, houtA⟩ :=
    terminal_traces_of_ae_const hDa hA (memH1NearBoundary_of_memWeightedH1 hu.1) hu.2.1
  obtain ⟨hinB, houtB⟩ :=
    terminal_traces_of_ae_const hDb hB (memH1NearBoundary_of_memWeightedH1 hu.1) hu.2.2
  exact ⟨hinA, houtA, hinB, houtB⟩

end EyringKramer

end
