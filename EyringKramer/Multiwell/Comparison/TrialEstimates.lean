/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Foundations.Gibbs

/-! # Range and weighted integrability estimates for comparison trials

Shared by the trial admissibility and trial energy arguments.
-/

public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- Extending a unit-range vertex vector by zero preserves its range. -/
theorem clusterValue_mem_Icc (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (hc : ∀ v, c v ∈ Icc 0 1) (v : Set (EuclideanSpace ℝ (Fin d))) :
    clusterValue G c v ∈ Icc 0 1 := by
  classical
  unfold clusterValue
  split
  · exact hc _
  · exact ⟨le_rfl, zero_le_one⟩

/-- The quadratic lower bound on the potential transfers Lebesgue `L²` to Gibbs `L²`. -/
theorem memLp_two_gibbs_of_volume (ε : Ioc (0 : ℝ) 1)
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : MemLp f 2 volume) : MemLp f 2 (gibbs U.U ε) := by
  obtain ⟨b, hb, D, hD⟩ := U.quadratic_lower
  apply hf.of_measure_le_smul (c := ENNReal.ofReal (Real.exp (D / ε))) ENNReal.ofReal_ne_top
  rw [gibbs, ← withDensity_const]
  apply withDensity_mono
  apply ae_of_all
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right ε.property.1).mpr
  linarith only [hD x, mul_nonneg hb.le (sq_nonneg ‖x‖)]

end EyringKramer.Multiwell.Comparison
