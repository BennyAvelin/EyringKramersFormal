/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# Integrability of the divergence for compactly supported fields

Prove integrability of directional derivatives of compactly supported `C¹` maps
and of the divergence of a compactly supported `C¹` vector field.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace EyringKramer.Poisson.Green

/-- A fixed directional derivative of a compactly supported `C¹` map is integrable
with respect to a measure finite on compact sets. -/
theorem integrable_fderiv_apply_of_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → F} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) (v : E) :
    Integrable (fun x ↦ fderiv ℝ f x v) μ :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hfs.fderiv_apply (𝕜 := ℝ) v)

/-- The divergence of a compactly supported `C¹` vector field is integrable with
respect to volume restricted to any set. -/
theorem integrableOn_divergence_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) (O : Set E) :
    IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) O volume := by
  let b := stdOrthonormalBasis ℝ E
  have htr (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap =
        ∑ i, inner ℝ (b i) ((fderiv ℝ X x) (b i)) := by
    simpa using LinearMap.trace_eq_sum_inner (fderiv ℝ X x).toLinearMap b
  simp_rw [htr]
  apply Integrable.integrableOn
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (innerSL ℝ (b i)).integrable_comp (integrable_fderiv_apply_of_hasCompactSupport hX hXs _)

end EyringKramer.Poisson.Green

end
