/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Vanishing of the divergence integral away from the frontier

Show that the integral of the divergence vanishes for a field supported inside
the domain or disjoint from it.
-/

@[expose] public section

open MeasureTheory

namespace EyringKramer.Poisson.Green

/-- The divergence integral on a set vanishes if the topological support of the
compactly supported `C¹` field is contained in the set or disjoint from it. -/
theorem integral_divergence_eq_zero_of_support_inside_or_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (O : Set E) (Y : E → E) (hY : ContDiff ℝ 1 Y) (hYs : HasCompactSupport Y)
    (hs : tsupport Y ⊆ O ∨ Disjoint (tsupport Y) O) :
    (∫ x in O, LinearMap.trace ℝ E (fderiv ℝ Y x).toLinearMap) = 0 := by
  classical
  rcases hs with hinside | hdisj
  · let b := stdOrthonormalBasis ℝ E
    have htrace (x : E) :
        LinearMap.trace ℝ E (fderiv ℝ Y x).toLinearMap =
          ∑ i, inner ℝ (b i) ((fderiv ℝ Y x) (b i)) := by
      simpa using LinearMap.trace_eq_sum_inner (fderiv ℝ Y x).toLinearMap b
    have hterm_int (i : Fin (Module.finrank ℝ E)) :
        Integrable (fun x : E => inner ℝ (b i) (fderiv ℝ Y x (b i)))
          (volume.restrict O) := by
      exact (innerSL ℝ (b i)).integrable_comp <|
        (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hY hYs (b i)).integrableOn
    have hterm_eq (i : Fin (Module.finrank ℝ E)) :
        ∫ x in O, inner ℝ (b i) (fderiv ℝ Y x (b i)) ∂volume =
          ∫ x, inner ℝ (b i) (fderiv ℝ Y x (b i)) ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hxO
      have hxY : x ∉ tsupport Y := by
        intro hxY
        exact hxO (hinside hxY)
      rw [fderiv_of_notMem_tsupport ℝ hxY]
      simp
    have hterm_zero (i : Fin (Module.finrank ℝ E)) :
        ∫ x in O, inner ℝ (b i) (fderiv ℝ Y x (b i)) ∂volume = 0 := by
      rw [hterm_eq i]
      have hdi : Integrable (fun x : E => fderiv ℝ Y x (b i)) volume :=
        TauCeti.integrable_fderiv_apply_of_hasCompactSupport hY hYs (b i)
      calc
        ∫ x, inner ℝ (b i) (fderiv ℝ Y x (b i)) ∂volume =
            inner ℝ (b i) (∫ x, fderiv ℝ Y x (b i) ∂volume) := by
          simpa only [innerSL_apply_apply] using
            (innerSL ℝ (b i)).integral_comp_comm hdi
        _ = 0 := by
          rw [TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hY hYs (b i)]
          simp
    calc
      ∫ x in O, LinearMap.trace ℝ E (fderiv ℝ Y x).toLinearMap ∂volume =
          ∫ x in O, ∑ i : Fin (Module.finrank ℝ E),
            inner ℝ (b i) (fderiv ℝ Y x (b i)) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall htrace
      _ = ∑ i : Fin (Module.finrank ℝ E),
          ∫ x in O, inner ℝ (b i) (fderiv ℝ Y x (b i)) ∂volume := by
        rw [integral_finsetSum Finset.univ (fun i hi => hterm_int i)]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact hterm_zero i
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hxO
    have hxY : x ∉ tsupport Y := by
      intro hxY
      exact (Set.disjoint_left.mp hdisj) hxY hxO
    rw [fderiv_of_notMem_tsupport ℝ hxY]
    simp

end EyringKramer.Poisson.Green

end
