/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sobolev representatives for localized extensions

Apply the Hilbert Sobolev embedding to whole-space extensions of localized functions.
Tau Ceti supplies both finite-order and smooth real-valued representatives.
-/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Analytic

set_option linter.unusedVariables false in
/-- Whole-space localized Sobolev functions have representatives of the prescribed regularity.
Membership in every integer-order Sobolev space gives a single smooth representative.
The dimension hypothesis is retained although the library embedding covers dimension zero. -/
theorem localized_sobolev_exists_contDiff {d : ℕ} (hd : 1 ≤ d) :
    (∀ (k j : ℕ), (j : ℝ) + (d : ℝ) / 2 < k →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        u ∈ TemperedDistribution.realSobolevFunctions (EuclideanSpace ℝ (Fin d)) (k : ℝ) 2 →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ j v ∧ v =ᵐ[volume] u) ∧
    ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k : ℕ,
        u ∈ TemperedDistribution.realSobolevFunctions (EuclideanSpace ℝ (Fin d)) (k : ℝ) 2) →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ v =ᵐ[volume] u := by
  constructor
  · intro k j hkj u hu
    have hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 2 * j < 2 * k := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      linarith only [hkj]
    obtain ⟨v, hv, huv⟩ :=
      TemperedDistribution.exists_contDiff_ae_eq_of_mem_realSobolevFunctions hs hu
    exact ⟨v, hv, huv.symm⟩
  · intro u hu
    obtain ⟨v, hv, huv⟩ :=
      TemperedDistribution.exists_contDiff_ae_eq_of_forall_mem_realSobolevFunctions hu
    exact ⟨v, hv, huv.symm⟩

end EyringKramer.Multiwell.Analytic
