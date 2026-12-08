/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-! # Sobolev rigidity on connected open sets -/

public section

open MeasureTheory TopologicalSpace

namespace EyringKramer.Multiwell.LocalSaddle

/-- A Sobolev function with a.e. zero weak gradient on a connected open set is a.e. constant.
This is the local rigidity statement of Evans, Section 5.10, Problem 10. -/
theorem zero_weak_gradient_eq_const {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2)
    (hg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.gradient v x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value v x = c := by
  exact TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hΩ.isPreconnected
    (Lp.eq_zero_iff_ae_eq_zero.mpr hg)

end EyringKramer.Multiwell.LocalSaddle
