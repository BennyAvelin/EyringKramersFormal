/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Jensen's inequality for the exponential function
-/

public section

open MeasureTheory

namespace EyringKramer.Localization

/-- Exponential Jensen inequality for an integrable function on a probability space. -/
theorem exponential_jensen {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (v : X → ℝ) (hv : Integrable v ν)
    (he : Integrable (fun x => Real.exp (v x)) ν) :
    Real.exp (∫ x, v x ∂ν) ≤ ∫ x, Real.exp (v x) ∂ν := by
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun x => Set.mem_univ (v x)) hv he

end EyringKramer.Localization
