/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-! # Absolutely continuous representatives of interval weak derivatives

Tau Ceti supplies continuous representatives and their weak-line calculus. This module
adapts the agreement and derivative to the restricted measures used by chart fibers.

Integrating the derivative between two points of the closed interval gives the difference
of the representative's values at those points.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace Distributions Topology

namespace EyringKramer

/-- A weak line derivative `g` integrable on `(a, b)` yields an absolutely continuous
representative on `[a, b]`. It agrees almost everywhere with `u` on the closed interval,
has derivative `g` almost everywhere in the interior, and its increments are given
by the oriented integral of `g` between any two points in `[a, b]`. -/
theorem exists_interval_representative {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u g 1)
    (hg : IntegrableOn g (Ioo a b)) :
    ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Icc a b)] u ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (g t) t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (∫ r in s..t, g r) = v t - v s := by
  obtain ⟨v, hv, huv⟩ := hweak.exists_continuousOn_ae_eq hg
  refine ⟨v, hweak.absolutelyContinuousOnInterval hg hv huv hab.le, ?_, ?_, ?_⟩
  · rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact huv.symm
  · filter_upwards [ae_restrict_of_ae
      (hweak.ae_hasDerivAt (hv.mono Ioo_subset_Icc_self) huv hab.le),
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    apply ht
    rw [uIoc_of_le hab.le]
    exact Ioo_subset_Ioc_self hmem
  · intro s hs t ht
    exact hweak.integral_eq_sub hg hv huv hs ht

end EyringKramer

end
