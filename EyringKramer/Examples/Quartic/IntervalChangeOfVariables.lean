/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Change of variables through a smooth inverse on open intervals

Apply the one-dimensional Jacobian formula to the inverse map. The inverse identities
and the given bijection identify its image with the original interval.
-/

public section

open MeasureTheory Set

namespace EyringKramer.Quartic

/-- Integrability and the change of variables formula for a smooth interval inverse. -/
theorem interval_inverse_change_of_variables (a b c d : ℝ) (_hab : a < b) (_hcd : c < d)
    (φ ψ : ℝ → ℝ) (_hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo a b))
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioo c d)) (hmap : BijOn φ (Ioo a b) (Ioo c d))
    (hleft : ∀ t ∈ Ioo a b, ψ (φ t) = t) (hright : ∀ u ∈ Ioo c d, φ (ψ u) = u)
    (_hmono : StrictMonoOn φ (Ioo a b) ∨ StrictAntiOn φ (Ioo a b)) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun u => f (ψ u) * |deriv ψ u|) (Ioo c d)) :
    IntegrableOn f (Ioo a b) ∧
      (∫ t in Ioo a b, f t) = ∫ u in Ioo c d, f (ψ u) * |deriv ψ u| := by
  have hψimage : ψ '' Ioo c d = Ioo a b := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨t, ht, htu⟩ := hmap.surjOn hu
      rw [← htu, hleft t ht]
      exact ht
    · intro t ht
      exact ⟨φ t, hmap.mapsTo ht, hleft t ht⟩
  have hψinj : InjOn ψ (Ioo c d) := by
    intro u hu v hv huv
    calc
      u = φ (ψ u) := (hright u hu).symm
      _ = φ (ψ v) := congrArg φ huv
      _ = v := hright v hv
  have hψderiv : ∀ u ∈ Ioo c d, HasDerivWithinAt ψ (deriv ψ u) (Ioo c d) u := by
    intro u hu
    exact ((hψ.differentiableOn (by simp)).hasDerivAt
      (isOpen_Ioo.mem_nhds hu)).hasDerivWithinAt
  constructor
  · have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hψderiv hψinj f
    rw [hψimage] at hiff
    apply hiff.mpr
    simpa only [smul_eq_mul, mul_comm] using hf
  · have heq := integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hψderiv hψinj f
    simpa only [hψimage, smul_eq_mul, mul_comm] using heq

end EyringKramer.Quartic

end
