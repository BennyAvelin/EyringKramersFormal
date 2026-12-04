/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import EyringKramer.Examples.Quartic.IntervalChangeOfVariables

/-!
# The change of variables at the left quartic minimum

The substitution at the left minimum converts the quartic phase into a Gaussian
phase with its inverse Jacobian `minimumJacobian`.
-/

public section

open MeasureTheory Set

namespace EyringKramer.Quartic

/-- The quadratic substitution at the left minimum gives a Gaussian weight times
the inverse Jacobian on the interval with the two transformed endpoints. -/
theorem minimum_change_of_variables (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    (∀ t ∈ Icc (-(ℓ : ℝ)) ℓ,
      well (-1 + t) = minimumChange t ^ 2 ∧ minimumChange t < 1 / 2 ∧
        1 - Real.sqrt (1 - 2 * minimumChange t) = t) ∧
    (∀ u ∈ Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ),
      HasDerivAt (fun v : ℝ => 1 - Real.sqrt (1 - 2 * v))
        ((Real.sqrt (1 - 2 * u))⁻¹) u) ∧
    ∀ ε : Ioc (0 : ℝ) 1,
      minimumIntegral ℓ ε = ∫ u in Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ),
        Real.exp (-u ^ 2 / ε) * (Real.sqrt (1 - 2 * u))⁻¹ := by
  let a : ℝ := -(ℓ : ℝ)
  let b : ℝ := ℓ
  let c := minimumChange a
  let d := minimumChange b
  let ψ := fun u : ℝ => 1 - Real.sqrt (1 - 2 * u)
  have hab : a < b := neg_lt_self ℓ.property.1
  have hwell : ∀ t : ℝ, well (-1 + t) = minimumChange t ^ 2 := by
    intro t
    unfold well minimumChange
    ring
  have hbranch : ∀ t ∈ Icc a b, minimumChange t < 1 / 2 ∧ ψ (minimumChange t) = t := by
    intro t ht
    have ht1 : 0 < 1 - t := by
      have htb : t ≤ (ℓ : ℝ) := ht.2
      linarith only [htb, ℓ.property.2]
    have hsq : 1 - 2 * minimumChange t = (1 - t) ^ 2 := by
      unfold minimumChange
      ring
    constructor
    · linarith only [hsq, sq_pos_of_pos ht1]
    · change 1 - Real.sqrt (1 - 2 * minimumChange t) = t
      rw [hsq, Real.sqrt_sq ht1.le, sub_sub_cancel]
  have hrad : ∀ u ∈ Icc c d, 0 < 1 - 2 * u := by
    intro u hu
    have hud : u ≤ minimumChange b := hu.2
    linarith only [hud, (hbranch b ⟨hab.le, le_rfl⟩).1]
  have hderiv : ∀ u ∈ Ioo c d, HasDerivAt ψ ((Real.sqrt (1 - 2 * u))⁻¹) u := by
    intro u hu
    have hlin : HasDerivAt (fun v : ℝ => 1 - 2 * v) (-2) u := by
      simpa only [zero_sub, mul_one] using
        ((hasDerivAt_id' u).const_mul (2 : ℝ)).const_sub 1
    have hpos := hrad u (Ioo_subset_Icc_self hu)
    have hsqrt := (Real.sqrt_pos.mpr hpos).ne'
    have h := (hlin.sqrt hpos.ne').const_sub 1
    convert h using 1
    field_simp [hsqrt]
  refine ⟨fun t ht => ⟨hwell t, hbranch t ht⟩, hderiv, ?_⟩
  have hmono : StrictMonoOn minimumChange (Icc a b) := by
    intro x hx y hy hxy
    have hxℓ : x ≤ (ℓ : ℝ) := hx.2
    have hyℓ : y ≤ (ℓ : ℝ) := hy.2
    have hfactor : 0 < 1 - (x + y) / 2 := by
      linarith only [hxℓ, hyℓ, ℓ.property.2]
    apply sub_pos.mp
    calc
      0 < (y - x) * (1 - (x + y) / 2) := mul_pos (sub_pos.mpr hxy) hfactor
      _ = minimumChange y - minimumChange x := by
        unfold minimumChange
        ring
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hcd : c < d := hmono ha hb hab
  have hmono' := hmono.mono Ioo_subset_Icc_self
  have hφ : ContDiff ℝ (⊤ : ℕ∞) minimumChange := by
    unfold minimumChange
    fun_prop
  have hmap : BijOn minimumChange (Ioo a b) (Ioo c d) := by
    have himage := hφ.continuous.continuousOn.image_Ioo_of_strictMonoOn hab.le hmono
    rw [← himage]
    exact hmono'.injOn.bijOn_image
  have hleft : LeftInvOn ψ minimumChange (Ioo a b) :=
    fun t ht => (hbranch t (Ioo_subset_Icc_self ht)).2
  have hright : LeftInvOn minimumChange ψ (Ioo c d) :=
    hmap.surjOn.leftInvOn_of_rightInvOn hleft
  have hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioo c d) := by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => 1 - 2 * u) (Ioo c d) := by
      fun_prop
    exact contDiffOn_const.sub (hs.sqrt fun u hu => (hrad u (Ioo_subset_Icc_self hu)).ne')
  intro ε
  let f := fun t : ℝ => Real.exp (-well (-1 + t) / (ε : ℝ))
  let g := fun u : ℝ => Real.exp (-u ^ 2 / (ε : ℝ)) * (Real.sqrt (1 - 2 * u))⁻¹
  have hweight : EqOn (fun u => f (ψ u) * |deriv ψ u|) g (Ioo c d) := by
    intro u hu
    have hnonneg : 0 ≤ (Real.sqrt (1 - 2 * u))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    dsimp only [f, g]
    rw [hwell, hright hu, (hderiv u hu).deriv, abs_of_nonneg hnonneg]
  have hg : IntegrableOn g (Ioo c d) := by
    have hexp : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / (ε : ℝ))) := by fun_prop
    have hsqrt : Continuous (fun u : ℝ => Real.sqrt (1 - 2 * u)) := by fun_prop
    have hinv := hsqrt.continuousOn.inv₀
      (fun u hu => (Real.sqrt_pos.mpr (hrad u hu)).ne')
    exact (hexp.continuousOn.mul hinv).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf := (integrableOn_congr_fun hweight measurableSet_Ioo).mpr hg
  exact (interval_inverse_change_of_variables a b c d hab hcd minimumChange ψ
    hφ.contDiffOn hψ hmap (fun _ ht => hleft ht) (fun _ hu => hright hu)
    (Or.inl hmono') f hf).2.trans (setIntegral_congr_fun measurableSet_Ioo hweight)

end EyringKramer.Quartic

end
