/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.FiberTests

/-! # Weak derivatives on almost every product fiber

Integration by parts in the interval coordinate of a product domain gives the
one-dimensional weak derivative identity on almost every fiber.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace Distributions Topology

namespace EyringKramer

private theorem tsupport_separated_mul {Y : Type*} [TopologicalSpace Y]
    (ψ : ℝ → ℝ) (η : Y → ℝ) :
    tsupport (fun p : ℝ × Y => ψ p.1 * η p.2) ⊆ tsupport ψ ×ˢ tsupport η := by
  apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport η))
  intro p hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩

/-- If `u` and its weak derivative `g` in direction `(1, 0)` are integrable on the open
product, then for almost every cross-section point `y`, `g (·, y)` is the weak
line derivative of `u (·, y)` on the interval. -/
theorem ae_hasWeakLineDerivOn_fiber {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {a b : ℝ} (hab : a < b) {D : Set Y} (hD : IsOpen D)
    {u g : ℝ × Y → ℝ}
    (hu : IntegrableOn u (Ioo a b ×ˢ D)) (hg : IntegrableOn g (Ioo a b ×ˢ D))
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b ×ˢ D, isOpen_Ioo.prod hD⟩
      u g (1, 0)) :
    ∀ᵐ y ∂volume.restrict D, TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t => u (t, y)) (fun t => g (t, y)) 1 := by
  have hμ : (volume : Measure (ℝ × Y)).restrict (Ioo a b ×ˢ D) =
      (volume.restrict (Ioo a b)).prod (volume.restrict D) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hui : Integrable u ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    simpa only [IntegrableOn, hμ] using hu
  have hgi : Integrable g ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    simpa only [IntegrableOn, hμ] using hg
  apply ae_all_interval_tests hab hui.prod_left_ae hgi.prod_left_ae
  intro ψ
  have hψd : Differentiable ℝ (ψ : ℝ → ℝ) := ψ.contDiff.differentiable (by simp only [ne_eq,
    WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  have hψc : Continuous (deriv (ψ : ℝ → ℝ)) := ψ.contDiff.continuous_deriv (by simp only
    [WithTop.le_coe_top, ne_eq, WithTop.one_ne_top, not_false_eq_true])
  obtain ⟨Cψ, hCψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨Cdψ, hCdψ⟩ := hψc.bounded_above_of_compact_support ψ.hasCompactSupport.deriv
  let f₁ (p : ℝ × Y) : ℝ := deriv (ψ : ℝ → ℝ) p.1 * u p
  let f₂ (p : ℝ × Y) : ℝ := ψ p.1 * g p
  have hf₁ : Integrable f₁ ((volume.restrict (Ioo a b)).prod (volume.restrict D)) :=
    hui.bdd_mul (hψc.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => hCdψ p.1)
  have hf₂ : Integrable f₂ ((volume.restrict (Ioo a b)).prod (volume.restrict D)) :=
    hgi.bdd_mul (ψ.continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => hCψ p.1)
  let R (y : Y) : ℝ := (∫ t in Ioo a b, f₁ (t, y)) + ∫ t in Ioo a b, f₂ (t, y)
  have hRi : IntegrableOn R D := by
    simpa only [IntegrableOn, R, Pi.add_def] using
      hf₁.integral_prod_right.add hf₂.integral_prod_right
  have hR : ∀ᵐ y ∂volume.restrict D, R y = 0 := by
    apply (ae_restrict_iff' hD.measurableSet).2
    apply hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hRi.locallyIntegrableOn
    intro η hη hηc hηD
    let F (p : ℝ × Y) : ℝ := ψ p.1 * η p.2
    have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
      (ψ.contDiff.comp contDiff_fst).mul (hη.comp contDiff_snd)
    have hFc : HasCompactSupport F :=
      (ψ.hasCompactSupport.prod hηc).of_isClosed_subset (isClosed_tsupport F)
        (tsupport_separated_mul ψ η)
    have hFs : tsupport F ⊆ Ioo a b ×ˢ D :=
      (tsupport_separated_mul ψ η).trans (Set.prod_mono ψ.tsupport_subset hηD)
    have hd : ∀ p : ℝ × Y, lineDeriv ℝ F p (1, 0) =
        deriv (ψ : ℝ → ℝ) p.1 * η p.2 := by
      intro p
      rw [(hF.differentiable (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero,
        not_false_eq_true]) p).lineDeriv_eq_fderiv]
      have h := ((hψd p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
        ((hη.differentiable (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero,
          not_false_eq_true]) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
      change (fderiv ℝ (fun p : ℝ × Y => ψ p.1 * η p.2) p) (1, 0) = _
      change HasFDerivAt (fun p : ℝ × Y => ψ p.1 * η p.2) _ p at h
      rw [h.fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', map_zero, mul_zero, zero_add, smul_eq_mul,
        fderiv_apply_one_eq_deriv]
      exact mul_comm _ _
    let χ : 𝓓(⟨Ioo a b ×ˢ D, isOpen_Ioo.prod hD⟩, ℝ) := ⟨F, hF, hFc, hFs⟩
    have hi := hweak.integral_lineDeriv_smul_eq_neg_integral_smul χ
    have hl := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (w := u) χ (1, 0)
    have hr := TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := g) χ
    change (∫ p, lineDeriv ℝ F p (1, 0) * u p) = -(∫ p, F p * g p) at hi
    change (∫ p in Ioo a b ×ˢ D, lineDeriv ℝ F p (1, 0) * u p) =
      (∫ p, lineDeriv ℝ F p (1, 0) * u p) at hl
    change (∫ p in Ioo a b ×ˢ D, F p * g p) = (∫ p, F p * g p) at hr
    rw [← hl, ← hr] at hi
    simp only [hd, hμ] at hi
    obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
    have hi₁ : Integrable (fun p : ℝ × Y => f₁ p * η p.2)
        ((volume.restrict (Ioo a b)).prod (volume.restrict D)) :=
      hf₁.mul_bdd (hη.continuous.comp continuous_snd).aestronglyMeasurable
        (.of_forall fun p => hCη p.2)
    have hi₂ : Integrable (fun p : ℝ × Y => f₂ p * η p.2)
        ((volume.restrict (Ioo a b)).prod (volume.restrict D)) :=
      hf₂.mul_bdd (hη.continuous.comp continuous_snd).aestronglyMeasurable
        (.of_forall fun p => hCη p.2)
    have hid : (∫ p, f₁ p * η p.2
        ∂((volume.restrict (Ioo a b)).prod (volume.restrict D))) +
        (∫ p, f₂ p * η p.2
        ∂((volume.restrict (Ioo a b)).prod (volume.restrict D))) = 0 := by
      have he₁ : (fun p : ℝ × Y => f₁ p * η p.2) =
          fun p => (deriv (ψ : ℝ → ℝ) p.1 * η p.2) * u p := by
        funext p
        dsimp only [f₁]
        ring
      have he₂ : (fun p : ℝ × Y => f₂ p * η p.2) = fun p => F p * g p := by
        funext p
        dsimp only [f₂, F]
        ring
      rw [he₁, he₂, hi, neg_add_cancel]
    calc
      (∫ y, η y • R y) = ∫ y in D, η y * R y := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hηD h)), zero_mul]
      _ = (∫ p, f₁ p * η p.2
          ∂((volume.restrict (Ioo a b)).prod (volume.restrict D))) +
          (∫ p, f₂ p * η p.2
          ∂((volume.restrict (Ioo a b)).prod (volume.restrict D))) := by
        rw [integral_prod_symm _ hi₁, integral_prod_symm _ hi₂,
          ← integral_add hi₁.integral_prod_right hi₂.integral_prod_right]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [integral_mul_const, R]
        ring
      _ = 0 := hid
  filter_upwards [hR] with y hy
  exact eq_neg_of_add_eq_zero_left hy

end EyringKramer

end
