/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.WeakDifferential

/-! # A common exceptional set for one-dimensional fiber tests

A countable dense family of interval tests gives a single null exceptional set outside
which the weak derivative identity holds for every test function.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace Distributions Topology

namespace EyringKramer

/-- If each member of an indexed family in a second-countable space satisfies a closed
condition almost everywhere, then almost everywhere every member satisfies the condition. -/
theorem ae_forall_of_closed {α X ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace X] [SecondCountableTopology X]
    (f : ι → X) (P : α → X → Prop) (hclosed : ∀ a, IsClosed {x | P a x})
    (h : ∀ i, ∀ᵐ a ∂μ, P a (f i)) : ∀ᵐ a ∂μ, ∀ i, P a (f i) := by
  obtain ⟨S, hSc, hSf, hfS⟩ := exists_countable_dense_subset (range f)
  have hS : ∀ x ∈ S, ∀ᵐ a ∂μ, P a x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hSf hx
    exact h i
  filter_upwards [(ae_ball_iff hSc).2 hS] with a ha i
  exact (closure_minimal (fun x hx => ha x hx) (hclosed a)) (hfS (mem_range_self i))

private theorem weightedIntegral_continuous {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Ioo a b)) :
    Continuous (fun f : C(Icc a b, ℝ) =>
      ∫ t in Ioo a b, w t * f (projIcc a b hab t)) := by
  let eval (f : C(Icc a b, ℝ)) : ℝ → ℝ := fun t => f (projIcc a b hab t)
  have hev (f : C(Icc a b, ℝ)) : IntegrableOn (fun t => w t * eval f t) (Ioo a b) :=
    by
      rw [IntegrableOn]
      exact hw.integrable.mul_bdd (f.continuous.comp continuous_projIcc).aestronglyMeasurable
          (.of_forall fun t => f.norm_coe_le_norm _)
  let L : C(Icc a b, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in Ioo a b, w t * eval f t
      map_add' := fun f g => by
        simp only [eval, ContinuousMap.add_apply, mul_add]
        exact integral_add (hev f) (hev g)
      map_smul' := fun c f => by
        simp only [eval, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (w _) c]
        exact integral_const_mul c _ }
  have hbound : ∀ f, ‖L f‖ ≤ (∫ t in Ioo a b, ‖w t‖) * ‖f‖ := by
    intro f
    change ‖∫ t in Ioo a b, w t * eval f t‖ ≤ _
    calc
      _ ≤ ∫ t in Ioo a b, ‖w t * eval f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo a b, ‖w t‖ * ‖f‖ := by
        apply integral_mono (hev f).norm (hw.norm.mul_const _)
        intro t
        exact (norm_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
      _ = _ := integral_mul_const _ _
  exact (L.mkContinuous _ hbound).continuous

/-- Suppose the functions and candidate weak derivatives on the interval fibers are
integrable for almost every fiber. If each smooth compactly supported interval test
gives the weak derivative identity for almost every fiber, then almost every fiber
has the stated weak derivative with one exceptional set for all tests. -/
theorem ae_all_interval_tests {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : ℝ} (hab : a < b) {u g : ℝ × α → ℝ}
    (hu : ∀ᵐ y ∂μ, IntegrableOn (fun t => u (t, y)) (Ioo a b))
    (hg : ∀ᵐ y ∂μ, IntegrableOn (fun t => g (t, y)) (Ioo a b))
    (htest : ∀ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ), ∀ᵐ y ∂μ,
      (∫ t in Ioo a b, deriv (ψ : ℝ → ℝ) t * u (t, y)) =
        -(∫ t in Ioo a b, ψ t * g (t, y))) :
    ∀ᵐ y ∂μ, TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t => u (t, y)) (fun t => g (t, y)) 1 := by
  let jet (ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
      C(Icc a b, ℝ) × C(Icc a b, ℝ) :=
    (⟨fun t => ψ t, ψ.continuous.comp continuous_subtypeVal⟩,
      ⟨fun t => deriv (ψ : ℝ → ℝ) t,
        (ψ.contDiff.continuous_deriv (by simp only [WithTop.le_coe_top, ne_eq, WithTop.one_ne_top,
          not_false_eq_true])).comp
          continuous_subtypeVal⟩)
  let R (y : α) (F : C(Icc a b, ℝ) × C(Icc a b, ℝ)) : ℝ :=
    (∫ t in Ioo a b, u (t, y) * F.2 (projIcc a b hab.le t)) +
      ∫ t in Ioo a b, g (t, y) * F.1 (projIcc a b hab.le t)
  have hjet (y : α) (ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
      R y (jet ψ) = (∫ t in Ioo a b, deriv (ψ : ℝ → ℝ) t * u (t, y)) +
        ∫ t in Ioo a b, ψ t * g (t, y) := by
    apply congrArg₂ (· + ·)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [jet, ContinuousMap.coe_mk, projIcc_of_mem hab.le
        (Ioo_subset_Icc_self ht), mul_comm]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [jet, ContinuousMap.coe_mk, projIcc_of_mem hab.le
        (Ioo_subset_Icc_self ht), mul_comm]
  let P (y : α) (F : C(Icc a b, ℝ) × C(Icc a b, ℝ)) : Prop :=
    IntegrableOn (fun t => u (t, y)) (Ioo a b) →
      IntegrableOn (fun t => g (t, y)) (Ioo a b) → R y F = 0
  have hclosed (y : α) : IsClosed {F | P y F} := by
    by_cases huy : IntegrableOn (fun t => u (t, y)) (Ioo a b)
    · by_cases hgy : IntegrableOn (fun t => g (t, y)) (Ioo a b)
      · have hc : Continuous (R y) :=
          ((weightedIntegral_continuous hab.le huy).comp continuous_snd).add
            ((weightedIntegral_continuous hab.le hgy).comp continuous_fst)
        simpa only [P, huy, hgy, true_implies] using isClosed_eq hc continuous_const
      · simp only [P, hgy, IsEmpty.forall_iff, implies_true, ofPred_true, isClosed_univ]
    · simp only [P, huy, IsEmpty.forall_iff, ofPred_true, isClosed_univ]
  have hP (ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) : ∀ᵐ y ∂μ, P y (jet ψ) := by
    filter_upwards [htest ψ] with y hy _ _
    rw [hjet, hy, neg_add_cancel]
  filter_upwards [ae_forall_of_closed jet P hclosed hP, hu, hg] with y hy huy hgy
  apply (TauCeti.hasWeakLineDerivOn_iff huy.locallyIntegrableOn
    hgy.locallyIntegrableOn).2
  intro φ hφ hφc hφs
  let ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := ⟨φ, hφ, hφc, hφs⟩
  have hid := hy ψ huy hgy
  rw [hjet] at hid
  have hl := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
    (μ := volume) (w := fun t => u (t, y)) ψ 1
  have hr := TauCeti.setIntegral_smul_eq_integral_smul
    (μ := volume) (w := fun t => g (t, y)) ψ
  change (∫ t in Ioo a b, lineDeriv ℝ φ t 1 * u (t, y)) =
    (∫ t, lineDeriv ℝ φ t 1 * u (t, y)) at hl
  change (∫ t in Ioo a b, φ t * g (t, y)) = (∫ t, φ t * g (t, y)) at hr
  simp only [TauCeti.lineDeriv_one] at hl
  simp only [TauCeti.lineDeriv_one, smul_eq_mul]
  rw [← hl, ← hr]
  exact eq_neg_of_add_eq_zero_left hid

end EyringKramer

end
