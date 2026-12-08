/-
Copyright (c) 2026 Benny Avelin and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, the Tau Ceti contributors
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Sobolev.WeakDeriv.LinearSurjection
import TauCeti.MeasureTheory.Function.MemLpLoc.Submersion
import TauCeti.Topology.Algebra.Support
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! # The constant extension from an interval to a disk -/

public noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace ContDiff Distributions

namespace EyringKramer.Multiwell.Analytic.DimensionOneLift

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "X₂" => EuclideanSpace ℝ (Fin 2)

/-- Split the first and second coordinates, retaining the Euclidean one-dimensional carrier. -/
private def coordinates : X₂ ≃L[ℝ] X₁ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans <|
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans <|
      (PiLp.equivOfUnique (ι := Fin 1) 2 ℝ (fun _ => ℝ)).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)

def projection : X₂ →L[ℝ] X₁ :=
  (ContinuousLinearMap.fst ℝ X₁ ℝ).comp coordinates.toContinuousLinearMap

def inclusion : X₁ →L[ℝ] X₂ :=
  coordinates.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X₁ ℝ)

@[simp] theorem projection_apply (x : X₂) :
    projection x = WithLp.toLp 2 (fun _ : Fin 1 => x 0) := by rfl

@[simp] theorem inclusion_apply (y : X₁) : inclusion y = EuclideanSpace.single 0 (y 0) := by
  ext i
  fin_cases i <;> simp [inclusion, coordinates]

@[simp] private theorem projection_inclusion (y : X₁) : projection (inclusion y) = y := by
  ext i
  fin_cases i
  simp

private theorem projection_surjective : Function.Surjective projection :=
  fun y => ⟨inclusion y, projection_inclusion y⟩

@[simp] private theorem norm_one (y : X₁) : ‖y‖ = |y 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

@[simp] theorem norm_inclusion (y : X₁) : ‖inclusion y‖ = ‖y‖ := by
  simp only [inclusion_apply, PiLp.norm_single, Real.norm_eq_abs, norm_one]

private theorem norm_projection_le (x : X₂) : ‖projection x‖ ≤ ‖x‖ := by
  rw [norm_one, projection_apply]
  exact PiLp.norm_apply_le x 0

private theorem projection_ball {R : ℝ} :
    MapsTo projection (Metric.ball (0 : X₂) R) (Metric.ball (0 : X₁) R) := by
  intro x hx
  simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
  exact (norm_projection_le x).trans_lt hx

theorem projection_quasiMeasurePreserving {R : ℝ} :
    QuasiMeasurePreserving projection (volume.restrict (Metric.ball (0 : X₂) R))
      (volume.restrict (Metric.ball (0 : X₁) R)) :=
  (projection.toLinearMap.quasiMeasurePreserving_of_surjective projection_surjective
    volume volume).restrict projection_ball

private theorem coordinates_measurePreserving : MeasurePreserving coordinates volume volume := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 2)
  have h₂ := volume_preserving_finTwoArrow ℝ
  have h₃ := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h₄ := PiLp.volume_preserving_toLp (Fin 1)
  exact ((h₄.comp h₃).prod (MeasurePreserving.id volume)).comp (h₂.comp h₁)

private theorem inner_inclusion (y : X₁) (x : X₂) :
    ⟪inclusion y, x⟫_ℝ = ⟪y, projection x⟫_ℝ := by
  rw [inclusion_apply, EuclideanSpace.inner_single_left]
  simp [PiLp.inner_apply, mul_comm]

private theorem innerSL_inclusion (y : X₁) :
    innerSL ℝ (inclusion y) = (innerSL ℝ y).comp projection := by
  ext x
  exact inner_inclusion y x

/-- Constant extension preserves the specified local Sobolev jet. -/
private theorem memH1LocOn_lift {R : ℝ} {w : X₁ → ℝ} {g : X₁ → X₁}
    (h : Poisson.MemH1LocOn ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ w g) :
    Poisson.MemH1LocOn ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      (w ∘ projection) (inclusion ∘ g ∘ projection) := by
  have hw : MemLpLoc 2 (Metric.ball (0 : X₁) R) w :=
    memLpLoc_iff.mpr fun K hK hc => (h.2 K hc hK).1
  have hg : MemLpLoc 2 (Metric.ball (0 : X₁) R) g :=
    memLpLoc_iff.mpr fun K hK hc => (h.2 K hc hK).2
  have hw' := hw.comp_surjective (μ₀ := (volume : Measure X₂)) projection_surjective
  have hg' := (hg.comp_surjective (μ₀ := (volume : Measure X₂))
    projection_surjective).clm_comp inclusion
  refine ⟨?_, fun K hc hK => ⟨memLpLoc_iff.mp hw' K (fun x hx => projection_ball (hK hx)) hc,
    memLpLoc_iff.mp hg' K (fun x hx => projection_ball (hK hx)) hc⟩⟩
  have hd := (h.1.comp_surjective (μ := (volume : Measure X₂))
    projection_surjective).mono (show
      (⟨Metric.ball (0 : X₂) R, Metric.isOpen_ball⟩ : Opens X₂) ≤ _ from
        fun x hx => projection_ball hx)
  simpa only [Function.comp_apply, innerSL_inclusion] using hd

/-- Integrating a function of the first coordinate over a rectangle. -/
private theorem lintegral_rectangle {a t : ℝ} {H : X₁ → ℝ≥0∞}
    (hH : AEMeasurable H (volume.restrict (Metric.ball 0 a))) :
    (∫⁻ x in coordinates ⁻¹' (Metric.ball (0 : X₁) a ×ˢ Ioo (-t) t), H (projection x)) =
      ENNReal.ofReal (2 * t) * ∫⁻ y in Metric.ball (0 : X₁) a, H y := by
  have he := coordinates.toHomeomorph.measurableEmbedding
  change (∫⁻ x in coordinates ⁻¹' (Metric.ball (0 : X₁) a ×ˢ Ioo (-t) t),
    (fun z : X₁ × ℝ => H z.1) (coordinates x)) = _
  calc
    _ = ∫⁻ z in Metric.ball (0 : X₁) a ×ˢ Ioo (-t) t, H z.1 :=
      coordinates_measurePreserving.setLIntegral_comp_preimage_emb he
        (fun z : X₁ × ℝ => H z.1) _
    _ = _ := by
      rw [Measure.volume_eq_prod, setLIntegral_prod _ (by
        rw [← Measure.prod_restrict]
        exact hH.comp_fst)]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const'' _ hH, sub_neg_eq_add, ← two_mul, mul_comm]

/-- The disk is contained in the rectangle with the same radius in each coordinate. -/
private theorem ball_subset_rectangle {r : ℝ} : Metric.ball (0 : X₂) r ⊆
    coordinates ⁻¹' (Metric.ball (0 : X₁) r ×ˢ Ioo (-r) r) := by
  intro x hx
  refine ⟨projection_ball hx, ?_⟩
  have h : |x 1| < r := (PiLp.norm_apply_le x 1).trans_lt (by
    simpa only [Metric.mem_ball, dist_zero_right] using hx)
  exact abs_lt.mp h

/-- A rectangle of half the radius in each coordinate lies inside the disk. -/
private theorem rectangle_subset_ball {r : ℝ} (hr : 0 < r) :
    coordinates ⁻¹' (Metric.ball (0 : X₁) (r / 2) ×ˢ Ioo (-(r / 2)) (r / 2)) ⊆
      Metric.ball (0 : X₂) r := by
  intro x hx
  have h₀ : |x 0| < r / 2 := by
    simpa [Metric.mem_ball, norm_one, coordinates] using hx.1
  have h₁ : |x 1| < r / 2 := abs_lt.mpr hx.2
  have hs : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h₀' := sq_lt_sq₀ (abs_nonneg (x 0)) (by positivity : 0 ≤ r / 2) |>.2 h₀
  have h₁' := sq_lt_sq₀ (abs_nonneg (x 1)) (by positivity : 0 ≤ r / 2) |>.2 h₁
  rw [sq_abs] at h₀' h₁'
  simp only [Metric.mem_ball, dist_zero_right]
  nlinarith only [hs, h₀', h₁', norm_nonneg x, hr]

/-- Fubini bounds on the concentric disk and interval, for arbitrary nonnegative densities. -/
theorem lintegral_comparison {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {H : X₁ → ℝ≥0∞} (hH : AEMeasurable H (volume.restrict (Metric.ball 0 R))) :
    (∫⁻ x in Metric.ball (0 : X₂) r, H (projection x)) ≤
        ENNReal.ofReal (2 * r) * (∫⁻ y in Metric.ball (0 : X₁) r, H y) ∧
      ENNReal.ofReal r * (∫⁻ y in Metric.ball (0 : X₁) (r / 2), H y) ≤
        ∫⁻ x in Metric.ball (0 : X₂) r, H (projection x) := by
  have h₁ := hH.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrR) le_rfl)
  have h₂ := h₁.mono_measure (Measure.restrict_mono
    (Metric.ball_subset_ball (by linarith only [hr] : r / 2 ≤ r)) le_rfl)
  constructor
  · exact (lintegral_mono_set ball_subset_rectangle).trans_eq (lintegral_rectangle h₁)
  · have h := lintegral_mono_set (μ := volume) (f := fun x => H (projection x))
      (rectangle_subset_ball hr)
    rw [lintegral_rectangle h₂] at h
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

@[simp] private theorem projection_coordinates_symm (z : X₁ × ℝ) :
    projection (coordinates.symm z) = z.1 := by
  change (coordinates (coordinates.symm z)).1 = z.1
  rw [coordinates.apply_symm_apply]

/-- A disk test restricted to a horizontal line. -/
private def slice (φ : X₂ → ℝ) (t : ℝ) (y : X₁) : ℝ :=
  φ (coordinates.symm (y, t))

private theorem contDiff_slice {φ : X₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    ContDiff ℝ ∞ (slice φ t) :=
  hφ.comp (coordinates.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))

private theorem hasCompactSupport_slice {φ : X₂ → ℝ} (hφ : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (slice φ t) :=
  (hφ.comp_homeomorph coordinates.symm.toHomeomorph).comp_prodMk_left t

private theorem tsupport_slice_subset {φ : X₂ → ℝ} {R : ℝ}
    (hφ : tsupport φ ⊆ Metric.ball 0 R) (t : ℝ) :
    tsupport (slice φ t) ⊆ Metric.ball (0 : X₁) R := by
  intro y hy
  have hy' := tsupport_comp_subset_preimage φ
    (coordinates.symm.continuous.comp (Continuous.prodMk_left t)) hy
  simpa only [Function.comp_apply, projection_coordinates_symm] using
    projection_ball (hφ hy')

private theorem inner_gradient_slice {φ : X₂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) (y v : X₁) :
    ⟪inclusion v, gradient φ (coordinates.symm (y, t))⟫_ℝ =
      ⟪v, gradient (slice φ t) y⟫_ℝ := by
  have hD := ((hφ.differentiable (by simp) _).hasFDerivAt.comp y
    (coordinates.symm.hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))))
  simp only [inner_gradient_right]
  rw [show fderiv ℝ (slice φ t) y = _ from hD.fderiv]
  rfl

private theorem coordinates_symm_measurePreserving :
    MeasurePreserving coordinates.symm volume volume :=
  (show MeasurePreserving coordinates.toHomeomorph.toMeasurableEquiv volume volume from
    coordinates_measurePreserving).symm

/-- Fubini transfers the complete test pairing to the family of interval slices. -/
private theorem integral_test_lift {R : ℝ} {g : X₁ → X₁} {q : X₁ → ℝ}
    (hg : LocallyIntegrableOn g (Metric.ball 0 R))
    (hq : LocallyIntegrableOn q (Metric.ball 0 R))
    {φ : X₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Metric.ball 0 R) :
    (∫ x, ⟪inclusion (g (projection x)), gradient φ x⟫_ℝ) +
        (∫ x, q (projection x) * φ x) =
      ∫ t : ℝ, ((∫ y : X₁, ⟪g y, gradient (slice φ t) y⟫_ℝ) +
        (∫ y : X₁, q y * slice φ t y)) := by
  have hg' := inclusion.locallyIntegrableOn_comp
    (hg.comp_surjective Metric.isOpen_ball projection_surjective
      (μ := (volume : Measure X₂)))
  have hq' := hq.comp_surjective Metric.isOpen_ball projection_surjective
    (μ := (volume : Measure X₂))
  have hsgrad : tsupport (gradient φ) ⊆ tsupport φ :=
    (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ X₂).symm)
      (map_zero _) _).trans (tsupport_fderiv_subset ℝ)
  have hgInt : Integrable (fun x => ⟪inclusion (g (projection x)), gradient φ x⟫_ℝ) := by
    simpa only [real_inner_comm, Function.comp_def] using
      hg'.integrable_inner_left_of_hasCompactSupport
        (hφ.continuous_gradient (by simp)).continuousOn hc.gradient
        (hsgrad.trans (fun x hx => projection_ball (hs hx)))
  have hqInt : Integrable (fun x => q (projection x) * φ x) := by
    simpa only [smul_eq_mul, mul_comm, Function.comp_def] using
      hq'.integrable_smul_left_of_hasCompactSupport hφ.continuous.continuousOn hc
        (fun x hx => projection_ball (hs hx))
  have he := coordinates.symm.toHomeomorph.measurableEmbedding
  have hgProd : Integrable (fun z : X₁ × ℝ =>
      ⟪g z.1, gradient (slice φ z.2) z.1⟫_ℝ) (volume.prod volume) := by
    have hh := (coordinates_symm_measurePreserving.integrable_comp_emb he).2 hgInt
    rw [Measure.volume_eq_prod] at hh
    simpa only [Function.comp_def, projection_coordinates_symm,
      inner_gradient_slice hφ] using hh
  have hqProd : Integrable (fun z : X₁ × ℝ => q z.1 * slice φ z.2 z.1)
      (volume.prod volume) := by
    have hh := (coordinates_symm_measurePreserving.integrable_comp_emb he).2 hqInt
    rw [Measure.volume_eq_prod] at hh
    simpa only [Function.comp_def, projection_coordinates_symm, slice] using hh
  have hgEq : (∫ x, ⟪inclusion (g (projection x)), gradient φ x⟫_ℝ) =
      ∫ t : ℝ, ∫ y : X₁, ⟪g y, gradient (slice φ t) y⟫_ℝ := by
    rw [← coordinates_symm_measurePreserving.integral_comp he]
    simp only [projection_coordinates_symm, inner_gradient_slice hφ]
    rw [Measure.volume_eq_prod, integral_prod_symm _ hgProd]
  have hqEq : (∫ x, q (projection x) * φ x) =
      ∫ t : ℝ, ∫ y : X₁, q y * slice φ t y := by
    rw [← coordinates_symm_measurePreserving.integral_comp he]
    simp only [projection_coordinates_symm]
    exact integral_prod_symm _ hqProd
  rw [hgEq, hqEq, integral_add hgProd.integral_prod_right hqProd.integral_prod_right]

/-- The drift pairing is locally integrable for a bounded drift and a local square jet. -/
private theorem locallyIntegrable_drift {R : ℝ} {b g : X₁ → X₁} {M : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Metric.ball 0 R)))
    (hM : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R), ‖b y‖ ≤ M)
    (hg : MemLpLoc 2 (Metric.ball 0 R) g) :
    LocallyIntegrableOn (fun y => ⟪b y, g y⟫_ℝ) (Metric.ball 0 R) := by
  apply (locallyIntegrableOn_iff Metric.isOpen_ball.isLocallyClosed).2
  intro K hK hc
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have hbK := hb.mono_measure (Measure.restrict_mono hK le_rfl)
  have hMK := ae_restrict_of_ae_restrict_of_subset hK hM
  exact (MemLp.of_bound hbK M hMK (p := 2)).integrable_inner
    (memLpLoc_iff.mp hg K hK hc)

/-- Write a smooth test's drift equation as its residual on the whole space. -/
private theorem test_residual_eq {n : ℕ} {W : Opens (EuclideanSpace ℝ (Fin n))}
    {B f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hB : LocallyIntegrableOn B W) (hf : LocallyIntegrableOn f W)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ W) :
    (∫ x in W, ⟪g x, gradient φ x⟫_ℝ) + (∫ x in W, B x * φ x) -
        (∫ x in W, f x * φ x) =
      (∫ x, ⟪g x, gradient φ x⟫_ℝ) + (∫ x, (B x - f x) * φ x) := by
  have hIntB : Integrable (fun x => B x * φ x) := by
    simpa only [smul_eq_mul, mul_comm] using
      hB.integrable_smul_left_of_hasCompactSupport hφ.continuous.continuousOn hc hs
  have hIntf : Integrable (fun x => f x * φ x) := by
    simpa only [smul_eq_mul, mul_comm] using
      hf.integrable_smul_left_of_hasCompactSupport hφ.continuous.continuousOn hc hs
  have hmul (a : EuclideanSpace ℝ (Fin n) → ℝ) :
      (∫ x in W, a x * φ x) = ∫ x, a x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hs hm)), mul_zero]
  let ψ : 𝓓(W, ℝ) := ⟨φ, hφ, hc, hs⟩
  have hgrad := ψ.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume) g hs
  change (∫ x in W, ⟪g x, gradient φ x⟫_ℝ) =
    ∫ x, ⟪g x, gradient φ x⟫_ℝ at hgrad
  rw [hgrad, hmul B, hmul f,
    add_sub_assoc, ← integral_sub hIntB hIntf]
  simp only [sub_mul]

/-- Bounded measurable forcing is locally integrable on the interval. -/
private theorem locallyIntegrable_force {R : ℝ} {f : X₁ → ℝ} {A : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 R)))
    (hA : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R), |f y| ≤ A) :
    LocallyIntegrableOn f (Metric.ball 0 R) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : X₁) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf₂ : MemLp f 2 (volume.restrict (Metric.ball 0 R)) :=
    MemLp.of_bound hf A (hA.mono fun y hy => by rwa [Real.norm_eq_abs])
  exact hf₂.memLpLoc.locallyIntegrableOn (by norm_num) Metric.isOpen_ball.isLocallyClosed

/-- The residual of a disk test is the integral of the residuals of its horizontal slices. -/
private theorem test_residual_lift {R : ℝ} {g : X₁ → X₁} {B f : X₁ → ℝ}
    (hg : LocallyIntegrableOn g (Metric.ball 0 R))
    (hB : LocallyIntegrableOn B (Metric.ball 0 R))
    (hf : LocallyIntegrableOn f (Metric.ball 0 R))
    {φ : X₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Metric.ball 0 R) :
    ((∫ x in Metric.ball (0 : X₂) R,
        ⟪inclusion (g (projection x)), gradient φ x⟫_ℝ) +
      (∫ x in Metric.ball (0 : X₂) R, B (projection x) * φ x) -
      (∫ x in Metric.ball (0 : X₂) R, f (projection x) * φ x)) =
      ∫ t : ℝ, ((∫ y in Metric.ball (0 : X₁) R, ⟪g y, gradient (slice φ t) y⟫_ℝ) +
        (∫ y in Metric.ball (0 : X₁) R, B y * slice φ t y) -
        (∫ y in Metric.ball (0 : X₁) R, f y * slice φ t y)) := by
  have hB' : LocallyIntegrableOn (fun x => B (projection x)) (Metric.ball (0 : X₂) R) :=
    (hB.comp_surjective Metric.isOpen_ball projection_surjective).mono_set
      (fun x hx => projection_ball hx)
  have hf' : LocallyIntegrableOn (fun x => f (projection x)) (Metric.ball (0 : X₂) R) :=
    (hf.comp_surjective Metric.isOpen_ball projection_surjective).mono_set
      (fun x hx => projection_ball hx)
  have hres := test_residual_eq (W := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩)
    hB' hf' (fun x => inclusion (g (projection x))) hφ hc hs
  simp only [Opens.coe_mk] at hres
  have hq : LocallyIntegrableOn (fun y => B y - f y) (Metric.ball 0 R) := by
    have heq : B - f = (fun y => B y - f y) := by
      funext y
      exact Pi.sub_apply B f y
    rw [← heq]
    exact hB.sub hf
  rw [hres, integral_test_lift hg hq hφ hc hs]
  apply integral_congr_ae
  exact .of_forall fun t =>
    (test_residual_eq (W := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩)
      hB hf g (contDiff_slice hφ t) (hasCompactSupport_slice hc t)
      (tsupport_slice_subset hs t)).symm

@[simp] private theorem inner_inclusion_inclusion (y z : X₁) :
    ⟪inclusion y, inclusion z⟫_ℝ = ⟪y, z⟫_ℝ := by
  rw [inner_inclusion, projection_inclusion]

/-- The weak equation is preserved by constant extension in a second coordinate. -/
theorem solution_lift {R : ℝ} {b g : X₁ → X₁} {f w : X₁ → ℝ} {M A : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Metric.ball 0 R)))
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 R)))
    (hM : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R), ‖b y‖ ≤ M)
    (hA : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R), |f y| ≤ A)
    (h : Localization.IsWeakDriftSolution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ b f w g) :
    Localization.IsWeakDriftSolution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      (inclusion ∘ b ∘ projection) (f ∘ projection) (w ∘ projection)
      (inclusion ∘ g ∘ projection) := by
  have hg : MemLpLoc 2 (Metric.ball 0 R) g :=
    memLpLoc_iff.mpr fun K hK hc => (h.1.2 K hc hK).2
  have hgl := hg.locallyIntegrableOn (by norm_num) Metric.isOpen_ball.isLocallyClosed
  have hB := locallyIntegrable_drift hb hM hg
  have hfl := locallyIntegrable_force hf hA
  refine ⟨memH1LocOn_lift h.1, fun φ hφ hc hs => ?_⟩
  apply sub_eq_zero.mp
  simp only [Function.comp_apply, inner_inclusion_inclusion, Opens.coe_mk]
  rw [test_residual_lift hgl hB hfl hφ hc hs]
  apply integral_eq_zero_of_ae
  exact .of_forall fun t => sub_eq_zero.mpr
    (h.2 (slice φ t) (contDiff_slice hφ t) (hasCompactSupport_slice hc t)
      (tsupport_slice_subset hs t))

/-- The nonnegative-test inequality is preserved by the same constant extension. -/
theorem subsolution_lift {R : ℝ} {b g : X₁ → X₁} {f w : X₁ → ℝ} {M A : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Metric.ball 0 R)))
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 R)))
    (hM : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R), ‖b y‖ ≤ M)
    (hA : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R), |f y| ≤ A)
    (h : IsWeakDriftSubsolution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ b f w g) :
    IsWeakDriftSubsolution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      (inclusion ∘ b ∘ projection) (f ∘ projection) (w ∘ projection)
      (inclusion ∘ g ∘ projection) := by
  have hg : MemLpLoc 2 (Metric.ball 0 R) g :=
    memLpLoc_iff.mpr fun K hK hc => (h.1.2 K hc hK).2
  have hgl := hg.locallyIntegrableOn (by norm_num) Metric.isOpen_ball.isLocallyClosed
  have hB := locallyIntegrable_drift hb hM hg
  have hfl := locallyIntegrable_force hf hA
  refine ⟨memH1LocOn_lift h.1, fun φ hφ hc hs hnonneg => ?_⟩
  apply sub_nonpos.mp
  simp only [Function.comp_apply, inner_inclusion_inclusion, Opens.coe_mk]
  rw [test_residual_lift hgl hB hfl hφ hc hs]
  apply integral_nonpos_of_ae
  exact .of_forall fun t => sub_nonpos.mpr
    (h.2 (slice φ t) (contDiff_slice hφ t) (hasCompactSupport_slice hc t)
      (tsupport_slice_subset hs t) (fun y => hnonneg _))

end EyringKramer.Multiwell.Analytic.DimensionOneLift

end
