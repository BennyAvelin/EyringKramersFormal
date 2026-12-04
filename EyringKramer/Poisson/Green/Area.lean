/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph
public import EyringKramer.Poisson.Green.Charts
import TauCeti.Analysis.Calculus.Gradient
import EyringKramer.Poisson.Green.GraphSupport

/-!
# Gauss–Green flux on a graph

Use the graph area formula to express the normal flux as a Lebesgue integral over
the base of the graph.
-/

@[expose] public noncomputable section

open Set MeasureTheory TauCeti

namespace EyringKramer.Poisson.Green

private abbrev GGBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def gaussGreenRawNormal {m : ℕ} (h : GGBase m → ℝ) (y : GGBase m) : Chart m :=
  WithLp.toLp 2 ((1 : ℝ), -gradient h y)

private def gaussGreenUnitNormal {m : ℕ} (h : GGBase m → ℝ)
    (z : Chart m) : Chart m :=
  ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
    WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)

private def gaussGreenFluxPullback {m : ℕ} (h : GGBase m → ℝ)
    (Y : Chart m → Chart m) (y : GGBase m) : ℝ :=
  inner ℝ (Y (TauCeti.normalGraphEmbedding h y)) (gaussGreenRawNormal h y)

private theorem gaussGreenRawNormal_norm_sq {m : ℕ} (h : GGBase m → ℝ)
    (y : GGBase m) :
    ‖gaussGreenRawNormal h y‖ ^ 2 = 1 + ‖fderiv ℝ h y‖ ^ 2 := by
  have hgrad : ‖gradient h y‖ = ‖fderiv ℝ h y‖ :=
    TauCeti.norm_gradient_eq_norm_fderiv h y
  simp [gaussGreenRawNormal, WithLp.prod_norm_sq_eq_of_L2, hgrad]

private theorem gaussGreenRawNormal_norm {m : ℕ} (h : GGBase m → ℝ)
    (y : GGBase m) :
    ‖gaussGreenRawNormal h y‖ = Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) := by
  have hsqrt : 0 ≤ Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) := Real.sqrt_nonneg _
  have hsq : ‖gaussGreenRawNormal h y‖ ^ 2 =
      (Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact gaussGreenRawNormal_norm_sq h y
  nlinarith only [hsq, hsqrt, norm_nonneg (gaussGreenRawNormal h y)]

private theorem gaussGreenFluxPullback_continuous {m : ℕ} (h : GGBase m → ℝ)
    (hh : ContDiff ℝ 1 h) (Y : Chart m → Chart m) (hY : Continuous Y) :
    Continuous (gaussGreenFluxPullback h Y) := by
  have hgrad := hh.continuous_gradient one_ne_zero
  have hgraph := hh.continuous.normalGraphEmbedding
  have hnormal : Continuous (gaussGreenRawNormal h) := by
    have hrepr : gaussGreenRawNormal h = fun y : GGBase m =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm (1, -gradient h y) := by
      funext y
      rfl
    rw [hrepr]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm.continuous.comp
      (continuous_const.prodMk hgrad.neg)
  exact (hY.comp hgraph).inner hnormal

private theorem gaussGreenFluxPullback_integrable {m : ℕ} (h : GGBase m → ℝ)
    (hh : ContDiff ℝ 1 h) (Y : Chart m → Chart m) (hY : Continuous Y)
    (hYs : HasCompactSupport Y) : Integrable (gaussGreenFluxPullback h Y) volume :=
  (gaussGreenFluxPullback_continuous h hh Y hY).integrable_of_hasCompactSupport
    (hasCompactSupport_graph_pullback h Y hYs
      (fun y v => inner ℝ v (gaussGreenRawNormal h y)) (by intro y; simp))

private theorem gaussGreenFluxPullback_expand {m : ℕ} (h : GGBase m → ℝ)
    (Y : Chart m → Chart m) (y : GGBase m) :
    gaussGreenFluxPullback h Y y =
      (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
        inner ℝ (gradient h y) (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
  simp [gaussGreenFluxPullback, gaussGreenRawNormal,
    TauCeti.normalGraphEmbedding_apply, WithLp.prod_inner_apply, inner_gradient_left]
  ring

/-- The normal flux of a compactly supported continuous field on a `C¹` graph is
integrable, and its surface integral equals the integral of the field paired with
the unnormalized normal over the graph base. -/
theorem integrableOn_normal_flux_and_integral_eq_on_graph {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : Chart m → Chart m) (hY : Continuous Y) (hYs : HasCompactSupport Y) :
    let Γ : Set (Chart m) :=
      {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
    let ν : Chart m → Chart m := fun z ↦
      ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
        WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)
    IntegrableOn (fun z ↦ inner ℝ (Y z) (ν z)) Γ μHE[m] ∧
      (∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
        inner ℝ (gradient h y) (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) =
        (∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m]) := by
  let Γ : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
  let ν : Chart m → Chart m := gaussGreenUnitNormal h
  let g : Chart m → ℝ := fun z => inner ℝ (Y z) (ν z)
  have hdiff : ∀ y ∈ (Set.univ : Set (GGBase m)), DifferentiableAt ℝ h y := by
    intro y _
    exact (hh.differentiable (by norm_num)).differentiableAt
  have hcancel (y : GGBase m) :
      Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (TauCeti.normalGraphEmbedding h y) =
        gaussGreenFluxPullback h Y y := by
    have hnorm := gaussGreenRawNormal_norm h y
    have hnorm' : ‖WithLp.toLp 2 ((1 : ℝ), -gradient h y)‖ =
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) := by
      simpa [gaussGreenRawNormal] using hnorm
    simp only [g, ν, gaussGreenUnitNormal, gaussGreenFluxPullback,
      gaussGreenRawNormal, TauCeti.ofLp_normalGraphEmbedding]
    rw [inner_smul_right]
    simp only [smul_eq_mul]
    rw [hnorm']
    have hsqrt : 0 < Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) :=
      Real.sqrt_pos.2 (by positivity)
    field_simp
  have hpullEq :
      (fun y : GGBase m =>
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (TauCeti.normalGraphEmbedding h y)) =
        gaussGreenFluxPullback h Y := funext hcancel
  have hpullInt : IntegrableOn
      (fun y : GGBase m =>
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (TauCeti.normalGraphEmbedding h y))
      Set.univ volume := by
    rw [hpullEq]
    exact (gaussGreenFluxPullback_integrable h hh Y hY hYs).integrableOn
  have hareaCriterion :=
    integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
      (E := GGBase m) (φ := h) (s := Set.univ) MeasurableSet.univ hdiff g
  have hareaInt := hareaCriterion.2 hpullInt
  have hareaIntegral :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      (E := GGBase m) (φ := h) (s := Set.univ) MeasurableSet.univ hdiff g
  have hrange : Set.range (TauCeti.normalGraphEmbedding h) = Γ := by
    simpa only [Γ, WithLp.ofLp_fst, WithLp.ofLp_snd] using
      TauCeti.range_normalGraphEmbedding h
  have hcancelInt :
      (∫ y in (Set.univ : Set (GGBase m)),
        Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (TauCeti.normalGraphEmbedding h y)) =
      ∫ y, gaussGreenFluxPullback h Y y := by
    rw [hpullEq, Measure.restrict_univ]
  have hfluxInt : IntegrableOn g Γ μHE[m] := by
    simpa [hrange, Set.image_univ, GGBase] using hareaInt
  have hidentity :
      (∫ z in Γ, g z ∂μHE[m]) = ∫ y, gaussGreenFluxPullback h Y y := by
    calc
      (∫ z in Γ, g z ∂μHE[m]) =
          ∫ y, Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2) • g (TauCeti.normalGraphEmbedding h y) := by
        simpa [hrange, Set.image_univ, GGBase] using hareaIntegral
      _ = ∫ y, gaussGreenFluxPullback h Y y := by simpa using hcancelInt
  constructor
  · simpa [Γ, g, ν, gaussGreenUnitNormal] using hfluxInt
  · calc
      (∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
          inner ℝ (gradient h y)
            (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) =
          ∫ y, gaussGreenFluxPullback h Y y := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y =>
          (gaussGreenFluxPullback_expand h Y y).symm
      _ = ∫ z in Γ, g z ∂μHE[m] := hidentity.symm
      _ = ∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m] := by
        simp [g]

end EyringKramer.Poisson.Green

end
