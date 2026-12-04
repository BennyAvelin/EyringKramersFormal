/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace
public import TauCeti.Analysis.Calculus.FDeriv.WithLp
public import EyringKramer.Poisson.Green.Charts
public import EyringKramer.Poisson.Green.Slice
import EyringKramer.Poisson.Green.VolumeIntegrable

/-!
# Tangential derivative integral on an undergraph

Flatten a subgraph by a measure-preserving shear and compute the tangential
derivative integral from its boundary term.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Poisson.Green

/-- Reuse continuity of scalar multiplication in the chart derivative calculations. -/
private local instance instTangentialChartContinuousSMul {m : ℕ} :
    ContinuousSMul ℝ (Chart m) := inferInstance

private abbrev GGBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def gaussGreenUnderGraphShear {m : ℕ} (h : GGBase m → ℝ) :
    Chart m → Chart m := fun z ↦
  WithLp.toLp 2 (h (WithLp.ofLp z).2 - (WithLp.ofLp z).1, (WithLp.ofLp z).2)

private def gaussGreenUnderGraphShearHomeomorph {m : ℕ} (h : GGBase m → ℝ)
    (hh : Continuous h) : Chart m ≃ₜ Chart m := by
  let P := WithLp.homeomorphProd 2 ℝ (GGBase m)
  let Q : (ℝ × GGBase m) ≃ₜ (ℝ × GGBase m) := {
    toEquiv := {
      toFun := fun z ↦ (h z.2 - z.1, z.2)
      invFun := fun z ↦ (h z.2 - z.1, z.2)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp }
    continuous_toFun := Continuous.prodMk
      ((hh.comp continuous_snd).sub continuous_fst) continuous_snd
    continuous_invFun := Continuous.prodMk
      ((hh.comp continuous_snd).sub continuous_fst) continuous_snd }
  exact P.trans (Q.trans P.symm)

private theorem gaussGreenUnderGraphShearHomeomorph_apply {m : ℕ}
    (h : GGBase m → ℝ) (hh : Continuous h) (z : Chart m) :
    gaussGreenUnderGraphShearHomeomorph h hh z = gaussGreenUnderGraphShear h z := by
  change WithLp.toLp 2 (h (WithLp.ofLp z).2 - (WithLp.ofLp z).1,
    (WithLp.ofLp z).2) = _
  rfl

private theorem gaussGreenUnderGraphShear_measurePreserving {m : ℕ}
    (h : GGBase m → ℝ) (hh : Continuous h) :
    MeasurePreserving (gaussGreenUnderGraphShearHomeomorph h hh) volume volume := by
  let E := GGBase m
  have hF : MeasurePreserving (fun z : E × ℝ ↦ (z.1, h z.1 - z.2))
      ((volume : Measure E).prod (volume : Measure ℝ))
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
    refine (MeasurePreserving.id (volume : Measure E)).skew_product
      (g := fun (y : E) (r : ℝ) ↦ h y - r) ?_ ?_
    · fun_prop
    · filter_upwards with y
      simpa only [Function.comp_def, sub_eq_add_neg] using
        ((measurePreserving_add_left (volume : Measure ℝ) (h y)).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  have hswapLE : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure E))
      ((volume : Measure E).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have hswapEL : MeasurePreserving Prod.swap
      ((volume : Measure E).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    Measure.measurePreserving_swap
  have hQprod : MeasurePreserving (fun z : ℝ × E ↦ (h z.2 - z.1, z.2))
      ((volume : Measure ℝ).prod (volume : Measure E))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    convert hswapEL.comp (hF.comp hswapLE) using 1
    funext z
    simp [sub_eq_add_neg]
  change MeasurePreserving
    (WithLp.toLp 2 ∘ (fun z : ℝ × E ↦ (h z.2 - z.1, z.2)) ∘ WithLp.ofLp) volume volume
  exact (WithLp.volume_preserving_toLp ℝ E).comp
    (hQprod.comp (WithLp.volume_preserving_ofLp ℝ E))

private theorem gaussGreenUnderGraphShear_image {m : ℕ} (h : GGBase m → ℝ)
    (hh : Continuous h) :
    gaussGreenUnderGraphShearHomeomorph h hh ''
        {z : Chart m | 0 < (WithLp.ofLp z).1} =
      {z : Chart m | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [gaussGreenUnderGraphShearHomeomorph_apply]
    change 0 < (WithLp.ofLp y).1 at hy
    change h (WithLp.ofLp y).2 - (WithLp.ofLp y).1 < h (WithLp.ofLp y).2
    exact sub_lt_self _ hy
  · intro hz
    change (WithLp.ofLp z).1 < h (WithLp.ofLp z).2 at hz
    refine ⟨WithLp.toLp 2 (h (WithLp.ofLp z).2 - (WithLp.ofLp z).1,
        (WithLp.ofLp z).2), ?_, ?_⟩
    · change 0 < h (WithLp.ofLp z).2 - (WithLp.ofLp z).1
      linarith
    · rw [gaussGreenUnderGraphShearHomeomorph_apply]
      change WithLp.toLp 2
        (h (WithLp.ofLp z).2 - (h (WithLp.ofLp z).2 - (WithLp.ofLp z).1),
          (WithLp.ofLp z).2) = z
      simp only [sub_sub_cancel]

private theorem gaussGreenUnderGraphShear_fderiv {m : ℕ}
    (h : GGBase m → ℝ) (hh : ContDiff ℝ 1 h) (g : Chart m → ℝ)
    (hg : ContDiff ℝ 1 g) (z : Chart m) (w : GGBase m) :
    fderiv ℝ g (gaussGreenUnderGraphShear h z) (WithLp.toLp 2 (0, w)) =
      fderiv ℝ (g ∘ gaussGreenUnderGraphShear h) z (WithLp.toLp 2 (0, w)) -
        (fderiv ℝ h (WithLp.ofLp z).2 w) *
          fderiv ℝ g (gaussGreenUnderGraphShear h z) (WithLp.toLp 2 (1, 0)) := by
  let π₁ : Chart m →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ (GGBase m)
  let π₂ : Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let A : Chart m → ℝ := fun x ↦ h (π₂ x) - π₁ x
  let B : Chart m → GGBase m := fun x ↦ π₂ x
  let H : Chart m → Chart m := fun x ↦ WithLp.toLp 2 (A x, B x)
  have hπ₁ : fderiv ℝ (fun x : Chart m ↦ π₁ x) z = π₁ := by
    exact ContinuousLinearMap.fderiv π₁
  have hπ₂ : fderiv ℝ (fun x : Chart m ↦ π₂ x) z = π₂ := by
    exact ContinuousLinearMap.fderiv π₂
  have hπ₁v : fderiv ℝ (fun x : Chart m ↦ π₁ x) z
      (WithLp.toLp 2 (0, w)) = 0 := by
    rw [hπ₁]
    simp [π₁, WithLp.fstL_apply]
  have hπ₂v : fderiv ℝ (fun x : Chart m ↦ π₂ x) z
      (WithLp.toLp 2 (0, w)) = w := by
    rw [hπ₂]
    simp [π₂, WithLp.sndL_apply]
  have hhs : DifferentiableAt ℝ (fun x : Chart m ↦ h (π₂ x)) z :=
    (hh.differentiable (by norm_num) (π₂ z)).comp z π₂.differentiableAt
  have hA : DifferentiableAt ℝ A z := by
    exact (hhs.sub π₁.differentiableAt)
  have hB : DifferentiableAt ℝ B z := π₂.differentiableAt
  have hA_v : fderiv ℝ A z (WithLp.toLp 2 (0, w)) =
      fderiv ℝ h (π₂ z) w := by
    rw [show A = (fun x : Chart m ↦ h (π₂ x)) - π₁ by rfl,
      fderiv_sub hhs π₁.differentiableAt]
    change (fderiv ℝ (h ∘ π₂) z - fderiv ℝ (fun x : Chart m ↦ π₁ x) z)
      (WithLp.toLp 2 (0, w)) = _
    rw [fderiv_comp (f := π₂) (g := h) (x := z)
      (hh.differentiable (by norm_num) (π₂ z))
      π₂.differentiableAt, hπ₂]
    rw [sub_apply, ContinuousLinearMap.comp_apply]
    have hπ₂v' : π₂ (WithLp.toLp 2 (0, w)) = w := by
      simp [π₂, WithLp.sndL_apply]
    rw [hπ₂v', hπ₁v]
    ring
  have hB_v : fderiv ℝ B z (WithLp.toLp 2 (0, w)) = w := by
    simpa [B] using hπ₂v
  have hH_eq : H = gaussGreenUnderGraphShear h := by
    funext x
    simp [H, A, B, π₁, π₂, gaussGreenUnderGraphShear,
      WithLp.fstL_apply, WithLp.sndL_apply]
  have hH_diff : DifferentiableAt ℝ (gaussGreenUnderGraphShear h) z := by
    rw [← hH_eq]
    change DifferentiableAt ℝ (fun x : Chart m ↦ WithLp.toLp 2 (A x, B x)) z
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GGBase m)).symm.differentiableAt).comp
      z (hA.prodMk hB)
  have hH_v : fderiv ℝ (gaussGreenUnderGraphShear h) z (WithLp.toLp 2 (0, w)) =
      WithLp.toLp 2 (fderiv ℝ h (π₂ z) w, w) := by
    rw [← hH_eq]
    rw [TauCeti.fderiv_toLp_prodMk_apply hA hB (WithLp.toLp 2 (0, w))]
    rw [hA_v, hB_v]
  have hcomp : fderiv ℝ (g ∘ gaussGreenUnderGraphShear h) z =
      fderiv ℝ g (gaussGreenUnderGraphShear h z) ∘SL
        fderiv ℝ (gaussGreenUnderGraphShear h) z :=
    fderiv_comp (f := gaussGreenUnderGraphShear h) (x := z)
      (hg.differentiable (by norm_num) (gaussGreenUnderGraphShear h z))
      hH_diff
  have hcompv := congrArg (fun L : Chart m →L[ℝ] ℝ => L (WithLp.toLp 2 (0, w))) hcomp
  have hlinear : fderiv ℝ g (gaussGreenUnderGraphShear h z)
      (WithLp.toLp 2 (fderiv ℝ h (π₂ z) w, w)) =
        fderiv ℝ g (gaussGreenUnderGraphShear h z) (WithLp.toLp 2 (0, w)) +
          (fderiv ℝ h (π₂ z) w) *
            fderiv ℝ g (gaussGreenUnderGraphShear h z) (WithLp.toLp 2 (1, 0)) := by
    let a := fderiv ℝ h (π₂ z) w
    have hv : WithLp.toLp 2 (a, w) =
        a • WithLp.toLp 2 (1, (0 : GGBase m)) + WithLp.toLp 2 (0, w) := by
      have hp : (a, w) = a • (1, (0 : GGBase m)) + (0, w) := by
        ext <;> simp
      exact congrArg (WithLp.toLp 2) hp
    have h := congrArg (fderiv ℝ g (gaussGreenUnderGraphShear h z)) hv
    simpa only [map_add, map_smul, smul_eq_mul, a, add_comm] using h
  have hgoal := hcompv
  rw [ContinuousLinearMap.comp_apply, hH_v, hlinear] at hgoal
  change fderiv ℝ g (gaussGreenUnderGraphShear h z) (WithLp.toLp 2 (0, w)) =
    fderiv ℝ (g ∘ gaussGreenUnderGraphShear h) z (WithLp.toLp 2 (0, w)) -
      (fderiv ℝ h (π₂ z) w) *
        fderiv ℝ g (gaussGreenUnderGraphShear h z) (WithLp.toLp 2 (1, 0))
  linear_combination -hgoal

private theorem gaussGreenUnderGraphChartSetIntegral {m : ℕ}
    (F : Chart m → ℝ) :
    (∫ z in {z : Chart m | 0 < (WithLp.ofLp z).1}, F z) =
      ∫ p in Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GGBase m)), F (WithLp.toLp 2 p) := by
  let E := GGBase m
  let S : Set (ℝ × E) := Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)
  have himage : (WithLp.toLp 2 : ℝ × E → Chart m) '' S =
      {z : Chart m | 0 < (WithLp.ofLp z).1} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) at hp
      have hp' : 0 < p.1 := Set.mem_Ioi.mp (Set.mem_prod.mp hp).1
      change 0 < (WithLp.toLp 2 p).fst
      simpa using hp'
    · intro hz
      change 0 < z.fst at hz
      refine ⟨WithLp.ofLp z, ?_, WithLp.toLp_ofLp 2 z⟩
      change WithLp.ofLp z ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)
      apply Set.mem_prod.mpr
      exact ⟨by simpa using hz, Set.mem_univ _⟩
  rw [← himage]
  exact (WithLp.volume_preserving_toLp ℝ E).setIntegral_image_emb
    ((WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding) F S

private theorem gaussGreenUnderGraphVerticalSlice {m : ℕ}
    (h : GGBase m → ℝ) (g : Chart m → ℝ)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (y : GGBase m) :
    (∫ r in Ioi (0 : ℝ),
      fderiv ℝ g (WithLp.toLp 2 (h y - r, y)) (WithLp.toLp 2 (1, (0 : GGBase m)))) =
        g (WithLp.toLp 2 (h y, y)) := by
  let R : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft (h y))
  have hR : MeasurePreserving (R : ℝ → ℝ) volume volume := by
    change MeasurePreserving (fun r : ℝ ↦ h y + -r) volume volume
    exact (measurePreserving_add_left (volume : Measure ℝ) (h y)).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hImage : R '' Ioi (0 : ℝ) = Iio (h y) := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r at hr
      change h y + -r < h y
      linarith
    · intro hx
      change x < h y at hx
      refine ⟨h y - x, ?_, ?_⟩
      · change 0 < h y - x
        linarith
      · change h y + -(h y - x) = x
        ring
  have hChange := hR.setIntegral_image_emb R.measurableEmbedding
    (fun x : ℝ ↦ fderiv ℝ g (WithLp.toLp 2 (x, y))
      (WithLp.toLp 2 (1, (0 : GGBase m)))) (Ioi (0 : ℝ))
  calc
    _ = ∫ x in Iio (h y),
        fderiv ℝ g (WithLp.toLp 2 (x, y))
          (WithLp.toLp 2 (1, (0 : GGBase m))) := by
      rw [← hImage]
      simpa [R, sub_eq_add_neg] using hChange.symm
    _ = g (WithLp.toLp 2 (h y, y)) :=
      integral_vertical_derivative_Iio_eq g hg hgs (h y) y

private theorem gaussGreenUnderGraphProdRestrict {m : ℕ} :
    ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume : Measure (GGBase m))) =
        (volume : Measure (ℝ × GGBase m)).restrict
          (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GGBase m))) := by
  rw [← MeasureTheory.Measure.restrict_univ (μ := (volume : Measure (GGBase m))),
    Measure.prod_restrict]
  simp [Measure.volume_eq_prod]

/-- For a compactly supported `C¹` scalar function, the integral of its derivative
in direction `(0, w)` over a `C¹` subgraph is the negative integral over the graph
base of its trace on the graph times the derivative of the height along `w`. -/
theorem integral_tangential_derivative_subgraph_eq {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (g : Chart m → ℝ) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (w : EuclideanSpace ℝ (Fin m)) :
    (∫ z in {z : Chart m | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2},
      fderiv ℝ g z (WithLp.toLp 2 (0, w))) =
        -∫ y, (fderiv ℝ h y w) * g (WithLp.toLp 2 (h y, y)) := by
  let E := GGBase m
  let H : Chart m → Chart m := gaussGreenUnderGraphShear h
  let Hh := gaussGreenUnderGraphShearHomeomorph h hh.continuous
  let D : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let D₀ : Set (Chart m) := {z | 0 < (WithLp.ofLp z).1}
  let e₁ : Chart m := WithLp.toLp 2 (1, (0 : E))
  let ew : Chart m := WithLp.toLp 2 (0, w)
  let q : Chart m → ℝ := fun z ↦
    (fderiv ℝ h (WithLp.ofLp z).2 w) * fderiv ℝ g (H z) e₁
  let G : Chart m → ℝ := g ∘ H
  have hH_eq : H = gaussGreenUnderGraphShear h := rfl
  have hHc1 : ContDiff ℝ 1 H := by
    let π₁ : Chart m →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ E
    let π₂ : Chart m →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
    change ContDiff ℝ 1 (fun z ↦ WithLp.toLp 2 (h (π₂ z) - π₁ z, π₂ z))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      ((hh.comp π₂.contDiff).sub π₁.contDiff |>.prodMk π₂.contDiff)
  have hHcompact : HasCompactSupport G := hgs.comp_homeomorph Hh
  have hGc1 : ContDiff ℝ 1 G := hg.comp hHc1
  have hGtanInt : Integrable (fun z ↦ fderiv ℝ G z ew) volume :=
    integrable_fderiv_apply_of_hasCompactSupport hGc1 hHcompact ew
  have hVCont : Continuous (fun z ↦ fderiv ℝ g (H z) e₁) :=
    ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp hHc1.continuous
  have hVcompact : HasCompactSupport (fun z ↦ fderiv ℝ g (H z) e₁) :=
    (hgs.fderiv_apply (𝕜 := ℝ) e₁).comp_homeomorph Hh
  have haCont : Continuous (fun z : Chart m ↦ fderiv ℝ h (WithLp.ofLp z).2 w) := by
    let π₂ : Chart m →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
    have hπ₂ : Continuous (fun z : Chart m ↦ (WithLp.ofLp z).2) := by
      change Continuous (WithLp.sndL 2 ℝ ℝ E)
      exact π₂.continuous
    exact ((hh.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp hπ₂
  have hqCont : Continuous q := by
    exact haCont.mul (by simpa only [q] using hVCont)
  have hqCompact : HasCompactSupport q := by
    exact hVcompact.mul_left
  have hqInt : Integrable q volume := hqCont.integrable_of_hasCompactSupport hqCompact
  have hDimage : Hh '' D₀ = D := by
    simpa only [Hh, D₀, D] using gaussGreenUnderGraphShear_image h hh.continuous
  have hHmp : MeasurePreserving Hh volume volume :=
    gaussGreenUnderGraphShear_measurePreserving h hh.continuous
  have hChain : ∀ z, fderiv ℝ g (H z) ew = fderiv ℝ G z ew - q z := by
    intro z
    simpa [G, q, H, ew, e₁] using gaussGreenUnderGraphShear_fderiv h hh g hg z w
  let S : Set (ℝ × E) := Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)
  have hProdRestrict : ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) =
      (volume : Measure (ℝ × E)).restrict S :=
    gaussGreenUnderGraphProdRestrict
  have hTanZero : (∫ z in D₀, fderiv ℝ G z ew) = 0 := by
    rw [gaussGreenUnderGraphChartSetIntegral]
    change (∫ p, fderiv ℝ G (WithLp.toLp 2 p) ew ∂(volume.restrict S)) = 0
    rw [← hProdRestrict]
    exact TauCeti.integral_prod_fderiv_tangent hGc1 hHcompact 0 w
  have hqProdInt : Integrable (fun p : ℝ × E ↦ q (WithLp.toLp 2 p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    have hglobal : Integrable (fun p : ℝ × E ↦ q (WithLp.toLp 2 p)) volume := by
      exact (WithLp.volume_preserving_toLp ℝ E).integrable_comp_of_integrable hqInt
    rw [hProdRestrict]
    exact hglobal.restrict
  have hqBoundary :
      (∫ z in D₀, q z) = ∫ y, (fderiv ℝ h y w) * g (WithLp.toLp 2 (h y, y)) := by
    rw [gaussGreenUnderGraphChartSetIntegral]
    change (∫ p, q (WithLp.toLp 2 p) ∂(volume.restrict S)) = _
    rw [← hProdRestrict, integral_prod_symm _ hqProdInt]
    apply integral_congr_ae
    filter_upwards [] with y
    change (∫ x in Ioi (0 : ℝ), (fderiv ℝ h y w) *
      fderiv ℝ g (WithLp.toLp 2 (h y - x, y)) e₁) = _
    rw [integral_const_mul]
    exact congrArg (fun x : ℝ ↦ (fderiv ℝ h y w) * x)
      (gaussGreenUnderGraphVerticalSlice h g hg hgs y)
  calc
    (∫ z in D, fderiv ℝ g z ew) = ∫ z in D₀, fderiv ℝ g (H z) ew := by
      rw [← hDimage]
      exact hHmp.setIntegral_image_emb Hh.measurableEmbedding
        (fun z ↦ fderiv ℝ g z ew) D₀
    _ = ∫ z in D₀, fderiv ℝ G z ew - q z := by
      refine integral_congr_ae ?_
      filter_upwards [] with z
      exact hChain z
    _ = (∫ z in D₀, fderiv ℝ G z ew) - ∫ z in D₀, q z := by
      rw [integral_sub hGtanInt.restrict hqInt.restrict]
    _ = -∫ y, (fderiv ℝ h y w) * g (WithLp.toLp 2 (h y, y)) := by
      rw [hTanZero, hqBoundary]
      simp

end EyringKramer.Poisson.Green

end
