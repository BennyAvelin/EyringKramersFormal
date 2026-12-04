/-
Copyright (c) 2026 Benny Avelin and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, The Tau Ceti contributors
-/
module

public import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-! # Sobolev pullback on compact chart domains

The chart source may have a different norm and carrier from its Euclidean target.
A fixed continuous linear equivalence reduces to a change of variables on the target.
Tau Ceti supplies the weak chain rule, compact Jacobian estimates, and independence of
local `Lᵖ` membership from the choice of Haar measure.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace EyringKramer

private theorem det_fderiv_comp_symm_ne_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {W : Set E} {Ψ : E → F}
    (hderiv : ∀ q ∈ W, ∃ L : E ≃L[ℝ] F, HasFDerivAt Ψ (L : E →L[ℝ] F) q) :
    ∀ q ∈ e.symm ⁻¹' W, (fderiv ℝ (Ψ ∘ e.symm) q).det ≠ 0 := by
  intro q hq
  obtain ⟨L, hL⟩ := hderiv (e.symm q) hq
  rw [(hL.comp q e.symm.hasFDerivAt).fderiv]
  exact (e.symm.trans L).toLinearEquiv.isUnit_det'.ne_zero

/-- Precomposition with a `C¹` chart with invertible derivative pulls a function that is
`Lᵖ` on every compact set back to `Lᵖ` on any compact subset of the chart domain. -/
theorem memLp_comp_chart {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [_finiteDimensional : FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup Z] {p : ℝ≥0∞} {u : F → Z}
    (hu : ∀ K, IsCompact K → MemLp u p (volume.restrict K)) (e : E ≃L[ℝ] F)
    {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {Ψ : E → F} (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hderiv : ∀ q ∈ W, ∃ L : E ≃L[ℝ] F, HasFDerivAt Ψ (L : E →L[ℝ] F) q) :
    MemLp (u ∘ Ψ) p (volume.restrict K) := by
  let μ : Measure F := (volume : Measure E).map e
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have he : MeasurePreserving e volume μ := ⟨e.continuous.measurable, rfl⟩
  let Φ : F → F := Ψ ∘ e.symm
  let W' : Set F := e.symm ⁻¹' W
  let K' : Set F := e '' K
  have hW' : IsOpen W' := hW.preimage e.symm.continuous
  have hK' : IsCompact K' := hK.image e.continuous
  have hKW' : K' ⊆ W' := by
    rintro _ ⟨q, hq, rfl⟩
    simpa only [W', mem_preimage, e.symm_apply_apply] using hKW hq
  have hΦ : ContDiffOn ℝ 1 Φ W' :=
    hΨ.comp e.symm.contDiff.contDiffOn (fun _ hx => hx)
  have hdet := det_fderiv_comp_symm_ne_zero e hderiv
  have himage : Φ '' K' = Ψ '' K := by
    simp only [K', image_image, Φ, Function.comp_apply, e.symm_apply_apply]
  have hΨK : IsCompact (Ψ '' K) := hK.image_of_continuousOn (hΨ.continuousOn.mono hKW)
  have hu' : MemLp u p (μ.restrict (Φ '' K')) := by
    rw [himage]
    have hlocal : TauCeti.MemLpLoc p (Ψ '' K) u volume :=
      TauCeti.memLpLoc_iff.2 (fun C _ hC => hu C hC)
    exact TauCeti.memLpLoc_iff.1
      ((TauCeti.memLpLoc_iff_of_isAddHaarMeasure μ volume).2 hlocal) _ subset_rfl hΨK
  have hp := hu'.comp_restrict_of_isCompact hW' hΦ
    (fun q hq => hdet q (hKW' hq)) hK' hKW'
  have hs := (he.memLp_comp_restrict_preimage_iff e.toHomeomorph.measurableEmbedding).2 hp
  have hpre : e ⁻¹' K' = K := e.injective.preimage_image K
  simpa only [Function.comp_def, Φ, e.symm_apply_apply, hpre] using hs

/-- An almost-everywhere property on a set `s` pulls back almost everywhere to an open
chart domain when the `C¹` chart maps into `s`, is injective, and has invertible derivative. -/
theorem ae_comp_chart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [_finiteDimensional : FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    (e : E ≃L[ℝ] F) {W : Set E} (hW : IsOpen W) {Ψ : E → F}
    (hΨ : ContDiffOn ℝ 1 Ψ W) (hinj : InjOn Ψ W)
    (hderiv : ∀ q ∈ W, ∃ L : E ≃L[ℝ] F, HasFDerivAt Ψ (L : E →L[ℝ] F) q)
    {s : Set F} (hmaps : MapsTo Ψ W s) {P : F → Prop}
    (h : ∀ᵐ x ∂volume.restrict s, P x) : ∀ᵐ q ∂volume.restrict W, P (Ψ q) := by
  let μ : Measure F := (volume : Measure E).map e
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have he : MeasurePreserving e volume μ := ⟨e.continuous.measurable, rfl⟩
  let Φ : F → F := Ψ ∘ e.symm
  let W' : Set F := e.symm ⁻¹' W
  have hW' : IsOpen W' := hW.preimage e.symm.continuous
  have hΦ : ContDiffOn ℝ 1 Φ W' :=
    hΨ.comp e.symm.contDiff.contDiffOn (fun _ hx => hx)
  have hΦinj : InjOn Φ W' := fun x hx y hy hxy =>
    e.symm.injective (hinj hx hy hxy)
  have hdet := det_fderiv_comp_symm_ne_zero e hderiv
  have hμ : ∀ᵐ x ∂μ.restrict s, P x :=
    ((Measure.absolutelyContinuous_isAddHaarMeasure μ volume).restrict s).ae_le h
  have hp := MeasureTheory.ae_restrict_comp_of_differentiableOn μ hW'
    (hΦ.differentiableOn one_ne_zero) hΦinj hdet (fun _ hx => hmaps hx) hμ
  have heW := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding W'
  have hs := heW.quasiMeasurePreserving.ae hp
  have hpre : e ⁻¹' W' = W := by
    ext q
    simp only [W', mem_preimage, e.symm_apply_apply]
  simpa only [hpre, Φ, Function.comp_apply, e.symm_apply_apply] using hs

/-- Under a `C¹` chart `Ψ` with invertible derivative, the weak gradient `g` of `u` gives
the weak differential of `u ∘ Ψ` by composing the functional associated to `g (Ψ q)`
with `fderiv ℝ Ψ q` at each chart point `q`. -/
theorem IsWeakGradient.hasWeakDifferentialOn_comp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {W : Set E} (hW : IsOpen W) {Ψ : E → EuclideanSpace ℝ (Fin d)}
    (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hderiv : ∀ q ∈ W, ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt Ψ (L : E →L[ℝ] EuclideanSpace ℝ (Fin d)) q) :
    HasWeakDifferentialOn (u ∘ Ψ)
      (fun q => (innerSL ℝ (g (Ψ q))).comp (fderiv ℝ Ψ q)) W := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume : Measure E).map e
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have he : MeasurePreserving e volume μ := ⟨e.continuous.measurable, rfl⟩
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Ψ ∘ e.symm
  let W' : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨e.symm ⁻¹' W, hW.preimage e.symm.continuous⟩
  have hΦ : ContDiffOn ℝ 1 Φ W' :=
    hΨ.comp e.symm.contDiff.contDiffOn (fun _ hx => hx)
  have hdet := det_fderiv_comp_symm_ne_zero e hderiv
  have huμ := (hu.hasWeakFDerivOn ⊤).of_isAddHaarMeasure μ
  have hpW := huμ.comp_contDiffOn_diffeo hΦ hdet (fun _ _ => mem_univ _)
  have hp := hpW.comp_continuousLinearEquiv (U := ⟨W, hW⟩) e he (fun q hq => by
    change e.symm (e q) ∈ W
    rwa [e.symm_apply_apply])
  apply (hasWeakDifferentialOn_iff_hasWeakFDerivOn hW).2
  have hfd : ∀ q, fderiv ℝ Φ q =
      (fderiv ℝ Ψ (e.symm q)).comp (e.symm : _ →L[ℝ] E) :=
    fun _ => e.symm.comp_right_fderiv
  simp only [hfd] at hp
  simpa only [Function.comp_def, Φ, e.symm_apply_apply,
    ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_symm_comp_coe,
    ContinuousLinearMap.comp_id] using hp

/-- A function and its weak gradient that are square integrable on every compact set
pull back to `MemH1On` on an open set whose compact closure lies in a nonsingular `C¹`
chart domain. The weak differential is given by the chain rule. -/
theorem IsWeakGradient.memH1On_comp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hu2 : ∀ K, IsCompact K → MemLp u 2 (volume.restrict K))
    (hg2 : ∀ K, IsCompact K → MemLp g 2 (volume.restrict K))
    {W Ω : Set E} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W)
    {Ψ : E → EuclideanSpace ℝ (Fin d)} (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hderiv : ∀ q ∈ W, ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt Ψ (L : E →L[ℝ] EuclideanSpace ℝ (Fin d)) q) :
    MemH1On (u ∘ Ψ) (fun q => (innerSL ℝ (g (Ψ q))).comp (fderiv ℝ Ψ q)) Ω := by
  have hup := memLp_comp_chart hu2 e hW hΩc hΩW hΨ hderiv
  have hgp := memLp_comp_chart hg2 e hW hΩc hΩW hΨ hderiv
  have hinner := (innerSL ℝ).comp_memLp' hgp
  have hfdc := (hΨ.continuousOn_fderiv_of_isOpen hW le_rfl).mono hΩW
  have hfd := hfdc.memLp_top_restrict_of_subset_isCompact (μ := volume)
    hΩc hΩc.measurableSet subset_rfl
  let comp := ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin d)) ℝ
  have hG := comp.memLp_of_bilin 2 hinner hfd
  refine ⟨hu.hasWeakDifferentialOn_comp e hΩ
    (hΨ.mono (subset_closure.trans hΩW))
    (fun q hq => hderiv q (hΩW (subset_closure hq))),
    hup.mono_measure (Measure.restrict_mono subset_closure le_rfl), ?_⟩
  exact hG.mono_measure (Measure.restrict_mono subset_closure le_rfl)

end EyringKramer

end
