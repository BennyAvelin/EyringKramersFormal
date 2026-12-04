/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.GraphFlux
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gauss–Green flux in a local affine chart

Transport the subgraph divergence theorem through an affine isometry for fields
supported in a single boundary chart.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped Gradient

namespace EyringKramer.Poisson.Green

private theorem image_inter_eq_of_mem_iff {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s k : Set α} {t : Set β}
    (h : ∀ x ∈ k, x ∈ s ↔ f x ∈ t) :
    (f '' s) ∩ (f '' k) = t ∩ (f '' k) := by
  rw [← Set.image_inter hf, ← Set.image_preimage_inter f k t]
  apply congrArg (Set.image f)
  ext x
  exact and_congr_left (h x)

private theorem gaussGreenLocalChartSetIntegralRestrictCompact
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {f : α → F} {K s : Set α} (hK : MeasurableSet K)
    (hf : ∀ x, x ∉ K → f x = 0) :
    (∫ x in s, f x ∂μ) = ∫ x in s ∩ K, f x ∂μ := by
  calc
    (∫ x in s, f x ∂μ) = ∫ x in K, f x ∂(μ.restrict s) := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero hf
    _ = ∫ x in s ∩ K, f x ∂μ := by
      rw [Measure.restrict_restrict hK]
      rw [inter_comm]

/-- If the topological support of a compactly supported `C¹` field lies in a
chart where `O` is a `C¹` subgraph and its frontier is the graph, the flux
against `gaussGreenChartNormal` is integrable on `frontier O` with respect
to `μHE[m]`. Its integral equals the divergence integral over `O`. -/
theorem gauss_green_of_support_subset_chart {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (O V : Set E) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) (hXV : tsupport X ⊆ V)
    (hchart : ∀ y ∈ V,
      (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
      (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) :
    IntegrableOn (fun x ↦ inner ℝ (X x) (gaussGreenChartNormal Ψ h x))
      (frontier O) μHE[m] ∧
      (∫ x in O, LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) =
        ∫ x in frontier O, inner ℝ (X x) (gaussGreenChartNormal Ψ h x) ∂μHE[m] := by
  classical
  let L := Ψ.linearIsometryEquiv
  let Y : Chart m → Chart m := fun z ↦ L (X (Ψ.symm z))
  let D : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let Γ : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
  let K : Set (Chart m) := Ψ '' tsupport X
  let divX (x : E) := LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
  let divY (z : Chart m) :=
    LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap
  let fluxX (x : E) := inner ℝ (X x) (gaussGreenChartNormal Ψ h x)
  let fluxY (z : Chart m) := inner ℝ (Y z)
    (‖WithLp.toLp 2
      ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
      WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2))
  have hK : IsCompact K := hXs.isCompact.image Ψ.toHomeomorph.continuous
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hYsupport : Function.support Y ⊆ K := by
    intro z hz
    rw [Function.mem_support] at hz
    refine ⟨Ψ.symm z, ?_, Ψ.apply_symm_apply z⟩
    by_contra hx
    apply hz
    simp [Y, image_eq_zero_of_notMem_tsupport hx]
  have hYtsupport : tsupport Y ⊆ K := by
    change closure (Function.support Y) ⊆ K
    exact closure_minimal hYsupport hK.isClosed
  have hYs : HasCompactSupport Y := HasCompactSupport.of_support_subset_isCompact hK hYsupport
  have hSymmRepr : (Ψ.symm : Chart m → E) =
      fun z ↦ (L.symm : Chart m →L[ℝ] E) z + Ψ.symm 0 := by
    funext z
    calc
      Ψ.symm z = Ψ.symm.linearIsometryEquiv z + Ψ.symm 0 := by
        simpa only [vadd_eq_add, zero_add, add_zero] using (Ψ.symm).map_vadd 0 z
      _ = (L.symm : Chart m →L[ℝ] E) z + Ψ.symm 0 := by rfl
  have hSymmCont : ContDiff ℝ 1 (Ψ.symm : Chart m → E) := by
    rw [hSymmRepr]
    exact (L.symm : Chart m →L[ℝ] E).contDiff.add contDiff_const
  have hYcont : ContDiff ℝ 1 Y := by
    change ContDiff ℝ 1 (fun z ↦ L (X (Ψ.symm z)))
    exact ((L : E →L[ℝ] Chart m).contDiff.comp hX).comp hSymmCont
  have hFderiv (x : E) :
      fderiv ℝ (fun x : E ↦ L (X x)) x =
        (L : E →L[ℝ] Chart m).comp (fderiv ℝ X x) := by
    calc
      fderiv ℝ (fun x : E ↦ L (X x)) x =
          fderiv ℝ ((fun y : E ↦ L y) ∘ X) x := rfl
      _ = fderiv ℝ (fun y : E ↦ L y) (X x) ∘SL fderiv ℝ X x :=
        fderiv_comp x (L : E →L[ℝ] Chart m).differentiableAt
          (hX.differentiable (by norm_num) x)
      _ = _ := by
        change fderiv ℝ (L : E →L[ℝ] Chart m) (X x) ∘SL fderiv ℝ X x = _
        rw [(L : E →L[ℝ] Chart m).fderiv]
  have hSymmFderiv (z : Chart m) :
      fderiv ℝ (Ψ.symm : Chart m → E) z =
        (L.symm : Chart m →L[ℝ] E) := by
    rw [hSymmRepr, fderiv_add_const]
    exact (L.symm : Chart m →L[ℝ] E).fderiv
  have hYFderiv (z : Chart m) :
      fderiv ℝ Y z =
        (L : E →L[ℝ] Chart m).comp
          ((fderiv ℝ X (Ψ.symm z)).comp (L.symm : Chart m →L[ℝ] E)) := by
    calc
      fderiv ℝ Y z =
          fderiv ℝ ((fun x : E ↦ L (X x)) ∘ Ψ.symm) z := rfl
      _ = fderiv ℝ (fun x : E ↦ L (X x)) (Ψ.symm z) ∘SL
          fderiv ℝ (Ψ.symm : Chart m → E) z :=
        fderiv_comp z
          (((L : E →L[ℝ] Chart m).contDiff.comp hX).differentiable
            (by norm_num) (Ψ.symm z))
          (hSymmCont.differentiable (by norm_num) z)
      _ = _ := by
        rw [hFderiv, hSymmFderiv]
        simp only [ContinuousLinearMap.comp_assoc]
  have hTrace (z : Chart m) : divY z = divX (Ψ.symm z) := by
    have hconj : (fderiv ℝ Y z).toLinearMap =
        L.toLinearEquiv.conj (fderiv ℝ (X) (Ψ.symm z)).toLinearMap := by
      ext w
      rw [hYFderiv]
      change L ((fderiv ℝ X (Ψ.symm z)) (L.symm w)) =
        L ((fderiv ℝ X (Ψ.symm z)) (L.symm w))
      rfl
    change LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap = _
    rw [hconj]
    exact LinearMap.trace_conj' _ L.toLinearEquiv
  have hFlux (x : E) : fluxY (Ψ x) = fluxX x := by
    let n : Chart m := WithLp.toLp 2
      ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2)
    have hn : ‖L.symm n‖ = ‖n‖ := L.symm.norm_map n
    have hvec : ‖n‖⁻¹ • n = L (‖L.symm n‖⁻¹ • L.symm n) := by
      rw [hn]
      simp
    calc
      fluxY (Ψ x) = inner ℝ (L (X x)) (‖n‖⁻¹ • n) := by
        simp [fluxY, Y, n]
      _ = inner ℝ (L (X x)) (L (‖L.symm n‖⁻¹ • L.symm n)) := by rw [hvec]
      _ = inner ℝ (X x) (‖L.symm n‖⁻¹ • L.symm n) := L.inner_map_map _ _
      _ = fluxX x := by simp [fluxX, gaussGreenChartNormal, n, L]
  have hVol := Ψ.measurePreserving
  have hSurf : MeasurePreserving Ψ (μHE[m] : Measure E) (μHE[m] : Measure (Chart m)) :=
    Ψ.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure m
  have hImageO : (Ψ '' O) ∩ K = D ∩ K :=
    image_inter_eq_of_mem_iff Ψ.injective fun x hx ↦ (hchart x (hXV hx)).1
  have hImageFrontier : (Ψ '' frontier O) ∩ K = Γ ∩ K :=
    image_inter_eq_of_mem_iff Ψ.injective fun x hx ↦ (hchart x (hXV hx)).2
  have hdivYzero : ∀ z, z ∉ K → divY z = 0 := by
    intro z hz
    have hzy : z ∉ tsupport Y := fun h => hz (hYtsupport h)
    simp [divY, fderiv_of_notMem_tsupport ℝ hzy]
  have hfluxYzero : ∀ z, z ∉ K → fluxY z = 0 := by
    intro z hz
    have hzy : z ∉ tsupport Y := fun h => hz (hYtsupport h)
    simp [fluxY, image_eq_zero_of_notMem_tsupport hzy]
  have hgg := gauss_green_subgraph h hh Y hYcont hYs
  have hΓmeas : MeasurableSet Γ := by
    let H := EuclideanSpace ℝ (Fin m)
    let q := WithLp.prod_continuous_ofLp 2 ℝ H
    have hfst : Continuous (fun z : Chart m ↦ (WithLp.ofLp z).1) :=
      continuous_fst.comp q
    have hsnd : Continuous (fun z : Chart m ↦ (WithLp.ofLp z).2) :=
      continuous_snd.comp q
    have hheight : Continuous (fun z : Chart m ↦ h (WithLp.ofLp z).2) :=
      hh.continuous.comp hsnd
    change MeasurableSet {z : Chart m | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
    exact (isClosed_eq hfst hheight).measurableSet
  have hImageFrontierMeas : MeasurableSet (Ψ '' frontier O) := by
    exact (Ψ.toHomeomorph.isClosedMap (frontier O) isClosed_frontier).measurableSet
  have hGammaFluxInt : IntegrableOn fluxY Γ μHE[m] := by
    simpa [Γ, fluxY] using hgg.2.2.1
  have hGammaIndicatorInt : Integrable (Γ.indicator fluxY) μHE[m] :=
    (integrable_indicator_iff hΓmeas).2 hGammaFluxInt
  have hImageFrontierFluxInt : IntegrableOn fluxY (Ψ '' frontier O) μHE[m] := by
    change Integrable fluxY ((μHE[m] : Measure (Chart m)).restrict (Ψ '' frontier O))
    have heq : fluxY =ᵐ[(μHE[m] : Measure (Chart m)).restrict (Ψ '' frontier O)]
        Γ.indicator fluxY := by
      apply (ae_restrict_iff' hImageFrontierMeas).2
      exact Filter.Eventually.of_forall fun z hzA ↦ by
        by_cases hzΓ : z ∈ Γ
        · simp [hzΓ]
        · have hzK : z ∉ K := by
            intro hzK
            have hz : z ∈ (Ψ '' frontier O) ∩ K := ⟨hzA, hzK⟩
            have hz' : z ∈ Γ ∩ K := by rw [← hImageFrontier]; exact hz
            exact hzΓ hz'.1
          simp [hzΓ, hfluxYzero z hzK]
    exact (integrable_congr heq).2 hGammaIndicatorInt.restrict
  have hfluxCompInt : IntegrableOn (fun x : E ↦ fluxY (Ψ x)) (frontier O) μHE[m] :=
    (hSurf.integrableOn_image Ψ.toHomeomorph.measurableEmbedding
      (f := fluxY) (s := frontier O)).mp hImageFrontierFluxInt
  have hfluxInt : IntegrableOn fluxX (frontier O) μHE[m] := by
    change Integrable fluxX ((μHE[m] : Measure E).restrict (frontier O))
    exact (integrable_congr (Filter.Eventually.of_forall hFlux)).mp hfluxCompInt
  refine ⟨hfluxInt, ?_⟩
  calc
    (∫ x in O, divX x ∂volume) = ∫ z in Ψ '' O, divY z ∂volume := by
      calc
        _ = ∫ x in O, divY (Ψ x) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simpa using (hTrace (Ψ x)).symm
        _ = _ := (hVol.setIntegral_image_emb Ψ.toHomeomorph.measurableEmbedding divY O).symm
    _ = ∫ z in (Ψ '' O) ∩ K, divY z ∂volume :=
      gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hdivYzero (s := Ψ '' O)
    _ = ∫ z in D ∩ K, divY z ∂volume := by
      rw [hImageO]
    _ = ∫ z in D, divY z ∂volume :=
      (gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hdivYzero (s := D)).symm
    _ = ∫ z in Γ, fluxY z ∂μHE[m] := hgg.2.2.2
    _ = ∫ z in Γ ∩ K, fluxY z ∂μHE[m] :=
      gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hfluxYzero (s := Γ)
    _ = ∫ z in (Ψ '' frontier O) ∩ K, fluxY z ∂μHE[m] := by
      rw [hImageFrontier]
    _ = ∫ z in Ψ '' frontier O, fluxY z ∂μHE[m] :=
      (gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hfluxYzero
        (s := Ψ '' frontier O)).symm
    _ = ∫ x in frontier O, fluxX x ∂μHE[m] := by
      calc
        _ = ∫ x in frontier O, fluxY (Ψ x) ∂μHE[m] :=
          hSurf.setIntegral_image_emb Ψ.toHomeomorph.measurableEmbedding fluxY
            (frontier O)
        _ = _ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hFlux

end EyringKramer.Poisson.Green

end
