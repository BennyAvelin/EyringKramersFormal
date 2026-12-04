/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin

The disjoint-cover summation follows
TauCeti/MeasureTheory/Integral/FiberCardinality.lean, copyright (c) 2026
The Tau Ceti contributors, released under Apache 2.0.

-/
module

public import EyringKramer.Lib.Geometry.Hypersurface
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.MeasureTheory.Covering.DisjointCover

/-! # Area formula on regular `C¹` hypersurfaces

The tangent space defined intrinsically by the tangent cone agrees with the kernel of
any local regular defining function, independently of the orientation.
Regular charts and a disjoint measurable refinement reduce the weighted area formula on
compact surface pieces to the Euclidean area formula with extended fiber multiplicities.
-/

noncomputable section

open Filter Set MeasureTheory Module
open scoped Topology ENNReal NNReal

namespace EyringKramer

/-- A regular parametrization of the correct dimension spans the intrinsic tangent space. -/
private theorem range_fderiv_eq_tangentSpan
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsC1Hypersurface S)
    {θ : E → EuclideanSpace ℝ (Fin d)} {U : Set E} {u : E}
    (hU : IsOpen U) (hu : u ∈ U) (hθ : DifferentiableAt ℝ θ u)
    (hmaps : MapsTo θ U S) (hinj : Function.Injective (fderiv ℝ θ u))
    (hdim : finrank ℝ E = d - 1) :
    (fderiv ℝ θ u).range = tangentSpan S (θ u) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨z, rfl⟩
    apply Submodule.subset_span
    have hz : z ∈ tangentConeAt ℝ U u := by
      rw [tangentConeAt_of_mem_nhds (hU.mem_nhds hu)]
      trivial
    exact tangentConeAt_mono hmaps.image_subset
      (hθ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hz)
  · rw [LinearMap.finrank_range_of_inj hinj, hdim,
      hS.finrank_tangentSpan (hmaps hu)]

/-- A regular defining function gives an injective `C¹` parametrization near a surface
point. Its parameter space is the derivative kernel, and its derivative at the origin
is the kernel inclusion. The image contains a relative neighborhood in the whole surface. -/
private theorem IsC1Hypersurface.exists_local_parametrization_within
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsC1Hypersurface S)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S)
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : N ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ ∧
      fderiv ℝ φ x ≠ 0 ∧ tangentSpan S x = (fderiv ℝ φ x).ker ∧
      ∃ (θ : (fderiv ℝ φ x).ker → EuclideanSpace ℝ (Fin d))
        (U : Set (fderiv ℝ φ x).ker),
        IsOpen U ∧ 0 ∈ U ∧ θ 0 = x ∧ ContDiffOn ℝ 1 θ U ∧
        HasFDerivAt θ (fderiv ℝ φ x).ker.subtypeL 0 ∧
        InjOn θ U ∧ MapsTo θ U S ∧ MapsTo θ U N ∧
        Convex ℝ U ∧
        (∃ C L : ℝ≥0, LipschitzOnWith C θ U ∧ AntilipschitzWith L (U.domRestrict θ)) ∧
        (∀ u ∈ U, Function.Injective (fderiv ℝ θ u) ∧
          (fderiv ℝ θ u).range = tangentSpan S (θ u)) ∧
        ∃ V ∈ 𝓝 x, S ∩ V ⊆ θ '' U := by
  classical
  obtain ⟨W₀, hW₀, φ, hφ, hD₀, hlevel₀⟩ := hS.2 x hx
  let W := W₀ ∩ N
  have hW : W ∈ 𝓝 x := inter_mem hW₀ hN
  have hD (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ W) : fderiv ℝ φ y ≠ 0 :=
    hD₀ y hy.1
  have hlevel (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ W) : y ∈ S ↔ φ y = 0 :=
    hlevel₀ y hy.1
  have hxW := mem_of_mem_nhds hW
  have hφx : φ x = 0 := (hlevel x hxW).mp hx
  have hD' : (fderiv ℝ φ x).toLinearMap ≠ 0 := by
    intro h
    apply hD x hxW
    ext v
    exact LinearMap.congr_fun h v
  let D := fderiv ℝ φ x
  have hrange : D.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hD'
  have hker : D.ker.ClosedComplemented :=
    D.ker_closedComplemented_of_finiteDimensional_range
  let hg := hφ.hasStrictFDerivAt (x := x) one_ne_zero
  let P := Classical.choose hker
  let T := hg.implicitToOpenPartialHomeomorphOfComplemented φ D hrange hker
  let θ : D.ker → EuclideanSpace ℝ (Fin d) := fun u ↦ T.symm (φ x, u)
  have hTapply (y : EuclideanSpace ℝ (Fin d)) : T y = (φ y, P (y - x)) :=
    hg.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker y
  have hθeq (u : D.ker) : θ u = T.symm (φ x, u) := rfl
  have hTx : T x = (φ x, (0 : D.ker)) :=
    hg.implicitToOpenPartialHomeomorphOfComplemented_self hrange hker
  have hxT : x ∈ T.source :=
    hg.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
  have hθ0 : θ 0 = x :=
    hg.implicitToOpenPartialHomeomorphOfComplemented_symm_self hrange hker
  have hθder : HasFDerivAt θ D.ker.subtypeL 0 :=
    (hg.to_implicitFunctionOfComplemented hrange hker).hasFDerivAt.congr_of_eventuallyEq
      (Filter.EventuallyEq.symm
        (hg.eventually_implicitFunctionOfComplemented_eq hrange hker))
  have hθcd : ContDiffAt ℝ 1 θ 0 :=
    (hg.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm
      hφ.contDiffAt hrange hker).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨U₀, hU₀, hcd⟩ := hθcd.contDiffOn le_rfl (by simp only [WithTop.one_eq_coe,
    ENat.top_ne_one, WithTop.one_ne_top, imp_self])
  have htarget : (fun u : D.ker ↦ (φ x, u)) ⁻¹' T.target ∈ 𝓝 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (T.open_target.mem_nhds (hTx ▸ T.map_source hxT))
  have hθW : θ ⁻¹' W ∈ 𝓝 0 := by
    apply hθder.continuousAt.preimage_mem_nhds
    rwa [hθ0]
  obtain ⟨C, B, hB, hθLip⟩ := hθcd.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem hU₀ htarget) hθW) hB)
  let U := Metric.ball (0 : D.ker) r
  have hUsub : U ⊆ (U₀ ∩ (fun u : D.ker ↦ (φ x, u)) ⁻¹' T.target) ∩ θ ⁻¹' W :=
    fun u hu ↦ (hball hu).1
  have hUopen : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : D.ker) ∈ U := Metric.mem_ball_self hr
  have hUcd : ContDiffOn ℝ 1 θ U := hcd.mono fun u hu ↦ (hUsub hu).1.1
  have hθinj : InjOn θ U := by
    intro u hu v hv huv
    have hpair := T.symm.injOn (hUsub hu).1.2 (hUsub hv).1.2
      ((hθeq u).symm.trans (huv.trans (hθeq v)))
    exact congrArg Prod.snd hpair
  have hθS : MapsTo θ U S := by
    intro u hu
    apply (hlevel (θ u) (hUsub hu).2).mpr
    have hpair := congrArg Prod.fst (T.right_inv (hUsub hu).1.2)
    simpa only [hTapply, ← hθeq u] using hpair.trans hφx
  have hPθ (u : D.ker) (hu : u ∈ U) : P (θ u - x) = u := by
    have hpair := congrArg Prod.snd (T.right_inv (hUsub hu).1.2)
    simpa only [hTapply, ← hθeq u] using hpair
  have hθAnti : AntilipschitzWith ‖P‖₊ (U.domRestrict θ) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    have h := P.lipschitzWith.dist_le_mul (θ u - x) (θ v - x)
    simpa only [hPθ u u.property, hPθ v v.property, dist_sub_right,
      Subtype.dist_eq, domRestrict_apply] using h
  have hθregular (u : D.ker) (hu : u ∈ U) :
      Function.Injective (fderiv ℝ θ u) ∧
        (fderiv ℝ θ u).range = tangentSpan S (θ u) := by
    have hdiff := (hUcd.contDiffAt (hUopen.mem_nhds hu)).differentiableAt one_ne_zero
    have hleft : P.comp (fderiv ℝ θ u) = ContinuousLinearMap.id ℝ D.ker := by
      have heq : (fun v ↦ P (θ v - x)) =ᶠ[𝓝 u] id :=
        Filter.Eventually.mono (hUopen.mem_nhds hu) fun v hv ↦ hPθ v hv
      exact ((P.hasFDerivAt.comp u (hdiff.hasFDerivAt.sub_const x)).congr_of_eventuallyEq
        heq.symm).unique (hasFDerivAt_id u)
    have hinj : Function.Injective (fderiv ℝ θ u) := by
      apply Function.LeftInverse.injective (g := P)
      intro v
      exact congrArg (fun L : D.ker →L[ℝ] D.ker ↦ L v) hleft
    refine ⟨hinj, range_fderiv_eq_tangentSpan hS hUopen hu hdiff hθS hinj ?_⟩
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hD'
    rw [finrank_euclideanSpace_fin] at hdim
    change finrank ℝ D.ker + 1 = d at hdim
    omega
  have hρ : Continuous (fun y ↦ (T y).2) := by
    simpa only [hTapply, Function.comp_def, Pi.sub_apply, id_eq] using
      (P.continuous.comp (continuous_id.sub (continuous_const (y := x))))
  have hρ0 : (T x).2 = (0 : D.ker) := by
    rw [hTx]
  have hρU : (fun y ↦ (T y).2) ⁻¹' U ∈ 𝓝 x := by
    apply hρ.continuousAt.preimage_mem_nhds
    rw [hρ0]
    exact hUopen.mem_nhds h0U
  refine ⟨φ, hφ, hD x hxW,
    tangentSpan_eq_ker_of_local_definingFunction hφ (hD x hxW) hφx
      (Filter.Eventually.mono hW hlevel), θ, U, hUopen, h0U, hθ0, hUcd, hθder,
    hθinj, hθS, (fun u hu ↦ (hUsub hu).2.2), convex_ball 0 r,
    ⟨C, ‖P‖₊, hθLip.mono (fun u hu ↦ (hball hu).2), hθAnti⟩,
    hθregular, W ∩ (T.source ∩ (fun y ↦ (T y).2) ⁻¹' U),
    inter_mem hW (inter_mem (T.open_source.mem_nhds hxT) hρU), ?_⟩
  rintro y ⟨hyS, hyW, hyT, hyU⟩
  refine ⟨(T y).2, hyU, ?_⟩
  have hφy : φ y = φ x := ((hlevel y hyW).mp hyS).trans hφx.symm
  have hfst : (T y).1 = φ y := by
    rw [hTapply]
  have hTy : T y = (φ y, (T y).2) := Prod.ext hfst rfl
  rw [hθeq, ← hφy, ← hTy]
  exact T.left_inv hyT

/-- The intrinsic tangential Jacobian is nonnegative. -/
private theorem tangentialJacobian_nonneg
    {d k : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ tangentialJacobian S f x :=
  LinearMap.normDet_nonneg _

/-- The chain rule for a parametrization whose derivative spans the surface tangent space.
It also applies when the derivative of the projected map is singular. -/
private theorem normDet_fderiv_comp_eq_tangentialJacobian_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d k : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {θ : E → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {u : E}
    (hθ : DifferentiableAt ℝ θ u) (hπ : DifferentiableAt ℝ π (θ u))
    (hrange : (fderiv ℝ θ u).range = tangentSpan S (θ u)) :
    (fderiv ℝ (π ∘ θ) u).toLinearMap.normDet =
      tangentialJacobian S π (θ u) * (fderiv ℝ θ u).toLinearMap.normDet := by
  rw [fderiv_comp u hπ hθ]
  change ((fderiv ℝ π (θ u)).toLinearMap.comp (fderiv ℝ θ u).toLinearMap).normDet = _
  rw [LinearMap.normDet_comp]
  congr 1
  exact congrArg
    (fun p : Submodule ℝ (EuclideanSpace ℝ (Fin d)) ↦
      ((fderiv ℝ π (θ u)).toLinearMap.domRestrict p).normDet) hrange

private theorem tsum_weight_fiber
    {X Y : Type*} (f : X → Y) (w : Y → ℝ≥0∞) (B : Set X) (y : Y) :
    (∑' x : ↥(B ∩ f ⁻¹' {y}), w (f x)) = w y * ({x ∈ B | f x = y}).encard := by
  have hset : B ∩ f ⁻¹' {y} = {x ∈ B | f x = y} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  calc
    _ = ∑' _ : ↥(B ∩ f ⁻¹' {y}), w y := by
      apply tsum_congr
      intro x
      have hx : f x = y := x.property.2
      rw [hx]
    _ = _ := by rw [ENNReal.tsum_set_const, hset, mul_comm]

private theorem chart_area_formula
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (hdim : finrank ℝ E = d - 1)
    {U t : Set E} (hU : IsOpen U) (ht : MeasurableSet t) (htU : t ⊆ U)
    {θ : E → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ u ∈ U, DifferentiableAt ℝ θ u) (hinj : InjOn θ U)
    (hreg : ∀ u ∈ U, Function.Injective (fderiv ℝ θ u) ∧
      (fderiv ℝ θ u).range = tangentSpan S (θ u))
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1))}
    (hπ : ∀ u ∈ U, DifferentiableAt ℝ π (θ u))
    (hproj : ∃ C : ℝ≥0, LipschitzOnWith C (π ∘ θ) U)
    (w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (fun y ↦ w y * ({x ∈ θ '' t | π x = y}).encard) volume ∧
      (∫⁻ x in θ '' t, w (π x) * ENNReal.ofReal (tangentialJacobian S π x)
        ∂μHE[d - 1]) = ∫⁻ y, w y * ({x ∈ θ '' t | π x = y}).encard := by
  obtain ⟨C, hC⟩ := hproj
  obtain ⟨ψ, hψ, heq⟩ := hC.extend_finite_dimension
  have hweight : Measurable (w ∘ ψ) := hw.comp hψ.continuous.measurable
  have hμ : (μHE[finrank ℝ E] : Measure (EuclideanSpace ℝ (Fin (d - 1)))) = volume := by
    simpa only [hdim, finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := EuclideanSpace ℝ (Fin (d - 1))))
  have hfib (y : EuclideanSpace ℝ (Fin (d - 1))) :
      (∑' u : ↥(t ∩ ψ ⁻¹' {y}), (w ∘ ψ) u) =
        w y * ({x ∈ θ '' t | π x = y}).encard := by
    have himg : θ '' (t ∩ ψ ⁻¹' {y}) = {x ∈ θ '' t | π x = y} := by
      ext x
      constructor
      · rintro ⟨u, ⟨hu, hψu⟩, rfl⟩
        exact ⟨mem_image_of_mem θ hu, (heq (htU hu)).trans hψu⟩
      · rintro ⟨⟨u, hu, rfl⟩, hπu⟩
        exact ⟨u, ⟨hu, (heq (htU hu)).symm.trans hπu⟩, rfl⟩
    have hcard : (t ∩ ψ ⁻¹' {y}).encard = ({x ∈ θ '' t | π x = y}).encard := by
      rw [← himg, (hinj.mono (inter_subset_left.trans htU)).encard_image]
    have hcard' : ({u ∈ t | ψ u = y}).encard =
        ({x ∈ θ '' t | π x = y}).encard := by
      simpa only [inter_def, mem_preimage, mem_singleton_iff] using hcard
    simpa only [Function.comp_apply, hcard'] using tsum_weight_fiber ψ w t y
  refine ⟨?_, ?_⟩
  · simpa only [hμ, hfib] using hψ.aemeasurable_tsum_fiber ht.nullMeasurableSet hweight
  · have hsurf := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul ht
      (fun u hu ↦ hθ u (htU hu)) (fun u hu ↦ (hreg u (htU hu)).1)
      (hinj.mono htU) (fun x ↦ w (π x) * ENNReal.ofReal (tangentialJacobian S π x))
    rw [hdim] at hsurf
    refine hsurf.trans (Eq.trans (b := ∫⁻ u in t,
      ENNReal.ofReal (fderiv ℝ ψ u).toLinearMap.normDet * (w ∘ ψ) u)
      (setLIntegral_congr_fun ht ?_) ?_)
    · intro u hu
      dsimp only [Function.comp_apply]
      have hdψ : fderiv ℝ ψ u = fderiv ℝ (π ∘ θ) u :=
        (heq.eventuallyEq_of_mem (hU.mem_nhds (htU hu))).fderiv_eq.symm
      rw [hdψ, normDet_fderiv_comp_eq_tangentialJacobian_mul
        (hθ u (htU hu)) (hπ u (htU hu)) (hreg u (htU hu)).2,
        ENNReal.ofReal_mul (tangentialJacobian_nonneg S π (θ u))]
      change _ = _ * (w (ψ u))
      rw [← heq (htU hu)]
      ac_rfl
    · have harea := hψ.lintegral_normDet_fderiv_mul_eq_lintegral_tsum
        ht.nullMeasurableSet hweight
      rw [hμ] at harea
      exact harea.trans (lintegral_congr hfib)

private theorem exists_local_area_formula
    {d : ℕ} {S W : Set (EuclideanSpace ℝ (Fin d))} (hS : IsC1Hypersurface S)
    (hW : IsOpen W)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1))}
    (hπ : ContDiffOn ℝ 1 π W)
    (w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ≥0∞) (hw : Measurable w)
    {x : EuclideanSpace ℝ (Fin d)} (hxS : x ∈ S) (hxW : x ∈ W) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ x ∈ V ∧
      ∀ B ⊆ S ∩ V, MeasurableSet B →
        AEMeasurable (fun y ↦ w y * ({z ∈ B | π z = y}).encard) volume ∧
        (∫⁻ z in B, w (π z) * ENNReal.ofReal (tangentialJacobian S π z)
          ∂μHE[d - 1]) = ∫⁻ y, w y * ({z ∈ B | π z = y}).encard := by
  classical
  obtain ⟨Cπ, N, hN, hπLip⟩ :=
    (hπ.contDiffAt (hW.mem_nhds hxW)).exists_lipschitzOnWith
  obtain ⟨φ, _, _, hker, θ, U, hU, _, _, hθ, _, hinj, _, hθN, _,
    hbi, hreg, V₀, hV₀, hcover⟩ :=
      hS.exists_local_parametrization_within hxS (inter_mem (hW.mem_nhds hxW) hN)
  obtain ⟨Cθ, _, hθLip, _⟩ := hbi
  obtain ⟨V, hVV₀, hV, hxV⟩ := mem_nhds_iff.mp hV₀
  refine ⟨V, hV, hxV, ?_⟩
  intro B hBsub hB
  let t := U ∩ θ ⁻¹' B
  have ht : MeasurableSet t := by
    let θ' := U.piecewise θ (fun _ ↦ 0)
    have hθm : Measurable θ' :=
      hθ.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
    have heq : t = U ∩ θ' ⁻¹' B := by
      ext u
      by_cases hu : u ∈ U
      · simp only [t, mem_inter_iff, mem_preimage, θ',
          piecewise_eq_of_mem U θ (fun _ ↦ 0) hu]
      · simp only [t, mem_inter_iff, hu, false_and]
    rw [heq]
    exact hU.measurableSet.inter (hB.preimage hθm)
  have himg : θ '' t = B := by
    apply Subset.antisymm
    · rintro z ⟨u, hu, rfl⟩
      exact hu.2
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := hcover ⟨(hBsub hz).1, hVV₀ (hBsub hz).2⟩
      exact ⟨u, ⟨hu, hz⟩, rfl⟩
  have hdim : finrank ℝ (fderiv ℝ φ x).ker = d - 1 := by
    rw [← hker]
    exact hS.finrank_tangentSpan hxS
  have hdiff (u) (hu : u ∈ U) : DifferentiableAt ℝ θ u :=
    (hθ.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero
  have hπdiff (u) (hu : u ∈ U) : DifferentiableAt ℝ π (θ u) :=
    (hπ.contDiffAt (hW.mem_nhds (hθN hu).1)).differentiableAt one_ne_zero
  have hproj : LipschitzOnWith (Cπ * Cθ) (π ∘ θ) U :=
    hπLip.comp hθLip (fun u hu ↦ (hθN hu).2)
  simpa only [himg] using chart_area_formula S hdim hU ht inter_subset_left
    hdiff hinj hreg hπdiff ⟨_, hproj⟩ w hw

/-- For a map `π` from an ambient neighborhood of a compact piece `K` of a regular `C¹`
hypersurface into Euclidean space of the same dimension as the surface, the weighted
tangential Jacobian integral over `K` equals the integral of the weight times the
extended cardinality of each fiber in `K`. The map is `C¹` on that neighborhood and
the weight is measurable and extended nonnegative. -/
public theorem lintegral_tangentialJacobian_eq_fiber_multiplicity
    {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsC1Hypersurface S)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKS : K ⊆ S)
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW : IsOpen W) (hKW : K ⊆ W)
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)))
    (hπ : ContDiffOn ℝ 1 π W)
    (w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x in K, w (π x) * ENNReal.ofReal (tangentialJacobian S π x) ∂μHE[d - 1]) =
      ∫⁻ y, w y * ({x ∈ K | π x = y}).encard := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [Measure.restrict_empty, lintegral_zero_measure, mem_empty_iff_false,
      false_and, Set.ofPred_false, encard_empty, ENat.toENNReal_zero, mul_zero, lintegral_zero]
  have hpatch (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) :=
    exists_local_area_formula hS hW hπ w hw (hKS hx) (hKW hx)
  choose! V hVopen hxV hV using hpatch
  obtain ⟨D, hDm, hDd, hKD, hDV⟩ :=
    TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds hne hK.isLindelof V
      (fun x hx ↦ (hVopen x hx).mem_nhds (hxV x hx))
      (fun x hx ↦ (hVopen x hx).measurableSet)
  choose c hc hcD using hDV
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ K ∩ D n
  have hBm (n : ℕ) : MeasurableSet (B n) := hK.measurableSet.inter (hDm n)
  have hBd : Pairwise (fun i j ↦ Disjoint (B i) (B j)) :=
    fun _ _ h ↦ (hDd h).mono inter_subset_right inter_subset_right
  have hBcover : ⋃ n, B n = K := by
    rw [← inter_iUnion]
    exact inter_eq_self_of_subset_left hKD
  have hEach (n : ℕ) := hV (c n) (hc n) (B n)
    (fun z hz ↦ ⟨hKS hz.1, hcD n hz.2⟩) (hBm n)
  have hcounts (y : EuclideanSpace ℝ (Fin (d - 1))) :
      w y * ({x ∈ K | π x = y}).encard =
        ∑' n, w y * ({x ∈ B n | π x = y}).encard := by
    simp_rw [← tsum_weight_fiber π w]
    rw [← hBcover]
    exact MeasureTheory.tsum_fiber_iUnion π (fun x ↦ w (π x)) B hBd y
  nth_rw 1 [← hBcover]
  rw [lintegral_iUnion hBm hBd]
  simp_rw [fun n ↦ (hEach n).2]
  rw [← lintegral_tsum (fun n ↦ (hEach n).1)]
  exact lintegral_congr fun y ↦ (hcounts y).symm

end EyringKramer
