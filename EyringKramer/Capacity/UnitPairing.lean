/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.TubeCurrent
public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Lib.Sobolev.FiberSlicing
import EyringKramer.Lib.Calculus.ChangeOfVariables
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.MeasureTheory.Measure.WithDensity.Compact
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-! # Pairing the tube current with an admissible weak gradient

The tube current pairs to minus one with every admissible weak gradient. The chart Jacobian
cancels the current denominator. Sobolev slicing supplies absolutely continuous representatives
with terminal values one and zero, and Fubini gives the normalized pairing.
-/

public noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Parameters {d : ℕ} (V : EKPotential d) := ℝ × (ℝ ∙ saddleAxis V)ᗮ

/-- Transport integrability and the diffeomorphism integral formula to tube coordinates. -/
private theorem tube_integral_transport {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς)
    (e : Parameters V ≃L[ℝ] Ambient d) (he : MeasurePreserving e volume volume)
    (heinv : (e.symm : Ambient d →L[ℝ] Parameters V) = tubeCoordinateLinear V ς)
    (f : Ambient d → ℝ)
    (hf : IntegrableOn (fun q => tubeJacobian T q * f (T.Ψ q)) (tubeParameterSet T)) :
    IntegrableOn f (tubeImage T) ∧
    (∫ x in tubeImage T, f x) =
      ∫ q in tubeParameterSet T, tubeJacobian T q * f (T.Ψ q) := by
  obtain ⟨W, hW, hKW, hsm, hinj, hder⟩ := T.exists_open_diffeo
  let K := tubeParameterSet T
  let Φ := T.Ψ ∘ e.symm
  have hK : MeasurableSet K := (isClosed_Icc.prod isClosed_closure).measurableSet
  have hKe : MeasurableSet (e '' K) := e.toHomeomorph.measurableEmbedding.measurableSet_image' hK
  have hWe : IsOpen (e '' W) := e.toHomeomorph.isOpenMap W hW
  have hKWe : e '' K ⊆ e '' W := image_mono hKW
  have hmaps : MapsTo e.symm (e '' W) W := by
    rintro x ⟨q, hq, rfl⟩
    simpa only [e.symm_apply_apply] using hq
  have hsm' : ContDiffOn ℝ 1 Φ (e '' W) :=
    (hsm.of_le (WithTop.coe_le_coe.mpr le_top)).comp e.symm.contDiff.contDiffOn hmaps
  have hinj' : InjOn Φ (e '' W) := hinj.comp e.symm.injective.injOn hmaps
  have hder' : ∀ x ∈ e '' W, ∃ L : Ambient d ≃L[ℝ] Ambient d,
      HasFDerivAt Φ (L : Ambient d →L[ℝ] Ambient d) x := by
    intro x hx
    obtain ⟨L, hL⟩ := hder (e.symm x) (hmaps hx)
    exact ⟨e.symm.trans L, hL.comp x e.symm.hasFDerivAt⟩
  have hdiff : ∀ x ∈ e '' K, HasFDerivWithinAt Φ (fderiv ℝ Φ x) (e '' K) x := by
    intro x hx
    obtain ⟨L, hL⟩ := hder' x (hKWe hx)
    exact hL.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have himage : Φ '' (e '' K) = tubeImage T := by
    ext x
    simp only [image_image, Φ, Function.comp_def, e.symm_apply_apply,
      tubeImage, mem_range, tubeEmbedding, Function.Embedding.coeFn_mk, mem_image, K]
    exact ⟨fun ⟨q, hq, hx⟩ => ⟨⟨q, hq⟩, hx⟩, fun ⟨q, hx⟩ => ⟨q, q.property, hx⟩⟩
  have hJ (q : Parameters V) : |(fderiv ℝ Φ (e q)).det| = tubeJacobian T q := by
    rw [show fderiv ℝ Φ (e q) =
      (fderiv ℝ T.Ψ (e.symm (e q))).comp e.symm.toContinuousLinearMap from
        e.symm.comp_right_fderiv]
    rw [e.symm_apply_apply, heinv]
    rfl
  have hpre : e ⁻¹' (e '' K) = K := e.injective.preimage_image K
  have hmp := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding (e '' K)
  have hInt := hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding
    (g := fun x => |(fderiv ℝ Φ x).det| * f (Φ x))
  have hEq := he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding
    (fun x => |(fderiv ℝ Φ x).det| * f (Φ x)) K
  have hfun : (fun x => |(fderiv ℝ Φ x).det| * f (Φ x)) ∘ e =
      (fun q => tubeJacobian T q * f (T.Ψ q)) := by
    funext q
    change |(fderiv ℝ Φ (e q)).det| * f (Φ (e q)) = _
    rw [hJ]
    simp only [Φ, Function.comp_apply, e.symm_apply_apply]
  rw [hpre, hfun] at hInt
  change (∫ x in e '' K, |(fderiv ℝ Φ x).det| * f (Φ x)) =
    ∫ q in K, ((fun x => |(fderiv ℝ Φ x).det| * f (Φ x)) ∘ e) q at hEq
  rw [hfun] at hEq
  have hfImage : IntegrableOn f (Φ '' (e '' K)) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hKe hdiff (hinj'.mono hKWe)]
    simpa only [smul_eq_mul, IntegrableOn] using hInt.mp hf
  have hcv :=
    (diffeomorphism_change_of_variables (e '' W) (e '' K) hWe hKe hKWe
      Φ hsm' hinj' hder').2 f hfImage
  exact ⟨himage ▸ hfImage, (himage ▸ hcv).trans hEq⟩

/--
The tube current pairs to minus one with every admissible weak gradient, using absolutely
continuous representatives on almost every chart fiber.
-/
theorem tube_current_unit_pairing {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff V r χ) (ε : Ioc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu : IsCapacityAdmissible Tm ε u g) :
    Integrable (fun x => ⟪g x, tubeCurrent r T χ ε x⟫) ∧
      ∃ v : (ℝ ∙ saddleAxis V)ᗮ → ℝ → ℝ,
        (∀ᵐ y ∂volume.restrict (neckY V r),
          AbsolutelyContinuousOnInterval (v y) T.tMinus T.tPlus ∧
          v y =ᵐ[volume.restrict (Icc T.tMinus T.tPlus)] (fun t => u (T.Ψ (t, y))) ∧
          (∀ᵐ t ∂volume.restrict (Ioo T.tMinus T.tPlus),
            HasDerivAt (v y) ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫ t) ∧
          v y T.tMinus = 1 ∧ v y T.tPlus = 0) ∧
        (∫ x, ⟪g x, tubeCurrent r T χ ε x⟫) =
          (∫ y in neckY V r, transverseFluxDensity V r χ ε y *
            (v y T.tPlus - v y T.tMinus)) ∧
        (∫ y in neckY V r, transverseFluxDensity V r χ ε y *
          (v y T.tPlus - v y T.tMinus)) = -1 := by
  classical
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  let : IsModuleTopology ℝ Y := isModuleTopologyOfFiniteDimensional
  let : (volume : Measure (Parameters V)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let K := tubeParameterSet T
  have hK : IsClosed K := isClosed_Icc.prod isClosed_closure
  obtain ⟨_, he, hA⟩ := (saddle_precision_posDef V).1
  let i : Y →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp Y.subtype
  let A : QuadraticForm ℝ (Fin d → ℝ) := (saddleAbsHessian V).toQuadraticForm'
  let G : QuadraticForm ℝ Y := (1 / 2 : ℝ) • A.comp i
  have hG (y : Y) : G y = saddleTransQuad V y := by
    have horth : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp (y : Ambient d) = 0 := by
      rw [dotProduct_comm]
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    have hmul : saddleAbsHessian V *ᵥ WithLp.ofLp (y : Ambient d) =
        hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (y : Ambient d) := by
      simp only [saddleAbsHessian, add_mulVec, smul_mulVec, vecMulVec_mulVec, horth,
        op_smul_eq_smul, zero_smul, smul_zero, add_zero]
    simp only [G, A, i, smul_apply, smul_eq_mul, QuadraticMap.comp_apply, LinearMap.comp_apply,
      Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', saddleTransQuad, LinearEquiv.coe_coe,
      WithLp.coe_linearEquiv, Submodule.subtype_apply, hmul]
  have hq : Continuous (fun y : Y => saddleTransQuad V y) :=
    (continuous_saddleTransQuad V).comp continuous_subtypeVal
  have hY : IsOpen (neckY V r) := isOpen_lt hq continuous_const
  have hi : Function.Injective i :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective.comp Subtype.val_injective
  have hGpos : G.PosDef := by
    apply QuadraticMap.PosDef.smul ?_ (by norm_num)
    intro y hy
    exact hA.toQuadraticForm' (i y) (fun hz => hy (hi (hz.trans (map_zero i).symm)))
  have hYc : IsCompact (closure (neckY V r)) := by
    apply (hGpos.anisotropic.isCompact_setOf_norm_apply_le (r : ℝ)).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ (isClosed_le G.continuous.norm continuous_const)
    intro y hy
    change ‖G y‖ ≤ (r : ℝ)
    rw [Real.norm_of_nonneg (hGpos.nonneg y), hG]
    exact le_of_lt hy
  have hKc : IsCompact K := isCompact_Icc.prod hYc
  have hab : T.tMinus < T.tPlus :=
    T.tMinus_lt.trans ((neg_le_self (Real.sqrt_nonneg _)).trans_lt T.lt_tPlus)
  have hlocal {F : Type} [NormedAddCommGroup F] {f : Ambient d → F}
      (hf : MemLp f 2 (gibbs V ε)) (C : Set (Ambient d)) (hC : IsCompact C) :
      MemLp f 2 (volume.restrict C) := by
    obtain ⟨c, hc, hcmp⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hC
      (continuous_gibbsDensity V ε).continuousOn (fun x _ => gibbsDensity_pos V ε x)
    rw [← gibbs_eq_withDensity] at hcmp
    exact hf.of_measure_le_smul hc hcmp
  obtain ⟨W, hW, hKW, hsm, hinj, hder⟩ := T.exists_open_diffeo
  have hsm1 : ContDiffOn ℝ 1 T.Ψ W := hsm.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨_, hfib⟩ := sobolev_chart_fiber_fundamental_theorem
    T.tMinus T.tPlus hab (neckY V r) hY hYc W hW hKW T.Ψ hsm1 hinj hder
    (interior Tm.A) (interior Tm.B) isOpen_interior isOpen_interior
    T.left_end_mem T.right_end_mem u g hu.1.1
    (hlocal hu.1.2.1) (hlocal hu.1.2.2) 1 0
    ((ae_restrict_iff' isOpen_interior.measurableSet).2 hu.2.1)
    ((ae_restrict_iff' isOpen_interior.measurableSet).2 hu.2.2)
  let v : Y → ℝ → ℝ := fun y => Classical.epsilon fun v =>
    AbsolutelyContinuousOnInterval v T.tMinus T.tPlus ∧
      v =ᵐ[volume.restrict (Icc T.tMinus T.tPlus)] (fun t => u (T.Ψ (t, y))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo T.tMinus T.tPlus),
        HasDerivAt v ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫ t) ∧
      v T.tMinus = 1 ∧ v T.tPlus = 0 ∧
      (∫ t in T.tMinus..T.tPlus,
        ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫) = 0 - 1
  have hv : ∀ᵐ y ∂volume.restrict (neckY V r),
    AbsolutelyContinuousOnInterval (v y) T.tMinus T.tPlus ∧
      v y =ᵐ[volume.restrict (Icc T.tMinus T.tPlus)] (fun t => u (T.Ψ (t, y))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo T.tMinus T.tPlus),
        HasDerivAt (v y) ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫ t) ∧
      v y T.tMinus = 1 ∧ v y T.tPlus = 0 ∧
      (∫ t in T.tMinus..T.tPlus,
        ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫) = 0 - 1 := by
    filter_upwards [hfib] with y hy
    exact Classical.epsilon_spec hy
  let R : WithLp 2 (Parameters V) ≃ₗᵢ[ℝ] WithLp 2 (Parameters V) :=
    LinearIsometryEquiv.withLpProdCongr 2
      (if ς = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)
      (LinearIsometryEquiv.refl ℝ Y)
  let S := R.trans (TauCeti.lineOrthogonalIsometry (saddleAxis V) he)
  let e : Parameters V ≃L[ℝ] Ambient d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Y).symm.trans S.toContinuousLinearEquiv
  have heapply (q : Parameters V) : e q =
      (q.1 * ς) • saddleAxis V + (q.2 : Ambient d) := by
    obtain ⟨t, y⟩ := q
    rcases hς.1 with h | h
    · simp only [h, ↓reduceIte, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
        ContinuousLinearEquiv.trans_apply, WithLp.prodContinuousLinearEquiv_symm_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.withLpProdCongr_apply, WithLp.toLp_fst,
        LinearIsometryEquiv.coe_refl, id_eq, WithLp.toLp_snd,
        TauCeti.lineOrthogonalIsometry_apply, mul_one, add_right_inj, SetLike.coe_eq_coe,
        e, S, R]
      rfl
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [h, hne, ↓reduceIte, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
        ContinuousLinearEquiv.trans_apply, WithLp.prodContinuousLinearEquiv_symm_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.withLpProdCongr_apply, WithLp.toLp_fst,
        LinearIsometryEquiv.coe_neg, WithLp.toLp_snd, TauCeti.lineOrthogonalIsometry_apply,
        neg_smul, mul_neg, mul_one, add_right_inj, SetLike.coe_eq_coe, e, S, R]
      rfl
  have hemp : MeasurePreserving e volume volume :=
    S.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Y)
  have heinv : (e.symm : Ambient d →L[ℝ] Parameters V) = tubeCoordinateLinear V ς := by
    apply ContinuousLinearMap.ext
    intro x
    change e.symm x = tubeCoordinateLinear V ς x
    obtain ⟨q, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    apply Prod.ext
    · change q.1 = ς * ⟪saddleAxis V, e q⟫
      rw [heapply, add_comm, TauCeti.inner_add_smul _ he]
      rcases hς.1 with h | h <;> simp only [h, mul_one, one_mul, mul_neg_one, neg_mul,
        neg_neg]
    · change q.2 = (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (e q)
      rw [heapply, add_comm, Submodule.orthogonalProjectionOnto_add_smul]
  have hgp : MemLp (g ∘ T.Ψ) 2 (volume.restrict K) :=
    memLp_comp_chart (hlocal hu.1.2.2) e hW hKc hKW hsm1 hder
  have hfdc : ContinuousOn (fun q => fderiv ℝ T.Ψ q (1, 0)) K :=
    ((hsm1.continuousOn_fderiv_of_isOpen hW le_rfl).mono hKW).clm_apply continuousOn_const
  have hfd : MemLp (fun q => fderiv ℝ T.Ψ q (1, 0)) ⊤ (volume.restrict K) :=
    hfdc.memLp_top_restrict_of_subset_isCompact hKc hK.measurableSet subset_rfl
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hKc.measure_lt_top⟩
  have hgi : IntegrableOn
      (fun q => ⟪g (T.Ψ q), fderiv ℝ T.Ψ q (1, 0)⟫) K := by
    have hi := (innerSL ℝ).memLp_of_bilin 2 hgp hfd
    exact hi.integrable (by norm_num)
  let w := transverseFluxDensity V r χ ε
  have hwc : Continuous w := by
    exact ((hχ.1.continuous.mul (Real.continuous_exp.comp
      (hq.neg.div_const _))).div_const _)
  have hw0 (y : Y) (hy : y ∉ neckY V r) : w y = 0 := by
    have hz : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2.1 h))
    simp only [w, transverseFluxDensity, hz, zero_mul, zero_div]
  let F : Parameters V → ℝ := fun q =>
    w q.2 * ⟪g (T.Ψ q), fderiv ℝ T.Ψ q (1, 0)⟫
  have hFi : IntegrableOn F K := by
    obtain ⟨C, hC⟩ := hKc.bddAbove_image ((hwc.comp continuous_snd).norm.continuousOn)
    exact hgi.bdd_mul ((hwc.comp continuous_snd).aestronglyMeasurable.restrict)
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun q hq => hC ⟨q, hq, rfl⟩))
  obtain ⟨_, hwunit, hcurrent, hzero, _⟩ := tube_current_spec Tm r ς hς T χ hχ ε
  have hJn (q : Parameters V) (hq : q ∈ K) : tubeJacobian T q ≠ 0 := by
    obtain ⟨L, hL⟩ := hder q (hKW hq)
    rw [tubeJacobian, hL.fderiv, ← heinv]
    exact abs_ne_zero.mpr (e.symm.trans L).toLinearEquiv.isUnit_det'.ne_zero
  have hJF (q : Parameters V) (hq : q ∈ K) :
      tubeJacobian T q * ⟪g (T.Ψ q), tubeCurrent r T χ ε (T.Ψ q)⟫ = F q := by
    rw [hcurrent ⟨q, hq⟩, inner_smul_right]
    change tubeJacobian T q * (w q.2 / tubeJacobian T q *
      ⟪g (T.Ψ q), fderiv ℝ T.Ψ q (1, 0)⟫) = w q.2 * _
    rw [← mul_assoc, mul_div_cancel₀ _ (hJn q hq)]
  have htransport := tube_integral_transport T e hemp heinv
    (fun x => ⟪g x, tubeCurrent r T χ ε x⟫)
    (hFi.congr_fun (fun q hq => (hJF q hq).symm) hK.measurableSet)
  have hpairOn : IntegrableOn (fun x => ⟪g x, tubeCurrent r T χ ε x⟫) (tubeImage T) :=
    htransport.1
  have hpair : Integrable (fun x => ⟪g x, tubeCurrent r T χ ε x⟫) :=
    hpairOn.integrable_of_forall_notMem_eq_zero fun x hx => by
      rw [hzero x hx, inner_zero_right]
  have hFubini : (∫ q in K, F q) =
      ∫ y in closure (neckY V r), w y *
        ∫ t in Icc T.tMinus T.tPlus,
          ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫ := by
    have hFi' : Integrable F
        ((volume.restrict (Icc T.tMinus T.tPlus)).prod
          (volume.restrict (closure (neckY V r)))) := by
      simpa only [K, tubeParameterSet, IntegrableOn, Measure.volume_eq_prod,
        Measure.prod_restrict] using hFi
    change (∫ q in Icc T.tMinus T.tPlus ×ˢ closure (neckY V r), F q) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hFi']
    congr 1 with y
    exact integral_const_mul (w y) (fun t : ℝ =>
      ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫)
  have houter : (∫ y in closure (neckY V r), w y *
      ∫ t in Icc T.tMinus T.tPlus,
        ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫) =
      ∫ y in neckY V r, w y *
        ∫ t in Icc T.tMinus T.tPlus,
          ⟪g (T.Ψ (t, y)), fderiv ℝ T.Ψ (t, y) (1, 0)⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => mul_eq_zero_of_left (hw0 y (fun h => hy (subset_closure h))) _),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => mul_eq_zero_of_left (hw0 y hy) _)]
  have hparam : (∫ q in K, F q) = -1 := by
    rw [hFubini, houter]
    calc
      _ = ∫ y in neckY V r, w y * (0 - 1) := by
        apply integral_congr_ae
        filter_upwards [hv] with y hy
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
          hy.2.2.2.2.2]
      _ = -1 := by
        simp only [zero_sub, mul_neg, mul_one, integral_neg, w, hwunit]
  have hglobal : (∫ x, ⟪g x, tubeCurrent r T χ ε x⟫) = -1 := by
    calc
      _ = ∫ x in tubeImage T, ⟪g x, tubeCurrent r T χ ε x⟫ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hzero x hx, inner_zero_right]).symm
      _ = ∫ q in K, F q := htransport.2.trans
        (setIntegral_congr_fun hK.measurableSet hJF)
      _ = -1 := hparam
  have hboundary : (∫ y in neckY V r, w y *
      (v y T.tPlus - v y T.tMinus)) = -1 := by
    calc
      _ = ∫ y in neckY V r, w y * (0 - 1) := by
        apply integral_congr_ae
        filter_upwards [hv] with y hy
        rw [hy.2.2.2.1, hy.2.2.2.2.1]
      _ = -1 := by
        simp only [zero_sub, mul_neg, mul_one, integral_neg, w, hwunit]
  refine ⟨hpair, v, ?_, hglobal.trans hboundary.symm, hboundary⟩
  filter_upwards [hv] with y hy
  exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1⟩

end EyringKramer

end
