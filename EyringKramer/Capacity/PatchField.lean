/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.Capacity.TrialIdentity
import EyringKramer.Capacity.TruncatedProfile
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Sobolev.CompactPatch
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Weak gradient and support of the trial field

The trial potential `trialPotential` has weak gradient `trialGradient`. Its patch field is
uniformly bounded on a fixed compact set above the saddle energy.
-/

public noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

private theorem truncatedProfile_locallyLipschitz {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ε : Ioc (0 : ℝ) 1) :
    LocallyLipschitz (truncatedProfile V r ε) := by
  let j := neckj V r
  let f : ℝ → ℝ := fun s => Real.exp (-saddleLongQuad V s / ε)
  let A : ℝ → ℝ := fun s => (∫ t in s..j, f t) / truncatedNormalization V r ε
  have hf : Continuous f := by
    dsimp only [f, saddleLongQuad]
    fun_prop
  have hA (s : ℝ) : HasDerivAt A (-f s / truncatedNormalization V r ε) s :=
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable s j)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).div_const _
  have hAc : ContDiff ℝ 1 A := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hA s).differentiableAt, ?_⟩
    rw [show deriv A = fun s => -f s / truncatedNormalization V r ε from
      funext fun s => (hA s).deriv]
    fun_prop
  have hlam := (saddleAxis_spec V).1
  have hj : 0 ≤ j := Real.sqrt_nonneg _
  obtain ⟨hnorm, hleft, hright, _, _⟩ := truncated_profile_spec V r ε
  have hAj : A (-j) = 1 := by
    dsimp only [A]
    rw [intervalIntegral.integral_of_le (by linarith only [hj] : -j ≤ j),
      integral_Ioc_eq_integral_Ioo]
    have hJ : neckJ V (r : ℝ) = Ioo (-j) j := neckJ_eq_Ioo V hlam r
    rw [← hJ]
    exact div_self hnorm.ne'
  have heq : truncatedProfile V r ε = A ∘ (fun s => min (max s (-j)) j) := by
    funext s
    change truncatedProfile V r ε s = A (min (max s (-j)) j)
    by_cases h : s ≤ -j
    · rw [hleft s h, max_eq_right h, min_eq_left (by linarith only [hj]), hAj]
    by_cases hs : j ≤ s
    · rw [hright s hs, max_eq_left (le_of_not_ge h), min_eq_right hs]
      simp only [A, intervalIntegral.integral_same, zero_div]
    rw [max_eq_left (le_of_not_ge h), min_eq_left (le_of_not_ge hs),
      truncatedProfile, ite_eq_right h, ite_eq_right hs]
    dsimp only [A]
    rw [intervalIntegral.integral_of_le (le_of_not_ge hs), integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact hAc.locallyLipschitz.comp ((LipschitzWith.id.max_const (-j)).min_const j).locallyLipschitz

private theorem truncatedProfile_hasDerivAt {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ε : Ioc (0 : ℝ) 1) {s : ℝ}
    (hl : s ≠ -neckj V r) (hr : s ≠ neckj V r) :
    HasDerivAt (truncatedProfile V r ε) (truncatedSlope V r ε s) s := by
  obtain ⟨_, hleft, hright, _, hinner⟩ := truncated_profile_spec V r ε
  have hJ := neckJ_eq_Ioo V (saddleAxis_spec V).1 (r : ℝ)
  by_cases hs : s ∈ neckJ V r
  · rw [truncatedSlope, indicator_of_mem hs]
    exact hinner s hs
  rw [truncatedSlope, indicator_of_notMem hs, hJ, mem_Ioo, not_and_or] at *
  rcases hs with hs | hs
  · have hs' := lt_of_le_of_ne (le_of_not_gt hs) hl
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs'] with t ht
    exact hleft t ht.le
  · have hs' := lt_of_le_of_ne (le_of_not_gt hs) hr.symm
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs'] with t ht
    exact hright t ht.le

/--
The trial gradient is weak, and the patch field is uniformly bounded on a fixed compact set
separated in energy from the saddle.
-/
theorem trial_gradient_patch_spec {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ) :
    (∀ ε : Ioc (0 : ℝ) 1,
      IsWeakGradient (trialPotential r ς p Z χ ε) (trialGradient r ς p Z χ ε)) ∧
    ∃ C δ : ℝ, 0 < δ ∧ ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
      K ⊆ {x | V.U V.z + δ ≤ V.U x} ∧ ∀ ε : Ioc (0 : ℝ) 1,
      tsupport (patchField r ς p Z χ ε) ⊆ K ∧ (∀ x, ‖patchField r ς p Z χ ε x‖ ≤ C) ∧
      ∀ x ∈ tsupport (patchField r ς p Z χ ε) ∩ neck V r,
        saddleLongQuad V (saddleS V x) ≤ (r : ℝ) / 16 ∧
        (r : ℝ) / 4 ≤ saddleTransQuad V (saddleY V x) ∧
        V.U V.z + 19 * (r : ℝ) / 128 ≤ V.U x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let N := neck V r
  let s : E → ℝ := fun x => ς * saddleS V x
  let g : E → ℝ := fun x => saddleLongQuad V (saddleS V x)
  let G : E → ℝ := fun x => saddleTransQuad V (saddleY V x)
  let c := liftedCutoff V χ
  let e := ς • saddleAxis V
  let j := neckj V r
  have hlam := (saddleAxis_spec V).1
  obtain ⟨⟨O, hO⟩, _⟩ := saddle_taylor V
  have he : ‖saddleAxis V‖ = 1 := by
    have haxis : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
      simpa only [one_smul] using hO.2
    rw [← haxis, O.norm_map, PiLp.norm_single, norm_one]
  obtain ⟨R, hR, hU⟩ := r.property.potential_bounds
  have hr := r.property.pos
  have hg : Continuous g := (continuous_saddleLongQuad V).comp (continuous_saddleS V)
  have hG : Continuous G := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
  have hN : IsOpen N := isOpen_neck V r
  have hNbar : closure N ⊆ {x | g x ≤ 4 * (r : ℝ) ∧ G x ≤ (r : ℝ)} :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le hg continuous_const).inter (isClosed_le hG continuous_const))
  have hbox (x : E) (hx : x ∈ closure N) : x ∈ neckBox V R :=
    ⟨(hNbar hx).1.trans_lt (by linarith only [hR, hr]),
      (hNbar hx).2.trans_lt (by linarith only [hR, hr])⟩
  have hg₀ (t : ℝ) : 0 ≤ saddleLongQuad V t :=
    mul_nonneg (half_pos hlam).le (sq_nonneg _)
  have hNc : IsCompact (closure N) := r.property.isCompact_closure_neck
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : E => ς * innerSL ℝ (saddleAxis V) (x - V.z))
    fun_prop
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (χ ∘ fun x => (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))
    exact hχ.1.comp (by fun_prop)
  have hproj (x : E) :
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z) : E) = saddleY V x := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ he]
    rfl
  have hc₁ (x : E) (hx : G x ≤ (r : ℝ) / 4) : c x = 1 := by
    apply hχ.2.2.2.2.1
    rwa [hproj]
  have hc₀ (x : E) (hx : (r : ℝ) / 2 ≤ G x) : c x = 0 := by
    apply hχ.2.2.2.2.2.1
    rwa [hproj]
  have hlong (x : E) : saddleLongQuad V (s x) = g x := by
    rcases hς.1 with h | h <;> simp only [s, g, h, one_mul, neg_one_mul, saddleLongQuad, neg_sq]
  have hJ : neckJ V (r : ℝ) = Ioo (-j) j := neckJ_eq_Ioo V hlam r
  have hjsq : j ^ 2 = (r : ℝ) / (8 * saddleLam V) :=
    Real.sq_sqrt (div_nonneg hr.le (mul_nonneg (by norm_num) hlam.le))
  have hjquad : saddleLongQuad V j = (r : ℝ) / 16 := by
    unfold saddleLongQuad
    rw [hjsq]
    field_simp
    norm_num
  have hplateau (x : E) (hx : (r : ℝ) / 16 ≤ g x) :
      s x ≤ -j ∨ j ≤ s x := by
    have h : s x ∉ neckJ V r := fun hsJ => (not_lt_of_ge hx) (hlong x ▸ hsJ)
    simpa only [hJ, mem_Ioo, not_and_or, not_lt] using h
  have hderiv₀ (x : E) (hx : (r : ℝ) / 16 < g x) : deriv p (s x) = 0 := by
    have hn (hsx : s x = j ∨ s x = -j) : False := by
      have hh := hlong x
      rcases hsx with h | h
      · rw [h, hjquad] at hh
        exact hx.ne hh
      · rw [h, show saddleLongQuad V (-j) = saddleLongQuad V j by
          simp only [saddleLongQuad, neg_sq], hjquad] at hh
        exact hx.ne hh
    rcases hplateau x hx.le with h | h
    · have hp' : p =ᶠ[𝓝 (s x)] (fun _ => 1) := by
        filter_upwards [Iio_mem_nhds (lt_of_le_of_ne h (fun hn' => hn (Or.inr hn')))]
          with t ht
        exact hp.2.2.2.1 _ ht.le
      rw [hp'.deriv_eq, deriv_const]
    · have hp' : p =ᶠ[𝓝 (s x)] (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne h (fun hn' => hn (Or.inl hn'.symm)))]
          with t ht
        exact hp.2.2.2.2.1 _ ht.le
      rw [hp'.deriv_eq, deriv_const]
  have hdc : Continuous (gradient c) :=
    hc.continuous_gradient (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hdp : Continuous (fun x => deriv p (s x)) :=
    (hp.1.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).comp hs.continuous
  obtain ⟨M, hM⟩ := hNc.bddAbove_image hdp.norm.continuousOn
  obtain ⟨B, hB⟩ := hNc.bddAbove_image hdc.norm.continuousOn
  have hζc : Continuous (gradient Z.ζ) :=
    Z.contDiff.continuous_gradient (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  obtain ⟨Bζ, hBζ⟩ := Z.hasCompactSupport.gradient.exists_bound_of_continuous hζc
  have hχbd (x : E) : c x ∈ Icc (0 : ℝ) 1 := hχ.2.2.2.1 _
  let patch : Ioc (0 : ℝ) 1 → E → E := fun ε x =>
    ((1 - c x) * deriv p (s x)) • e +
      (truncatedProfile V r ε (s x) - p (s x)) • gradient c x
  have hqp (ε : Ioc (0 : ℝ) 1) (x : E) (hx : (r : ℝ) / 16 ≤ g x) :
      truncatedProfile V r ε (s x) = p (s x) := by
    obtain ⟨_, hqleft, hqright, _, _⟩ := truncated_profile_spec V r ε
    rcases hplateau x hx with h | h
    · exact (hqleft _ h).trans (hp.2.2.2.1 _ h).symm
    · exact (hqright _ h).trans (hp.2.2.2.2.1 _ h).symm
  have hpatch (ε : Ioc (0 : ℝ) 1) (x : E) (hx : x ∈ N) :
      ‖patch ε x‖ ≤ M * ‖e‖ + B := by
    have hc' := hχbd x
    have hp' := hp.2.2.1 (s x)
    have hq' := (truncated_profile_spec V r ε).2.2.2.1 (s x)
    have hcm : ‖1 - c x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc'.2)]
      exact sub_le_self _ hc'.1
    have hsub : ‖truncatedProfile V r ε (s x) - p (s x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [hp'.1, hp'.2, hq'.1, hq'.2]
    have hpx : ‖deriv p (s x)‖ ≤ M := hM (mem_image_of_mem _ (subset_closure hx))
    have hcx : ‖gradient c x‖ ≤ B := hB (mem_image_of_mem _ (subset_closure hx))
    dsimp only [patch]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul hcm hpx (norm_nonneg _) zero_le_one
    · rw [norm_smul]
      simpa only [one_mul] using mul_le_mul hsub hcx (norm_nonneg _) zero_le_one
  constructor
  · intro ε
    let q := truncatedProfile V r ε
    let a := truncatedSlope V r ε
    let f : E → ℝ := fun x => p (s x) + c x * (q (s x) - p (s x))
    let df : E → E := fun x =>
      (c x * a (s x)) • e + patch ε x
    let P : Set E := {x | g x ≤ (r : ℝ) / 16 ∧ G x ≤ (r : ℝ) / 2}
    have hPN : P ⊆ N := fun _ hx =>
      ⟨hx.1.trans_lt (by linarith only [hr]), hx.2.trans_lt (by linarith only [hr])⟩
    have hPc : IsCompact P := hNc.of_isClosed_subset
      ((isClosed_le hg continuous_const).inter (isClosed_le hG continuous_const))
      (hPN.trans subset_closure)
    obtain ⟨hNorm, _, _, hq, _⟩ := truncated_profile_spec V r ε
    have hagree : EqOn f Z.ζ (N \ P) := by
      intro x hx
      rw [Z.eq_profile x hx.1]
      change p (s x) + c x * (q (s x) - p (s x)) = p (s x)
      by_cases h : g x ≤ (r : ℝ) / 16
      · have hy : (r : ℝ) / 2 ≤ G x := le_of_lt (lt_of_not_ge (fun h' => hx.2 ⟨h, h'⟩))
        rw [hc₀ x hy, zero_mul, add_zero]
      · rw [show q (s x) = p (s x) from hqp ε x (le_of_not_ge h), sub_self, mul_zero, add_zero]
    let L : E →L[ℝ] ℝ := innerSL ℝ e
    have hLin (x : E) : L (x - V.z) = s x := by
      simp only [L, e, s, saddleS, innerSL_apply_apply, real_inner_smul_left]
    have hds (x : E) : HasFDerivAt s L x := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, hLin] using
        L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const V.z)
    have hL : L (saddleAxis V) = ς := by
      simp only [L, e, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he, one_pow, mul_one]
    have hne (t : ℝ) : ∀ᵐ x ∂(volume : Measure E), s x ≠ t := by
      let S : E →ᵃ[ℝ] ℝ := L.toLinearMap.toAffineMap - AffineMap.const ℝ E (L V.z)
      have hS (x : E) : S x = s x := by
        change L x - L V.z = s x
        rw [← map_sub, hLin]
      let T := (affineSpan ℝ ({t} : Set ℝ)).comap S
      have hT (x : E) : x ∈ T ↔ s x = t := by
        rw [AffineSubspace.mem_comap, AffineSubspace.affineSpan_singleton, hS]
        rfl
      have hT' : T ≠ ⊤ := by
        intro ht
        have hall (x : E) : s x = t :=
          (hT x).1 (ht ▸ AffineSubspace.mem_top ℝ E x)
        have h₀ : s V.z = 0 := by simp only [s, saddleS, sub_self, inner_zero_right, mul_zero]
        have h₁ : s (V.z + saddleAxis V) = ς := by
          rw [← hLin, add_sub_cancel_left, hL]
        have hς₀ : ς ≠ 0 := by rcases hς.1 with h | h <;> rw [h] <;> norm_num
        exact hς₀ (h₁.symm.trans ((hall _).trans ((hall _).symm.trans h₀)))
      rw [ae_iff]
      simpa only [not_not] using
        (show (volume : Measure E) {x | s x = t} = 0 by
          rw [← show (T : Set E) = {x | s x = t} from Set.ext hT]
          exact Measure.addHaar_affineSubspace volume T hT')
    have hp₁ : ContDiff ℝ 1 (p ∘ s) := (hp.1.comp hs).of_le (WithTop.coe_le_coe.mpr le_top)
    have hpl := hp₁.locallyLipschitz
    have hql : LocallyLipschitz (q ∘ s) :=
      (truncatedProfile_locallyLipschitz V r ε).comp (hs.of_le
        (WithTop.coe_le_coe.mpr le_top)).locallyLipschitz
    have hmul : ContDiff ℝ 1 (fun t : ℝ × ℝ => t.1 * t.2) := by fun_prop
    have hcₗ := (hc.of_le (WithTop.coe_le_coe.mpr le_top)).locallyLipschitz
    have hfl : LocallyLipschitz f :=
      hpl.add (hmul.locallyLipschitz.comp (hcₗ.prodMk (hql.sub hpl)))
    -- The two truncation levels are null hyperplanes. On their complement the
    -- ordinary product rule gives the prescribed differential.
    have hweak : TauCeti.HasWeakFDerivOn volume ⟨N, hN⟩ f (fun x => innerSL ℝ (df x)) := by
      apply hfl.locallyLipschitzOn.hasWeakFDerivOn
      filter_upwards [hne (-j), hne j] with x hx₁ hx₂ _
      have hdx := hds x
      have hpx :=
        ((hp.1.differentiable
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) _).hasDerivAt).comp_hasFDerivAt x hdx
      have hqx := (truncatedProfile_hasDerivAt V r ε hx₁ hx₂).comp_hasFDerivAt x hdx
      have hcx : HasFDerivAt c (innerSL ℝ (gradient c x)) x :=
        ((hc.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).hasGradientAt).hasFDerivAt
      apply (hpx.add (hcx.mul (hqx.sub hpx))).congr_fderiv
      ext v
      simp only [df, patch, L, Pi.sub_apply, Function.comp_apply, add_apply, sub_apply,
        smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left, real_inner_smul_left]
      ring
    let : IsFiniteMeasure ((volume : Measure E).restrict N) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact
        (measure_mono subset_closure).trans_lt hNc.measure_lt_top⟩
    have hdiff : HasWeakDifferentialOn f (fun x => innerSL ℝ (df x)) N :=
      (hasWeakDifferentialOn_iff_hasWeakFDerivOn hN).2 hweak
    have hf2 : MemLp f 2 (volume.restrict N) := by
      apply MemLp.of_bound hdiff.1.aestronglyMeasurable 1
      refine ae_of_all _ fun x => ?_
      have hp' := hp.2.2.1 (s x)
      have hq' := hq (s x)
      have hc' := hχbd x
      have hrepr : f x = (1 - c x) * p (s x) + c x * q (s x) := by dsimp only [f]; ring
      have hpos := add_nonneg (mul_nonneg (sub_nonneg.mpr hc'.2) hp'.1) (mul_nonneg hc'.1 hq'.1)
      rw [hrepr, Real.norm_eq_abs, abs_of_nonneg hpos]
      have hp'' := mul_le_mul_of_nonneg_left hp'.2 (sub_nonneg.mpr hc'.2)
      have hq'' := mul_le_mul_of_nonneg_left hq'.2 hc'.1
      linarith only [hp'', hq'']
    have hdf2 : MemLp (fun x => innerSL ℝ (df x)) 2 (volume.restrict N) := by
      apply MemLp.of_bound hdiff.2.1.aestronglyMeasurable
        ((1 / truncatedNormalization V r ε) * ‖e‖ + (M * ‖e‖ + B))
      filter_upwards [ae_restrict_mem hN.measurableSet] with x hx
      have hax : ‖a (s x)‖ ≤ 1 / truncatedNormalization V r ε := by
        dsimp only [a]
        by_cases h : s x ∈ neckJ V r
        · rw [truncatedSlope, indicator_of_mem h, Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_pos (Real.exp_pos _), abs_of_pos hNorm]
          exact div_le_div_of_nonneg_right
            (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (hg₀ _)) ε.property.1.le)) hNorm.le
        · rw [truncatedSlope, indicator_of_notMem h, norm_zero]
          positivity
      have hc' := hχbd x
      have hcp : ‖c x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hc'.1]
        exact hc'.2
      rw [innerSL_apply_norm]
      change ‖(c x * a (s x)) • e + patch ε x‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ (hpatch ε x hx))
      rw [norm_smul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul hcp hax (norm_nonneg _) zero_le_one
    have hζw : IsWeakGradient Z.ζ (gradient Z.ζ) := by
      have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        (μ := (volume : Measure E)) (Ω := ⊤)
          (Z.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      have hd := (hasWeakDifferentialOn_iff_hasWeakFDerivOn isOpen_univ).2 hw
      refine ⟨Z.contDiff.continuous.locallyIntegrable, hζc.locallyIntegrable, ?_⟩
      intro φ hφ hφc v
      simpa only [setIntegral_univ, innerSL_apply_apply] using
        hd.2.2 φ hφ hφc (subset_univ _) v
    have hpaste := (weighted_h1_glue_compact_patch N P hN
      (hNc.isBounded.subset subset_closure) hPc hPN Z.ζ f (gradient Z.ζ) df hζw
      (fun _ _ => (Z.contDiff.continuous.memLp_of_hasCompactSupport
        (μ := volume) Z.hasCompactSupport).mono_measure Measure.restrict_le_self)
      (fun _ _ => (hζc.memLp_of_hasCompactSupport
        (μ := volume) Z.hasCompactSupport.gradient).mono_measure Measure.restrict_le_self)
      Z.hasCompactSupport ⟨hdiff, hf2, hdf2⟩ hagree (fun _ => 1) contDiff_const
      (fun _ => zero_lt_one)).1
    obtain ⟨hin, hout⟩ := trial_potential_eq Tm r ς hς p hp Z χ hχ ε
    refine hpaste.congr_ae (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ N
      · rw [Pi.add_apply, indicator_of_mem hx, Pi.sub_apply, ← add_sub_assoc,
          add_sub_cancel_left, hin x hx]
      · rw [Pi.add_apply, indicator_of_notMem hx, add_zero, hout x hx]
    · by_cases hx : x ∈ neck V r
      · rw [Pi.add_apply, indicator_of_mem hx, Pi.sub_apply, ← add_sub_assoc, add_sub_cancel_left,
          trialGradient, Pi.add_apply, longitudinalField, indicator_of_mem hx,
          patchField, ite_eq_left hx]
      · rw [Pi.add_apply, indicator_of_notMem hx, add_zero, trialGradient, Pi.add_apply,
          longitudinalField, indicator_of_notMem hx, patchField, ite_eq_right hx, zero_add]
  · -- The closed neck part also bounds support accumulating at the neck boundary.
    let S : Set E := {x | g x ≤ (r : ℝ) / 16 ∧ (r : ℝ) / 4 ≤ G x}
    let K := (closure N ∩ S) ∪ (tsupport (gradient Z.ζ) \ N)
    have hS : IsClosed S :=
      (isClosed_le hg continuous_const).inter (isClosed_le continuous_const hG)
    have hZc : IsCompact (tsupport (gradient Z.ζ)) := Z.hasCompactSupport.gradient
    have hK : IsCompact K := (hNc.inter_right hS).union (hZc.diff hN)
    have hgap (x : E) (hx : x ∈ closure N) (hxS : x ∈ S) :
        V.U V.z + 19 * (r : ℝ) / 128 ≤ V.U x := by
      have h := (hU x (hbox x hx)).1
      obtain ⟨hs, hy⟩ := hxS
      linarith only [h, hs, hy]
    let δ := min (19 * (r : ℝ) / 128) Z.δs
    have hδ : 0 < δ := lt_min (by positivity) Z.δs_pos
    refine ⟨max (M * ‖e‖ + B) Bζ, δ, hδ, K, hK, ?_, ?_⟩
    · intro x hx
      change V.U V.z + δ ≤ V.U x
      rcases hx with hx | hx
      · exact (add_le_add_right (show δ ≤ 19 * (r : ℝ) / 128 from min_le_left _ _) _).trans
          (hgap x hx.1 hx.2)
      · have hsupport : Function.support (gradient Z.ζ) ⊆ Function.support (fderiv ℝ Z.ζ) := by
          intro y hy hn
          exact hy (by rw [gradient, hn, map_zero])
        have hsep : V.U V.z + Z.δs ≤ V.U x :=
          Z.tsupport_fderiv_diff_subset ⟨closure_mono hsupport hx.1, hx.2⟩
        exact (add_le_add_right (show δ ≤ Z.δs from min_le_right _ _) _).trans hsep
    · intro ε
      let q := truncatedProfile V r ε
      have hpatch₀ (x : E) (hx : x ∈ N) (hxS : x ∉ S) :
          patchField r ς p Z χ ε x = 0 := by
        change ¬(g x ≤ (r : ℝ) / 16 ∧ (r : ℝ) / 4 ≤ G x) at hxS
        rw [patchField, ite_eq_left hx]
        rcases not_and_or.1 hxS with hs' | hy
        · have hs' := lt_of_not_ge hs'
          have heq : q (s x) = p (s x) := hqp ε x hs'.le
          change ((1 - c x) * deriv p (s x)) • e + (q (s x) - p (s x)) • gradient c x = 0
          rw [hderiv₀ x hs', heq, mul_zero, sub_self, zero_smul, zero_smul, add_zero]
        · have hy := lt_of_not_ge hy
          have hloc : c =ᶠ[𝓝 x] (fun _ => 1) := by
            filter_upwards [(isOpen_lt hG continuous_const).mem_nhds hy] with y hy'
            exact hc₁ y (le_of_lt hy')
          change ((1 - c x) * deriv p (s x)) • e + (q (s x) - p (s x)) • gradient c x = 0
          rw [hc₁ x hy.le, hloc.gradient_eq, gradient_fun_const, sub_self, zero_mul,
            zero_smul, smul_zero, add_zero]
      have hsup : tsupport (patchField r ς p Z χ ε) ⊆ K := by
        apply closure_minimal ?_ hK.isClosed
        intro x hx
        by_cases hxN : x ∈ N
        · exact Or.inl ⟨subset_closure hxN, by_contra (fun h => hx (hpatch₀ x hxN h))⟩
        · right
          refine ⟨subset_tsupport _ ?_, hxN⟩
          change patchField r ς p Z χ ε x ≠ 0 at hx
          rwa [patchField, ite_eq_right hxN] at hx
      refine ⟨hsup, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ N
        · rw [patchField, ite_eq_left hx]
          exact le_max_of_le_left (hpatch ε x hx)
        · rw [patchField, ite_eq_right hx]
          exact le_max_of_le_right (hBζ x)
      · intro x hx
        rcases hsup hx.1 with h | h
        · exact ⟨h.2.1, h.2.2, hgap x h.1 h.2⟩
        · exact (h.2 hx.2).elim

end EyringKramer

end
