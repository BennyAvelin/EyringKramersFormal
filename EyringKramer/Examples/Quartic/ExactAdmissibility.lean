/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactProfile
import EyringKramer.Lib.Sobolev.CompactPatch
import EyringKramer.Passage.DescendingFieldGeometry
import EyringKramer.Passage.NeckScaleChoice
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Admissibility of the exact quartic profile competitor

The exact longitudinal profile defines an admissible weighted Sobolev trial potential
with `trialGradient` as its weak gradient.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Quartic

private theorem exact_correction_support {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r)
    (ε : Ioc (0 : ℝ) 1) :
    let c := fun x => liftedCutoff V χ x *
      (profile ℓ ε (ς * saddleS V x) - p (ς * saddleS V x))
    tsupport c ⊆ neck V r ∧ IsCompact (tsupport c) ∧
      trialPotential r ς p Z χ ℓ ε = Z.ζ + c := by
  classical
  intro c
  have hspec := exact_profile_spec ℓ ε
  rw [hℓ] at hspec
  let E := TauCeti.orthogonalLineEquiv (saddleAxis V) (saddleAxis_spec V).2.1
  let π := fun x : EuclideanSpace ℝ (Fin d) =>
    (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z)
  let j := neckj V r
  let K := (fun q : (ℝ ∙ saddleAxis V)ᗮ × ℝ => V.z + E q) ''
    (tsupport χ ×ˢ Icc (-j) j)
  have hK : IsCompact K := (hχ.2.1.prod isCompact_Icc).image
    (continuous_const.add E.continuous)
  have hπ (x : EuclideanSpace ℝ (Fin d)) : (π x : EuclideanSpace ℝ (Fin d)) =
      saddleY V x :=
    Submodule.coe_orthogonalProjectionOnto_orthogonal_singleton (saddleAxis_spec V).2.1 _
  have hcoord (x : EuclideanSpace ℝ (Fin d)) :
      E.symm (x - V.z) = (π x, saddleS V x) := by
    apply Prod.ext
    · apply Subtype.ext
      exact (TauCeti.orthogonalLineEquiv_symm_fst _ _ _).trans (hπ x).symm
    · exact TauCeti.orthogonalLineEquiv_symm_snd _ _ _
  have hKN : K ⊆ neck V r := by
    rintro x ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    have hc := hcoord (V.z + E (y, s))
    rw [add_sub_cancel_left, E.symm_apply_apply] at hc
    have hS : saddleS V (V.z + E (y, s)) = s := (congrArg Prod.snd hc).symm
    have hY : saddleY V (V.z + E (y, s)) = y := by
      rw [← hπ]
      exact congrArg Subtype.val (congrArg Prod.fst hc).symm
    change saddleLongQuad V _ < 4 * (r : ℝ) ∧ saddleTransQuad V _ < (r : ℝ)
    rw [hS, hY]
    refine ⟨?_, hχ.2.2.1 hy⟩
    have hj2 : j ^ 2 = (r : ℝ) / (8 * saddleLam V) :=
      Real.sq_sqrt (le_of_lt (div_pos r.property.pos
        (mul_pos (by norm_num) (saddleAxis_spec V).1)))
    have hs2 : s ^ 2 ≤ j ^ 2 := sq_le_sq' hs.1 hs.2
    have hg : saddleLongQuad V s ≤ (r : ℝ) / 16 := by
      dsimp only [saddleLongQuad]
      calc
        saddleLam V / 2 * s ^ 2 ≤ saddleLam V / 2 * j ^ 2 :=
          mul_le_mul_of_nonneg_left hs2
            (div_nonneg (saddleAxis_spec V).1.le (by norm_num))
        _ = (r : ℝ) / 16 := by
          rw [hj2]
          field_simp [(saddleAxis_spec V).1.ne']
          ring
    linarith only [hg, r.property.pos]
  have hsupp : Function.support c ⊆ K := by
    intro x hx
    have hχx : χ (π x) ≠ 0 := by
      intro hz
      exact hx (by change χ (π x) * _ = 0; rw [hz, zero_mul])
    have hdiff : profile ℓ ε (ς * saddleS V x) ≠ p (ς * saddleS V x) := by
      intro hz
      exact hx (by change _ * (_ - _) = 0; rw [hz, sub_self, mul_zero])
    have hs : ς * saddleS V x ∈ Ioo (-j) j := by
      constructor
      · by_contra! h
        exact hdiff ((hspec.2.1 _ h).trans
          (hp.2.2.2.1 _ h).symm)
      · by_contra! h
        exact hdiff ((hspec.2.2.1 _ h).trans
          (hp.2.2.2.2.1 _ h).symm)
    have hs' : saddleS V x ∈ Icc (-j) j := by
      rcases hς.1 with h | h
      · rw [h, one_mul] at hs
        exact ⟨hs.1.le, hs.2.le⟩
      · simp only [h, neg_one_mul] at hs
        constructor <;> linarith only [hs.1, hs.2]
    refine ⟨(π x, saddleS V x), ⟨subset_tsupport χ hχx, hs'⟩, ?_⟩
    change V.z + E (π x, saddleS V x) = x
    rw [← hcoord, E.apply_symm_apply, add_sub_cancel]
  have hts : tsupport c ⊆ K := closure_minimal hsupp hK.isClosed
  refine ⟨hts.trans hKN, hK.of_isClosed_subset (isClosed_tsupport c) hts, ?_⟩
  have hin (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ neck V r) :
      trialPotential r ς p Z χ ℓ ε x = p (ς * saddleS V x) + liftedCutoff V χ x *
        (profile ℓ ε (ς * saddleS V x) - p (ς * saddleS V x)) := by
    rw [trialPotential, ite_eq_left hx]
  have hout (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ neck V r) :
      trialPotential r ς p Z χ ℓ ε x = Z.ζ x := by
    rw [trialPotential, ite_eq_right hx]
  funext x
  by_cases hx : x ∈ neck V r
  · rw [hin x hx, Pi.add_apply, Z.eq_profile x hx]
  · have hc : c x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hKN (hts h)))
    rw [hout x hx, Pi.add_apply, hc, add_zero]

/-- The exact profile gives an admissible weighted Sobolev competitor at small scales. -/
theorem exact_trial_potential_admissible {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ p : ℝ → ℝ,
        IsNeckProfile (neckj V r) p → ∀ Z : Separator V Tm r ς p,
          ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
            ∀ (ℓ : Ioo (0 : ℝ) (1 / 2)), (ℓ : ℝ) = neckj V r →
            ∀ ε : Ioc (0 : ℝ) 1,
              tsupport (fun x => trialPotential r ς p Z χ ℓ ε x - Z.ζ x) ⊆ neck V r ∧
                IsCompact (tsupport (fun x => trialPotential r ς p Z χ ℓ ε x - Z.ζ x)) ∧
                IsCapacityAdmissible Tm ε (trialPotential r ς p Z χ ℓ ε)
                  (trialGradient r ς p Z χ ℓ ε) := by
  classical
  obtain ⟨r₁, hr₁, hterminal⟩ := exists_closure_neck_disjoint_terminals Tm
  obtain ⟨R, hR, hslabs, _⟩ := exists_compact_saddle_slabs V
  refine ⟨min r₁ R, lt_min hr₁ hR, ?_⟩
  intro r hr ς hς p hp Z χ hχ ℓ hℓ ε
  have hr₁ := hr.trans (min_le_left r₁ R)
  have hrR := hr.trans (min_le_right r₁ R)
  have hin (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ neck V r) :
      trialPotential r ς p Z χ ℓ ε x = p (ς * saddleS V x) + liftedCutoff V χ x *
        (profile ℓ ε (ς * saddleS V x) - p (ς * saddleS V x)) := by
    rw [trialPotential, ite_eq_left hx]
  have hout (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ neck V r) :
      trialPotential r ς p Z χ ℓ ε x = Z.ζ x := by
    rw [trialPotential, ite_eq_right hx]
  let 𝓔 := EuclideanSpace ℝ (Fin d)
  let S : 𝓔 → ℝ := fun x => ς * saddleS V x
  let P : 𝓔 → ℝ := fun x => p (S x)
  let Q : 𝓔 → ℝ := fun x => profile ℓ ε (S x)
  let C : 𝓔 → ℝ := liftedCutoff V χ
  let c : 𝓔 → ℝ := C * (Q - P)
  let f : 𝓔 → ℝ := P + c
  let u := trialPotential r ς p Z χ ℓ ε
  let g := trialGradient r ς p Z χ ℓ ε
  obtain ⟨hcN, hccompact, hu⟩ := exact_correction_support r ς hς p hp Z χ hχ ℓ hℓ ε
  change tsupport c ⊆ neck V r at hcN
  change IsCompact (tsupport c) at hccompact
  change u = Z.ζ + c at hu
  have hcorr : (fun x => u x - Z.ζ x) = c := by
    funext x
    rw [hu, Pi.add_apply, add_sub_cancel_left]
  change tsupport (fun x => u x - Z.ζ x) ⊆ neck V r ∧
    IsCompact (tsupport (fun x => u x - Z.ζ x)) ∧ IsCapacityAdmissible Tm ε u g
  refine ⟨by simpa only [hcorr] using hcN, by simpa only [hcorr] using hccompact, ?_⟩
  have hs : ContDiff ℝ 1 (saddleS V) :=
    (innerSL ℝ (saddleAxis V)).contDiff.comp (contDiff_id.sub contDiff_const)
  have hS : ContDiff ℝ 1 S := contDiff_const.mul hs
  have hP : ContDiff ℝ 1 P := (hp.1.of_le (by simp)).comp hS
  have hC : ContDiff ℝ 1 C :=
    (hχ.1.of_le (by simp)).comp
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto.contDiff.comp
        (contDiff_id.sub contDiff_const))
  have hQ : LocallyLipschitz Q :=
    (exact_profile_locallyLipschitz ℓ ε).comp hS.locallyLipschitz
  have hcLip : LocallyLipschitz c := by
    change LocallyLipschitz (fun x => C x * (Q x - P x))
    exact (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 * q.2) from
      contDiff_fst.mul contDiff_snd).locallyLipschitz.comp
        (hC.locallyLipschitz.prodMk (hQ.sub hP.locallyLipschitz))
  have hfLip : LocallyLipschitz f := hP.locallyLipschitz.add hcLip
  have hneck : IsOpen (neck V r) := isOpen_neck V r
  have hDb : Bornology.IsBounded (neck V r) := by
    apply (hslabs (-neckL V r) (neckL V r) r hrR).isBounded.subset
    intro x hx
    have hsx : saddleS V x ∈ neckI V r := hx.1
    rw [neckI_eq_Ioo V (saddleAxis_spec V).1] at hsx
    exact ⟨⟨hsx.1.le, hsx.2.le⟩, hx.2.le⟩
  have hNc := hDb.isCompact_closure
  have hν : ς • saddleAxis V ≠ 0 := by
    have he : saddleAxis V ≠ 0 := norm_ne_zero_iff.mp (by rw [(saddleAxis_spec V).2.1]; norm_num)
    rcases hς.1 with h | h <;> simp only [h, one_smul, neg_smul] <;> simpa using he
  have hnull (a : ℝ) : ∀ᵐ x : 𝓔, S x ≠ a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_setOf_inner_eq volume hν (a + ⟪V.z, ς • saddleAxis V⟫))]
      with x hx hxa
    apply hx
    change ⟪x, ς • saddleAxis V⟫ = a + ⟪V.z, ς • saddleAxis V⟫
    change ς * ⟪saddleAxis V, x - V.z⟫ = a at hxa
    simp only [real_inner_smul_right]
    rw [real_inner_comm (saddleAxis V) x, real_inner_comm (saddleAxis V) V.z]
    rw [inner_sub_right] at hxa
    linarith only [hxa]
  have hderiv : ∀ᵐ x : 𝓔, x ∈ neck V r →
      HasFDerivAt f (innerSL ℝ (g x)) x := by
    filter_upwards [hnull (-neckj V r), hnull (neckj V r)] with x hl hr hx
    have hSd : HasGradientAt S (ς • saddleAxis V) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd := ((innerSL ℝ (saddleAxis V)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const V.z)).const_smul ς
      refine hd.congr_fderiv ?_
      ext v
      change ς * ⟪saddleAxis V, v⟫ = ⟪ς • saddleAxis V, v⟫
      rw [real_inner_smul_left]
    have hPd := (((hp.1.differentiable (by simp) (S x)).hasDerivAt).comp_hasGradientAt
      hSd).hasFDerivAt
    have hQd := ((exact_profile_hasDerivAt ℓ ε (S x)
      (by simpa only [hℓ] using hl) (by simpa only [hℓ] using hr)).comp_hasGradientAt
      hSd).hasFDerivAt
    have hCd : HasFDerivAt C (innerSL ℝ (gradient C x)) x :=
      (hC.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.congr_fderiv
        (by ext v; simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply])
    have hd := hPd.add (hCd.mul (hQd.sub hPd))
    apply hd.congr_fderiv
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, g, trialGradient, Pi.add_apply, longitudinalField,
      indicator_of_mem hx, patchField, ite_eq_left hx, inner_add_left]
    dsimp only [P, Q, C, S, Function.comp_def]
    simp only [Pi.sub_apply]
    ring
  have hw := hfLip.locallyLipschitzOn.hasWeakFDerivOn
    (μ := (volume : Measure 𝓔)) (Ω := ⟨neck V r, hneck⟩) hderiv
  have hdiff : HasWeakDifferentialOn f (fun x => innerSL ℝ (g x)) (neck V r) :=
    (hasWeakDifferentialOn_iff_hasWeakFDerivOn hneck).2 hw
  let : IsFiniteMeasure ((volume : Measure 𝓔).restrict (neck V r)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hNc.measure_lt_top⟩
  have hf2 : MemLp f 2 (volume.restrict (neck V r)) := by
    obtain ⟨B, hB⟩ := hNc.bddAbove_image hfLip.continuous.norm.continuousOn
    apply MemLp.of_bound hdiff.1.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hneck.measurableSet] with x hx
    exact hB (mem_image_of_mem _ (subset_closure hx))
  obtain ⟨K, hK, hKneck⟩ := exists_compact_superset hNc
  obtain ⟨L, hL⟩ := hfLip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  have hg2 : MemLp (fun x => innerSL ℝ (g x)) 2 (volume.restrict (neck V r)) := by
    apply MemLp.of_bound hdiff.2.1.aestronglyMeasurable L
    filter_upwards [ae_restrict_of_ae hderiv, ae_restrict_mem hneck.measurableSet]
      with x hd hx
    rw [← (hd hx).fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ
      (mem_interior_iff_mem_nhds.1 (hKneck (subset_closure hx))) hL
  have hZc : Continuous (gradient Z.ζ) := Z.contDiff.continuous_gradient (by simp)
  have hZw : IsWeakGradient Z.ζ (gradient Z.ζ) := by
    have hwZ := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      (μ := (volume : Measure 𝓔)) (Ω := ⊤) (Z.contDiff.of_le (by simp)).contDiffOn
    have hd := (hasWeakDifferentialOn_iff_hasWeakFDerivOn isOpen_univ).2 hwZ
    refine ⟨Z.contDiff.continuous.locallyIntegrable, hZc.locallyIntegrable, ?_⟩
    intro φ hφ hc v
    simpa only [setIntegral_univ, innerSL_apply_apply] using
      hd.2.2 φ hφ hc (subset_univ _) v
  have hagree : EqOn f Z.ζ (neck V r \ tsupport c) := by
    intro x hx
    calc
      f x = u x := (hin x hx.1).symm
      _ = Z.ζ x := by
        rw [hu, Pi.add_apply, image_eq_zero_of_notMem_tsupport hx.2, add_zero]
  have hwDensity : ContDiff ℝ (⊤ : ℕ∞) (gibbsDensity V ε) :=
    (V.isEKPotential.smooth.neg.div_const _).exp
  have hpaste := weighted_h1_glue_compact_patch (neck V r) (tsupport c) hneck hDb
    hccompact hcN Z.ζ f (gradient Z.ζ) g hZw
    (fun _ _ => (Z.contDiff.continuous.memLp_of_hasCompactSupport
      (μ := volume) Z.hasCompactSupport).mono_measure Measure.restrict_le_self)
    (fun _ _ => (hZc.memLp_of_hasCompactSupport
      (μ := volume) Z.hasCompactSupport.gradient).mono_measure Measure.restrict_le_self)
    Z.hasCompactSupport ⟨hdiff, hf2, hg2⟩ hagree (gibbsDensity V ε) hwDensity
    (gibbsDensity_pos V ε)
  have hpatchU : Z.ζ + (neck V r).indicator (f - Z.ζ) = u := by
    funext x
    by_cases hx : x ∈ neck V r
    · rw [Pi.add_apply, indicator_of_mem hx, Pi.sub_apply, ← add_sub_assoc,
        add_sub_cancel_left]
      exact (hin x hx).symm
    · rw [Pi.add_apply, indicator_of_notMem hx, add_zero]
      exact (hout x hx).symm
  have hpatchG : gradient Z.ζ + (neck V r).indicator (g - gradient Z.ζ) = g := by
    funext x
    by_cases hx : x ∈ neck V r
    · rw [Pi.add_apply, indicator_of_mem hx, Pi.sub_apply, ← add_sub_assoc,
        add_sub_cancel_left]
    · simp only [Pi.add_apply, add_zero, g, trialGradient, longitudinalField,
        patchField, indicator_of_notMem hx, ite_eq_right hx, zero_add]
  rw [hpatchU, hpatchG, ← gibbs_eq_withDensity] at hpaste
  refine ⟨⟨hpaste.1, hpaste.2.1, hpaste.2.2.1⟩, ?_, ?_⟩
  · refine ae_of_all _ fun x hx => ?_
    have hxN : x ∉ neck V r := fun h =>
      Set.disjoint_left.mp (hterminal r ⟨r.property.pos, hr₁⟩)
        (subset_closure h) (Or.inl (interior_subset hx))
    exact (hout x hxN).trans
      (Z.eventually_eq_one.self_of_nhdsSet x (interior_subset hx))
  · refine ae_of_all _ fun x hx => ?_
    have hxN : x ∉ neck V r := fun h =>
      Set.disjoint_left.mp (hterminal r ⟨r.property.pos, hr₁⟩)
        (subset_closure h) (Or.inr (interior_subset hx))
    exact (hout x hxN).trans
      (Z.eventually_eq_zero.self_of_nhdsSet x (interior_subset hx))

end EyringKramer.Quartic
