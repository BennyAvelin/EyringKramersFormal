/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
import EyringKramer.Geometry.AreaGaussian
import EyringKramer.Geometry.CommonNeck
import EyringKramer.Lib.Geometry.FlatMeasure
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Geometry.CompactArea
import EyringKramer.Localization.RegularSublevels

/-!
# The separating half level and its weighted area

Constructs the separating half level, splits its neck and exterior areas,
and bounds the weighted area by the transverse Gaussian model.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ} {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ} {p : ℝ → ℝ}

private theorem exists_area_transverse_frame (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hO : IsSaddleFrame V O 1) :
    ∃ e : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ saddleAxis V)ᗮ,
      ∀ x, (e x : EuclideanSpace ℝ (Fin d)) = frameTransverse O x := by
  let idx : Fin (d - 1) ↪ Fin d := ⟨transverseIdx, by
    intro i j hij
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val hij)⟩
  let extension := LinearIsometry.piLpExtendByZero 2 ℝ ℝ idx
  let frame := O.toLinearIsometry.comp extension
  have hframe (x : EuclideanSpace ℝ (Fin (d - 1))) : frame x = frameTransverse O x := by
    change O (extension x) = O (transverseInsert x)
    congr 1
    have hsum : (∑ j, x j • EuclideanSpace.single j 1) = x := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin (d - 1)) ℝ).sum_repr x
    conv_lhs => rw [← hsum]
    simp only [map_sum, map_smul, extension, LinearIsometry.piLpExtendByZero_apply_single]
    rfl
  have hrange : frame.toLinearMap.range = (ℝ ∙ saddleAxis V)ᗮ := by
    apply SetLike.coe_injective
    change range (frame : _ → _) = ((ℝ ∙ saddleAxis V)ᗮ : Set _)
    rw [show (frame : _ → _) = frameTransverse O from funext hframe]
    exact (saddle_model_integrals V O 1 hO).2.1
  let equiv := frame.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hrange)
  refine ⟨equiv, fun x => ?_⟩
  change frame x = frameTransverse O x
  exact hframe x

private theorem separator_half_level_is_hypersurface (Z : Separator V Tm r ς p) :
    IsC1Hypersurface (separatorHalfLevel Z) :=
  (Localization.regular_sublevel_component_domain Z.ζ Z.contDiff (1 / 2)
    Z.fderiv_ne_zero_of_halfLevel).2.1

private theorem separator_half_level_separates (Z : Separator V Tm r ς p) :
    separatorHalfLevel Z ∈ separatingSurfaces Tm.A Tm.B := by
  have hA (x) (hx : x ∈ Tm.A) : Z.ζ x = 1 :=
    Z.eventually_eq_one.self_of_nhdsSet x hx
  have hB (x) (hx : x ∈ Tm.B) : Z.ζ x = 0 :=
    Z.eventually_eq_zero.self_of_nhdsSet x hx
  refine ⟨separator_half_level_is_hypersurface Z, disjoint_left.mpr ?_, ?_⟩
  · intro x hx hterminal
    change Z.ζ x = 1 / 2 at hx
    rcases hterminal with ha | hb
    · linarith only [hx, hA x ha]
    · linarith only [hx, hB x hb]
  · intro γ hγ hγA hγB
    obtain ⟨n, t, ht0, htn, hmono, hpieces⟩ := hγ
    by_contra hnone
    have hnodes : ∀ i, (1 / 2 : ℝ) < Z.ζ (γ (t i)) := by
      intro i
      induction i using Fin.induction with
      | zero => rw [ht0, hA _ hγA]; norm_num
      | succ i hi =>
        by_contra! hle
        have hcont : ContinuousOn (fun s => Z.ζ (γ s))
            (Icc (t i.castSucc) (t i.succ)) :=
          Z.contDiff.continuous.comp_continuousOn (hpieces i).continuousOn
        obtain ⟨s, hs, hhalf⟩ := intermediate_value_Icc'
          (hmono.monotone i.castSucc_lt_succ.le)
          hcont ⟨hle, hi.le⟩
        apply hnone
        refine ⟨s, ⟨?_, ?_⟩, hhalf⟩
        · rw [← ht0]
          exact (hmono.monotone (Fin.zero_le _)).trans hs.1
        · rw [← htn]
          exact hs.2.trans (hmono.monotone (Fin.le_last _))
    have hlast := hnodes (Fin.last n)
    rw [htn, hB _ hγB] at hlast
    linarith only [hlast]

private theorem separator_half_level_neck (hr : IsNeckScale V r)
    (hς : IsWellAOrientation V ς) (hp : IsNeckProfile (neckj V r) p)
    (Z : Separator V Tm r ς p) :
    separatorHalfLevel Z ∩ neck V r =
      (fun y : (ℝ ∙ saddleAxis V)ᗮ => V.z + (y : EuclideanSpace ℝ (Fin d))) ''
        neckY V r := by
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr
    (div_pos hr.pos (mul_pos (by norm_num) (saddleAxis_spec V).1))
  have hzero : (0 : ℝ) ∈ Icc (-neckj V r) (neckj V r) := ⟨by linarith, hj.le⟩
  have hςne : ς ≠ 0 := by rcases hς.1 with h | h <;> rw [h] <;> norm_num
  ext x
  constructor
  · rintro ⟨hhalf, hx⟩
    have hps : p (ς * saddleS V x) = 1 / 2 := (Z.eq_profile x hx).symm.trans hhalf
    have hs : ς * saddleS V x ∈ Icc (-neckj V r) (neckj V r) := by
      constructor
      · by_contra! h
        have heq := hp.2.2.2.1 _ h.le
        linarith only [heq, hps]
      · by_contra! h
        have heq := hp.2.2.2.2.1 _ h.le
        linarith only [heq, hps]
    have hs0 : saddleS V x = 0 := (mul_eq_zero.mp
      (hp.2.2.2.2.2.1.injOn hs hzero (hps.trans hp.2.2.2.2.2.2.1.symm))).resolve_left hςne
    let y : (ℝ ∙ saddleAxis V)ᗮ :=
      ⟨saddleY V x, saddleY_mem_orthogonal V (saddleAxis_spec V).2.1 x⟩
    refine ⟨y, hx.2, ?_⟩
    have heq := eq_add_saddleS_smul_add_saddleY V x
    simpa only [hs0, zero_smul, add_zero] using heq.symm
  · rintro ⟨y, hy, rfl⟩
    have hs : saddleS V (V.z + y) = 0 := by
      rw [saddleS, add_sub_cancel_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    have hY : saddleY V (V.z + y) = y := by
      rw [saddleY, hs, add_sub_cancel_left, zero_smul, sub_zero]
    have hx : V.z + (y : EuclideanSpace ℝ (Fin d)) ∈ neck V r := by
      refine ⟨?_, ?_⟩
      · simpa only [hs, saddleLongQuad, zero_pow (by decide : 2 ≠ 0), mul_zero]
          using mul_pos (by norm_num : (0 : ℝ) < 4) hr.pos
      · rw [hY]
        exact hy
    refine ⟨?_, hx⟩
    change Z.ζ _ = 1 / 2
    rw [Z.eq_profile _ hx, hs, mul_zero, hp.2.2.2.2.2.2.1]

private theorem separator_half_level_remainder (Z : Separator V Tm r ς p) :
    IsCompact (separatorHalfLevel Z \ neck V r) ∧
      ∀ x ∈ separatorHalfLevel Z \ neck V r, V.U V.z + Z.δs ≤ V.U x := by
  refine ⟨Z.isCompact_halfLevel.diff (isOpen_neck V r), ?_⟩
  intro x hx
  apply Z.tsupport_fderiv_diff_subset
  exact ⟨subset_tsupport _ (Z.fderiv_ne_zero_of_halfLevel x hx.1), hx.2⟩

private theorem separator_half_level_area_split (hr : IsNeckScale V r)
    (hς : IsWellAOrientation V ς) (hp : IsNeckProfile (neckj V r) p)
    (Z : Separator V Tm r ς p)
    (e : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ saddleAxis V)ᗮ)
    (ε : Ioc (0 : ℝ) 1)
    (hi : IntegrableOn
      (fun y : (ℝ ∙ saddleAxis V)ᗮ => Real.exp (-V.U (V.z + y) / ε)) (neckY V r)) :
    surfaceWeightedArea V ε (separatorHalfLevel Z) ≤
      ENNReal.ofReal ((∫ y in neckY V r,
        Real.exp (-V.U (V.z + (y : EuclideanSpace ℝ (Fin d))) / ε)) +
        (μHE[d - 1] (separatorHalfLevel Z \ neck V r)).toReal *
          Real.exp (-(V.U V.z + Z.δs) / ε)) := by
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  let f : Y → EuclideanSpace ℝ (Fin d) := fun y => V.z + y
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (-V.U x / ε))
  let ι := (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) V.z).toAffineIsometry.comp
    (Y.subtypeₗᵢ.comp e.toLinearIsometry).toAffineIsometry
  have hf : Isometry f := (isometry_add_left V.z).comp Y.subtypeₗᵢ.isometry
  have hrange : range ι = range f := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, rfl⟩
  have hmap : Measure.map f volume = (μHE[d - 1]).restrict (range f) := by
    rw [← e.measurePreserving.map_eq, Measure.map_map hf.continuous.measurable
      e.continuous.measurable]
    change Measure.map ι volume = _
    exact (hausdorffMeasure_affine_isometry_image ι univ MeasurableSet.univ).2.symm.trans
      (by rw [hrange])
  have htransport : (∫⁻ y in neckY V r, w (f y)) =
      ∫⁻ x in f '' neckY V r, w x ∂μHE[d - 1] := by
    have hpres : MeasurePreserving f volume ((μHE[d - 1]).restrict (range f)) :=
      ⟨hf.continuous.measurable, hmap⟩
    rw [hpres.setLIntegral_comp_emb hf.isClosedEmbedding.measurableEmbedding]
    rw [Measure.restrict_restrict_of_subset (image_subset_range _ _)]
  have hneck : (∫⁻ x in separatorHalfLevel Z ∩ neck V r, w x ∂μHE[d - 1]) =
      ENNReal.ofReal (∫ y in neckY V r, Real.exp (-V.U (V.z + y) / ε)) := by
    rw [separator_half_level_neck hr hς hp Z, ← htransport]
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  obtain ⟨hcompact, hhigh⟩ := separator_half_level_remainder Z
  have hfinite := hausdorffMeasure_compact_piece_lt_top (separatorHalfLevel Z)
    (separator_half_level_is_hypersurface Z) _ hcompact sdiff_subset
  have hout : (∫⁻ x in separatorHalfLevel Z \ neck V r, w x ∂μHE[d - 1]) ≤
      ENNReal.ofReal ((μHE[d - 1] (separatorHalfLevel Z \ neck V r)).toReal *
        Real.exp (-(V.U V.z + Z.δs) / ε)) := by
    calc
      _ ≤ ∫⁻ _ in separatorHalfLevel Z \ neck V r,
          ENNReal.ofReal (Real.exp (-(V.U V.z + Z.δs) / ε)) ∂μHE[d - 1] := by
        apply setLIntegral_mono' hcompact.measurableSet
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg (hhigh x hx)) ε.property.1.le
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul
          ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite.ne, mul_comm]
  have hopen := (isOpen_neck V r).measurableSet
  rw [surfaceWeightedArea, ← lintegral_inter_add_sdiff w (separatorHalfLevel Z) hopen, hneck]
  rw [ENNReal.ofReal_add (integral_nonneg fun _ => (Real.exp_pos _).le)
    (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
  exact add_le_add le_rfl hout

private theorem exp_gap_eventually_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (q : ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Real.exp (-δ / ε) ≤ c * ε ^ q * ε / 2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q + 1) δ hδ).comp
    tendsto_inv_nhdsGT_zero
  obtain ⟨ε₀, hε₀, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.eventually (gt_mem_nhds (half_pos hc)))
  refine ⟨ε₀, hε₀, fun ε hε hsmall => ?_⟩
  have hb := hbound ⟨hε, hsmall⟩
  change (ε⁻¹) ^ (q + 1) * Real.exp (-δ * ε⁻¹) < c / 2 at hb
  rw [Real.inv_rpow hε.le] at hb
  have hp : 0 < ε ^ (q + 1) := Real.rpow_pos_of_pos hε _
  have hb' := mul_le_mul_of_nonneg_left hb.le hp.le
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hb'
  calc
    Real.exp (-δ / ε) = Real.exp (-δ * ε⁻¹) := by rw [div_eq_mul_inv]
    _ ≤ ε ^ (q + 1) * (c / 2) := hb'
    _ = c * ε ^ q * ε / 2 := by rw [Real.rpow_add hε, Real.rpow_one]; ring

/-- The regular half level `separatorHalfLevel Z` is a separating competitor.
Its neck disk has the transverse Gibbs mass, and its compact exterior has an
exponentially smaller area. -/
theorem separator_half_level_area_upper {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ p : ℝ → ℝ,
        IsNeckProfile (neckj V r) p → ∀ Z : Separator V Tm r ς p,
          separatorHalfLevel Z ∈ separatingSurfaces Tm.A Tm.B ∧
          separatorHalfLevel Z ∩ neck V r =
            (fun y : (ℝ ∙ saddleAxis V)ᗮ => V.z + (y : EuclideanSpace ℝ (Fin d))) ''
              neckY V r ∧
          IsCompact (separatorHalfLevel Z \ neck V r) ∧
          (∀ x ∈ separatorHalfLevel Z \ neck V r, V.U V.z + Z.δs ≤ V.U x) ∧
          ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            minCut Tm ε ≤ surfaceWeightedArea V ε (separatorHalfLevel Z) ∧
            surfaceWeightedArea V ε (separatorHalfLevel Z) ≤
              ENNReal.ofReal ((∫ y in neckY V r,
                Real.exp (-V.U (V.z + (y : EuclideanSpace ℝ (Fin d))) / ε)) +
                K * Real.exp (-(V.U V.z + Z.δs) / ε)) ∧
            ENNReal.ofReal ((∫ y in neckY V r,
                Real.exp (-V.U (V.z + (y : EuclideanSpace ℝ (Fin d))) / ε)) +
                K * Real.exp (-(V.U V.z + Z.δs) / ε)) ≤
              ENNReal.ofReal ((Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 + K * ε)) := by
  obtain ⟨Cₙ, hCₙ, rₙ, hrₙ, hcommon⟩ := exists_common_geometry_neck Tm
  obtain ⟨O, hO⟩ := (saddle_taylor V).1
  obtain ⟨e, he⟩ := exists_area_transverse_frame V O hO
  obtain ⟨r₀, hr₀, hslice⟩ := saddle_slice_gaussian_upper V O hO e he hCₙ hrₙ
    (fun ρ hρ => (hcommon ρ hρ).2.2.2.2.1)
  refine ⟨r₀, hr₀, fun r hr ς hς p hp Z => ?_⟩
  have hsep := separator_half_level_separates Z
  obtain ⟨hcompact, hhigh⟩ := separator_half_level_remainder Z
  refine ⟨hsep, separator_half_level_neck r.property hς hp Z, hcompact, hhigh, ?_⟩
  obtain ⟨C, c, ε₁, hC, hc, hε₁, hbound⟩ := hslice r hr
  let M := (μHE[d - 1] (separatorHalfLevel Z \ neck V r)).toReal
  let K := max M (2 * C)
  have hK : 0 ≤ K := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  obtain ⟨ε₀, hε₀, htail⟩ := exp_gap_eventually_le Z.δs_pos hc
    (((d - 1 : ℕ) : ℝ) / 2)
  refine ⟨K, min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hεsmall => ?_⟩
  obtain ⟨hi, hsliceupper, hZlower⟩ := hbound ε (hεsmall.trans (min_le_right _ _))
  have hε := ε.property.1
  have hZpos : 0 < saddleZ V ε :=
    (mul_pos hc (Real.rpow_pos_of_pos hε _)).trans_le hZlower
  have htail' : Real.exp (-Z.δs / ε) ≤ saddleZ V ε * ε / 2 :=
    (htail ε hε (hεsmall.trans (min_le_left _ _))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hZlower hε.le) (by norm_num))
  have hexp : Real.exp (-(V.U V.z + Z.δs) / ε) =
      Real.exp (-V.U V.z / ε) * Real.exp (-Z.δs / ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨?_, ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [minCut_eq_iInf_surfaceWeightedArea]
    exact iInf₂_le_of_le (separatorHalfLevel Z) hsep le_rfl
  · exact (separator_half_level_area_split r.property hς hp Z e ε hi).trans
      (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_left M (2 * C)) (Real.exp_pos _).le)))
  · calc
      _ ≤ (Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 + C * ε) +
          K * Real.exp (-(V.U V.z + Z.δs) / ε) := add_le_add hsliceupper le_rfl
      _ ≤ (Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 + C * ε) +
          K * (Real.exp (-V.U V.z / ε) * (saddleZ V ε * ε / 2)) := by
        rw [hexp]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail' (Real.exp_pos _).le) hK)
      _ = (Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 + (C + K / 2) * ε) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos (Real.exp_pos _) hZpos).le
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_right _ hε.le
        have hCK := le_max_right M (2 * C)
        linarith only [hCK]

end EyringKramer

end
