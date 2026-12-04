/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Projection
public import EyringKramer.Passage.NeckScale
import EyringKramer.Geometry.ProjectedWeight
import EyringKramer.Geometry.FiberIntersection
import EyringKramer.Geometry.TubeProjection
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Lib.Geometry.AreaFormula
import EyringKramer.Lib.MeasureTheory.MonotoneConvergence

/-!
# The weighted area comparison on the access tube

The compact hypersurface area formula is applied on an increasing compact covering
inside the open tube. Monotone convergence on their projected images suffices for
the lower bound, since every transverse fiber meets the separating surface.
-/

public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/-- Compact pieces suffice for a lower bound on the weighted area of an image.
No measurability of the tangential Jacobian on the whole surface is needed. -/
private theorem lintegral_image_le_tangential_area {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsC1Hypersurface S)
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW : IsOpen W)
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)))
    (hπ : ContDiffOn ℝ 1 π W)
    (w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in π '' (S ∩ W), w y) ≤
      ∫⁻ x in S ∩ W, w (π x) * ENNReal.ofReal (tangentialJacobian S π x)
        ∂μHE[d - 1] := by
  classical
  let instLocallyCompactSpace : LocallyCompactSpace W := hW.locallyCompactSpace
  let K (n : ℕ) := S ∩ Subtype.val '' compactCovering W n
  have hK (n : ℕ) : IsCompact (K n) :=
    ((isCompact_compactCovering W n).image continuous_subtypeVal).inter_left hS.1
  have hKW (n : ℕ) : K n ⊆ W := by
    rintro x ⟨_, q, _, rfl⟩
    exact q.property
  have hKSW (n : ℕ) : K n ⊆ S ∩ W := fun x hx => ⟨hx.1, hKW n hx⟩
  have hmono : Monotone K := fun _ _ h =>
    inter_subset_inter_right S (image_mono (compactCovering_subset W h))
  have hcover : ⋃ n, K n = S ∩ W := by
    apply Subset.antisymm (iUnion_subset hKSW)
    intro x hx
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx.2⟩ : W)
    exact mem_iUnion.mpr ⟨n, hx.1, ⟨x, hx.2⟩, hn, rfl⟩
  have himage : ⋃ n, π '' K n = π '' (S ∩ W) := by
    rw [← image_iUnion, hcover]
  have hmonoImage : Monotone (fun n => π '' K n) := fun _ _ h => image_mono (hmono h)
  have hm (n : ℕ) : MeasurableSet (π '' K n) :=
    ((hK n).image_of_continuousOn (hπ.continuousOn.mono (hKW n))).measurableSet
  have hlim := lintegral_monotone_limit volume (fun n => (π '' K n).indicator w)
    (fun n => hw.indicator (hm n))
    (fun _ _ h => indicator_le_indicator_of_subset (hmonoImage h) (fun _ => bot_le))
  rw [← himage, ← lintegral_indicator (MeasurableSet.iUnion hm)]
  simp_rw [indicator_iUnion_apply (M := ℝ≥0∞) rfl]
  rw [hlim]
  apply iSup_le
  intro n
  calc
    (∫⁻ y, (π '' K n).indicator w y) ≤ ∫⁻ y, w y * ({x ∈ K n | π x = y}).encard := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ π '' K n
      · rw [indicator_of_mem hy]
        obtain ⟨x, hx, hxy⟩ := hy
        have hcount : 1 ≤ ({x ∈ K n | π x = y}).encard :=
          one_le_encard_iff_nonempty.mpr ⟨x, hx, hxy⟩
        simpa only [ENat.toENNReal_one, mul_one] using
          mul_le_mul_right (ENat.toENNReal_mono hcount) (w y)
      · rw [indicator_of_notMem hy]
        exact bot_le
    _ = ∫⁻ x in K n, w (π x) * ENNReal.ofReal (tangentialJacobian S π x)
          ∂μHE[d - 1] :=
      (lintegral_tangentialJacobian_eq_fiber_multiplicity S hS (K n) (hK n)
        inter_subset_left W hW (hKW n) π hπ w hw).symm
    _ ≤ _ := lintegral_mono_set (hKSW n)

/-- The two inequalities from the area formula on the access tube, including
noncompact separating surfaces and infinite weighted areas. -/
theorem surface_area_ge_projection_integral {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
        ∃ ε₀ > 0,
          ∀ O : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
            IsSaddleFrame V O ς →
            ∀ π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
              IsTubeProjection T O π → ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
                ∀ S : Set (EuclideanSpace ℝ (Fin d)), S ∈ separatingSurfaces Tm.A Tm.B →
                  ENNReal.ofReal (Real.exp (-V.U V.z / ε)) *
                      projectedWeightedArea V C O π ε S (openTube T) ≤
                    surfaceWeightedArea V ε S ∧
                  ENNReal.ofReal (Real.exp (-V.U V.z / ε)) *
                      (∫⁻ y in frameNeckY V O r,
                        ENNReal.ofReal
                          (Real.exp (-transverseEnvelope V C (frameTransverse O y) / ε))) ≤
                    ENNReal.ofReal (Real.exp (-V.U V.z / ε)) *
                      projectedWeightedArea V C O π ε S (openTube T) := by
  classical
  obtain ⟨C, hC, r₁, hr₁, hneck⟩ := neck_weight_dominates_projected_weight Tm
  obtain ⟨r₂, hr₂, haccess⟩ := access_weight_dominates_projected_weight Tm C
  refine ⟨C, hC, min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro r hr ς hς T
  obtain ⟨ε₀, hε₀, haccess⟩ := haccess r (hr.trans (min_le_right _ _)) ς hς T
  refine ⟨ε₀, hε₀, ?_⟩
  intro O hO π hπ ε hε S hS
  obtain ⟨hTube, _, _, hproj⟩ := tube_projection_jacobian_bounds Tm r ς hς T
  have hπsmooth := ((hproj O hO).2 π hπ).1
  have hneck := (hneck r (hr.trans (min_le_left _ _)) ς hς T O hO).2 π hπ ε S hS
  have haccess := haccess O hO π hπ ε hε S hS
  constructor
  · unfold projectedWeightedArea surfaceWeightedArea
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ x in S ∩ openTube T, ENNReal.ofReal (Real.exp (-V.U x / ε))
            ∂μHE[d - 1] := by
        apply setLIntegral_mono' (hS.1.1.measurableSet.inter hTube.measurableSet)
        intro x hx
        have hweight := if hxN : x ∈ neck V r then hneck x ⟨hx.1, hxN⟩
          else haccess x ⟨hx, hxN⟩
        simpa only [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc] using hweight
      _ ≤ _ := lintegral_mono_set inter_subset_left
  · apply mul_le_mul_right
    let w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (Real.exp (-transverseEnvelope V C (frameTransverse O y) / ε))
    have hIso := (saddle_model_integrals V O ς hO).1
    have hw : Measurable w := by
      have hquad := continuous_saddleTransQuad V
      have hcubic : Continuous (saddleTransCubic V) :=
        (MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp
          ((((hquad.add hcubic).add (continuous_const.mul (continuous_norm.pow 4))).comp
            hIso.continuous).neg.div_const (ε : ℝ))).measurable
    have hcovered : frameNeckY V O r ⊆ π '' (S ∩ openTube T) := by
      intro y hy
      have hv : frameTransverse O y ∈ (ℝ ∙ saddleAxis V)ᗮ := by
        change frameTransverse O y ∈
          ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d)))
        rw [← (saddle_model_integrals V O ς hO).2.1]
        exact mem_range_self y
      let v : (ℝ ∙ saddleAxis V)ᗮ := ⟨frameTransverse O y, hv⟩
      have hvY : v ∈ neckY V r := hy
      obtain ⟨t, ht, hSt⟩ :=
        (separating_surface_meets_tube_fiber Tm r ς hς T S hS v hvY).1
      have hcoord : frameTransverseCoords O (frameTransverse O y) = y := by
        ext j
        change (O.symm (O (transverseInsert y))) (transverseIdx j) = y j
        rw [O.symm_apply_apply]
        have hidx : Function.Injective (transverseIdx : Fin (d - 1) → Fin d) :=
          transverseIdx_injective
        have hbasis := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).comp _ hidx
        simpa only [Function.comp_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
          transverseInsert] using hbasis.inner_right_fintype (fun i => y i) j
      have hq : (t, v) ∈ openTubeParameters T := ⟨ht, hvY⟩
      refine ⟨T.Ψ (t, v), ⟨hSt, mem_image_of_mem T.Ψ hq⟩, ?_⟩
      exact (hπ _ hq).trans hcoord
    exact (lintegral_mono_set hcovered).trans
      (lintegral_image_le_tangential_area S hS.1 (openTube T) hTube π hπsmooth w hw)

end EyringKramer

end
