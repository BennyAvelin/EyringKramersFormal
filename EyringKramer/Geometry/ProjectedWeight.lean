/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Projection
public import EyringKramer.Passage.NeckScale
import EyringKramer.Geometry.CommonNeck
import EyringKramer.Geometry.Envelopes
import EyringKramer.Geometry.TubeProjection
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor

/-!
# The projected weight on the neck and access tube

Compares the Gibbs weight with the projected transverse envelope weight
on the neck and on the two access portions of the tube.
-/

public section

open Matrix Set
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem frameTransverse_frameTransverseCoords_of_mem_range {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ range (frameTransverse O)) :
    frameTransverse O (frameTransverseCoords O v) = v := by
  obtain ⟨y, rfl⟩ := hv
  congr 1
  ext j
  change (O.symm (O (transverseInsert y))) (transverseIdx j) = y j
  rw [O.symm_apply_apply]
  have hidx : Function.Injective (transverseIdx : Fin (d - 1) → Fin d) :=
    transverseIdx_injective
  have hbasis := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).comp _ hidx
  simpa only [Function.comp_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    transverseInsert] using hbasis.inner_right_fintype (fun i => y i) j

/-- On every sufficiently small neck the transverse envelope is nonnegative, and the
Gibbs weight dominates the transverse weight times the tangential projection Jacobian. -/
theorem neck_weight_dominates_projected_weight {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
        ∀ O : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
          IsSaddleFrame V O ς →
          (∀ y ∈ frameNeckY V O r, 0 ≤ transverseEnvelope V C (frameTransverse O y)) ∧
          ∀ π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
            IsTubeProjection T O π → ∀ ε : Ioc (0 : ℝ) 1,
              ∀ S : Set (EuclideanSpace ℝ (Fin d)), S ∈ separatingSurfaces Tm.A Tm.B →
                ∀ x ∈ S ∩ neck V r,
                  ENNReal.ofReal (Real.exp (-V.U V.z / ε) *
                    Real.exp (-transverseEnvelope V C (frameTransverse O (π x)) / ε) *
                    tangentialJacobian S π x) ≤ ENNReal.ofReal (Real.exp (-V.U x / ε)) := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hcommon⟩ := exists_common_geometry_neck Tm
  obtain ⟨C₂, _, r₂, hr₂, hcut⟩ := potential_le_transverse_envelope V
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C, hC, min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro r hr ς hς T O hO
  have hr₁' : (r : ℝ) ∈ Ioc 0 r₁ := ⟨r.property.pos, hr.trans (min_le_left _ _)⟩
  have hr₂' : (r : ℝ) ∈ Ioc 0 r₂ := ⟨r.property.pos, hr.trans (min_le_right _ _)⟩
  obtain ⟨_, _, _, _, hcubic, _⟩ := hcommon r hr₁'
  have hrange := (saddle_model_integrals V O ς hO).2.1
  constructor
  · intro y hy
    let v := frameTransverse O y
    have hv : v ∈ (ℝ ∙ saddleAxis V)ᗮ := by
      change v ∈ ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d)))
      rw [← hrange]
      exact ⟨y, rfl⟩
    have hbound := hcubic ⟨v, hv⟩ (subset_closure (show ⟨v, hv⟩ ∈ neckY V r from hy))
    change |saddleTransCubic V v| + C₁ * ‖v‖ ^ 4 ≤ saddleTransQuad V v / 4 at hbound
    have hquart₁ := mul_nonneg hC₁.le (pow_nonneg (norm_nonneg v) 4)
    have hquart := mul_nonneg hC.le (pow_nonneg (norm_nonneg v) 4)
    change 0 ≤ saddleTransQuad V v + saddleTransCubic V v + C * ‖v‖ ^ 4
    linarith only [hbound, hquart₁, hquart, abs_nonneg (saddleTransCubic V v),
      neg_abs_le (saddleTransCubic V v)]
  · intro π hπ ε S hS x hx
    obtain ⟨hlam, he, _⟩ := (saddle_precision_posDef V).1
    let q : ℝ × (ℝ ∙ saddleAxis V)ᗮ :=
      (ς * saddleS V x, ⟨saddleY V x, saddleY_mem_orthogonal V he x⟩)
    have ht : q.1 ∈ neckI V r := by
      change saddleLongQuad V (ς * saddleS V x) < 4 * (r : ℝ)
      rcases hO.1 with h | h
      · simpa only [h, one_mul] using hx.2.1
      · simpa only [h, neg_one_mul, saddleLongQuad, neg_sq] using hx.2.1
    have hy : q.2 ∈ neckY V r := hx.2.2
    have ht' := ht
    rw [neckI_eq_Ioo V hlam r] at ht'
    have hq : q ∈ openTubeParameters T :=
      ⟨⟨T.tMinus_lt.trans ht'.1, ht'.2.trans T.lt_tPlus⟩, hy⟩
    have hςsq : ς * ς = 1 := by
      rcases hO.1 with h | h <;> simp only [h, neg_mul_neg, one_mul]
    have hqx : T.Ψ q = x := by
      rw [T.eq_saddleChart q ⟨subset_closure ht, subset_closure hy⟩]
      change V.z + ((ς * saddleS V x) * ς) • saddleAxis V + saddleY V x = x
      rw [mul_right_comm ς, hςsq, one_mul]
      exact (eq_add_saddleS_smul_add_saddleY V x).symm
    have hxTube : x ∈ openTube T := ⟨q, hq, hqx⟩
    obtain ⟨_, _, _, hjac⟩ := tube_projection_jacobian_bounds Tm r ς hς T
    have hJ := (((hjac O hO).2 π hπ).2 S hS x ⟨hx.1, hxTube⟩).1 hx.2
    have hπx : frameTransverse O (π x) = saddleY V x := by
      have hproj := hπ q hq
      rw [hqx] at hproj
      change π x = frameTransverseCoords O (saddleY V x) at hproj
      rw [hproj, frameTransverse_frameTransverseCoords_of_mem_range O]
      rw [hrange]
      exact q.2.property
    have hU : V.U x ≤ V.U V.z + transverseEnvelope V C (saddleY V x) := by
      refine (hcut r hr₂' x hx.2).trans ?_
      unfold transverseEnvelope
      exact add_le_add le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg (norm_nonneg _) 4)))
    rw [hπx]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-V.U V.z / ε) *
          Real.exp (-transverseEnvelope V C (saddleY V x) / ε) :=
        mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hJ
      _ = Real.exp (-(V.U V.z + transverseEnvelope V C (saddleY V x)) / ε) := by
        rw [← Real.exp_add, ← add_div, neg_add]
      _ ≤ Real.exp (-V.U x / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hU) ε.property.1.le)

private theorem exists_transverseEnvelope_nonneg_on_neckY {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) (C : ℝ) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ y ∈ neckY V r,
      0 ≤ transverseEnvelope V C (y : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨K, hK, R, hR, hcommon⟩ := exists_common_geometry_neck Tm
  obtain ⟨_, _, _, _, hbound, _⟩ := hcommon R ⟨hR, le_rfl⟩
  -- Dilation makes the quartic coefficient in the common-neck bound as large as needed.
  let k := Real.sqrt (max 1 (|C| / K))
  have hk : 0 < k := Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_left _ _))
  have hk_sq : k ^ 2 = max 1 (|C| / K) :=
    Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))
  have hC : |C| ≤ K * k ^ 2 := by
    rw [hk_sq, mul_comm K]
    exact (div_le_iff₀ hK).mp (le_max_right _ _)
  have hk_one : 1 ≤ k ^ 2 := hk_sq ▸ le_max_left _ _
  refine ⟨R / k ^ 2, div_pos hR (sq_pos_of_pos hk), ?_⟩
  intro r hr y hy
  change saddleTransQuad V y < r at hy
  have hrR : k ^ 2 * r ≤ R := by
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hk)).mp hr.2
  have hyR : y ∈ neckY V R := by
    change saddleTransQuad V y < R
    exact hy.trans_le ((le_mul_of_one_le_left hr.1.le hk_one).trans hrR)
  have hkyR : k • y ∈ neckY V R := by
    change saddleTransQuad V (k • (y : EuclideanSpace ℝ (Fin d))) < R
    rw [saddleTransQuad_smul]
    exact (mul_lt_mul_of_pos_left hy (sq_pos_of_pos hk)).trans_le hrR
  have hcub := hbound y (subset_closure hyR)
  have hquart_scaled :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound _ (subset_closure hkyR))
  change K * ‖k • (y : EuclideanSpace ℝ (Fin d))‖ ^ 4 ≤
    saddleTransQuad V (k • (y : EuclideanSpace ℝ (Fin d))) / 4 at hquart_scaled
  rw [saddleTransQuad_smul, norm_smul, Real.norm_of_nonneg hk.le] at hquart_scaled
  have hquart_abs : |C| * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 4 ≤ saddleTransQuad V y / 4 := by
    refine (mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg _) 4)).trans ?_
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    convert hquart_scaled using 1 <;> ring
  have hcub_neg : -saddleTransCubic V y ≤ saddleTransQuad V y / 4 := by
    refine (neg_le_abs _).trans ((le_add_of_nonneg_right ?_).trans hcub)
    exact mul_nonneg hK.le (pow_nonneg (norm_nonneg _) 4)
  have hquart_neg : -C * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 4 ≤ saddleTransQuad V y / 4 :=
    (mul_le_mul_of_nonneg_right (neg_le_abs C) (pow_nonneg (norm_nonneg _) 4)).trans hquart_abs
  have hquad_nonneg : 0 ≤ saddleTransQuad V y / 4 :=
    (mul_nonneg (abs_nonneg C) (pow_nonneg (norm_nonneg _) 4)).trans hquart_abs
  unfold transverseEnvelope
  linarith only [hcub_neg, hquart_neg, hquad_nonneg]

/-- On the access portions the potential gap absorbs the uniform projection Jacobian
bound for sufficiently small noise. -/
theorem access_weight_dominates_projected_weight {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) (C : ℝ) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
        ∃ ε₀ > 0,
          ∀ O : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
            IsSaddleFrame V O ς →
            ∀ π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
              IsTubeProjection T O π → ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
                ∀ S : Set (EuclideanSpace ℝ (Fin d)), S ∈ separatingSurfaces Tm.A Tm.B →
                  ∀ x ∈ (S ∩ openTube T) \ neck V r,
                    ENNReal.ofReal (Real.exp (-V.U V.z / ε) *
                      Real.exp (-transverseEnvelope V C (frameTransverse O (π x)) / ε) *
                      tangentialJacobian S π x) ≤ ENNReal.ofReal (Real.exp (-V.U x / ε)) := by
  obtain ⟨r₀, hr₀, hEnvelope⟩ := exists_transverseEnvelope_nonneg_on_neckY Tm C
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr ς hς T
  obtain ⟨_, C₀, hC₀, hproj⟩ := tube_projection_jacobian_bounds Tm r ς hς T
  refine ⟨T.δa / C₀, div_pos T.δa_pos hC₀, ?_⟩
  intro O hO π hπ ε hε S hS x hx
  obtain ⟨q, hq, hqx⟩ := hx.1.2
  have hπx : frameTransverse O (π x) = (q.2 : EuclideanSpace ℝ (Fin d)) := by
    rw [← hqx, hπ q hq, frameTransverse_frameTransverseCoords_of_mem_range O]
    rw [(saddle_model_integrals V O ς hO).2.1]
    exact q.2.property
  have hF := hEnvelope r ⟨r.property.pos, hr⟩ q.2 hq.2
  obtain ⟨hlam, he, _⟩ := (saddle_precision_posDef V).1
  have ht : q.1 ∉ Ioo (-neckL V r) (neckL V r) := by
    intro ht
    rw [← neckI_eq_Ioo V hlam] at ht
    have hchart : x = saddleChart V ς q :=
      hqx.symm.trans (T.eq_saddleChart q ⟨subset_closure ht, subset_closure hq.2⟩)
    have hee : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hy : ⟪saddleAxis V, (q.2 : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.2.property
    have hs : saddleS V x = q.1 * ς := by
      rw [hchart, saddleS, saddleChart, add_assoc, add_sub_cancel_left, inner_add_right,
        inner_smul_right, hee, hy, mul_one, add_zero]
    have hY : saddleY V x = (q.2 : EuclideanSpace ℝ (Fin d)) := by
      rw [saddleY, hs, hchart, saddleChart, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    apply hx.2
    change saddleLongQuad V (saddleS V x) < 4 * (r : ℝ) ∧ saddleTransQuad V (saddleY V x) < r
    rw [hs, hY]
    refine ⟨?_, hq.2⟩
    change saddleLongQuad V q.1 < 4 * (r : ℝ) at ht
    rcases hς.1 with h | h
    · simpa only [h, mul_one] using ht
    · simpa only [h, mul_neg_one, saddleLongQuad, neg_sq] using ht
  have hU : V.U x ≤ V.U V.z - T.δa := by
    rw [← hqx]
    exact T.access q.1 (Ioo_subset_Icc_self hq.1) ht q.2 (subset_closure hq.2)
  have hJ := (((hproj O hO).2 π hπ).2 S hS x hx.1).2 hx.2
  have hεpos := ε.property.1
  have hCexp : C₀ ≤ Real.exp (T.δa / ε) := by
    have hCdiv : C₀ ≤ T.δa / (ε : ℝ) := by
      apply (le_div_iff₀ hεpos).mpr
      rw [mul_comm]
      exact (le_div_iff₀ hC₀).mp hε
    exact hCdiv.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [hπx]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-V.U V.z / ε) * Real.exp (T.δa / ε) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hE : Real.exp (-transverseEnvelope V C (q.2 : EuclideanSpace ℝ (Fin d)) / ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hF) hεpos.le)
      exact (mul_le_of_le_one_left (LinearMap.normDet_nonneg _) hE).trans (hJ.trans hCexp)
    _ = Real.exp ((-V.U V.z + T.δa) / ε) := by rw [← Real.exp_add, ← add_div]
    _ ≤ Real.exp (-V.U x / ε) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hεpos.le
      linarith only [hU]

end EyringKramer

end
