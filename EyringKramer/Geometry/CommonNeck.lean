/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
import EyringKramer.Geometry.Envelopes
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Passage.SaddlePassage
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# A common neck for the passage and the geometric envelopes

Chooses one neck scale for the passage, both potential envelopes, and their
boundary estimates for cubic and quartic terms.
-/

public section

open Matrix Set
open scoped RealInnerProductSpace

namespace EyringKramer

/-- Every sufficiently small neck satisfies the passage and both cubic envelope bounds,
with the pure cubic and quartic terms controlled up to the boundary. -/
theorem exists_common_geometry_neck {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      IsNeckScale V r ∧ Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B) ∧
      (∀ x ∈ neck V r, V.U V.z + longitudinalEnvelope V C (saddleS V x) ≤ V.U x ∧
        V.U x ≤ V.U V.z + transverseEnvelope V C (saddleY V x)) ∧
      (∀ s ∈ closure (neckI V r),
        |saddleLongCubic V s| + C * s ^ 4 ≤ saddleLongQuad V s / 4) ∧
      (∀ y ∈ closure (neckY V r),
        |saddleTransCubic V (y : EuclideanSpace ℝ (Fin d))| +
          C * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 4 ≤ saddleTransQuad V y / 4) ∧
      (∃ ς, IsWellAOrientation V ς ∧ Nonempty (AccessTube V Tm r ς) ∧
        ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p → Nonempty (Separator V Tm r ς p)) := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hlower⟩ := potential_ge_longitudinal_envelope V
  obtain ⟨C₂, _, r₂, hr₂, hupper⟩ := potential_le_transverse_envelope V
  obtain ⟨rp, hrp, hpass⟩ := exists_saddle_passage Tm
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  obtain ⟨hLam, he, hPD⟩ := (saddle_precision_posDef V).1
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let S := saddleAbsHessian V
  let Q := (Matrix.toBilin b S).toContinuousBilinearMap
  have hQ (y : EuclideanSpace ℝ (Fin d)) : Q y y = y.ofLp ⬝ᵥ S *ᵥ y.ofLp := by
    dsimp only [Q]
    rw [LinearMap.toContinuousBilinearMap_apply,
      LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b,
      LinearMap.BilinForm.toMatrix_toBilin]
    rfl
  obtain ⟨c, hc, hcoerc⟩ :=
    (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
      (b := fun _ => Q) continuousOn_const (fun _ _ y hy => by
        rw [hQ, ← star_trivial y.ofLp]
        exact hPD.dotProduct_mulVec_pos (fun h => hy ((WithLp.ofLp_eq_zero 2).mp h)))
  -- The rank-one correction to the saddle Hessian vanishes on the transverse space.
  let a := min (saddleLam V / 2) (c / 2)
  have ha : 0 < a := lt_min (half_pos hLam) (half_pos hc)
  have hg (s : ℝ) : a * |s| ^ 2 ≤ saddleLongQuad V s := by
    rw [sq_abs, saddleLongQuad]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hG (y : (ℝ ∙ saddleAxis V)ᗮ) :
      a * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ saddleTransQuad V y := by
    have horth : (saddleAxis V).ofLp ⬝ᵥ (y : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by
      rw [dotProduct_comm, ← star_trivial (saddleAxis V).ofLp,
        ← EuclideanSpace.inner_eq_star_dotProduct]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    have hy := hcoerc () (mem_singleton ()) (y : EuclideanSpace ℝ (Fin d))
    rw [hQ] at hy
    dsimp only [S] at hy
    rw [saddleAbsHessian, add_mulVec, smul_mulVec, vecMulVec_mulVec, horth,
      MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hy
    calc
      _ ≤ c / 2 * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ _ := by
        rw [saddleTransQuad]
        linarith only [hy]
  let P := (6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z
  have hP (y : EuclideanSpace ℝ (Fin d)) : |saddleTransCubic V y| ≤ ‖P‖ * ‖y‖ ^ 3 := by
    have heval : saddleTransCubic V y = P (fun _ => y) := by
      rw [saddleTransCubic, eval_jet]
      norm_num [P, Nat.factorial, div_eq_inv_mul]
    rw [heval]
    simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using P.le_opNorm (fun _ => y)
  -- A single scalar restriction absorbs the higher-order terms in both directions.
  let δ := min 1 (a / (4 * (‖P‖ + C)))
  have hPC : 0 < ‖P‖ + C := add_pos_of_nonneg_of_pos (norm_nonneg _) hC
  have hδ : 0 < δ := lt_min one_pos (div_pos ha (mul_pos (by norm_num) hPC))
  have habsorb (t : ℝ) (ht : 0 ≤ t) (htδ : t ≤ δ) :
      ‖P‖ * t ^ 3 + C * t ^ 4 ≤ (a * t ^ 2) / 4 := by
    have ht₁ := htδ.trans (min_le_left _ _ : δ ≤ 1)
    have htsq : t ^ 2 ≤ t := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left ht₁ ht
    have hδPC : (‖P‖ + C) * δ ≤ a / 4 := by
      have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hPC)).mp
        (min_le_right 1 (a / (4 * (‖P‖ + C))))
      linarith only [h]
    calc
      _ = (‖P‖ * t + C * t ^ 2) * t ^ 2 := by ring
      _ ≤ ((‖P‖ + C) * t) * t ^ 2 := by
        rw [add_mul ‖P‖ C t]
        exact mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left htsq hC.le)) (sq_nonneg _)
      _ ≤ (a / 4) * t ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left htδ hPC.le).trans hδPC) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨C, hC, min (min r₁ r₂) (min rp (a * δ ^ 2 / 4)),
    lt_min (lt_min hr₁ hr₂) (lt_min hrp (by positivity)), ?_⟩
  intro r hr
  rw [mem_Ioc, le_min_iff, le_min_iff, le_min_iff] at hr
  obtain ⟨hr, ⟨hr₁', hr₂'⟩, hrp', hrδ⟩ := hr
  obtain ⟨hscale, hdisjoint, hpassage, _⟩ := hpass r ⟨hr, hrp'⟩
  refine ⟨hscale, hdisjoint, ?_, ?_, ?_, hpassage⟩
  · intro x hx
    have h₁ := hlower r ⟨hr, hr₁'⟩ x hx
    have h₂ := hupper r ⟨hr, hr₂'⟩ x hx
    unfold longitudinalEnvelope at h₁ ⊢
    unfold transverseEnvelope at h₂ ⊢
    have hs := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (by positivity : 0 ≤ saddleS V x ^ 4)
    have hy := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (by positivity : 0 ≤ ‖saddleY V x‖ ^ 4)
    exact ⟨(add_le_add le_rfl (sub_le_sub_left hs _)).trans h₁,
      h₂.trans (add_le_add le_rfl (add_le_add le_rfl hy))⟩
  · intro s hs
    have hcont := continuous_saddleLongQuad V
    have hsquad : saddleLongQuad V s ≤ 4 * r := closure_lt_subset_le hcont continuous_const hs
    have hsδ : |s| ≤ δ := le_of_sq_le_sq
      ((mul_le_mul_iff_right₀ ha).mp (by linarith only [hg s, hsquad, hrδ])) hδ.le
    have hnorm : ‖s • saddleAxis V‖ = |s| := by
      rw [norm_smul, Real.norm_eq_abs, he, mul_one]
    have hsP := hP (s • saddleAxis V)
    change |saddleLongCubic V s| ≤ ‖P‖ * ‖s • saddleAxis V‖ ^ 3 at hsP
    rw [hnorm] at hsP
    rw [← (show Even (4 : ℕ) by decide).pow_abs s]
    exact (add_le_add hsP le_rfl).trans
      ((habsorb |s| (abs_nonneg _) hsδ).trans (div_le_div_of_nonneg_right (hg s) (by norm_num)))
  · intro y hy
    have hcont : Continuous (fun y : (ℝ ∙ saddleAxis V)ᗮ => saddleTransQuad V y) :=
      (continuous_saddleTransQuad V).comp continuous_subtypeVal
    have hyquad : saddleTransQuad V y ≤ r := closure_lt_subset_le hcont continuous_const hy
    have hyδ : ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ δ := le_of_sq_le_sq
      ((mul_le_mul_iff_right₀ ha).mp
        (by linarith only [hG y, hyquad, hrδ, mul_nonneg ha.le (sq_nonneg δ)])) hδ.le
    exact (add_le_add (hP y) le_rfl).trans
      ((habsorb _ (norm_nonneg _) hyδ).trans (div_le_div_of_nonneg_right (hG y) (by norm_num)))

end EyringKramer

end
