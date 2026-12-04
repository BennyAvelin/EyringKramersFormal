/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Projection
public import EyringKramer.Passage.NeckScale
import EyringKramer.Lib.Geometry.TangentialJacobian
import EyringKramer.Setting.SaddleTaylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict

/-!
# C¹ regularity and tangential Jacobian bounds for the tube projection

Constructs the transverse projection on the open access tube and proves its
C¹ regularity and tangential Jacobian bounds on the neck and access portions.
-/

public noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private abbrev Transverse (V : EKPotential d) := (ℝ ∙ saddleAxis V)ᗮ
private abbrev Parameters (V : EKPotential d) := ℝ × Transverse V

private def transverseCoordsLinear {d : ℕ}
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) : Ambient d →L[ℝ] Ambient (d - 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d - 1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => (EuclideanSpace.proj (transverseIdx j)).comp
      O.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem transverseCoordsLinear_bound {d : ℕ}
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Ambient d) :
    ‖transverseCoordsLinear O x‖ ≤ ‖x‖ := by
  have hidx : Function.Injective (transverseIdx : Fin (d - 1) → Fin d) :=
    transverseIdx_injective
  have hv := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp transverseIdx hidx
  rw [← O.symm.norm_map x, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  change ∑ j : Fin (d - 1), ((O.symm x) (transverseIdx j)) ^ 2 ≤ ‖O.symm x‖ ^ 2
  simpa only [Function.comp_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, Real.norm_eq_abs, sq_abs] using
    hv.sum_inner_products_le (s := Finset.univ) (O.symm x)

private theorem tube_parameters_open {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς) : IsOpen (openTubeParameters T) := by
  have hY : IsOpen (neckY V r) :=
    isOpen_lt ((continuous_saddleTransQuad V).comp continuous_subtypeVal) continuous_const
  exact isOpen_Ioo.prod hY

private theorem tube_isOpen {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς) : IsOpen (openTube T) := by
  obtain ⟨W, hW, hKW, hsm, _, hder⟩ := T.exists_open_diffeo
  have hopen := TauCeti.isOpenMap_domRestrict_of_hasStrictFDerivAt_of_isInvertible
    (f' := fderiv ℝ T.Ψ) (tube_parameters_open T)
    (fun q hq => by
      have hqW := hKW (Set.prod_mono Ioo_subset_Icc_self subset_closure hq)
      obtain ⟨L, hL⟩ := hder q hqW
      rw [hL.fderiv]
      exact (hsm.contDiffAt (hW.mem_nhds hqW)).hasStrictFDerivAt hL (by simp))
    (fun q hq => by
      obtain ⟨L, hL⟩ := hder q (hKW (Set.prod_mono Ioo_subset_Icc_self subset_closure hq))
      exact ⟨L, hL.fderiv.symm⟩)
  simpa only [openTube, image_univ, range_domRestrict] using hopen _ isOpen_univ

private theorem tube_projection_local {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (π : Ambient d → Ambient (d - 1))
    (hπ : IsTubeProjection T O π) (q : Parameters V) (hq : q ∈ openTubeParameters T) :
    ContDiffAt ℝ 1 π (T.Ψ q) ∧
      ∃ L : Parameters V ≃L[ℝ] Ambient d,
        HasFDerivAt T.Ψ (L : Parameters V →L[ℝ] Ambient d) q ∧
        fderiv ℝ π (T.Ψ q) =
          ((transverseCoordsLinear O).comp (Transverse V).subtypeL).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Transverse V)).comp L.symm.toContinuousLinearMap) := by
  obtain ⟨W, hW, hKW, hsm, _, hder⟩ := T.exists_open_diffeo
  have hqW := hKW (Set.prod_mono Ioo_subset_Icc_self subset_closure hq)
  obtain ⟨L, hL⟩ := hder q hqW
  have hsmq : ContDiffAt ℝ 1 T.Ψ q :=
    (hsm.contDiffAt (hW.mem_nhds hqW)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hs := hsmq.hasStrictFDerivAt hL one_ne_zero
  let g := hs.localInverse T.Ψ L q
  let P := ((transverseCoordsLinear O).comp (Transverse V).subtypeL).comp
    (ContinuousLinearMap.snd ℝ ℝ (Transverse V))
  have heq : π =ᶠ[𝓝 (T.Ψ q)] fun x => P (g x) := by
    filter_upwards [hs.eventually_right_inverse,
      hs.localInverse_tendsto ((tube_parameters_open T).mem_nhds hq)] with x hx hgx
    calc
      π x = π (T.Ψ (g x)) := congrArg π hx.symm
      _ = P (g x) := hπ _ hgx
  have hgsm : ContDiffAt ℝ 1 g (T.Ψ q) := hsmq.to_localInverse hL one_ne_zero
  refine ⟨(P.contDiff.contDiffAt.comp (T.Ψ q) hgsm).congr_of_eventuallyEq heq,
    L, hL, ?_⟩
  have hD := (P.hasFDerivAt.comp (T.Ψ q) hs.to_localInverse.hasFDerivAt
    ).congr_of_eventuallyEq heq
  exact hD.fderiv

private theorem tube_projection_neck_fderiv {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (hO : IsSaddleFrame V O ς)
    (π : Ambient d → Ambient (d - 1)) (hπ : IsTubeProjection T O π)
    (x : Ambient d) (hx : x ∈ neck V r) :
    fderiv ℝ π x = transverseCoordsLinear O := by
  have hS := (saddle_precision_posDef V).1
  let P := transverseCoordsLinear O
  have hςς : ς * ς = 1 := by
    rcases hO.1 with h | h <;> norm_num [h]
  have hςne : ς ≠ 0 := by
    rcases hO.1 with h | h <;> norm_num [h]
  have haxis' : P (ς • saddleAxis V) = 0 := by
    rw [← hO.2]
    ext j
    change (O.symm (O (EuclideanSpace.single (saddleIdx V) 1))) (transverseIdx j) = 0
    rw [O.symm_apply_apply]
    simp [saddleIdx, transverseIdx, Fin.ext_iff]
  have haxis : P (saddleAxis V) = 0 := by
    rw [map_smul] at haxis'
    exact (smul_eq_zero.mp haxis').resolve_left hςne
  have hEq : EqOn π (fun y => P (y - V.z)) (neck V r) := by
    intro y hy
    let q : Parameters V :=
      (ς * saddleS V y, ⟨saddleY V y, saddleY_mem_orthogonal V hS.2.1 y⟩)
    have ht : q.1 ∈ neckI V r := by
      change saddleLongQuad V (ς * saddleS V y) < 4 * r
      rcases hO.1 with h | h
      · simpa only [h, one_mul] using hy.1
      · simpa only [h, neg_one_mul, saddleLongQuad, neg_sq] using hy.1
    have hyY : q.2 ∈ neckY V r := hy.2
    have htI := ht
    rw [neckI_eq_Ioo V hS.1] at htI
    have hq : q ∈ openTubeParameters T :=
      ⟨⟨T.tMinus_lt.trans htI.1, htI.2.trans T.lt_tPlus⟩, hyY⟩
    have hqy : T.Ψ q = y := by
      rw [T.eq_saddleChart q ⟨subset_closure ht, subset_closure hyY⟩]
      change V.z + ((ς * saddleS V y) * ς) • saddleAxis V + saddleY V y = y
      rw [mul_right_comm ς, hςς, one_mul]
      exact (eq_add_saddleS_smul_add_saddleY V y).symm
    rw [← hqy, hπ q hq]
    change P (saddleY V y) = P (T.Ψ q - V.z)
    rw [hqy]
    simp only [saddleY, map_sub, map_smul, haxis, smul_zero, sub_zero]
  have hN := isOpen_neck V r
  have heq : π =ᶠ[𝓝 x] fun y => P (y - V.z) :=
    Filter.eventually_of_mem (hN.mem_nhds hx) hEq
  exact (P.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const V.z)
    |>.congr_of_eventuallyEq heq).fderiv

/-- The transverse projection exists and is `C¹` on the open tube. Its tangential Jacobian
is at most one on the straight neck, and uniformly bounded on the access portions. -/
theorem tube_projection_jacobian_bounds {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (_hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) :
    IsOpen (openTube T) ∧ ∃ C₀ > 0,
      ∀ O : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
        IsSaddleFrame V O ς →
        (∃ π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
          IsTubeProjection T O π) ∧
        ∀ π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
          IsTubeProjection T O π → ContDiffOn ℝ 1 π (openTube T) ∧
          ∀ S : Set (EuclideanSpace ℝ (Fin d)), S ∈ separatingSurfaces Tm.A Tm.B →
            ∀ x ∈ S ∩ openTube T,
              (x ∈ neck V r → tangentialJacobian S π x ≤ 1) ∧
              (x ∉ neck V r → tangentialJacobian S π x ≤ C₀) := by
  obtain ⟨C, hC⟩ := T.jacobian_bound
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right C 1)
  refine ⟨tube_isOpen T, B ^ (d - 1), pow_pos hB _, fun O hO => ⟨?_, ?_⟩⟩
  · obtain ⟨W, _, hKW, _, hinj, _⟩ := T.exists_open_diffeo
    have hinjP : InjOn T.Ψ (openTubeParameters T) :=
      hinj.mono ((Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hKW)
    refine ⟨fun x => frameTransverseCoords O
      ((Function.invFunOn T.Ψ (openTubeParameters T) x).2 : Ambient d), ?_⟩
    intro q hq
    dsimp only
    rw [hinjP.leftInvOn_invFunOn hq]
  · intro π hπ
    have hsm : ∀ x ∈ openTube T, ContDiffAt ℝ 1 π x := by
      rintro _ ⟨q, hq, rfl⟩
      exact (tube_projection_local T O π hπ q hq).1
    have hnorm : ∀ x ∈ openTube T, ‖fderiv ℝ π x‖ ≤ B := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨L, hL, hD⟩ := (tube_projection_local T O π hπ q hq).2
      have hInv (v : Ambient d) : ‖L.symm v‖ ≤ B * ‖v‖ := by
        calc
          ‖L.symm v‖ ≤ C * ‖fderiv ℝ T.Ψ q (L.symm v)‖ :=
            (hC q (Set.prod_mono Ioo_subset_Icc_self subset_closure hq)).2 _
          _ = C * ‖v‖ := by
            rw [hL.fderiv]
            exact congrArg (fun z : Ambient d => C * ‖z‖) (L.apply_symm_apply v)
          _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg v)
      apply ContinuousLinearMap.opNorm_le_bound _ hB.le
      intro v
      rw [hD]
      change ‖transverseCoordsLinear O ((L.symm v).2 : Ambient d)‖ ≤ B * ‖v‖
      exact (transverseCoordsLinear_bound O _).trans ((norm_snd_le _).trans (hInv v))
    refine ⟨fun x hx => (hsm x hx).contDiffWithinAt, fun S hS x hx => ?_⟩
    have hJ := tangentialJacobian_le_derivative_norm S hS.1 π x hx.1 (hsm x hx.2)
    refine ⟨fun hxN => hJ.2 ?_, fun _ => hJ.1.trans ?_⟩
    · rw [tube_projection_neck_fderiv T O hO π hπ x hxN]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simpa only [one_mul] using transverseCoordsLinear_bound O v
    · exact pow_le_pow_left₀ (norm_nonneg _) (hnorm x hx.2) _

end EyringKramer

end
