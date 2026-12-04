/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.FrameCoordinates
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.SaddleAbsHessian
public import EyringKramer.Lib.Calculus.Taylor
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.HessianTests
import EyringKramer.Setting.SaddleSpectrum
import EyringKramer.Lib.Calculus.FiniteTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Lib.LinearAlgebra.Spectral

/-!
# The saddle Taylor expansion

A reflection carrying the first standard basis vector to the canonical axis gives a saddle
frame. In any saddle frame `x = z + O(s, y)` the quadratic part of `U` at `z` splits as
`-λ s² / 2 + yᵀ Q y / 2`. The transverse Hessian `Q` is positive
definite by positivity of `D²U(z)` on the orthogonal complement of the negative eigenvector.
The remainder differs from the cubic jet by the fourth-order Taylor remainder, whose
constant is uniform over all frames.
-/

public section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- Each jet is homogeneous of its degree (Mathlib `IsHomogeneous.eval_smul`). -/
private lemma eval_jet_smul (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp (t • ξ)) (jet U hU x j) = t ^ j * eval (WithLp.ofLp ξ) (jet U hU x j) := by
  have hh : (jet U hU x j).IsHomogeneous j := by
    unfold jet
    apply IsHomogeneous.sum
    intro f _
    apply IsHomogeneous.C_mul
    simpa using
      (IsHomogeneous.prod Finset.univ (fun k => X (R := ℝ) (f k)) (fun _ => 1)
        (fun k _ => isHomogeneous_X ℝ (f k)))
  simpa only [WithLp.ofLp_smul] using hh.eval_smul t (WithLp.ofLp ξ)

/-- For a smooth `U`, the second Fréchet derivative at `x` applied to `v` and `w`
is the bilinear form `vᵀ (hessianMatrix U hU x) w`. -/
theorem fderiv_fderiv_apply_eq_dotProduct_hessianMatrix (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ U) x v w =
      WithLp.ofLp v ⬝ᵥ hessianMatrix U hU x *ᵥ WithLp.ofLp w := by
  let B := (fderiv ℝ (fderiv ℝ U) x).toBilinForm
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hM : B.toMatrix b = hessianMatrix U hU x := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hessianMatrix, of_apply]
    simp only [b, B, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [← hM]
  exact B.apply_eq_dotProduct_toMatrix_mulVec b v w

/-- At the saddle `V.z`, the third-order Taylor value at displacement `h` is the sum
of `V.U V.z`, half the Hessian quadratic form at `h`, and the cubic jet at `h`. -/
theorem taylorValue_three_saddle (V : EKPotential d) (h : EuclideanSpace ℝ (Fin d)) :
    taylorValue V.U V.z 3 h = V.U V.z +
      1 / 2 * (WithLp.ofLp h ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ
        WithLp.ofLp h) + eval (WithLp.ofLp h) (jet V.U V.isEKPotential.smooth V.z 3) := by
  have h3 := (smooth_taylor_jet_integral_remainder V.U V.isEKPotential.smooth V.z 3 ∅
    isCompact_empty).1 h
  have h2 := (smooth_taylor_jet_integral_remainder V.U V.isEKPotential.smooth V.z 2 ∅
    isCompact_empty).1 h
  rw [Finset.sum_range_succ, ← h2] at h3
  rw [h3]
  have hcrit : fderiv ℝ V.U V.z = 0 :=
    ((potential_assumptions V).fderiv_eq_zero_iff V.z).2 (Or.inr (Or.inr rfl))
  simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, hcrit,
    fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth, zero_apply]
  norm_num [Nat.factorial]
  ring

/-- Symmetry of the Hessian quadratic form (Mathlib `IsHermitian.star_dotProduct_mulVec_comm`). -/
private lemma dotProduct_hessian_comm (V : EKPotential d) (a b : Fin d → ℝ) :
    a ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ b =
      b ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ a := by
  have hH : (hessianMatrix V.U V.isEKPotential.smooth V.z).IsHermitian :=
    isHermitian_hessianMatrix V.U V.isEKPotential.smooth V.z
  simpa only [star_trivial] using hH.star_dotProduct_mulVec_comm a b

/-- `D²U(z)` is positive on the orthogonal complement of the canonical axis. -/
private lemma hessian_pos_of_orthogonal (V : EKPotential d) (w : EuclideanSpace ℝ (Fin d))
    (hw : w ≠ 0) (horth : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp w = 0) :
    0 < WithLp.ofLp w ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp w := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hproj⟩ := saddle_axis_canonical V
  obtain ⟨lam, hlam, _, _, _, _, _, hsign, _⟩ := saddle_negative_eigenpair V
  set H := hessianMatrix V.U V.isEKPotential.smooth V.z with hHdef
  have hH : H.IsHermitian :=
    isHermitian_hessianMatrix V.U V.isEKPotential.smooth V.z
  obtain ⟨P, ν, hPtP, hPPt, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  set c : Fin d → ℝ := Pᵀ *ᵥ WithLp.ofLp w with hc
  have hquad : WithLp.ofLp w ⬝ᵥ H *ᵥ WithLp.ofLp w = ∑ i, c i * (ν i * c i) := by
    rw [hdiag, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal, c]
  -- The negative spectral projection `e eᵀ` annihilates `w`, so `w` has no negative modes.
  have hci (i : Fin d) (hνi : ν i < 0) : c i = 0 := by
    have hPw : saddleProj V *ᵥ WithLp.ofLp w = 0 := by
      rw [hproj, vecMulVec_mulVec, horth]
      simp
    have hD : diagonal ((fun r : ℝ => if r < 0 then (1 : ℝ) else 0) ∘ ν) *ᵥ c = 0 :=
      calc
        _ = Pᵀ *ᵥ (P *ᵥ (diagonal ((fun r : ℝ => if r < 0 then (1 : ℝ) else 0) ∘ ν) *ᵥ
            c)) := by rw [mulVec_mulVec _ Pᵀ P, hPtP, one_mulVec]
        _ = Pᵀ *ᵥ (saddleProj V *ᵥ WithLp.ofLp w) := by
          rw [show saddleProj V = cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H from rfl,
            hcfc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = 0 := by rw [hPw, mulVec_zero]
    simpa [mulVec_diagonal, hνi] using congrFun hD i
  have hν (i : Fin d) : ν i < 0 ∨ 0 < ν i := by
    rcases hsign (ν i) (by rw [hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
      with h | h
    · exact Or.inl (by rw [h]; linarith)
    · exact Or.inr h
  have hc0 : ∃ i, c i ≠ 0 := by
    by_contra! h
    apply hw
    have hw' : WithLp.ofLp w = P *ᵥ c := by
      rw [hc, mulVec_mulVec, hPPt, one_mulVec]
    have hc' : c = 0 := funext h
    rw [hc', mulVec_zero] at hw'
    exact (WithLp.ofLp_eq_zero 2).mp hw'
  obtain ⟨i, hi⟩ := hc0
  rw [hquad]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rcases hν j with h | h
    · rw [hci j h, zero_mul]
    · nlinarith [mul_nonneg h.le (mul_self_nonneg (c j))]
  · rcases hν i with h | h
    · exact absurd (hci i h) hi
    · have : 0 < c i * c i := mul_self_pos.mpr hi
      nlinarith

/-- A reflection carrying the first standard basis vector to the canonical axis is a saddle
frame with orientation `1`. -/
private lemma exists_saddle_frame (V : EKPotential d) (hnorm : ‖saddleAxis V‖ = 1) :
    ∃ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), IsSaddleFrame V O 1 := by
  refine ⟨Submodule.reflection (ℝ ∙ (EuclideanSpace.single (saddleIdx V) 1 - saddleAxis V))ᗮ,
    Or.inl rfl, ?_⟩
  rw [one_smul]
  exact Submodule.reflection_sub (by rw [hnorm, PiLp.norm_single, norm_one])

/-- The transverse form of `Q` is the Hessian form at `O(0, y)`. -/
theorem frameTransverseHessian_dotProduct_mulVec (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ WithLp.ofLp y =
      WithLp.ofLp (O (transverseInsert y)) ⬝ᵥ
        hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ
          WithLp.ofLp (O (transverseInsert y)) := by
  simp only [transverseInsert, map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    sum_dotProduct, dotProduct_sum, mulVec_sum, smul_dotProduct, dotProduct_smul, mulVec_smul,
    smul_eq_mul]
  conv_lhs => simp only [dotProduct, mulVec]
  simp only [frameTransverseHessian, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The transverse directions in a saddle frame are orthogonal to the canonical axis. -/
theorem inner_saddleAxis_frameTransverse (V : EKPotential d)
    {O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} {ς : ℝ}
    (hO : IsSaddleFrame V O ς) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪saddleAxis V, frameTransverse O y⟫ = 0 := by
  change ⟪saddleAxis V, O (transverseInsert y)⟫ = 0
  obtain ⟨hς, hOe⟩ := hO
  have hςς : ς * ς = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have he : saddleAxis V = ς • O (EuclideanSpace.single (saddleIdx V) 1) := by
    rw [hOe, smul_smul, hςς, one_smul]
  have hins : (transverseInsert y) (saddleIdx V) = 0 := by
    simp only [transverseInsert, saddleIdx, transverseIdx, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    simp [Fin.ext_iff]
  rw [he, inner_smul_left, LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_single_left, hins, mul_zero, mul_zero]

/-- In a saddle frame, `O(s, y) = sςe + O(0, y)` with `O(0, y) ⟂ e`. -/
private lemma saddleFrame_apply (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    O (s • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y) =
        (s * ς) • saddleAxis V + O (transverseInsert y) ∧
      ⟪saddleAxis V, O (transverseInsert y)⟫ = 0 ∧ ς * ς = 1 := by
  have hςς : ς * ς = 1 := by
    rcases hO.1 with h | h <;> simp only [h, one_mul, neg_mul_neg]
  refine ⟨?_, inner_saddleAxis_frameTransverse V hO y, hςς⟩
  rw [map_add, map_smul, hO.2, smul_smul]

/-- The coordinates of `(0, y)` after the first are those of `y`. -/
private lemma transverseInsert_apply_transverseIdx (y : EuclideanSpace ℝ (Fin (d - 1)))
    (j : Fin (d - 1)) : transverseInsert y (transverseIdx j) = y j := by
  simp only [transverseInsert, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [transverseIdx_injective.ne hk.symm]
  · simp

/-- The transverse Hessian of a saddle frame is positive definite. -/
private lemma frameTransverseHessian_posDef (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) : (frameTransverseHessian V O).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp only [frameTransverseHessian, of_apply, star_trivial]
    exact dotProduct_hessian_comm V _ _
  · rw [star_trivial]
    have hquad := frameTransverseHessian_dotProduct_mulVec V O (WithLp.toLp 2 y)
    rw [WithLp.ofLp_toLp] at hquad
    rw [hquad]
    obtain ⟨_, horth, _⟩ := saddleFrame_apply V O ς hO 0 (WithLp.toLp 2 y)
    apply hessian_pos_of_orthogonal
    · rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
      intro h0
      apply hy
      funext j
      have hj := transverseInsert_apply_transverseIdx (WithLp.toLp 2 y) j
      rw [h0] at hj
      simpa only [Pi.zero_apply, PiLp.zero_apply] using hj.symm
    · rw [dotProduct_comm, ← star_trivial (WithLp.ofLp (saddleAxis V)),
        ← EuclideanSpace.inner_eq_star_dotProduct, horth]

/-- A saddle frame with sign `1` exists and the cubic jet is homogeneous of degree three.
In every saddle frame, the transverse Hessian `Q` is positive definite and
`U(z + O(s, y)) = U(z) - λ s² / 2 + yᵀ Q y / 2 + R`, where `R` is `saddleRemainder`.
On a fixed ball around the saddle, `R` differs from the cubic jet evaluated at
`O(s, y)` by at most `C ‖(s, y)‖⁴`, with a radius and constant independent of the frame. -/
theorem saddle_taylor {d : ℕ} (V : EKPotential d) :
    (∃ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), IsSaddleFrame V O 1) ∧
    (∀ t : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d),
      eval (WithLp.ofLp (t • ξ)) (jet V.U V.isEKPotential.smooth V.z 3) =
        t ^ 3 * eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.z 3)) ∧
    ∃ r > 0, ∃ C > 0, ∀ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ ς : ℝ, IsSaddleFrame V O ς → (frameTransverseHessian V O).PosDef ∧
        ∀ s : ℝ, ∀ y : EuclideanSpace ℝ (Fin (d - 1)),
          let ξ := s • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y;
          let x := V.z + O ξ;
          V.U x = V.U V.z - saddleLongQuad V s +
              1 / 2 * (WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ WithLp.ofLp y) +
              saddleRemainder V x ∧
            (‖ξ‖ ≤ r → |saddleRemainder V x -
              eval (WithLp.ofLp (O ξ)) (jet V.U V.isEKPotential.smooth V.z 3)| ≤
                C * ‖ξ‖ ^ 4) := by
  obtain ⟨_, _, _, _, _, hnorm, _, _, _, _, heig, _, _⟩ := saddle_axis_canonical V
  refine ⟨exists_saddle_frame V hnorm,
    fun t ξ => eval_jet_smul V.U V.isEKPotential.smooth V.z 3 t ξ, ?_⟩
  obtain ⟨C, hC, hbound⟩ := finite_taylor_bound_and_lagrange.1 V.U 3 Set.univ isOpen_univ
    ((potential_assumptions V).smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn V.z
    (Metric.closedBall V.z 1) (Set.mem_univ _) (isCompact_closedBall V.z 1) (Set.subset_univ _)
  refine ⟨1, one_pos, C, hC, fun O ς hO => ⟨frameTransverseHessian_posDef V O ς hO,
    fun s y => ?_⟩⟩
  intro ξ x
  obtain ⟨hOξ, horth, hςς⟩ := saddleFrame_apply V O ς hO s y
  set H := hessianMatrix V.U V.isEKPotential.smooth V.z with hHdef
  set e := saddleAxis V with he
  set u := O (transverseInsert y) with hu
  have hxz : x - V.z = (s * ς) • e + u := by
    simp only [x, ξ, add_sub_cancel_left, hOξ]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hS : saddleS V x = s * ς := by
    rw [saddleS, ← he, hxz, inner_add_right, inner_smul_right, hee, horth, mul_one, add_zero]
  have hY : saddleY V x = u := by
    rw [saddleY, hS, hxz, ← he, add_sub_cancel_left]
  have hg : saddleLongQuad V (s * ς) = saddleLongQuad V s := by
    simp only [saddleLongQuad]
    rw [mul_pow, sq ς, hςς, mul_one]
  have hG : saddleTransQuad V u =
      1 / 2 * (WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ WithLp.ofLp y) := by
    rw [frameTransverseHessian_dotProduct_mulVec, saddleTransQuad]
  refine ⟨?_, fun hξ => ?_⟩
  · rw [saddleRemainder, hS, hY, hg, hG]
    ring
  · have heu : WithLp.ofLp e ⬝ᵥ WithLp.ofLp u = 0 := by
      rw [dotProduct_comm, ← star_trivial (WithLp.ofLp e),
        ← EuclideanSpace.inner_eq_star_dotProduct, horth]
    have hHe : WithLp.ofLp u ⬝ᵥ H *ᵥ WithLp.ofLp e = 0 := by
      rw [heig, dotProduct_smul, dotProduct_comm, heu, smul_zero]
    have hEu : WithLp.ofLp e ⬝ᵥ H *ᵥ WithLp.ofLp u = 0 := by
      rw [dotProduct_hessian_comm, hHe]
    have hlamdef : WithLp.ofLp e ⬝ᵥ H *ᵥ WithLp.ofLp e = -saddleLam V := by
      rw [saddleLam, neg_neg]
    have hquad : WithLp.ofLp (O ξ) ⬝ᵥ H *ᵥ WithLp.ofLp (O ξ) =
        -saddleLam V * s ^ 2 + WithLp.ofLp u ⬝ᵥ H *ᵥ WithLp.ofLp u := by
      rw [show O ξ = (s * ς) • e + u from hOξ]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hHe, hEu, hlamdef]
      have : (s * ς) * (s * ς) = s ^ 2 := by rw [mul_mul_mul_comm, hςς, sq, mul_one]
      linear_combination (-saddleLam V) * this
    have hmem : V.z + O ξ ∈ Metric.closedBall V.z 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        LinearIsometryEquiv.norm_map]
      exact hξ
    have hb := hbound (V.z + O ξ) hmem
    rw [add_sub_cancel_left, taylorValue_three_saddle, hquad] at hb
    rw [LinearIsometryEquiv.norm_map] at hb
    have hR : saddleRemainder V x -
        eval (WithLp.ofLp (O ξ)) (jet V.U V.isEKPotential.smooth V.z 3) =
        V.U (V.z + O ξ) - (V.U V.z + 1 / 2 * (-saddleLam V * s ^ 2 +
          WithLp.ofLp u ⬝ᵥ H *ᵥ WithLp.ofLp u) +
            eval (WithLp.ofLp (O ξ)) (jet V.U V.isEKPotential.smooth V.z 3)) := by
      rw [saddleRemainder, hS, hY, hg, saddleTransQuad, saddleLongQuad]
      ring
    rw [hR]
    exact hb

/-- The rank-one update reverses the negative quadratic part and preserves its orthogonal
complement. -/
private lemma saddleAbsHessian_quad (V : EKPotential d) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d))
    (horth : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp u = 0) :
    WithLp.ofLp (s • saddleAxis V + u) ⬝ᵥ saddleAbsHessian V *ᵥ
        WithLp.ofLp (s • saddleAxis V + u) =
      saddleLam V * s ^ 2 +
        WithLp.ofLp u ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp u := by
  obtain ⟨_, hnorm, heig, _⟩ := saddleAxis_spec V
  have hee : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp (saddleAxis V) = 1 := by
    simpa only [dotProduct, sq, hnorm, one_mul] using
      (EuclideanSpace.real_norm_sq_eq (saddleAxis V)).symm
  have hue : WithLp.ofLp u ⬝ᵥ WithLp.ofLp (saddleAxis V) = 0 := by
    rw [dotProduct_comm, horth]
  have hHe : WithLp.ofLp u ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V) = 0 := by
    rw [heig, dotProduct_smul, hue, smul_zero]
  have hEu : WithLp.ofLp (saddleAxis V) ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp u = 0 := by
    rw [dotProduct_hessian_comm, hHe]
  have heHe : WithLp.ofLp (saddleAxis V) ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V) =
        -saddleLam V := by
    rw [heig, dotProduct_smul, hee, smul_eq_mul, mul_one]
  simp only [saddleAbsHessian, WithLp.ofLp_add, WithLp.ofLp_smul, add_mulVec, smul_mulVec,
    vecMulVec_mulVec, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, hee, hue, horth, hHe, hEu, heHe, op_smul_eq_smul,
    smul_eq_mul]
  ring

/-- The saddle eigenvalue magnitude `saddleLam V` is positive and `saddleAxis V` is a unit
vector. Flipping the negative eigenvalue gives the positive definite `saddleAbsHessian V`.
There is a saddle frame with sign `1` in which its quadratic form is
`λ s² + yᵀ Q y`, where `Q` is the positive definite transverse Hessian. -/
theorem saddle_precision_posDef {d : ℕ} (V : EKPotential d) :
    (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef) ∧
      ∃ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        IsSaddleFrame V O 1 ∧ (frameTransverseHessian V O).PosDef ∧
          ∀ s : ℝ, ∀ y : EuclideanSpace ℝ (Fin (d - 1)),
            let ξ := s • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y;
            WithLp.ofLp (O ξ) ⬝ᵥ saddleAbsHessian V *ᵥ WithLp.ofLp (O ξ) =
              saddleLam V * s ^ 2 +
                WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ WithLp.ofLp y := by
  obtain ⟨hpos, hnorm, _⟩ := saddleAxis_spec V
  have hPD : (saddleAbsHessian V).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
    · have hH := isHermitian_hessianMatrix V.U V.isEKPotential.smooth V.z
      have hP : (vecMulVec (WithLp.ofLp (saddleAxis V))
          (WithLp.ofLp (saddleAxis V))).IsHermitian := by
        simpa only [star_trivial] using
          (posSemidef_vecMulVec_self_star (WithLp.ofLp (saddleAxis V))).isHermitian
      exact hH.add (hP.smul (IsSelfAdjoint.all _))
    · rw [star_trivial]
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
      let s : ℝ := ⟪saddleAxis V, x⟫
      let u := x - s • saddleAxis V
      have hee : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      have horth : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp u = 0 := by
        rw [dotProduct_comm, ← star_trivial (WithLp.ofLp (saddleAxis V)),
          ← EuclideanSpace.inner_eq_star_dotProduct]
        simp only [u, inner_sub_right, inner_smul_right, hee, mul_one, s, sub_self]
      have hsplit : s • saddleAxis V + u = x := add_sub_cancel _ _
      have hquad := saddleAbsHessian_quad V s u horth
      rw [hsplit, WithLp.ofLp_toLp] at hquad
      rw [hquad]
      by_cases hu : u = 0
      · have hs : s ≠ 0 := by
          intro hs
          apply hw
          have hx : x = 0 := by
            rw [← hsplit, hu, hs, zero_smul, add_zero]
          exact (WithLp.toLp_eq_zero 2).mp hx
        simpa only [hu, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, add_zero] using
          mul_pos hpos (sq_pos_of_ne_zero hs)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hpos.le (sq_nonneg s))
          (hessian_pos_of_orthogonal V u hu horth)
  refine ⟨⟨hpos, hnorm, hPD⟩, ?_⟩
  obtain ⟨O, hO⟩ := (saddle_taylor V).1
  obtain ⟨_, _, _, _, hframes⟩ := (saddle_taylor V).2.2
  refine ⟨O, hO, (hframes O 1 hO).1, fun s y => ?_⟩
  dsimp only
  obtain ⟨happly, horth, _⟩ := saddleFrame_apply V O 1 hO s y
  rw [mul_one] at happly
  rw [happly, frameTransverseHessian_dotProduct_mulVec V O y]
  apply saddleAbsHessian_quad
  rw [dotProduct_comm, ← star_trivial (WithLp.ofLp (saddleAxis V)),
    ← EuclideanSpace.inner_eq_star_dotProduct, horth]

end EyringKramer

end
