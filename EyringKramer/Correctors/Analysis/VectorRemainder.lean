/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Passage.NeckScale
import EyringKramer.Correctors.Analysis.WeightRemainder
import EyringKramer.Correctors.Algebra.GradientFields
import TauCeti.Analysis.MvPolynomial.L1Norm

/-! # The finite vector remainder of the local corrector expansion

Subtract the truncated current from the weighted profile gradient. On the rescaled neck the
difference has order `(√ε)^(M+1)` after accounting for the leading profile derivative and a spatial
majorant.
-/

public noncomputable section

open Set MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

private theorem evalVec_growth (R : Fin d → MvPolynomial (Fin d) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖evalVec R ξ‖ ≤ B * (1 + ‖ξ‖) ^ n := by
  classical
  let P : MvPolynomial (Fin d) ℝ := ∑ i, R i ^ 2
  refine ⟨1 + P.l1Norm, add_nonneg zero_le_one P.l1Norm_nonneg, P.totalDegree, fun ξ => ?_⟩
  have hbase : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hnorm : ‖WithLp.ofLp ξ‖ ≤ ‖ξ‖ := by
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le ξ i
  have hmax : max 1 ‖WithLp.ofLp ξ‖ ≤ 1 + ‖ξ‖ :=
    max_le hbase (hnorm.trans (le_add_of_nonneg_left zero_le_one))
  have hP : ‖evalVec R ξ‖ ^ 2 ≤ P.l1Norm * (1 + ‖ξ‖) ^ P.totalDegree := by
    have heval : eval (WithLp.ofLp ξ) P = ‖evalVec R ξ‖ ^ 2 := by
      simp only [P, map_sum, map_pow, EuclideanSpace.real_norm_sq_eq, evalVec]
    calc
      _ = ‖eval (WithLp.ofLp ξ) P‖ := by rw [heval, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ _ := (P.norm_eval_le_l1Norm_mul_max_one_pow _).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hmax _) P.l1Norm_nonneg)
  have ht : ‖evalVec R ξ‖ ≤ 1 + ‖evalVec R ξ‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖evalVec R ξ‖ - 1)]
  calc
    _ ≤ 1 + P.l1Norm * (1 + ‖ξ‖) ^ P.totalDegree := ht.trans (by linarith only [hP])
    _ ≤ _ := by
      rw [add_mul, one_mul]
      have := one_le_pow₀ (n := P.totalDegree) hbase
      linarith only [this]

private theorem vectorRemainder_eq_sum (V : EKPotential d) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ k, DifferentiableAt ℝ (correctorProfile D p k) ξ) :
    vectorRemainder V D p M t ξ =
      ∑ k ∈ Finset.range (M + 1),
        (t ^ k * (weight V t ξ - ∑ j ∈ Finset.range (M - k + 1),
          t ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j))) •
            gradient (correctorProfile D p k) ξ := by
  classical
  have hsum : gradient (profileSum D p M t) ξ =
      ∑ k ∈ Finset.range (M + 1), t ^ k • gradient (correctorProfile D p k) ξ := by
    change gradient (fun η => ∑ k ∈ Finset.range (M + 1),
      t ^ k * correctorProfile D p k η) ξ = _
    simp only [gradient, fderiv_fun_sum (fun k _ => (hgrad k).const_mul (t ^ k)),
      fderiv_const_mul (hgrad _), map_sum, map_smul]
  have hcurrent : (∑ l ∈ Finset.range (M + 1), t ^ l • current D p l ξ) =
      ∑ k ∈ Finset.range (M + 1),
        (t ^ k * ∑ j ∈ Finset.range (M - k + 1),
          t ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j)) •
            gradient (correctorProfile D p k) ξ := by
    simp only [current, Finset.smul_sum, smul_smul]
    have heq : ∀ l ∈ Finset.range (M + 1), ∀ k ∈ Finset.range (l + 1),
        t ^ l = t ^ k * t ^ (l - k) := by
      intro l _ k hk
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    simp_rw [Finset.mul_sum, Finset.sum_smul]
    calc
      _ = ∑ l ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (l + 1),
          (t ^ k * (t ^ (l - k) *
            eval (WithLp.ofLp ξ) (weightPoly D.P (l - k)))) •
              gradient (correctorProfile D p k) ξ := by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro k hk
        rw [heq l hl k hk, mul_assoc]
      _ = _ := by
        rw [Finset.sum_range_diag_flip (M + 1) (fun k j =>
          (t ^ k * (t ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j))) •
            gradient (correctorProfile D p k) ξ)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [show M + 1 - k = M - k + 1 by
          have := Finset.mem_range.mp hk
          omega]
  rw [vectorRemainder, hsum, hcurrent, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_sub, sub_smul, smul_smul, mul_comm (weight V t ξ)]

/-- On the rescaled neck the weighted profile gradient is the truncated current plus
`vectorRemainder`. After division by the absolute leading profile derivative, the norm of the
remainder is bounded by a constant times `(√ε)^(M+1) * (1 + ‖ξ‖)^m * exp(modelPhase V ξ / 8)` for
some `m` at each order `M`. -/
theorem vector_remainder {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C : ℝ, ∃ m : ℕ, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r →
        weight V (Real.sqrt (ε : ℝ)) ξ •
            gradient (profileSum (saddleCorrectorData V hS) p M (Real.sqrt (ε : ℝ))) ξ =
          (∑ l ∈ Finset.range (M + 1), (Real.sqrt (ε : ℝ)) ^ l •
            current (saddleCorrectorData V hS) p l ξ) +
              vectorRemainder V (saddleCorrectorData V hS) p M (Real.sqrt (ε : ℝ)) ξ ∧
        ‖vectorRemainder V (saddleCorrectorData V hS) p M (Real.sqrt (ε : ℝ)) ξ‖ /
            |leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫| ≤
          C * (Real.sqrt (ε : ℝ)) ^ (M + 1) * (1 + ‖ξ‖) ^ m *
            Real.exp (modelPhase V ξ / 8) := by
  classical
  obtain ⟨hS, hgrad⟩ := hasGradientAt_correctorProfile V
  choose A hA using weight_remainder V r
  refine ⟨hS, fun p hp M => ?_⟩
  let D := saddleCorrectorData V hS
  choose B hB n hR using fun k => evalVec_growth (correctorField D p k)
  let s := Finset.range (M + 1)
  let m := ∑ k ∈ s, (3 * (M - k + 1) + n k)
  let C := ∑ k ∈ s, |A (M - k)| * B k
  refine ⟨C, m, fun ε ξ hneck => ⟨?_, ?_⟩⟩
  · simp only [vectorRemainder, add_sub_cancel]
  · let δ := Real.sqrt (ε : ℝ)
    let x := 1 + ‖ξ‖
    let E := Real.exp (modelPhase V ξ / 8)
    let f := leadingProfileDeriv D.lam ⟪D.e, ξ⟫
    have hδ : 0 ≤ δ := Real.sqrt_nonneg _
    have hx : 1 ≤ x := le_add_of_nonneg_right (norm_nonneg _)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hf : 0 < |f| := by
      apply abs_pos.mpr
      exact neg_ne_zero.mpr (mul_ne_zero
        (Real.sqrt_pos.mpr (div_pos D.lam_pos (mul_pos (by norm_num) Real.pi_pos))).ne'
        (Real.exp_ne_zero _))
    have hdiff (k : ℕ) : DifferentiableAt ℝ (correctorProfile D p k) ξ :=
      (hgrad p hp k ξ).differentiableAt
    have hterm (k : ℕ) (hk : k ∈ s) :
        ‖(δ ^ k * (weight V δ ξ - ∑ j ∈ Finset.range (M - k + 1),
          δ ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j))) •
            gradient (correctorProfile D p k) ξ‖ ≤
          |f| * (|A (M - k)| * B k * δ ^ (M + 1) * x ^ m * E) := by
      have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hBk : 0 ≤ B k := hB k
      have hpowers : δ ^ k * δ ^ (M - k + 1) = δ ^ (M + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hexp : 3 * (M - k + 1) + n k ≤ m :=
        Finset.single_le_sum (f := fun j => 3 * (M - j + 1) + n j)
          (fun j _ => Nat.zero_le _) hk
      have hxp : x ^ (3 * (M - k + 1)) * x ^ n k ≤ x ^ m := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hx hexp
      have hw : |weight V δ ξ - ∑ j ∈ Finset.range (M - k + 1),
          δ ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j)| ≤
          |A (M - k)| * δ ^ (M - k + 1) * x ^ (3 * (M - k + 1)) * E := by
        calc
          _ ≤ A (M - k) * δ ^ (M - k + 1) * x ^ (3 * (M - k + 1)) * E :=
            hA (M - k) ε ξ hneck
          _ ≤ _ := by
            gcongr
            exact le_abs_self _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _),
        (hgrad p hp k ξ).gradient, norm_smul, Real.norm_eq_abs]
      change δ ^ k * |weight V δ ξ - _| * (|f| * ‖evalVec _ ξ‖) ≤ _
      calc
        _ ≤ δ ^ k *
            (|A (M - k)| * δ ^ (M - k + 1) * x ^ (3 * (M - k + 1)) * E) *
              (|f| * (B k * x ^ n k)) := by
          gcongr
          exact hR k ξ
        _ = |f| * (|A (M - k)| * B k *
            (δ ^ k * δ ^ (M - k + 1)) *
              (x ^ (3 * (M - k + 1)) * x ^ n k) * E) := by ring
        _ ≤ _ := by
          rw [hpowers]
          gcongr
    have hbound : ‖vectorRemainder V D p M δ ξ‖ ≤
        |f| * (C * δ ^ (M + 1) * x ^ m * E) := by
      rw [vectorRemainder_eq_sum V D p M δ ξ hdiff]
      calc
        _ ≤ ∑ k ∈ s, ‖(δ ^ k * (weight V δ ξ -
            ∑ j ∈ Finset.range (M - k + 1),
              δ ^ j * eval (WithLp.ofLp ξ) (weightPoly D.P j))) •
                gradient (correctorProfile D p k) ξ‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ s, |f| * (|A (M - k)| * B k * δ ^ (M + 1) * x ^ m * E) :=
          Finset.sum_le_sum hterm
        _ = _ := by simp only [C, Finset.mul_sum, Finset.sum_mul]
    exact (div_le_iff₀ hf).mpr (by simpa only [mul_comm _ |f|] using hbound)

end EyringKramer.CorrectorAnalysis

end
