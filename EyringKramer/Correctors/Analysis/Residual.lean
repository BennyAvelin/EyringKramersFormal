/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.ModelMeasure
import EyringKramer.Correctors.Analysis.Pairing
import EyringKramer.Correctors.Analysis.Source
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # The corrector residual on the unit energy ball

The vector remainder and the exponentially small cutoff source and patch terms control the trial
energy pairing uniformly on the unit ball of the two-terminal Dirichlet space.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace EyringKramer.CorrectorAnalysis

/-- At each truncation order `M`, the squared trial energy pairing against a test in `MemVD` of
energy at most one is bounded by a constant times `ε^(M+1) * saddleK V ε`, uniformly for
`0 < ε ≤ 1`. -/
theorem trial_residual {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε v g → energyForm V ε g g ≤ 1 →
        |energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) g| ^ 2 ≤
          C * (ε : ℝ) ^ (M + 1) * saddleK V ε := by
  obtain ⟨hS, hidentity⟩ := pairing_identity_memVD V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hremainder⟩ := remainder_pairing_bound V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hsource⟩ := source_pairing_exponential V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hpatch⟩ := patch_pairing_bound V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, _, hmass, _, _, hscale⟩ := model_measure V
  refine ⟨hS, fun p hp M => ?_⟩
  obtain ⟨Cr, hr⟩ := hremainder p hp M
  obtain ⟨cs, hcs, hs⟩ := hsource p hp
  obtain ⟨Cs, hs⟩ := hs M
  obtain ⟨cp, hcp, hb⟩ := hpatch p hp
  obtain ⟨Cp, hb⟩ := hb M
  let m := M + 1
  let F (c : ℝ) := (m.factorial : ℝ) / c ^ m
  let C := 3 * (Cr ^ 2 + |Cs| * F cs + Cp ^ 2 * F (2 * cp))
  refine ⟨C, fun ε v g hv hg => ?_⟩
  let D := saddleCorrectorData V hS
  let K := saddleK V ε
  let E := energyForm V ε g g
  let R := remainderPairing V r ς χs χy D p M ε g
  let S := ∫ x, cutoffSource V r ς χs χy D p M ε x * v x ∂gibbs V ε
  let P := energyForm V ε (patch Z χs χy D p M ε) g
  have hε := noise_pos ε
  have hK : 0 ≤ K := by
    change 0 ≤ saddleK V ε
    rw [hscale]
    positivity
  have hE : 0 ≤ E :=
    mul_nonneg hε.le (integral_nonneg fun _ => real_inner_self_nonneg)
  -- The source and patch exponential rates both give the required power of ε.
  have hexp (c : ℝ) (hc : 0 < c) : Real.exp (-c / (ε : ℝ)) ≤ F c * (ε : ℝ) ^ m := by
    have h := TauCeti.pow_mul_exp_neg_mul_le hc (inv_nonneg.mpr hε.le) m
    rw [inv_pow, ← div_eq_mul_inv, inv_mul_eq_div, div_le_iff₀ (pow_pos hε m)] at h
    exact h
  have hR : |R| ^ 2 ≤ Cr ^ 2 * (ε : ℝ) ^ m * K * E := by
    have h : |R| ^ 2 ≤
        (Cr * (Real.sqrt (ε : ℝ)) ^ m * Real.sqrt K * Real.sqrt E) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg R) (hr ε v g hv) 2
    have hδsq : ((Real.sqrt (ε : ℝ)) ^ m) ^ 2 = (ε : ℝ) ^ m := by
      rw [← pow_mul, Nat.mul_comm m 2, pow_mul, Real.sq_sqrt hε.le]
    simpa only [mul_pow, hδsq, Real.sq_sqrt hK, Real.sq_sqrt hE] using h
  have hS' : |S| ^ 2 ≤ |Cs| * F cs * (ε : ℝ) ^ m * K * E := by
    calc
      _ ≤ Cs * Real.exp (-cs / (ε : ℝ)) * K * E := hs ε v g hv
      _ ≤ |Cs| * (F cs * (ε : ℝ) ^ m) * K * E := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_abs_self _) (hexp cs hcs) (Real.exp_nonneg _) (abs_nonneg _)) hK) hE
      _ = _ := by ring
  have hP : |P| ^ 2 ≤ Cp ^ 2 * F (2 * cp) * (ε : ℝ) ^ m * K * E := by
    have h := pow_le_pow_left₀ (abs_nonneg P) (hb ε v g hv).2 2
    have hexp_sq : Real.exp (-cp / (ε : ℝ)) ^ 2 = Real.exp (-(2 * cp) / (ε : ℝ)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hE, hexp_sq] at h
    calc
      _ ≤ Cp ^ 2 * Real.exp (-(2 * cp) / (ε : ℝ)) * K * E := h
      _ ≤ Cp ^ 2 * (F (2 * cp) * (ε : ℝ) ^ m) * K * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hexp _ (mul_pos two_pos hcp)) (sq_nonneg _)) hK) hE
      _ = _ := by ring
  have hsplit : |R + S + P| ^ 2 ≤ 3 * (|R| ^ 2 + |S| ^ 2 + |P| ^ 2) := by
    simp only [sq_abs]
    nlinarith only [sq_nonneg (R - S), sq_nonneg (R - P), sq_nonneg (S - P)]
  rw [(hidentity p hp M ε v g hv).2]
  calc
    |R + S + P| ^ 2 ≤ 3 * (|R| ^ 2 + |S| ^ 2 + |P| ^ 2) := hsplit
    _ ≤ 3 * (Cr ^ 2 * (ε : ℝ) ^ m * K * E + |Cs| * F cs * (ε : ℝ) ^ m * K * E +
        Cp ^ 2 * F (2 * cp) * (ε : ℝ) ^ m * K * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hR hS') hP) (by norm_num)
    _ = (C * (ε : ℝ) ^ m * K) * E := by dsimp only [C]; ring
    _ ≤ C * (ε : ℝ) ^ m * K := by
      apply mul_le_of_le_one_right _ hg
      have hF (c : ℝ) (hc : 0 < c) : 0 ≤ F c :=
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc.le _)
      have := hF cs hcs
      have := hF (2 * cp) (mul_pos two_pos hcp)
      dsimp only [C]
      positivity

end EyringKramer.CorrectorAnalysis
