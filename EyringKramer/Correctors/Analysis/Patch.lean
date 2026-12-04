/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.GradientSplitting
import EyringKramer.Correctors.Analysis.ProfileTail
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.L1Norm

/-! # The longitudinal, transverse and exterior corrector patches

The longitudinal transition uses the full Gaussian tail of the corrector profile. The transverse
transition and exterior separator gradient use positive potential gaps above the saddle height.
Together these bounds make the patch energy exponentially small.
-/

public noncomputable section

open Set Filter MvPolynomial
open scoped Topology RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- Either well-A orientation has unit absolute value. -/
private theorem abs_orientation_eq_one {V : EKPotential d} {ς : ℝ}
    (hς : IsWellAOrientation V ς) : |ς| = 1 := by
  rcases hς.1 with h | h <;> simp only [h, abs_one, abs_neg]

/-- A neck at an admissible scale lies in every larger neck box. -/
private theorem neck_subset_neckBox (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) {R : ℝ} (hR : (r : ℝ) < R) :
    neck V r ⊆ neckBox V R := by
  intro x hx
  have hr := r.property.pos
  exact ⟨hx.1.trans (by linarith only [hR, hr]),
    hx.2.trans (by linarith only [hR, hr])⟩

private theorem abs_eval_scaledPoint_le (V : EKPotential d) (P : MvPolynomial (Fin d) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x - V.z‖ ≤ B) :
    |eval (WithLp.ofLp (scaledPoint V ε x)) P| ≤
      P.l1Norm * (1 + B) ^ P.totalDegree * (ε : ℝ) ^ (-(P.totalDegree : ℤ)) := by
  have hroot := Real.sqrt_pos.mpr (noise_pos ε)
  have heps_root : (ε : ℝ) ≤ Real.sqrt (ε : ℝ) := by
    calc
      (ε : ℝ) = Real.sqrt (ε : ℝ) * Real.sqrt (ε : ℝ) :=
        (Real.mul_self_sqrt (noise_pos ε).le).symm
      _ ≤ Real.sqrt (ε : ℝ) :=
        mul_le_of_le_one_left hroot.le (Real.sqrt_le_one.mpr (noise_le_one ε))
  have hinv := (inv_le_inv₀ hroot (noise_pos ε)).mpr heps_root
  have hinv_one : 1 ≤ (ε : ℝ)⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ zero_lt_one (noise_pos ε)).mpr (noise_le_one ε)
  have hnorm : ‖WithLp.ofLp (scaledPoint V ε x)‖ ≤ ‖scaledPoint V ε x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le _ i
  have hscaled : ‖scaledPoint V ε x‖ ≤ B * (ε : ℝ)⁻¹ := by
    rw [scaledPoint, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hroot.le), mul_comm B]
    exact mul_le_mul hinv hx (norm_nonneg _) (inv_nonneg.mpr (noise_pos ε).le)
  have hmax : max 1 ‖WithLp.ofLp (scaledPoint V ε x)‖ ≤ (1 + B) * (ε : ℝ)⁻¹ := by
    rw [add_mul, one_mul]
    exact max_le (hinv_one.trans (le_add_of_nonneg_right (by positivity)))
      ((hnorm.trans hscaled).trans (le_add_of_nonneg_left (by positivity)))
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ P.l1Norm * max 1 ‖WithLp.ofLp (scaledPoint V ε x)‖ ^ P.totalDegree :=
      P.norm_eval_le_l1Norm_mul_max_one_pow _
    _ ≤ P.l1Norm * ((1 + B) * (ε : ℝ)⁻¹) ^ P.totalDegree :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
        hmax _) P.l1Norm_nonneg
    _ = _ := by rw [mul_pow, inv_pow, zpow_neg, zpow_natCast, mul_assoc]

private theorem exists_profileSum_step_bound (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x - V.z‖ ≤ B → b ≤ |saddleS V x| →
      |profileSum (saddleCorrectorData V hS) p M (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) -
          (if saddleS V x ≤ 0 then 1 else 0)| ≤
        C * (ε : ℝ) ^ (-(κ : ℤ)) *
          Real.exp (-saddleLongQuad V (saddleS V x) / (ε : ℝ)) := by
  obtain ⟨C₀, κ₀, htail⟩ := leading_profile_tail (saddleLam V) b hS.1 hb
  let κ := max κ₀ ((Finset.range M).sup fun k => (p (k + 1)).totalDegree)
  let A (k : ℕ) := Real.sqrt (saddleLam V / (2 * Real.pi)) *
    ((p (k + 1)).l1Norm * (1 + B) ^ (p (k + 1)).totalDegree)
  refine ⟨|C₀| + ∑ k ∈ Finset.range M, A k, κ, fun ε x hx hs => ?_⟩
  let E := Real.exp (-saddleLongQuad V (saddleS V x) / (ε : ℝ))
  let P := (ε : ℝ) ^ (-(κ : ℤ))
  let t := Real.sqrt (ε : ℝ)
  let ξ := scaledPoint V ε x
  let D := saddleCorrectorData V hS
  have hzpow {n : ℕ} (hn : n ≤ κ) : (ε : ℝ) ^ (-(n : ℤ)) ≤ P :=
    zpow_le_zpow_right_of_le_one₀ (noise_pos ε) (noise_le_one ε)
      (neg_le_neg (Int.ofNat_le.mpr hn))
  have hinner : ⟪D.e, ξ⟫ = saddleS V x / t := by
    change ⟪saddleAxis V, t⁻¹ • (x - V.z)⟫ = _
    rw [inner_smul_right, ← saddleS, div_eq_mul_inv, mul_comm]
  have hphase : -(D.lam * (saddleS V x / t) ^ 2 / 2) =
      -saddleLongQuad V (saddleS V x) / (ε : ℝ) := by
    dsimp only [D, saddleCorrectorData, t]
    rw [div_pow, Real.sq_sqrt (noise_pos ε).le, saddleLongQuad]
    ring
  have hlead : |leadingProfile D.lam ⟪D.e, ξ⟫ - (if saddleS V x ≤ 0 then 1 else 0)| ≤
      |C₀| * P * E := by
    rw [hinner]
    have h := htail ε (saddleS V x) hs
    have hexp : -(saddleLam V * saddleS V x ^ 2 / 2) =
        -saddleLongQuad V (saddleS V x) := by unfold saddleLongQuad; ring
    rw [hexp] at h
    change _ ≤ |C₀| * P * E
    apply h.trans
    calc
      C₀ * (ε : ℝ) ^ (-(κ₀ : ℤ)) * E ≤ |C₀| * (ε : ℝ) ^ (-(κ₀ : ℤ)) * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_nonneg (noise_pos ε).le _))
          (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hzpow (le_max_left _ _)) (abs_nonneg _)) (by positivity)
  have hterms (k : ℕ) (hk : k ∈ Finset.range M) :
      |t ^ (k + 1) * correctorProfile D p (k + 1) ξ| ≤ A k * P * E := by
    have hn : (p (k + 1)).totalDegree ≤ κ :=
      (Finset.le_sup (f := fun j => (p (j + 1)).totalDegree) hk).trans (le_max_right _ _)
    have hcoef := abs_eval_scaledPoint_le V (p (k + 1)) hB ε x hx
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht₁ : t ≤ 1 := Real.sqrt_le_one.mpr (noise_le_one ε)
    have hderiv : |leadingProfileDeriv D.lam ⟪D.e, ξ⟫| =
        Real.sqrt (saddleLam V / (2 * Real.pi)) * E := by
      rw [leadingProfileDeriv, hinner, hphase, abs_neg, abs_of_nonneg (by positivity)]
      rfl
    simp only [correctorProfile, Nat.add_one_ne_zero, ite_false, abs_mul,
      abs_of_nonneg (pow_nonneg ht _), hderiv]
    calc
      _ ≤ 1 * (Real.sqrt (saddleLam V / (2 * Real.pi)) * E *
          (((p (k + 1)).l1Norm * (1 + B) ^ (p (k + 1)).totalDegree) * P)) := by
        apply mul_le_mul (pow_le_one₀ ht ht₁) _ (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_left (hcoef.trans (mul_le_mul_of_nonneg_left
          (hzpow hn) (mul_nonneg (p (k + 1)).l1Norm_nonneg (by positivity)))) (by positivity)
      _ = _ := by dsimp only [A]; ring
  change |profileSum D p M t ξ - (if saddleS V x ≤ 0 then 1 else 0)| ≤ _ * P * E
  rw [profileSum, Finset.sum_range_succ']
  have hzero : correctorProfile D p 0 ξ = leadingProfile D.lam ⟪D.e, ξ⟫ := by
    rw [correctorProfile, ite_eq_left rfl]
  rw [pow_zero, one_mul, hzero]
  rw [add_sub_assoc]
  calc
    _ ≤ |∑ k ∈ Finset.range M, t ^ (k + 1) * correctorProfile D p (k + 1) ξ| +
        |leadingProfile D.lam ⟪D.e, ξ⟫ - (if saddleS V x ≤ 0 then 1 else 0)| :=
      abs_add_le _ _
    _ ≤ (∑ k ∈ Finset.range M, A k * P * E) + |C₀| * P * E :=
      add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterms)) hlead
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul, add_mul, add_comm]

private theorem exists_neck_displacement_bound (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ neck V r, ‖x - V.z‖ ≤ B := by
  have hS := (saddle_precision_posDef V).1
  obtain ⟨R, hR, hpotential⟩ := r.property.potential_bounds
  obtain ⟨c, hc, B₀, hlower⟩ := V.isEKPotential.quadratic_lower
  let L := Real.sqrt (max 0 ((V.U V.z + 9 / 8 * (r : ℝ) + B₀) / c))
  refine ⟨L + ‖V.z‖, by positivity, fun x hx => ?_⟩
  have hxR : x ∈ neckBox V R := neck_subset_neckBox V r hR hx
  have hg : 0 ≤ saddleLongQuad V (saddleS V x) :=
    mul_nonneg (half_pos hS.1).le (sq_nonneg _)
  have hU := (hpotential x hxR).2
  have hn : ‖x‖ ≤ L := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ (le_max_right 0 _)
    apply (le_div_iff₀ hc).mpr
    linarith only [hlower x, hU, hx.2, hg]
  exact (norm_sub_le _ _).trans (add_le_add_left hn ‖V.z‖)

private theorem exists_scaled_profile_bound (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
    (M : ℕ) (ς : ℝ) (hς : |ς| = 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x - V.z‖ ≤ B →
      |orientedProfile (saddleCorrectorData V hS) p M ς (Real.sqrt (ε : ℝ))
        (scaledPoint V ε x)| +
        ‖gradient (profileSum (saddleCorrectorData V hS) p M (Real.sqrt (ε : ℝ)))
          (scaledPoint V ε x)‖ ≤ C * (ε : ℝ) ^ (-(κ : ℤ)) := by
  classical
  let D := saddleCorrectorData V hS
  let a := Real.sqrt (D.lam / (2 * Real.pi))
  let R (k : ℕ) : MvPolynomial (Fin d) ℝ := ∑ i, correctorField D p k i ^ 2
  let A (P : MvPolynomial (Fin d) ℝ) := P.l1Norm * (1 + B) ^ P.totalDegree
  let κ := (Finset.range (M + 1)).sup fun k => max (p k).totalDegree (R k).totalDegree
  let C₁ (k : ℕ) := 1 + a * A (p k)
  let C₂ (k : ℕ) := a * (1 + A (R k))
  have hA (P : MvPolynomial (Fin d) ℝ) : 0 ≤ A P := by
    exact mul_nonneg P.l1Norm_nonneg (pow_nonneg (by positivity) _)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hlead (s : ℝ) : |leadingProfile D.lam s| ≤ 1 := by
    rw [leadingProfile, abs_of_nonneg (mul_nonneg ha
      (MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le)),
      ← profile_gaussian_mass D.lam_pos]
    exact mul_le_mul_of_nonneg_left
      (MeasureTheory.setIntegral_le_integral (profile_gaussian_integrable D.lam_pos)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)) ha
  have hf (s : ℝ) : |leadingProfileDeriv D.lam s| ≤ a := by
    rw [leadingProfileDeriv, abs_neg, abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (mul_nonneg D.lam_pos.le (sq_nonneg _)) (by norm_num))))
  obtain ⟨_, hgrad⟩ := hasGradientAt_correctorProfile V
  refine ⟨|(1 - ς) / 2| + ∑ k ∈ Finset.range (M + 1), C₁ k +
    ∑ k ∈ Finset.range (M + 1), C₂ k, κ, fun ε x hx => ?_⟩
  let P := (ε : ℝ) ^ (-(κ : ℤ))
  let t := Real.sqrt (ε : ℝ)
  let ξ := scaledPoint V ε x
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 := Real.sqrt_le_one.mpr (noise_le_one ε)
  have hP : 1 ≤ P := by
    simpa only [zpow_zero] using zpow_le_zpow_right_of_le_one₀
      (noise_pos ε) (noise_le_one ε) (show -(κ : ℤ) ≤ 0 by omega)
  have heval (Q : MvPolynomial (Fin d) ℝ) (hQ : Q.totalDegree ≤ κ) :
      |eval (WithLp.ofLp ξ) Q| ≤ A Q * P := by
    apply (abs_eval_scaledPoint_le V Q hB ε x hx).trans
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right_of_le_one₀ (noise_pos ε) (noise_le_one ε)
        (neg_le_neg (Int.ofNat_le.mpr hQ))) (hA Q)
  have hdeg (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      max (p k).totalDegree (R k).totalDegree ≤ κ :=
    Finset.le_sup (f := fun j => max (p j).totalDegree (R j).totalDegree) hk
  have hh (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      |correctorProfile D p k ξ| ≤ C₁ k * P := by
    by_cases hk₀ : k = 0
    · rw [correctorProfile, ite_eq_left hk₀]
      exact (hlead _).trans
        ((le_add_of_nonneg_right (mul_nonneg ha (hA _))).trans
          (le_mul_of_one_le_right (add_nonneg zero_le_one (mul_nonneg ha (hA _))) hP))
    · rw [correctorProfile, ite_eq_right hk₀, abs_mul]
      calc
        _ ≤ a * (A (p k) * P) := mul_le_mul (hf _)
          (heval _ ((le_max_left _ _).trans (hdeg k hk))) (abs_nonneg _) ha
        _ ≤ C₁ k * P := by
          dsimp only [C₁]
          calc
            _ = (a * A (p k)) * P := (mul_assoc _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hP)
  have hvec (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      ‖evalVec (correctorField D p k) ξ‖ ≤ (1 + A (R k)) * P := by
    have heq : eval (WithLp.ofLp ξ) (R k) = ‖evalVec (correctorField D p k) ξ‖ ^ 2 := by
      simp only [R, map_sum, map_pow, EuclideanSpace.real_norm_sq_eq, evalVec]
    have hb := heval (R k) ((le_max_right _ _).trans (hdeg k hk))
    rw [heq, abs_of_nonneg (sq_nonneg _)] at hb
    have hn : ‖evalVec (correctorField D p k) ξ‖ ≤
        1 + ‖evalVec (correctorField D p k) ξ‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖evalVec (correctorField D p k) ξ‖ - 1)]
    calc
      _ ≤ 1 + A (R k) * P := hn.trans (add_le_add le_rfl hb)
      _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add hP le_rfl
  have hprofile : |profileSum D p M t ξ| ≤ (∑ k ∈ Finset.range (M + 1), C₁ k) * P := by
    unfold profileSum
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht₁)).trans (hh k hk)
  have hgradient : ‖gradient (profileSum D p M t) ξ‖ ≤
      (∑ k ∈ Finset.range (M + 1), C₂ k) * P := by
    rw [gradient_profileSum_eq D p M t ξ (fun k => hgrad p hp k ξ), Finset.smul_sum]
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (pow_nonneg ht _),
      mul_left_comm |leadingProfileDeriv D.lam ⟪D.e, ξ⟫|]
    calc
      _ ≤ |leadingProfileDeriv D.lam ⟪D.e, ξ⟫| * ‖evalVec (correctorField D p k) ξ‖ :=
        mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (pow_le_one₀ ht ht₁)
      _ ≤ a * ((1 + A (R k)) * P) := mul_le_mul (hf _) (hvec k hk) (norm_nonneg _) ha
      _ = C₂ k * P := (mul_assoc _ _ _).symm
  have horiented : |orientedProfile D p M ς t ξ| ≤
      |(1 - ς) / 2| * P + (∑ k ∈ Finset.range (M + 1), C₁ k) * P := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, hς, one_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) hP) hprofile
  exact (add_le_add horiented hgradient).trans_eq (by ring)

/-- In the neck where the longitudinal cutoff gradient is nonzero, the separator profile equals the
Heaviside step and the longitudinal quadratic form is at least `r / 16`. The corrector mismatch
decays at the full longitudinal Gaussian rate up to a power of `ε⁻¹`. Its Gibbs-weighted square
decays with the sum of the longitudinal and transverse quadratic forms plus the saddle remainder,
which is at least `7 / 8` of the quadratic sum. -/
theorem patch_longitudinal {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (_hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ)
    (hq : IsNeckProfile (neckj V r) q) (_Z : Separator V Tm r ς q)
    (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ x ∈ neck V r,
        gradient (longitudinalCutoff V χs) x ≠ 0 →
        q (ς * saddleS V x) = (if ς * saddleS V x ≤ 0 then 1 else 0) ∧
        r / 16 ≤ saddleLongQuad V (saddleS V x) ∧
        |orientedProfile (saddleCorrectorData V hS) p M ς
          (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) - q (ς * saddleS V x)| ≤
          C * (ε : ℝ) ^ (-(κ : ℤ)) *
            Real.exp (-saddleLongQuad V (saddleS V x) / (ε : ℝ)) ∧
        7 / 8 * (saddleLongQuad V (saddleS V x) + saddleTransQuad V (saddleY V x)) ≤
          saddleLongQuad V (saddleS V x) + saddleTransQuad V (saddleY V x) + saddleRemainder V x ∧
        gibbsDensity V ε x *
          |orientedProfile (saddleCorrectorData V hS) p M ς
            (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) - q (ς * saddleS V x)| ^ 2 ≤
          C ^ 2 * (ε : ℝ) ^ (-(2 * (κ : ℤ))) * Real.exp (-V.U V.z / (ε : ℝ)) *
            Real.exp (-(saddleLongQuad V (saddleS V x) + saddleTransQuad V (saddleY V x) +
              saddleRemainder V x) / (ε : ℝ)) := by
  have hS := (saddle_precision_posDef V).1
  have hr := r.property.pos
  have hj : 0 < neckj V r :=
    Real.sqrt_pos.mpr (div_pos hr (mul_pos (by norm_num) hS.1))
  obtain ⟨R, hR, hrem, -⟩ := r.property.exists_box
  have hbox : neck V r ⊆ neckBox V R := neck_subset_neckBox V r hR
  obtain ⟨B, hB₀, hB⟩ := exists_neck_displacement_bound V r
  obtain ⟨_, _, _, _, _, _, hone, _, _, _⟩ := hχ
  obtain ⟨_, _, _, hqone, hqzero, _, _, _⟩ := hq
  refine ⟨hS, fun p _hp M => ?_⟩
  obtain ⟨C, κ, htail⟩ := exists_profileSum_step_bound V hS p M hj hB₀
  refine ⟨C, κ, fun ε x hx hgrad => ?_⟩
  let s := saddleS V x
  let g := saddleLongQuad V s
  let G := saddleTransQuad V (saddleY V x)
  let Rₓ := saddleRemainder V x
  have hs : neckj V r ≤ |s| := by
    by_contra! hsmall
    have hcont : Continuous (fun y => |saddleS V y|) := by unfold saddleS; fun_prop
    have hnear := hcont.continuousAt.eventually_lt continuousAt_const hsmall
    have hχnear : longitudinalCutoff V χs =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      hnear.mono fun y hy => hone (saddleS V y) hy.le
    exact hgrad (hχnear.gradient_eq.trans (gradient_fun_const _ _))
  have hςabs : |ς| = 1 := abs_orientation_eq_one hς
  have hsoriented : neckj V r ≤ |ς * s| := by rw [abs_mul, hςabs, one_mul]; exact hs
  have hqstep : q (ς * s) = (if ς * s ≤ 0 then 1 else 0) := by
    rcases le_abs.mp hsoriented with hright | hleft
    · rw [ite_eq_right (not_le.mpr (hj.trans_le hright)), hqzero _ hright]
    · have hleft' : ς * s ≤ -neckj V r := le_neg.mp hleft
      rw [ite_eq_left (hleft'.trans (neg_nonpos.mpr hj.le)), hqone _ hleft']
  have hgap : (r : ℝ) / 16 ≤ g := by
    apply le_of_not_gt
    intro hg
    have hsJ : s ∈ neckJ V r := hg
    rw [neckJ_eq_Ioo V hS.1] at hsJ
    exact (not_lt_of_ge hs) (abs_lt.mpr hsJ)
  have hqaffine : q (ς * s) = (1 - ς) / 2 + ς * (if s ≤ 0 then 1 else 0) := by
    have hsne : s ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hs
      exact (not_le.mpr hj) hs
    rw [hqstep]
    rcases hς.1 with h | h
    · simp only [h, one_mul, sub_self, zero_div, zero_add]
    · rw [h, neg_one_mul]
      rcases lt_or_gt_of_ne hsne with hn | hp
      · rw [ite_eq_left hn.le, ite_eq_right (not_le.mpr (neg_pos.mpr hn))]
        norm_num
      · rw [ite_eq_right hp.not_ge, ite_eq_left (neg_nonpos.mpr hp.le)]
        norm_num
  have herror :
      |orientedProfile (saddleCorrectorData V hS) p M ς
        (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) - q (ς * s)| ≤
        C * (ε : ℝ) ^ (-(κ : ℤ)) * Real.exp (-g / (ε : ℝ)) := by
    rw [orientedProfile, hqaffine, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hςabs, one_mul]
    exact htail ε x (hB x hx) hs
  have hRₓ : |Rₓ| ≤ (g + G) / 8 := hrem x (hbox hx)
  refine ⟨hqstep, hgap, herror, by linarith only [(abs_le.mp hRₓ).1], ?_⟩
  let E := Real.exp (-g / (ε : ℝ))
  let P := (ε : ℝ) ^ (-(κ : ℤ))
  have hP : P ^ 2 = (ε : ℝ) ^ (-(2 * (κ : ℤ))) := by
    rw [show -(2 * (κ : ℤ)) = -(κ : ℤ) * 2 by ring, zpow_mul]
    exact (zpow_natCast P 2).symm
  have hE : gibbsDensity V ε x * E ^ 2 =
      Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-(g + G + Rₓ) / (ε : ℝ)) := by
    rw [gibbsDensity, show E = Real.exp (-g / (ε : ℝ)) from rfl,
      ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [Rₓ, saddleRemainder, G, g, s]
    push_cast
    ring
  calc
    _ ≤ gibbsDensity V ε x * (C * P * E) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) herror 2)
        (gibbsDensity_pos V ε x).le
    _ = C ^ 2 * P ^ 2 * (gibbsDensity V ε x * E ^ 2) := by ring
    _ = _ := by rw [hP, hE, mul_assoc (C ^ 2 * (ε : ℝ) ^ (-(2 * (κ : ℤ))))]

/-- Within the neck, the nonzero term `(1 - cutoff) * deriv q` in the patch has longitudinal
quadratic form at most `r / 16` and transverse form at least `r / 2`. Where `transversePatch` is
nonzero, the corresponding bounds are `r / 4` and `r / 2`, and the potential is at least
`5 * r / 32` above the saddle height. On the whole neck, the profile and rescaled profile
gradient grow at most polynomially in `ε⁻¹` at each order. -/
theorem patch_transverse {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (_hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ)
    (hq : IsNeckProfile (neckj V r) q) (_Z : Separator V Tm r ς q)
    (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ x ∈ neck V r,
        (((1 - cutoff V χs χy x) * deriv q (ς * saddleS V x) ≠ 0 →
            saddleLongQuad V (saddleS V x) ≤ r / 16 ∧
              r / 2 ≤ saddleTransQuad V (saddleY V x)) ∧
          (transversePatch V ς q χs χy (saddleCorrectorData V hS) p M ε x ≠ 0 →
            saddleLongQuad V (saddleS V x) ≤ r / 4 ∧
              r / 2 ≤ saddleTransQuad V (saddleY V x) ∧
                5 * r / 32 ≤ V.U x - V.U V.z)) ∧
          |orientedProfile (saddleCorrectorData V hS) p M ς (Real.sqrt (ε : ℝ))
            (scaledPoint V ε x)| +
            ‖gradient (profileSum (saddleCorrectorData V hS) p M (Real.sqrt (ε : ℝ)))
              (scaledPoint V ε x)‖ ≤ C * (ε : ℝ) ^ (-(κ : ℤ)) := by
  have hS := (saddle_precision_posDef V).1
  have hr := r.property.pos
  have hjsq : (neckj V r) ^ 2 = (r : ℝ) / (8 * saddleLam V) :=
    Real.sq_sqrt (div_nonneg hr.le (mul_nonneg (by norm_num) hS.1.le))
  have hjcancel : saddleLam V * (neckj V r) ^ 2 = (r : ℝ) / 8 := by
    rw [hjsq]
    field_simp [hS.1.ne']
  have hςabs : |ς| = 1 := abs_orientation_eq_one hς
  obtain ⟨_, _, _, _, _, _, hsone, hszero, hyone, _⟩ := hχ
  obtain ⟨_, _, _, hqone, hqzero, _, _, _⟩ := hq
  have hproj (x : EuclideanSpace ℝ (Fin d)) :
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z) :
        EuclideanSpace ℝ (Fin d)) = saddleY V x := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hS.2.1]
    rfl
  have hGcont : Continuous (fun x => saddleTransQuad V (saddleY V x)) :=
    (continuous_saddleTransQuad V).comp (continuous_saddleY V)
  have hgradzero (x : EuclideanSpace ℝ (Fin d))
      (hx : saddleTransQuad V (saddleY V x) < (r : ℝ) / 2) :
      gradient (transverseCutoff V χy) x = 0 := by
    have hnear := hGcont.continuousAt.eventually_lt continuousAt_const hx
    have heq : transverseCutoff V χy =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      apply hnear.mono
      intro y hy
      exact hyone _ (by rw [hproj]; exact hy.le)
    exact heq.gradient_eq.trans (gradient_fun_const _ _)
  obtain ⟨R, hR, hpotential⟩ := r.property.potential_bounds
  obtain ⟨B, hB₀, hB⟩ := exists_neck_displacement_bound V r
  refine ⟨hS, fun p hp M => ?_⟩
  obtain ⟨C, κ, hbound⟩ := exists_scaled_profile_bound V hS p hp M ς hςabs hB₀
  refine ⟨C, κ, fun ε x hx => ⟨⟨?_, ?_⟩, hbound ε x (hB x hx)⟩⟩
  · intro hn
    have hderiv : deriv q (ς * saddleS V x) ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hs : |saddleS V x| ≤ neckj V r := by
      by_contra! hlarge
      have hlarge' : neckj V r < |ς * saddleS V x| := by
        rw [abs_mul, hςabs, one_mul]
        exact hlarge
      rcases lt_abs.mp hlarge' with hright | hleft
      · have heq : q =ᶠ[𝓝 (ς * saddleS V x)] fun _ => (0 : ℝ) := by
          apply (continuousAt_const.eventually_lt continuous_id.continuousAt hright).mono
          intro s hs
          exact hqzero s hs.le
        exact hderiv (heq.deriv_eq.trans (deriv_const _ _))
      · have hleft' : ς * saddleS V x < -neckj V r := lt_neg.mp hleft
        have heq : q =ᶠ[𝓝 (ς * saddleS V x)] fun _ => (1 : ℝ) := by
          apply (continuous_id.continuousAt.eventually_lt continuousAt_const hleft').mono
          intro s hs
          exact hqone s hs.le
        exact hderiv (heq.deriv_eq.trans (deriv_const _ _))
    have hsq : saddleS V x ^ 2 ≤ (neckj V r) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hg : saddleLongQuad V (saddleS V x) ≤ (r : ℝ) / 16 := by
      have h := mul_le_mul_of_nonneg_left hsq (half_pos hS.1).le
      unfold saddleLongQuad
      nlinarith only [h, hjcancel]
    refine ⟨hg, ?_⟩
    by_contra! hsmall
    have hχs : longitudinalCutoff V χs x = 1 := hsone _ hs
    have hχy : transverseCutoff V χy x = 1 := hyone _ (by rw [hproj]; exact hsmall.le)
    exact hn (by rw [cutoff, hχs, hχy, mul_one, sub_self, zero_mul])
  · intro hn
    have hsnonzero : longitudinalCutoff V χs x ≠ 0 := by
      intro hz
      exact hn (by rw [transversePatch, hz, zero_mul, zero_smul])
    have hgrad : gradient (transverseCutoff V χy) x ≠ 0 := by
      intro hz
      exact hn (by rw [transversePatch, hz, smul_zero])
    have hs : |saddleS V x| ≤ 2 * neckj V r := by
      by_contra! hlarge
      exact hsnonzero (hszero _ hlarge.le)
    have hsq : saddleS V x ^ 2 ≤ (2 * neckj V r) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hg : saddleLongQuad V (saddleS V x) ≤ (r : ℝ) / 4 := by
      have h := mul_le_mul_of_nonneg_left hsq (half_pos hS.1).le
      unfold saddleLongQuad
      nlinarith only [h, hjcancel]
    have hG : (r : ℝ) / 2 ≤ saddleTransQuad V (saddleY V x) := by
      by_contra! hsmall
      exact hgrad (hgradzero x hsmall)
    have hxR : x ∈ neckBox V R := neck_subset_neckBox V r hR hx
    have hU := (hpotential x hxR).1
    exact ⟨hg, hG, by linarith only [hU, hg, hG]⟩

open MeasureTheory in
/-- The separator gradient has compact support and vanishes outside the neck wherever the potential
lies less than `Z.δs` above the saddle height. The exterior patch energy is bounded by a constant
times `exp(-(V.U V.z + Z.δs)/ε)` at each truncation order. -/
theorem patch_exterior {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        (∃ K : Set (EuclideanSpace ℝ (Fin d)),
          IsCompact K ∧ (∀ x ∉ K, gradient Z.ζ x = 0)) ∧
        (∀ x ∉ neck V r, gradient Z.ζ x ≠ 0 → V.U V.z + Z.δs ≤ V.U x) ∧
        ∀ M : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
          (ε : ℝ) * (∫ x in (neck V r)ᶜ,
            ‖patch Z χs χy (saddleCorrectorData V hS) p M ε x‖ ^ 2 ∂gibbs V ε) ≤
              C * Real.exp (-(V.U V.z + Z.δs) / (ε : ℝ)) := by
  classical
  obtain ⟨hS, _⟩ := gradient_trial V Tm r hN ς hς q hq Z χs χy hχ
  let S := (neck V r)ᶜ
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖gradient Z.ζ x‖ ^ 2
  have hSmeas : MeasurableSet S := (isOpen_neck V r).measurableSet.compl
  have hcompact := Z.hasCompactSupport.gradient
  have hgap (x) (hx : x ∈ S) (hg : gradient Z.ζ x ≠ 0) : V.U V.z + Z.δs ≤ V.U x :=
    Z.tsupport_fderiv_diff_subset
      ⟨subset_tsupport _ (fun h => hg (TauCeti.gradient_eq_zero_iff.mpr h)), hx⟩
  have hF : IntegrableOn F S := by
    have hcont : Continuous F := (Z.contDiff.continuous_gradient (by simp)).norm.pow 2
    have hsupport : HasCompactSupport F := hcompact.mono fun x hx hg =>
      hx (by simp only [F, hg, norm_zero, zero_pow (by decide : 2 ≠ 0)])
    exact (hcont.integrable_of_hasCompactSupport hsupport).integrableOn
  refine ⟨hS, fun p _ => ⟨?_, hgap, fun M => ⟨∫ x in S, F x, ?_⟩⟩⟩
  · exact ⟨tsupport (gradient Z.ζ), hcompact, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  intro ε
  let w := Real.exp (-(V.U V.z + Z.δs) / (ε : ℝ))
  have hpatch : (∫ x in S,
      ‖patch Z χs χy (saddleCorrectorData V hS) p M ε x‖ ^ 2 ∂gibbs V ε) =
        ∫ x in S, F x ∂gibbs V ε :=
    setIntegral_congr_fun hSmeas fun x hx => by
      rw [patch, ite_eq_right (show x ∉ neck V r from hx)]
  have hρ : Measurable (fun x => ENNReal.ofReal (gibbsDensity V ε x)) :=
    ENNReal.measurable_ofReal.comp (continuous_gibbsDensity V ε).measurable
  rw [hpatch, gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hρ
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hSmeas]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul]
  calc
    _ ≤ ∫ x in S, gibbsDensity V ε x * F x :=
      mul_le_of_le_one_left (integral_nonneg fun x =>
        mul_nonneg (gibbsDensity_pos V ε x).le (sq_nonneg _)) (noise_le_one ε)
    _ ≤ ∫ x in S, w * F x := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x =>
        mul_nonneg (gibbsDensity_pos V ε x).le (sq_nonneg _))
        (hF.const_mul w) ?_
      filter_upwards [ae_restrict_mem hSmeas] with x hx
      by_cases hg : gradient Z.ζ x = 0
      · simp only [F, hg, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_rfl]
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (hgap x hx hg)) (noise_pos ε).le)) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, mul_comm w]

open MeasureTheory in
/-- The patch energy is bounded by `C * ε^(-κ) * exp(-(V.U V.z + σ)/ε)` for `0 < ε ≤ 1`. The gap
`σ > 0` is independent of truncation order, while `C` and `κ` may depend on the order. -/
theorem patch_energy {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ)
    (hq : IsNeckProfile (neckj V r) q) (Z : Separator V Tm r ς q)
    (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∃ σ : ℝ, 0 < σ ∧ ∀ M : ℕ, ∃ C : ℝ, ∃ κ : ℕ, ∀ ε : Ioc (0 : ℝ) 1,
        energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε)
          (patch Z χs χy (saddleCorrectorData V hS) p M ε) ≤
            C * (ε : ℝ) ^ (-(κ : ℤ)) * Real.exp (-(V.U V.z + σ) / (ε : ℝ)) := by
  classical
  obtain ⟨hS, ht⟩ := patch_transverse V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hl⟩ := patch_longitudinal V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, he⟩ := patch_exterior V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨B, _, hB⟩ := exists_neck_displacement_bound V r
  let E := EuclideanSpace ℝ (Fin d)
  let S := neck V r
  let K := Metric.closedBall V.z B
  have hK : IsCompact K := isCompact_closedBall _ _
  have hSK : S ⊆ K := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hB x hx
  have hfinite : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hSK) hK.measure_lt_top).ne
  have hs : ContDiff ℝ (⊤ : ℕ∞) (longitudinalCutoff V χs) := by
    exact hχ.1.comp ((innerSL ℝ (saddleAxis V)).contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hy : ContDiff ℝ (⊤ : ℕ∞) (transverseCutoff V χy) := by
    exact hχ.2.1.comp ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto.contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hqcont : Continuous (fun x : E => deriv q (ς * saddleS V x)) := by
    apply (hq.1.continuous_deriv (by simp)).comp
    unfold saddleS
    fun_prop
  obtain ⟨Lq, hLq⟩ := hK.exists_bound_of_continuousOn hqcont.continuousOn
  obtain ⟨Ls, hLs⟩ := hK.exists_bound_of_continuousOn
    (hs.continuous_gradient (by simp)).continuousOn
  obtain ⟨Ly, hLy⟩ := hK.exists_bound_of_continuousOn
    (hy.continuous_gradient (by simp)).continuousOn
  let L := |Lq| + |Ls| + |Ly| + 1
  have hL : 0 ≤ L := by positivity
  have hbounds (x : E) (hx : x ∈ S) :
      |deriv q (ς * saddleS V x)| ≤ L ∧
        ‖gradient (longitudinalCutoff V χs) x‖ ≤ L ∧
        ‖gradient (transverseCutoff V χy) x‖ ≤ L := by
    have h₁ := hLq x (hSK hx)
    have h₂ := hLs x (hSK hx)
    have h₃ := hLy x (hSK hx)
    rw [Real.norm_eq_abs] at h₁
    dsimp only [L]
    constructor
    · linarith only [h₁, le_abs_self Lq, abs_nonneg Ls, abs_nonneg Ly]
    constructor
    · linarith only [h₂, le_abs_self Ls, abs_nonneg Lq, abs_nonneg Ly]
    · linarith only [h₃, le_abs_self Ly, abs_nonneg Lq, abs_nonneg Ls]
  have hmeas : MeasurableSet S := (isOpen_neck V r).measurableSet
  obtain ⟨R, hR, hpotential⟩ := r.property.potential_bounds
  obtain ⟨R', hR', hrem, _⟩ := r.property.exists_box
  have hr := r.property.pos
  -- The remainder bound at the pure transverse point also gives nonnegativity of G.
  have hG (x : E) (hx : x ∈ S) : 0 ≤ saddleTransQuad V (saddleY V x) := by
    let y := saddleY V x
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (saddleY_mem_orthogonal V hS.2.1 x)
    have hzero : saddleS V (V.z + y) = 0 := by
      rw [saddleS, add_sub_cancel_left]
      exact horth
    have hY : saddleY V (V.z + y) = y := by
      rw [saddleY, hzero, zero_smul, sub_zero, add_sub_cancel_left]
    have hbox : V.z + y ∈ neckBox V R' := by
      constructor
      · simp only [hzero, saddleLongQuad, zero_pow (by decide : 2 ≠ 0), mul_zero]
        linarith only [hR', hr]
      · rw [hY]
        exact hx.2.trans (by linarith only [hR', hr])
    have h := hrem (V.z + y) hbox
    rw [hzero, hY, saddleLongQuad, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
    linarith only [h, abs_nonneg (saddleRemainder V (V.z + y))]
  have hςabs : |ς| = 1 := abs_orientation_eq_one hς
  let σ := min Z.δs ((r : ℝ) / 64)
  have hσ : 0 < σ := lt_min Z.δs_pos (div_pos hr (by norm_num))
  have hσr : σ ≤ (r : ℝ) / 64 := min_le_right _ _
  have hσe : σ ≤ Z.δs := min_le_left _ _
  refine ⟨hS, fun p hp => ⟨σ, hσ, fun M => ?_⟩⟩
  obtain ⟨Ct, kt, htrans⟩ := ht p hp M
  obtain ⟨Cl, kl, hlong⟩ := hl p hp M
  obtain ⟨Ce, hext⟩ := (he p hp).2.2 M
  let A := L ^ 2 + Cl ^ 2 * L ^ 2 + (|Ct| + 1) ^ 2 * L ^ 2
  have hA : 0 ≤ A := by positivity
  let Cn := 4 * A
  have hCn : 0 ≤ Cn := by positivity
  refine ⟨volume.real S * Cn + |Ce|, 2 * (kl + kt), fun ε => ?_⟩
  let P := (ε : ℝ) ^ (-((kl + kt : ℕ) : ℤ))
  let w := Real.exp (-(V.U V.z + σ) / (ε : ℝ))
  have hP : 1 ≤ P := by
    simpa only [zpow_zero] using zpow_le_zpow_right_of_le_one₀
      (noise_pos ε) (noise_le_one ε) (show -((kl + kt : ℕ) : ℤ) ≤ 0 by omega)
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hP₂ : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hpow (k : ℕ) (hk : k ≤ kl + kt) : (ε : ℝ) ^ (-(k : ℤ)) ≤ P :=
    zpow_le_zpow_right_of_le_one₀ (noise_pos ε) (noise_le_one ε) (by omega)
  have hPsq : P ^ 2 = (ε : ℝ) ^ (-((2 * (kl + kt) : ℕ) : ℤ)) := by
    rw [show -((2 * (kl + kt) : ℕ) : ℤ) = -((kl + kt : ℕ) : ℤ) * 2 by omega,
      zpow_mul]
    exact (zpow_natCast P 2).symm
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hρ (x : E) (hx : V.U V.z + σ ≤ V.U x) : gibbsDensity V ε x ≤ w :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hx) (noise_pos ε).le)
  -- Bound the three patch terms by one polynomial factor and one fixed energy gap.
  have hneck (x : E) (hx : x ∈ S) :
      gibbsDensity V ε x * ‖patch Z χs χy (saddleCorrectorData V hS) p M ε x‖ ^ 2 ≤
        Cn * P ^ 2 * w := by
    let e := orientedProfile (saddleCorrectorData V hS) p M ς
      (Real.sqrt (ε : ℝ)) (scaledPoint V ε x) - q (ς * saddleS V x)
    let a := ((1 - cutoff V χs χy x) * deriv q (ς * saddleS V x)) • (ς • saddleAxis V)
    let b := (e * transverseCutoff V χy x) • gradient (longitudinalCutoff V χs) x
    let c := transversePatch V ς q χs χy (saddleCorrectorData V hS) p M ε x
    have hcut : gradient (cutoff V χs χy) x =
        longitudinalCutoff V χs x • gradient (transverseCutoff V χy) x +
          transverseCutoff V χy x • gradient (longitudinalCutoff V χs) x :=
      TauCeti.gradient_fun_mul (hs.differentiable (by simp) x)
        (hy.differentiable (by simp) x)
    have hsplit : patch Z χs χy (saddleCorrectorData V hS) p M ε x = a + b + c := by
      rw [patch, ite_eq_left hx, hcut, smul_add, smul_smul, smul_smul]
      dsimp only [a, b, c, e, transversePatch]
      simp only [smul_smul]
      rw [mul_comm (longitudinalCutoff V χs x)]
      abel
    have hbds := hbounds x hx
    have hχs := hχ.2.2.2.2.1 (saddleS V x)
    have hχy := hχ.2.2.2.2.2.1
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))
    have hχsabs : |longitudinalCutoff V χs x| ≤ 1 := by
      change |χs (saddleS V x)| ≤ 1
      rw [abs_of_nonneg hχs.1]
      exact hχs.2
    have hχyabs : |transverseCutoff V χy x| ≤ 1 := by
      change |χy ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))| ≤ 1
      rw [abs_of_nonneg hχy.1]
      exact hχy.2
    have hχprod : cutoff V χs χy x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hχs.1 hχy.1,
        (mul_le_mul_of_nonneg_right hχs.2 hχy.1).trans
          (by simpa only [one_mul] using hχy.2)⟩
    have ha : gibbsDensity V ε x * ‖a‖ ^ 2 ≤ L ^ 2 * P ^ 2 * w := by
      by_cases hz : (1 - cutoff V χs χy x) * deriv q (ς * saddleS V x) = 0
      · simp only [a, hz, zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        positivity
      · obtain ⟨hg, hGx⟩ := (htrans ε x hx).1.1 hz
        have hxR : x ∈ neckBox V R := neck_subset_neckBox V r hR hx
        have hpot := (hpotential x hxR).1
        have hgap : V.U V.z + σ ≤ V.U x := by
          linarith only [hpot, hg, hGx, hσr, hr]
        have hnorm : ‖a‖ ≤ L := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hςabs, hS.2.1,
            mul_one, mul_one, abs_mul, abs_of_nonneg (sub_nonneg.mpr hχprod.2)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hχprod.1])).trans
            hbds.1
        calc
          _ ≤ w * L ^ 2 := mul_le_mul (hρ x hgap)
            (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) hw
          _ ≤ L ^ 2 * P ^ 2 * w := by
            nlinarith only [mul_le_mul_of_nonneg_left hP₂ (mul_nonneg (sq_nonneg L) hw)]
    have hb : gibbsDensity V ε x * ‖b‖ ^ 2 ≤ Cl ^ 2 * L ^ 2 * P ^ 2 * w := by
      by_cases hz : gradient (longitudinalCutoff V χs) x = 0
      · simp only [b, hz, smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        positivity
      · obtain ⟨_, hg, _, hphase, htail⟩ := hlong ε x hx hz
        have hgap : σ ≤ saddleLongQuad V (saddleS V x) +
            saddleTransQuad V (saddleY V x) + saddleRemainder V x := by
          linarith only [hphase, hg, hG x hx, hσr, hr]
        have hphaseexp : Real.exp (-V.U V.z / (ε : ℝ)) *
            Real.exp (-(saddleLongQuad V (saddleS V x) +
              saddleTransQuad V (saddleY V x) + saddleRemainder V x) / (ε : ℝ)) ≤ w := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          calc
            _ = -(V.U V.z + (saddleLongQuad V (saddleS V x) +
              saddleTransQuad V (saddleY V x) + saddleRemainder V x)) / (ε : ℝ) := by ring
            _ ≤ _ := div_le_div_of_nonneg_right (neg_le_neg (add_le_add le_rfl hgap))
              (noise_pos ε).le
        have htail' : gibbsDensity V ε x * |e| ^ 2 ≤ Cl ^ 2 * P ^ 2 * w := by
          apply htail.trans
          have hpp : (ε : ℝ) ^ (-(2 * (kl : ℤ))) ≤ P ^ 2 := by
            rw [show -(2 * (kl : ℤ)) = -(kl : ℤ) * 2 by ring, zpow_mul]
            exact pow_le_pow_left₀ (zpow_nonneg (noise_pos ε).le _)
              (hpow kl (Nat.le_add_right _ _)) 2
          calc
            _ = Cl ^ 2 * (ε : ℝ) ^ (-(2 * (kl : ℤ))) *
                (Real.exp (-V.U V.z / (ε : ℝ)) *
                  Real.exp (-(saddleLongQuad V (saddleS V x) +
                    saddleTransQuad V (saddleY V x) + saddleRemainder V x) / (ε : ℝ))) :=
              mul_assoc _ _ _
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpp (sq_nonneg _))
              hphaseexp (by positivity) (by positivity)
        have hnorm : ‖b‖ ^ 2 ≤ |e| ^ 2 * L ^ 2 := by
          dsimp only [b]
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have h := mul_le_mul (mul_le_of_le_one_right (abs_nonneg e)
            hχyabs) hbds.2.1
            (norm_nonneg _) (abs_nonneg _)
          exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (mul_pow _ _ _)
        calc
          _ ≤ gibbsDensity V ε x * (|e| ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm (gibbsDensity_pos V ε x).le
          _ = (gibbsDensity V ε x * |e| ^ 2) * L ^ 2 := (mul_assoc _ _ _).symm
          _ ≤ (Cl ^ 2 * P ^ 2 * w) * L ^ 2 :=
            mul_le_mul_of_nonneg_right htail' (sq_nonneg _)
          _ = _ := by ring
    have hc : gibbsDensity V ε x * ‖c‖ ^ 2 ≤ (|Ct| + 1) ^ 2 * L ^ 2 * P ^ 2 * w := by
      by_cases hz : c = 0
      · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        positivity
      · have hgap₀ := (htrans ε x hx).1.2 hz |>.2.2
        have hgap : V.U V.z + σ ≤ V.U x := by linarith only [hgap₀, hσr, hr]
        have hprof : |orientedProfile (saddleCorrectorData V hS) p M ς
            (Real.sqrt (ε : ℝ)) (scaledPoint V ε x)| ≤ |Ct| * P := by
          apply (le_add_of_nonneg_right (norm_nonneg _)).trans (htrans ε x hx).2 |>.trans
          exact mul_le_mul (le_abs_self Ct) (hpow kt (Nat.le_add_left _ _))
            (zpow_nonneg (noise_pos ε).le _) (abs_nonneg _)
        have hq₁ : |q (ς * saddleS V x)| ≤ 1 := by
          rw [abs_of_nonneg (hq.2.2.1 _).1]
          exact (hq.2.2.1 _).2
        have herr : |e| ≤ (|Ct| + 1) * P := by
          apply (abs_sub _ _).trans
          calc
            _ ≤ |Ct| * P + 1 := add_le_add hprof hq₁
            _ ≤ _ := by nlinarith only [hP]
        have hnorm : ‖c‖ ≤ (|Ct| + 1) * P * L := by
          dsimp only [c]
          rw [transversePatch, norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul
            ((mul_le_of_le_one_left (abs_nonneg e)
              hχsabs).trans herr)
            hbds.2.2 (norm_nonneg _) (by positivity)
        calc
          _ ≤ w * (((|Ct| + 1) * P * L) ^ 2) :=
            mul_le_mul (hρ x hgap) (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
              (sq_nonneg _) hw
          _ = _ := by ring
    have hnorm : ‖a + b + c‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
      have h₁ := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a + b) c) 2).trans
        add_sq_le
      have h₂ := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le
      linarith only [h₁, h₂, sq_nonneg ‖c‖]
    rw [hsplit]
    calc
      _ ≤ gibbsDensity V ε x * (4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm (gibbsDensity_pos V ε x).le
      _ = 4 * (gibbsDensity V ε x * ‖a‖ ^ 2 + gibbsDensity V ε x * ‖b‖ ^ 2 +
          gibbsDensity V ε x * ‖c‖ ^ 2) := by ring
      _ ≤ 4 * (L ^ 2 * P ^ 2 * w + Cl ^ 2 * L ^ 2 * P ^ 2 * w +
          (|Ct| + 1) ^ 2 * L ^ 2 * P ^ 2 * w) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (by norm_num)
      _ = _ := by dsimp only [Cn, A]; ring
  -- Integrate against Lebesgue measure after multiplying by the Gibbs density.
  let f : E → ℝ := fun x => gibbsDensity V ε x *
    ‖patch Z χs χy (saddleCorrectorData V hS) p M ε x‖ ^ 2
  let F : E → ℝ := fun x => gibbsDensity V ε x * ‖gradient Z.ζ x‖ ^ 2
  have hF : Integrable F := by
    have hcont : Continuous F := (continuous_gibbsDensity V ε).mul
      ((Z.contDiff.continuous_gradient (by simp)).norm.pow 2)
    have hcompact : HasCompactSupport F :=
      Z.hasCompactSupport.gradient.mono fun x hx hz =>
        hx (by simp only [F, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hdom : Integrable (S.piecewise (fun _ => Cn * P ^ 2 * w) F) :=
    ((integrableOn_const hfinite).integrable_indicator hmeas).add
      (hF.integrableOn.integrable_indicator hmeas.compl) |>.congr
        (ae_of_all _ fun x => (congrFun (indicator_add_compl_eq_piecewise (s := S) _ _) x))
  have hint : (∫ x, f x) ≤ volume.real S * (Cn * P ^ 2 * w) + ∫ x in Sᶜ, F x := by
    calc
      _ ≤ ∫ x, S.piecewise (fun _ => Cn * P ^ 2 * w) F x := by
        apply integral_mono_of_nonneg (ae_of_all _ fun x =>
          mul_nonneg (gibbsDensity_pos V ε x).le (sq_nonneg _)) hdom
        apply ae_of_all
        intro x
        by_cases hx : x ∈ S
        · rw [piecewise_eq_of_mem S _ _ hx]
          exact hneck x hx
        · rw [piecewise_eq_of_notMem S _ _ hx]
          simp only [F, patch, show x ∉ neck V r from hx, ite_false, le_rfl]
      _ = _ := by rw [integral_piecewise hmeas (integrableOn_const hfinite)
        hF.integrableOn, setIntegral_const, smul_eq_mul]
  have hρmeas : Measurable (fun x => ENNReal.ofReal (gibbsDensity V ε x)) :=
    ENNReal.measurable_ofReal.comp (continuous_gibbsDensity V ε).measurable
  have hid : energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε)
      (patch Z χs χy (saddleCorrectorData V hS) p M ε) = (ε : ℝ) * ∫ x, f x := by
    simp only [energyForm, real_inner_self_eq_norm_sq]
    rw [gibbs_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hρmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul, f]
    rfl
  have hext' : (ε : ℝ) * (∫ x in Sᶜ, F x) ≤ Ce *
      Real.exp (-(V.U V.z + Z.δs) / (ε : ℝ)) := by
    have h := hext ε
    have heq : (∫ x in Sᶜ,
        ‖patch Z χs χy (saddleCorrectorData V hS) p M ε x‖ ^ 2 ∂gibbs V ε) =
          ∫ x in Sᶜ, ‖gradient Z.ζ x‖ ^ 2 ∂gibbs V ε :=
      setIntegral_congr_fun hmeas.compl fun x hx => by rw [patch, ite_eq_right hx]
    rw [heq, gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hρmeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hmeas.compl] at h
    simpa only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul, F] using h
  have hext'' : (ε : ℝ) * (∫ x in Sᶜ, F x) ≤ |Ce| * P ^ 2 * w := by
    apply hext'.trans
    have hexp : Real.exp (-(V.U V.z + Z.δs) / (ε : ℝ)) ≤ w :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add le_rfl hσe)) (noise_pos ε).le)
    calc
      _ ≤ |Ce| * w := mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hP₂ (mul_nonneg (abs_nonneg Ce) hw)]
  rw [hid, ← hPsq]
  calc
    _ ≤ (ε : ℝ) * (volume.real S * (Cn * P ^ 2 * w) + ∫ x in Sᶜ, F x) :=
      mul_le_mul_of_nonneg_left hint (noise_pos ε).le
    _ = (ε : ℝ) * (volume.real S * (Cn * P ^ 2 * w)) +
        (ε : ℝ) * (∫ x in Sᶜ, F x) := mul_add _ _ _
    _ ≤ volume.real S * (Cn * P ^ 2 * w) + |Ce| * P ^ 2 * w :=
      add_le_add (mul_le_of_le_one_left (by positivity) (noise_le_one ε)) hext''
    _ = _ := by ring

end EyringKramer.CorrectorAnalysis
