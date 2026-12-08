/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Correctors.Algebra.Frame
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.LocalSaddle.ProfileCalculus
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Multiwell.LocalSaddle.GaussianBounds
import EyringKramer.Multiwell.LocalSaddle.Currents
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.MvPolynomial.Jacobian
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.PolynomialMajorants
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Analysis.MvPolynomial.L1Norm

/-! # The finite weighted field remainder on the saddle box -/

public section

open MeasureTheory Set MvPolynomial
open scoped Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

-- This polynomial majorant and the finite current regrouping adapt the private calculations in
-- `EyringKramer/Correctors/Analysis/VectorRemainder.lean`.
private theorem corrector_field_growth (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ b : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖evalVec (correctorField D p k) ξ‖ ≤ B * (1 + ‖ξ‖) ^ b := by
  classical
  let R := correctorField D p k
  let P : MvPolynomial (Fin d) ℝ := ∑ i, R i ^ 2
  refine ⟨1 + P.l1Norm, add_nonneg zero_le_one P.l1Norm_nonneg, P.totalDegree, fun ξ => ?_⟩
  have hbase : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hnorm : ‖WithLp.ofLp ξ‖ ≤ ‖ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2 fun i => PiLp.norm_apply_le ξ i
  have hmax : max 1 ‖WithLp.ofLp ξ‖ ≤ 1 + ‖ξ‖ :=
    max_le hbase (hnorm.trans (le_add_of_nonneg_left zero_le_one))
  have heval : eval (WithLp.ofLp ξ) P = ‖evalVec R ξ‖ ^ 2 := by
    simp only [P, map_sum, map_pow, EuclideanSpace.real_norm_sq_eq, evalVec]
  have hsq : ‖evalVec R ξ‖ ^ 2 ≤ P.l1Norm * (1 + ‖ξ‖) ^ P.totalDegree := by
    rw [← Real.norm_of_nonneg (sq_nonneg ‖evalVec R ξ‖), ← heval]
    exact (P.norm_eval_le_l1Norm_mul_max_one_pow _).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hmax _) P.l1Norm_nonneg)
  calc
    ‖evalVec R ξ‖ ≤ 1 + ‖evalVec R ξ‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖evalVec R ξ‖ - 1)]
    _ ≤ 1 + P.l1Norm * (1 + ‖ξ‖) ^ P.totalDegree := add_le_add_right hsq 1
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add_left (one_le_pow₀ hbase) _

private theorem fieldError_eq_sum (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (n : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fieldError F p n δ ξ =
      ∑ k ∈ Finset.range (n + 1),
        (δ ^ k * (normalizedWeight U.U z.val δ ξ - ∑ j ∈ Finset.range (n - k + 1),
          δ ^ j * eval (WithLp.ofLp ξ) (weightPoly F.data.P j))) •
            gradient (profile F.data p k) ξ := by
  let w (j : ℕ) := eval (WithLp.ofLp ξ) (weightPoly F.data.P j)
  have hcurrent : (∑ m ∈ Finset.range (n + 1), δ ^ m • current F.data p m ξ) =
      ∑ k ∈ Finset.range (n + 1),
        (δ ^ k * ∑ j ∈ Finset.range (n - k + 1), δ ^ j * w j) •
          gradient (profile F.data p k) ξ := by
    simp only [current, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    calc
      _ = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (δ ^ k * (δ ^ (m - k) * w (m - k))) • gradient (profile F.data p k) ξ := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k hk => ?_
        have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
      _ = _ := by
        rw [Finset.sum_range_diag_flip (n + 1) (fun k j =>
          (δ ^ k * (δ ^ j * w j)) • gradient (profile F.data p k) ξ)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn := Finset.mem_range.mp hk
        rw [show n + 1 - k = n - k + 1 by omega]
  rw [fieldError, hcurrent, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub, sub_smul, smul_smul, mul_comm (normalizedWeight U.U z.val δ ξ)]

/-- The order-`n` weighted field error is bounded on the rescaled saddle box by
`δ ^ (n + 1)` times the Gaussian profile derivative and a spatial majorant. -/
theorem weighted_field_remainder {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) (n : ℕ) :
    ∃ (C : ℝ) (a : ℕ), 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin d),
      z.val + Real.sqrt (ε : ℝ) • ξ ∈ N.domain →
      ‖fieldError F p n (Real.sqrt (ε : ℝ)) ξ‖ ≤
        C * (Real.sqrt (ε : ℝ)) ^ (n + 1) * |profileDerivative z.lam ⟪ξ, z.axis⟫| *
          (1 + ‖ξ‖) ^ a * Real.exp (precisionQuadratic z.precision ξ / 8) := by
  classical
  choose A hA hweight using (saddle_weight_remainder N F).2.2
  choose B hB b hfield using corrector_field_growth F.data p
  let s := Finset.range (n + 1)
  let a := ∑ k ∈ s, (3 * (n - k + 1) + b k)
  let c (k : ℕ) := A (n - k) * B k
  have hc (k : ℕ) : 0 ≤ c k := mul_nonneg (hA (n - k)).le (hB k)
  refine ⟨1 + ∑ k ∈ s, c k, a,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => hc k), ?_⟩
  intro ε ξ hbox
  let δ := Real.sqrt (ε : ℝ)
  let x := 1 + ‖ξ‖
  let f := |profileDerivative z.lam ⟪ξ, z.axis⟫|
  let E := Real.exp (precisionQuadratic z.precision ξ / 8)
  let r (k : ℕ) := normalizedWeight U.U z.val δ ξ - ∑ j ∈ Finset.range (n - k + 1),
    δ ^ j * eval (WithLp.ofLp ξ) (weightPoly F.data.P j)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hx : 1 ≤ x := le_add_of_nonneg_right (norm_nonneg _)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hf : 0 ≤ f := abs_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hterm (k : ℕ) (hk : k ∈ s) :
      ‖(δ ^ k * r k) • gradient (profile F.data p k) ξ‖ ≤
        c k * δ ^ (n + 1) * f * x ^ a * E := by
    have hkn := Finset.mem_range.mp hk
    have hpow : δ ^ k * δ ^ (n - k + 1) = δ ^ (n + 1) := by
      rw [← pow_add, show k + (n - k + 1) = n + 1 by omega]
    have hdegree : 3 * (n - k + 1) + b k ≤ a :=
      Finset.single_le_sum (f := fun j => 3 * (n - j + 1) + b j) (fun _ _ => Nat.zero_le _) hk
    have hxp : x ^ (3 * (n - k + 1)) * x ^ b k ≤ x ^ a := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hx hdegree
    have hr : |r k| ≤ A (n - k) * δ ^ (n - k + 1) * x ^ (3 * (n - k + 1)) * E :=
      hweight (n - k) ε ξ hbox
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _),
      ((profile_gradient F p hp).1 k ξ).gradient, norm_smul, Real.norm_eq_abs]
    change δ ^ k * |r k| * (f * ‖evalVec (correctorField F.data p k) ξ‖) ≤ _
    calc
      _ ≤ δ ^ k * (A (n - k) * δ ^ (n - k + 1) * x ^ (3 * (n - k + 1)) * E) *
          (f * (B k * x ^ b k)) := by
        have hR : ‖evalVec (correctorField F.data p k) ξ‖ ≤ B k * x ^ b k := hfield k ξ
        have hAk := (hA (n - k)).le
        gcongr
      _ = c k * (δ ^ k * δ ^ (n - k + 1)) * f *
          (x ^ (3 * (n - k + 1)) * x ^ b k) * E := by
        dsimp only [c]
        ring
      _ ≤ _ := by
        rw [hpow]
        have := hc k
        gcongr
  change ‖fieldError F p n δ ξ‖ ≤ (1 + ∑ k ∈ s, c k) * δ ^ (n + 1) * f * x ^ a * E
  rw [fieldError_eq_sum]
  change ‖∑ k ∈ s, (δ ^ k * r k) • gradient (profile F.data p k) ξ‖ ≤ _
  calc
    _ ≤ ∑ k ∈ s, ‖(δ ^ k * r k) • gradient (profile F.data p k) ξ‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, c k * δ ^ (n + 1) * f * x ^ a * E := Finset.sum_le_sum hterm
    _ = (∑ k ∈ s, c k) * δ ^ (n + 1) * f * x ^ a * E := by
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one

private theorem cutoff_current_contDiff (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (current F.data p m) := by
  apply ContDiff.sum
  intro k _
  exact (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := (⊤ : ℕ∞))
    (weightPoly F.data.P (m - k))).smul (profile_gradient_contDiff F p hp k)

-- The finite polynomial majorant and Gaussian gap calculation below adapt
-- `Correctors/Analysis/Source.lean`, with the increasing profile and local box cutoff.
private theorem cutoff_current_majorant (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) (n : ℕ) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∑ m ∈ Finset.range (n + 1), t ^ m • current F.data p m ξ‖ ^ 2 ≤
        profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2 * |eval (WithLp.ofLp ξ) P| := by
  classical
  let R : ℕ → Fin d → MvPolynomial (Fin d) ℝ := fun m i =>
    ∑ k ∈ Finset.range (m + 1),
      weightPoly F.data.P (m - k) * correctorField F.data p k i
  have hcurrent (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
      current F.data p m ξ = profileDerivative z.lam ⟪ξ, z.axis⟫ • evalVec (R m) ξ := by
    simp only [current, fun k => ((profile_gradient F p hp).1 k ξ).gradient, smul_smul]
    ext i
    simp only [R, evalVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      WithLp.ofLp_smul, Pi.smul_apply, map_sum, map_mul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨P, hP⟩ := CorrectorAnalysis.exists_sum_pow_smul_evalVec_sq_le R n
  refine ⟨P, fun t ht ξ => ?_⟩
  simp only [hcurrent, smul_comm (t ^ _) (profileDerivative _ _),
    ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (hP t ht ξ) (sq_nonneg _)

private theorem cutoff_gradient_gap (N : SaddleBox z) (F : SaddleFrame z)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ tsupport (gradient χ),
      b ≤ precisionQuadratic z.precision (x - z.val) := by
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  have hzero : saddleQuadratics z z.val = (0, 0) := by
    simp only [saddleQuadratics, sub_self, inner_zero_left, zero_pow two_ne_zero,
      mul_zero, zero_div, zero_smul, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hone : χ =ᶠ[𝓝 z.val] fun _ => (1 : ℝ) := by
    have hg : (saddleQuadratics z z.val).1 < 2 * N.r := by
      rw [hzero]; exact mul_pos zero_lt_two N.radius_pos
    have hj : (saddleQuadratics z z.val).2 < N.r / 2 := by
      rw [hzero]; exact half_pos N.radius_pos
    filter_upwards [hQ.fst.continuousAt.eventually_lt continuousAt_const hg,
      hQ.snd.continuousAt.eventually_lt continuousAt_const hj] with x hx hy
    exact hχ.2.2.2.2.1 x hx.le hy.le
  have hz : z.val ∉ tsupport (gradient χ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact hone.gradient.mono fun x hx => hx.trans (gradient_const _ _)
  have hphase : Continuous (fun x => precisionQuadratic z.precision (x - z.val)) := by
    unfold precisionQuadratic Matrix.mulVec dotProduct
    fun_prop
  apply hχ.2.2.2.1.gradient.exists_forall_le' hphase.continuousOn
  intro x hx
  have hne : WithLp.ofLp (x - z.val) ≠ 0 := by
    intro heq
    have heq' : x - z.val = 0 := (WithLp.ofLp_injective 2) heq
    exact hz (sub_eq_zero.mp heq' ▸ hx)
  exact half_pos (by simpa only [star_trivial] using F.posDef.dotProduct_mulVec_pos hne)

private theorem cutoff_weight_continuous (F : SaddleFrame z) (δ : ℝ) :
    Continuous (normalizedWeight U.U z.val δ) := by
  have hsmooth := (weight_exponent_continuation U.U U.smooth z.val ∅
    (starConvex_empty _) Bornology.isBounded_empty z.precision F.posDef z.property.1
    (by simp)).1
  exact ((hsmooth.comp (contDiff_const.prodMk contDiff_id)).exp).continuous

private theorem cutoff_weight_identity (F : SaddleFrame z) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity U.U ε x = Real.exp (-L.H / (ε : ℝ)) *
      Real.exp (-quadraticTerm U.U z.val ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val))) *
        normalizedWeight U.U z.val (Real.sqrt (ε : ℝ))
          ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) := by
  let δ := Real.sqrt (ε : ℝ)
  let ξ := δ⁻¹ • (x - z.val)
  have hback : z.val + δ • ξ = x := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ε.property.1).ne',
      one_smul, add_sub_cancel]
  have h := gibbsDensity_saddle_rescale F ε ξ
  rw [hback] at h
  exact h

-- Adapted from the weighted remainder estimate in `Correctors/Analysis/Pairing.lean`.
/-- The squared field remainder has a Gaussian majorant on the rescaled box, and its
physical field pairs with a variation at order `δ ^ (n + 1)` in the local energy. -/
theorem weighted_field_pairing {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ (C : ℝ) (a : ℕ), 0 < C ∧
      (∀ ε : Ioc (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin d),
        z.val + Real.sqrt (ε : ℝ) • ξ ∈ N.domain →
        Real.exp (-quadraticTerm U.U z.val ξ) /
            normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ *
            ‖fieldError F p n (Real.sqrt (ε : ℝ)) ξ‖ ^ 2 ≤
          C * (Real.sqrt (ε : ℝ)) ^ (2 * n + 2) * (1 + ‖ξ‖) ^ (2 * a) *
            Real.exp (-5 * precisionQuadratic z.precision ξ / 8)) ∧
      ∀ ε : Ioc (0 : ℝ) 1, ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N v g →
        |gibbsEnergyOn U.U ε N.domain (residualField F p χ n ε) g| ≤
          C * (Real.sqrt (ε : ℝ)) ^ (n + 1) * Real.sqrt (energyScale d L.H ε) *
            Real.sqrt (gibbsEnergyOn U.U ε N.domain g g) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨A, a, _, hfield⟩ := weighted_field_remainder N F p hp n
  let B := A ^ 2 * (z.lam / (2 * Real.pi))
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (div_nonneg F.lam_pos.le (by positivity))
  let W (y : E) := (1 + ‖y‖) ^ (2 * a) * Real.exp (-5 * precisionQuadratic z.precision y / 8)
  have hW₀ (y : E) : 0 ≤ W y := by dsimp only [W]; positivity
  have hW : Integrable W := by
    let P : MvPolynomial (Fin d) ℝ :=
      (MvPolynomial.C 2 * (1 + ∑ i : Fin d, MvPolynomial.X i ^ 2)) ^ a
    have hP (y : E) : eval (WithLp.ofLp y) P = (2 * (1 + ‖y‖ ^ 2)) ^ a := by
      rw [EuclideanSpace.real_norm_sq_eq y]
      simp only [P, map_pow, map_mul, MvPolynomial.eval_C, map_add, map_one, map_sum,
        MvPolynomial.eval_X]
    have hmoment := ((gaussian_normalization_moments_tails z.precision F.posDef).1
      (5 / 8) (by norm_num)).2.1 P
    have hQ : Continuous (precisionQuadratic z.precision) := by
      unfold precisionQuadratic Matrix.mulVec dotProduct
      fun_prop
    have hcont : Continuous W :=
      ((continuous_const.add continuous_norm).pow _).mul
        (Real.continuous_exp.comp ((continuous_const.mul hQ).div_const 8))
    refine hmoment.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hW₀ y), hP, abs_of_nonneg (by positivity)]
    change (1 + ‖y‖) ^ (2 * a) * Real.exp (-5 * precisionQuadratic z.precision y / 8) ≤ _
    rw [show -5 * precisionQuadratic z.precision y / 8 =
      -(5 / 8) * precisionQuadratic z.precision y by ring, pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith only [sq_nonneg (‖y‖ - 1)]) _)
      (Real.exp_nonneg _)
  have hpoint (ε : Ioc (0 : ℝ) 1) (y : E)
      (hy : z.val + Real.sqrt (ε : ℝ) • y ∈ N.domain) :
      Real.exp (-quadraticTerm U.U z.val y) /
          normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) y *
          ‖fieldError F p n (Real.sqrt (ε : ℝ)) y‖ ^ 2 ≤
        B * (Real.sqrt (ε : ℝ)) ^ (2 * n + 2) * W y := by
    let δ := Real.sqrt (ε : ℝ)
    let θ := normalizedWeight U.U z.val δ y
    let Q := precisionQuadratic z.precision y
    let V := Real.exp (-quadraticTerm U.U z.val y)
    let J := Real.exp (Q / 8)
    let f := profileDerivative z.lam ⟪y, z.axis⟫
    have hinv : θ⁻¹ ≤ J := ((saddle_weight_remainder N F).2.1 ε y hy).2
    have hsq :
        ‖fieldError F p n δ y‖ ^ 2 ≤ (A * δ ^ (n + 1) * |f| * (1 + ‖y‖) ^ a * J) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hfield ε y hy) _
    change V / θ * ‖fieldError F p n δ y‖ ^ 2 ≤ B * δ ^ (2 * n + 2) * W y
    rw [div_eq_mul_inv]
    calc
      _ ≤ V * J * (A * δ ^ (n + 1) * |f| * (1 + ‖y‖) ^ a * J) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)) hsq
          (sq_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = A ^ 2 * δ ^ (2 * n + 2) * (1 + ‖y‖) ^ (2 * a) * (V * f ^ 2) * (J * J ^ 2) := by
        simp only [mul_pow, sq_abs, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega,
          Nat.mul_comm a 2]
        ring
      _ = _ := by
        have hGaussian : V * f ^ 2 = (z.lam / (2 * Real.pi)) * Real.exp (-Q) :=
          (leading_gaussian_density F p hp).1 y
        have hExp : Real.exp (-Q) * (J * J ^ 2) = Real.exp (-5 * Q / 8) := by
          dsimp only [J]
          rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hGaussian]
        dsimp only [B, W]
        rw [← hExp]
        ring
  let I := ∫ y, W y
  let C := 1 + B + Real.sqrt (B * I)
  have hI : 0 ≤ I := integral_nonneg hW₀
  have hBC : B ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (B * I)]
  have hsC : Real.sqrt (B * I) ≤ C := by dsimp only [C]; linarith only [hB]
  refine ⟨C, a, by dsimp only [C]; positivity, ?_, ?_⟩
  · intro ε y hy
    calc
      _ ≤ C * (Real.sqrt (ε : ℝ)) ^ (2 * n + 2) * W y :=
        (hpoint ε y hy).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBC (pow_nonneg (Real.sqrt_nonneg _) _)) (hW₀ y))
      _ = _ := by
        dsimp only [W]
        rw [mul_assoc (C * _)]
  intro ε v g hv
  let δ := Real.sqrt (ε : ℝ)
  let ξ (x : E) := δ⁻¹ • (x - z.val)
  let θ := normalizedWeight U.U z.val δ
  let r := residualField F p χ n ε
  let ρ := gibbsDensity U.U ε
  let μ := (gibbs U.U ε).restrict N.domain
  let H := Real.exp (-L.H / (ε : ℝ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have hξ : Continuous ξ := by dsimp only [ξ]; fun_prop
  have hback (x : E) : z.val + δ • ξ x = x := by
    dsimp only [ξ]
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have hθ := cutoff_weight_continuous F δ
  have herror : Continuous (fieldError F p n δ) := by
    unfold fieldError
    exact (hθ.smul (continuous_finsetSum _ fun k _ =>
      (profile_gradient_contDiff F p hp k).continuous.const_smul (δ ^ k))).sub
        (continuous_finsetSum _ fun m _ =>
          (cutoff_current_contDiff F p hp m).continuous.const_smul (δ ^ m))
  have hr : Continuous r :=
    ((hχ.1.continuous.div_const δ).div (hθ.comp hξ) fun _ => Real.exp_ne_zero _).smul
      (herror.comp hξ)
  have hzero (x : E) (hx : χ x = 0) : r x = 0 := by
    simp only [r, residualField, hx, zero_div, zero_smul]
  have hrc : HasCompactSupport r := hχ.2.2.2.1.mono fun x hx hχx => hx (hzero x hχx)
  have hrLp : MemLp r 2 μ := by
    let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
    exact (hr.memLp_of_hasCompactSupport hrc).restrict _
  have hN : MeasurableSet N.domain := by
    have hQ : Continuous (saddleQuadratics z) := by
      unfold saddleQuadratics Matrix.mulVec dotProduct
      fun_prop
    exact ((isOpen_lt hQ.fst continuous_const).inter
      (isOpen_lt hQ.snd continuous_const)).measurableSet
  obtain ⟨M, hM⟩ := (Geometry.isCompact_sublevel U (L.H + 2 * N.r)).bddAbove_image
    hρ.continuousOn
  have hgLp : MemLp g 2 μ := by
    have hμ : μ ≤ ENNReal.ofReal M • volume.restrict N.domain := by
      dsimp only [μ]
      rw [gibbs_eq_withDensity, restrict_withDensity hN, ← withDensity_const]
      apply withDensity_mono
      exact ae_restrict_of_forall_mem hN fun x hx =>
        ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem ρ (box_subset_potential_sublevel N hx)))
    exact (hv.2.2.1.restrict _).of_measure_le_smul ENNReal.ofReal_ne_top hμ
  let D (x : E) := (ε : ℝ) * (ρ x * ‖r x‖ ^ 2)
  have hD : Integrable D := by
    have hcont : Continuous D := continuous_const.mul (hρ.mul (hr.norm.pow 2))
    refine hcont.integrable_of_hasCompactSupport ?_
    exact hrc.mono fun x hx hrx => hx (by
      simp only [D, hrx, norm_zero, zero_pow two_ne_zero, mul_zero])
  have hbound (x : E) : D x ≤ H * (B * δ ^ (2 * n + 2)) * W (ξ x) := by
    by_cases hx : x ∈ N.domain
    · have hθx : 0 < θ (ξ x) := Real.exp_pos _
      have hχsq : χ x ^ 2 ≤ 1 := pow_le_one₀ (hχ.2.1 x).1 (hχ.2.1 x).2
      have hcancel : D x = H * χ x ^ 2 *
          (Real.exp (-quadraticTerm U.U z.val (ξ x)) / θ (ξ x) *
            ‖fieldError F p n δ (ξ x)‖ ^ 2) := by
        change (ε : ℝ) * (gibbsDensity U.U ε x *
          ‖(χ x / δ / θ (ξ x)) • fieldError F p n δ (ξ x)‖ ^ 2) = _
        have he : gibbsDensity U.U ε x =
            H * Real.exp (-quadraticTerm U.U z.val (ξ x)) * θ (ξ x) :=
          cutoff_weight_identity F ε x
        rw [he, ← hδsq]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
        change δ ^ 2 * (H * Real.exp (-quadraticTerm U.U z.val (ξ x)) * θ (ξ x) *
          ((χ x ^ 2 / δ ^ 2 / θ (ξ x) ^ 2) * ‖fieldError F p n δ (ξ x)‖ ^ 2)) = _
        field_simp [hδ.ne', hθx.ne']
      rw [hcancel]
      have hpt := hpoint ε (ξ x) (by change z.val + δ • ξ x ∈ N.domain; rwa [hback])
      change Real.exp (-quadraticTerm U.U z.val (ξ x)) / θ (ξ x) *
        ‖fieldError F p n δ (ξ x)‖ ^ 2 ≤ B * δ ^ (2 * n + 2) * W (ξ x) at hpt
      calc
        _ ≤ H * 1 * (B * δ ^ (2 * n + 2) * W (ξ x)) := by
          dsimp only [H]
          gcongr
        _ = _ := by ring
    · have hz := hzero x (image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2.1 h)))
      simp only [D, hz, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hB (pow_nonneg hδ.le _)))
        (hW₀ _)
  have hrescale : (∫ x, W (ξ x)) = δ ^ d * I := by
    rw [CorrectorAnalysis.integral_eq_pow_mul_integral_add_smul (fun x => W (ξ x)) z.val hδ]
    congr 2 with y
    dsimp only [ξ]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  have hscale : energyScale d L.H ε = δ ^ d * H := by
    unfold energyScale
    congr 1
    dsimp only [δ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ε.property.1.le]
    congr 1
    ring
  have henergy : gibbsEnergyOn U.U ε N.domain r r ≤
      B * I * (δ ^ (n + 1)) ^ 2 * energyScale d L.H ε := by
    have hWξ : Integrable (fun x => W (ξ x)) :=
      (hW.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right z.val
    calc
      _ = ∫ x, D x := by
        rw [gibbsEnergyOn, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [hzero x (image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2.1 h))),
            inner_zero_left]), gibbs_eq_withDensity,
          TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.measurable.aemeasurable
            (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le), ← integral_const_mul]
        simp only [real_inner_self_eq_norm_sq, smul_eq_mul]
        rfl
      _ ≤ ∫ x, H * (B * δ ^ (2 * n + 2)) * W (ξ x) :=
        integral_mono hD (hWξ.const_mul _) hbound
      _ = _ := by
        rw [integral_const_mul, hrescale, hscale, ← pow_mul,
          show (n + 1) * 2 = 2 * n + 2 by omega]
        ring
  have hs := Real.sqrt_le_sqrt henergy
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hB hI) (sq_nonneg _)),
    Real.sqrt_mul (mul_nonneg hB hI), Real.sqrt_sq (pow_nonneg hδ.le _)] at hs
  have hCS : |gibbsEnergyOn U.U ε N.domain r g| ≤
      Real.sqrt (gibbsEnergyOn U.U ε N.domain r r) *
        Real.sqrt (gibbsEnergyOn U.U ε N.domain g g) := by
    have hinner := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ r g hrLp hgLp).2
    simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq, Real.sqrt_mul ε.property.1.le,
      abs_mul, abs_of_nonneg ε.property.1.le]
    change (ε : ℝ) * |∫ x, ⟪r x, g x⟫ ∂μ| ≤
      δ * Real.sqrt (∫ x, ‖r x‖ ^ 2 ∂μ) * (δ * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ))
    calc
      _ ≤ (ε : ℝ) * ∫ x, |⟪r x, g x⟫| ∂μ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ) (fun x => ⟪r x, g x⟫)) ε.property.1.le
      _ ≤ (ε : ℝ) *
          (Real.sqrt (∫ x, ‖r x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hinner ε.property.1.le
      _ = _ := by rw [← hδsq]; ring
  exact hCS.trans ((mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans (by
    gcongr))

private theorem cutoff_source_norm_gap (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (∫ x in N.domain, |cutoffSource F p χ n ε x| ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (-(L.H + c) / ε) := by
  classical
  obtain ⟨b, hb, hgap⟩ := cutoff_gradient_gap N F χ hχ
  have hχdiff : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
  obtain ⟨B, hB⟩ := hχ.2.2.2.1.gradient.exists_bound_of_continuous
    (hχdiff.continuous_gradient one_ne_zero)
  obtain ⟨P, hP⟩ := cutoff_current_majorant F p hp n
  let W := fun ξ : EuclideanSpace ℝ (Fin d) =>
    |eval (WithLp.ofLp ξ) P| * Real.exp (-(7 / 16) * precisionQuadratic z.precision ξ)
  have hW : Integrable W :=
    ((gaussian_normalization_moments_tails z.precision F.posDef).1 (7 / 16)
      (by norm_num)).2.1 P
  have hW₀ (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ W ξ := by dsimp only [W]; positivity
  let A := B ^ 2 * (z.lam / (2 * Real.pi))
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (div_nonneg F.lam_pos.le (by positivity))
  let c : ℝ := (7 / 16) * b
  let C := A * ∫ ξ, W ξ
  refine ⟨1 + |C|, c, by positivity, mul_pos (by norm_num) hb, fun ε => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ξ := fun x : EuclideanSpace ℝ (Fin d) => δ⁻¹ • (x - z.val)
  let J := fun y : EuclideanSpace ℝ (Fin d) =>
    ∑ m ∈ Finset.range (n + 1), δ ^ m • current F.data p m y
  let S := cutoffSource F p χ n ε
  let a := Real.exp (-(L.H + c) / (ε : ℝ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδle : δ ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have hξ : Continuous ξ := by dsimp only [ξ]; fun_prop
  have hback (x : EuclideanSpace ℝ (Fin d)) : z.val + δ • ξ x = x := by
    change z.val + δ • (δ⁻¹ • (x - z.val)) = x
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hphase (x : EuclideanSpace ℝ (Fin d)) :
      precisionQuadratic z.precision (x - z.val) =
        (ε : ℝ) * precisionQuadratic z.precision (ξ x) := by
    have hdisp : x - z.val = δ • ξ x := by
      change x - z.val = δ • (δ⁻¹ • (x - z.val))
      rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [hdisp]
    simpa only [quadraticPhase_eq_dotProduct, precisionQuadratic, hδsq] using
      quadraticPhase_smul z.precision δ (ξ x)
  have hθcont : Continuous (normalizedWeight U.U z.val δ) := cutoff_weight_continuous F δ
  have hJmeas : Measurable J := by
    have hJ : ContDiff ℝ (⊤ : ℕ∞) J :=
      ContDiff.sum fun m _ => (cutoff_current_contDiff F p hp m).const_smul (δ ^ m)
    exact hJ.continuous.measurable
  have hSmeas : Measurable S :=
    (measurable_const.div (hθcont.measurable.comp hξ.measurable)).mul
      ((hJmeas.comp hξ.measurable).inner (hχdiff.continuous_gradient one_ne_zero).measurable)
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      gibbsDensity U.U ε x * S x ^ 2 ≤ A * a * W (ξ x) := by
    by_cases hg : gradient χ x = 0
    · simp only [S, cutoffSource]
      change gibbsDensity U.U ε x * (_ * ⟪J (ξ x), gradient χ x⟫) ^ 2 ≤ _
      rw [hg, inner_zero_right, mul_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (hW₀ _)
    have hx : x ∈ N.domain := hχ.2.2.1 (by
      by_contra hn
      exact hg (TauCeti.gradient_of_notMem_tsupport hn))
    have hbgap := hgap x (subset_tsupport _ hg)
    rw [hphase] at hbgap
    have hRbound : -weightExponent U.U z.val δ (ξ x) ≤
        precisionQuadratic z.precision (ξ x) / 8 :=
      (neg_le_abs _).trans (((saddle_weight_remainder N F).2.1 ε (ξ x)
        (by rw [hback]; exact hx)).1 δ ⟨hδ.le, le_rfl⟩)
    have hBsq : ‖gradient χ x‖ ^ 2 ≤ B ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hB x))).2 (hB x)
    have hinner : ⟪J (ξ x), gradient χ x⟫ ^ 2 ≤
        (profileDerivative z.lam ⟪ξ x, z.axis⟫ ^ 2 *
          |eval (WithLp.ofLp (ξ x)) P|) * B ^ 2 := by
      calc
        _ ≤ ‖J (ξ x)‖ ^ 2 * ‖gradient χ x‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
            pow_le_pow_left₀ (norm_nonneg (⟪J (ξ x), gradient χ x⟫ : ℝ))
              (norm_inner_le_norm (𝕜 := ℝ) (J (ξ x)) (gradient χ x)) 2
        _ ≤ _ := mul_le_mul (hP δ ⟨hδ.le, hδle⟩ (ξ x)) hBsq
          (sq_nonneg _) (by positivity)
    have hθpos : 0 < normalizedWeight U.U z.val δ (ξ x) := Real.exp_pos _
    have hsq : gibbsDensity U.U ε x * S x ^ 2 =
        (ε : ℝ) * Real.exp (-L.H / (ε : ℝ)) *
          Real.exp (-quadraticTerm U.U z.val (ξ x)) /
          normalizedWeight U.U z.val δ (ξ x) * ⟪J (ξ x), gradient χ x⟫ ^ 2 := by
      change gibbsDensity U.U ε x *
        (-δ / normalizedWeight U.U z.val δ (ξ x) * ⟪J (ξ x), gradient χ x⟫) ^ 2 = _
      rw [cutoff_weight_identity F ε x, mul_pow, div_pow, neg_sq, hδsq]
      field_simp [hθpos.ne']
      dsimp only [δ, ξ]
      ring_nf
    rw [hsq]
    calc
      _ ≤ Real.exp (-L.H / (ε : ℝ)) * Real.exp (-quadraticTerm U.U z.val (ξ x)) /
          normalizedWeight U.U z.val δ (ξ x) *
          ((profileDerivative z.lam ⟪ξ x, z.axis⟫ ^ 2 *
            |eval (WithLp.ofLp (ξ x)) P|) * B ^ 2) := by
        gcongr
        exact mul_le_of_le_one_left (Real.exp_nonneg _) ε.property.2
      _ = A * |eval (WithLp.ofLp (ξ x)) P| *
          Real.exp (-L.H / (ε : ℝ) - precisionQuadratic z.precision (ξ x) -
            weightExponent U.U z.val δ (ξ x)) := by
        rw [show Real.exp (-L.H / (ε : ℝ) - precisionQuadratic z.precision (ξ x) -
            weightExponent U.U z.val δ (ξ x)) =
          Real.exp (-L.H / (ε : ℝ)) * Real.exp (-precisionQuadratic z.precision (ξ x)) /
            normalizedWeight U.U z.val δ (ξ x) by
              simp only [normalizedWeight, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]]
        calc
          _ = (Real.exp (-quadraticTerm U.U z.val (ξ x)) *
              profileDerivative z.lam ⟪ξ x, z.axis⟫ ^ 2) *
              (Real.exp (-L.H / (ε : ℝ)) / normalizedWeight U.U z.val δ (ξ x) *
                |eval (WithLp.ofLp (ξ x)) P| * B ^ 2) := by ring
          _ = _ := by rw [(leading_gaussian_density F p hp).1]; dsimp only [A]; ring
      _ ≤ A * |eval (WithLp.ofLp (ξ x)) P| *
          Real.exp (-(L.H + c) / (ε : ℝ) - (7 / 16) *
            precisionQuadratic z.precision (ξ x)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (abs_nonneg _))
        apply Real.exp_le_exp.mpr
        have hg' : b / (ε : ℝ) ≤ precisionQuadratic z.precision (ξ x) :=
          (div_le_iff₀ ε.property.1).2 (by simpa only [mul_comm] using hbgap)
        dsimp only [c]
        simp only [neg_add, div_eq_mul_inv] at hg' ⊢
        linarith only [hRbound, hg']
      _ = A * a * W (ξ x) := by
        dsimp only [a, W]
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
  have hscaledW : Integrable (fun x => W (ξ x)) :=
    (hW.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right z.val
  have hdensity : Integrable (fun x => gibbsDensity U.U ε x * S x ^ 2) :=
    ((hscaledW.const_mul (A * a))).mono'
      ((continuous_gibbsDensity U.smooth.continuous ε).measurable.mul
        (hSmeas.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (gibbsDensity_pos U.U ε x).le (sq_nonneg _))]
        exact hpoint x)
  have hSsq : Integrable (fun x => S x ^ 2) (gibbs U.U ε) := by
    rw [gibbs_eq_withDensity]
    exact (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)).2 hdensity
  have hint : (∫ x, W (ξ x)) = δ ^ d * ∫ y, W y := by
    rw [CorrectorAnalysis.integral_eq_pow_mul_integral_add_smul (fun x => W (ξ x)) z.val hδ]
    congr 2 with y
    change W (δ⁻¹ • (z.val + δ • y - z.val)) = W y
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  calc
    _ = ∫ x in N.domain, S x ^ 2 ∂gibbs U.U ε := by simp only [sq_abs, S]
    _ ≤ ∫ x, S x ^ 2 ∂gibbs U.U ε :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => sq_nonneg _) hSsq
    _ = ∫ x, gibbsDensity U.U ε x * S x ^ 2 := by
      rw [gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
      rfl
    _ ≤ ∫ x, A * a * W (ξ x) :=
      integral_mono hdensity (hscaledW.const_mul _) hpoint
    _ = A * a * (δ ^ d * ∫ y, W y) := by rw [integral_const_mul, hint]
    _ ≤ A * a * (1 * ∫ y, W y) := by
      gcongr
      exact pow_le_one₀ hδ.le hδle
    _ = C * a := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)) (Real.exp_nonneg _)

private theorem cutoff_current_pairing (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ)
    (ε : Ioc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hv : MemVariation N v g) :
    gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) g -
      gibbsEnergyOn U.U ε N.domain (residualField F p χ n ε) g =
        ∫ x in N.domain, cutoffSource F p χ n ε x * v x ∂gibbs U.U ε := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let δ := Real.sqrt (ε : ℝ)
  let ξ := fun x : E => δ⁻¹ • (x - z.val)
  let a := Real.exp (-L.H / (ε : ℝ))
  let T := fun y : E => ∑ m ∈ Finset.range (n + 1), δ ^ m • current F.data p m y
  let W := fun m (y : E) => Real.exp (-quadraticTerm U.U z.val y) • current F.data p m y
  let J₀ := fun y : E => ∑ m ∈ Finset.range (n + 1), δ ^ m • W m y
  let J := fun x : E => J₀ (ξ x)
  have hδ : δ ≠ 0 := (Real.sqrt_pos.mpr ε.property.1).ne'
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have hscale : ContDiff ℝ (⊤ : ℕ∞) ξ := by dsimp only [ξ]; fun_prop
  have hgrad (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gradient (profile F.data p k)) :=
    profile_gradient_contDiff F p hp k
  have hcurrent (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (current F.data p m) :=
    cutoff_current_contDiff F p hp m
  have hquad : ContDiff ℝ (⊤ : ℕ∞) (quadraticTerm U.U z.val) := by
    unfold quadraticTerm
    exact ((iteratedFDeriv ℝ 2 U.U z.val).contDiff.comp
      (contDiff_pi.2 fun _ => contDiff_id)).div_const 2
  have hW (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (W m) := hquad.neg.exp.smul (hcurrent m)
  have hT : ContDiff ℝ (⊤ : ℕ∞) T :=
    ContDiff.sum fun m _ => (hcurrent m).const_smul (δ ^ m)
  have hJ₀ : ContDiff ℝ (⊤ : ℕ∞) J₀ :=
    ContDiff.sum fun m _ => (hW m).const_smul (δ ^ m)
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J := hJ₀.comp hscale
  have hJpoint (x : E) : J x = Real.exp (-quadraticTerm U.U z.val (ξ x)) • T (ξ x) := by
    simp only [J, J₀, W, T, Finset.smul_sum, smul_smul,
      mul_comm (Real.exp (-quadraticTerm U.U z.val (ξ x)))]
  have hdivW (m : ℕ) (y : E) : LinearMap.trace ℝ E (fderiv ℝ (W m) y).toLinearMap = 0 := by
    rw [TauCeti.trace_fderiv_eq_sum_fderiv_apply_single ((hW m).differentiable (by simp) y)]
    exact current_divergence_eq_zero F p hp m y
  have hdiv₀ (y : E) : LinearMap.trace ℝ E (fderiv ℝ J₀ y).toLinearMap = 0 := by
    dsimp only [J₀]
    rw [fderiv_fun_sum (A := fun m y => δ ^ m • W m y) (fun m _ =>
      (hW m).differentiable (by simp) y |>.const_smul (δ ^ m)),
      ContinuousLinearMap.toLinearMap_sum, map_sum]
    simp only [fderiv_fun_const_smul ((hW _).differentiable (by simp) _),
      ContinuousLinearMap.toLinearMap_smul, map_smul, hdivW, smul_zero,
      Finset.sum_const_zero]
  have hdivJ (x : E) : LinearMap.trace ℝ E (fderiv ℝ J x).toLinearMap = 0 := by
    change LinearMap.trace ℝ E
      (fderiv ℝ (fun x => J₀ (δ⁻¹ • (x - z.val))) x).toLinearMap = 0
    rw [fderiv_comp_sub (f := fun y => J₀ (δ⁻¹ • y)), fderiv_comp_smul,
      ContinuousLinearMap.toLinearMap_smul, map_smul, hdiv₀, smul_zero]
  let φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ (⊤ : ℕ∞) :=
    ⟨χ, hχ.1, hχ.2.2.2.1, subset_univ _⟩
  have hJOn : ContDiffOn ℝ (⊤ : ℕ∞) J (⊤ : TopologicalSpace.Opens E) := hJ.contDiffOn
  let Φ := TauCeti.smulTestField hJOn φ
  have hΦ (x : E) : Φ x = χ x • J x := TauCeti.smulTestField_apply hJOn φ x
  have hdivΦ (x : E) : TestFunction.divergenceCLM Φ x = ⟪J x, gradient χ x⟫ := by
    change TestFunction.divergenceCLM (TauCeti.smulTestField hJOn φ) x = _
    rw [TauCeti.divergenceCLM_smulTestField hJOn φ (Set.mem_univ x),
      hdivJ, mul_zero, zero_add]
    exact real_inner_comm _ _
  have hweak := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hv.1
  have hibp := hweak.integral_divergenceCLM_smul_eq_neg_integral Φ
  have hibp' : (∫ x, χ x * ⟪J x, g x⟫) = -(∫ x, v x * ⟪J x, gradient χ x⟫) := by
    have he : (∫ x, ⟪J x, gradient χ x⟫ * v x) =
        -(∫ x, χ x * ⟪J x, g x⟫) := by
      simpa only [hdivΦ, smul_eq_mul, innerSL_apply_apply, hΦ,
        real_inner_smul_right, real_inner_comm (g _)] using hibp
    rw [show (fun x => v x * ⟪J x, gradient χ x⟫) =
      (fun x => ⟪J x, gradient χ x⟫ * v x) from funext fun _ => mul_comm _ _, he, neg_neg]
  have hzero (x : E) (hx : x ∉ N.domain) : χ x = 0 ∧ gradient χ x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2.1 h))
  have hθ : Continuous (normalizedWeight U.U z.val δ) := cutoff_weight_continuous F δ
  have hθne (x : E) : normalizedWeight U.U z.val δ (ξ x) ≠ 0 := Real.exp_ne_zero _
  have hsum : Continuous (fun y : E =>
      ∑ k ∈ Finset.range (n + 1), δ ^ k • gradient (profile F.data p k) y) :=
    continuous_finsetSum (Finset.range (n + 1)) fun k _ =>
      (hgrad k).continuous.const_smul (δ ^ k)
  have hmain : Continuous (mainField F p χ n ε) :=
    (hχ.1.continuous.div_const δ).smul (hsum.comp hscale.continuous)
  have herr : Continuous (fieldError F p n δ) :=
    (hθ.smul hsum).sub hT.continuous
  have hres : Continuous (residualField F p χ n ε) :=
    ((hχ.1.continuous.div_const δ).div (hθ.comp hscale.continuous) hθne).smul
      (herr.comp hscale.continuous)
  have hmainc : HasCompactSupport (mainField F p χ n ε) :=
    hχ.2.2.2.1.mono fun x hx hzero => hx (by
      simp only [mainField, hzero, zero_div, zero_smul])
  have hresc : HasCompactSupport (residualField F p χ n ε) :=
    hχ.2.2.2.1.mono fun x hx hzero => hx (by
      simp only [residualField, hzero, zero_div, zero_smul])
  have hpair (A : E → E) (hA : Continuous A) (hc : HasCompactSupport A) :
      Integrable (fun x => gibbsDensity U.U ε x * ⟪A x, g x⟫) := by
    have hcont := (continuous_gibbsDensity U.smooth.continuous ε).smul hA
    have hcompact : HasCompactSupport (fun x => gibbsDensity U.U ε x • A x) :=
      hc.mono fun x hx hzero => hx (by simp only [hzero, smul_zero])
    simpa only [Pi.smul_apply', real_inner_smul_left] using
      (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 volume _ g
        (hcont.memLp_of_hasCompactSupport hcompact) hv.2.2.1).1
  have hleft : gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) g -
      gibbsEnergyOn U.U ε N.domain (residualField F p χ n ε) g =
        δ * a * ∫ x, χ x * ⟪J x, g x⟫ := by
    simp only [gibbsEnergyOn]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp only [mainField, (hzero x hx).1, zero_div, zero_smul, inner_zero_left]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp only [residualField, (hzero x hx).1, zero_div, zero_smul, inner_zero_left]),
      gibbs_eq_withDensity]
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le),
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
    simp only [smul_eq_mul]
    rw [← mul_sub, ← integral_sub (hpair _ hmain hmainc) (hpair _ hres hresc),
      ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [cutoff_weight_identity F ε x, hJpoint]
      simp only [mainField, residualField, fieldError, real_inner_smul_left,
        inner_sub_left, T]
      change (ε : ℝ) * (a * Real.exp (-quadraticTerm U.U z.val (ξ x)) *
        normalizedWeight U.U z.val δ (ξ x) * ((χ x / δ) * _ ) -
        a * Real.exp (-quadraticTerm U.U z.val (ξ x)) *
        normalizedWeight U.U z.val δ (ξ x) *
          ((χ x / δ / normalizedWeight U.U z.val δ (ξ x)) *
            (normalizedWeight U.U z.val δ (ξ x) * _ - _))) = _
      nth_rw 1 [← hδsq]
      field_simp [hδ, hθne x]
      dsimp only [δ, ξ]
      ring_nf
  have hright : (∫ x in N.domain, cutoffSource F p χ n ε x * v x ∂gibbs U.U ε) =
      -(δ * a) * ∫ x, v x * ⟪J x, gradient χ x⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp only [cutoffSource, (hzero x hx).2, inner_zero_right, mul_zero, zero_mul]),
      gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [cutoffSource, smul_eq_mul]
      rw [cutoff_weight_identity F ε x, hJpoint, real_inner_smul_left]
      change a * Real.exp (-quadraticTerm U.U z.val (ξ x)) *
        normalizedWeight U.U z.val δ (ξ x) *
          (-δ / normalizedWeight U.U z.val δ (ξ x) * ⟪T (ξ x), gradient χ x⟫ * v x) = _
      field_simp [hθne x]
  rw [hleft, hright, hibp']
  ring

/-- The cutoff Taylor currents leave an exponentially small scalar source and give the
exact weak energy pairing on the box. -/
theorem cutoff_current_source {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (∫ x in N.domain, |cutoffSource F p χ n ε x| ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (-(L.H + c) / ε) ∧
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N v g →
        gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) g -
          gibbsEnergyOn U.U ε N.domain (residualField F p χ n ε) g =
            ∫ x in N.domain, cutoffSource F p χ n ε x * v x ∂gibbs U.U ε := by
  obtain ⟨C, c, hC, hc, hbound⟩ := cutoff_source_norm_gap N F p hp χ hχ n
  exact ⟨C, c, hC, hc, fun ε => ⟨hbound ε, cutoff_current_pairing N F p hp χ hχ n ε⟩⟩

end EyringKramer.Multiwell.LocalSaddle
