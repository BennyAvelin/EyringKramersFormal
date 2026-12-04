/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
public import EyringKramer.Passage.NeckScale
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Calculus.RescaledTaylor
import EyringKramer.Passage.NeckScaleChoice
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.HessianTests
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-! # Taylor continuation at the saddle

The integral Taylor remainder removes the singularity in the rescaling parameter at zero. Bounds on
its parameter derivatives give bounds on the derivatives of the continued weight on the rescaled
neck.
-/

public section

open Matrix Set Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- In saddle coordinates the potential uses the signed longitudinal part, and the phase
uses the positive longitudinal part. -/
private theorem saddle_quadratic_parts (V : EKPotential d) (ξ : EuclideanSpace ℝ (Fin d)) :
    modelPotential V ξ =
      saddleTransQuad V (saddleY V (V.z + ξ)) - saddleLongQuad V (saddleS V (V.z + ξ)) ∧
    modelPhase V ξ =
      saddleTransQuad V (saddleY V (V.z + ξ)) + saddleLongQuad V (saddleS V (V.z + ξ)) := by
  let H := hessianMatrix V.U V.isEKPotential.smooth V.z
  let e := WithLp.ofLp (saddleAxis V)
  let x := WithLp.ofLp ξ
  let s := saddleS V (V.z + ξ)
  have heig : H *ᵥ e = (-saddleLam V) • e := (saddleAxis_spec V).2.2.1
  have hH : H.IsHermitian := (hessian_tests V.U V.z
    ((potential_assumptions V).smooth.of_le (by simp)).contDiffAt).1
  have hs : x ⬝ᵥ e = s := by
    simp only [s, saddleS, add_sub_cancel_left, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, x, e]
  have hee : e ⬝ᵥ H *ᵥ e = -saddleLam V := by rw [saddleLam, neg_neg]
  have hxe : x ⬝ᵥ H *ᵥ e = -saddleLam V * s := by
    rw [heig, dotProduct_smul, smul_eq_mul, hs]
  have hex : e ⬝ᵥ H *ᵥ x = -saddleLam V * s := by
    simpa only [star_trivial, hxe] using hH.star_dotProduct_mulVec_comm e x
  have hy : WithLp.ofLp (saddleY V (V.z + ξ)) = x - s • e := by
    simp only [saddleY, add_sub_cancel_left, WithLp.ofLp_sub, WithLp.ofLp_smul, s, x, e]
  have htrans : saddleTransQuad V (saddleY V (V.z + ξ)) =
      (x ⬝ᵥ H *ᵥ x) / 2 + saddleLongQuad V s := by
    change 1 / 2 * (WithLp.ofLp (saddleY V (V.z + ξ)) ⬝ᵥ
      H *ᵥ WithLp.ofLp (saddleY V (V.z + ξ))) = _
    rw [hy, saddleLongQuad]
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hxe, hex, hee]
    ring
  constructor
  · rw [modelPotential, quadraticPhase_eq_dotProduct, htrans]
    exact (add_sub_cancel_right _ _).symm
  · rw [modelPhase, quadraticPhase_eq_dotProduct, saddleAbsHessian, htrans, saddleLongQuad]
    change (x ⬝ᵥ (H + (2 * saddleLam V) • vecMulVec e e) *ᵥ x) / 2 = _
    simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
      IsCentralScalar.op_smul_eq_smul, smul_eq_mul, dotProduct_comm e x, hs]
    ring

/-- The second-order remainder is smooth jointly in `t` and `ξ`, and multiplication by `t²`
recovers the potential difference with the quadratic term subtracted. On the rescaled neck for
`0 ≤ t ≤ √ε`, its absolute value is at most `modelPhase V ξ / 8`, and each parameter derivative
of order `k ≥ 1` is bounded by a constant times `‖ξ‖^(k+2)`. -/
theorem taylor_continuation {d : ℕ} (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r}) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => secondOrderRemainder V.U V.z z.1 z.2) ∧
    (∀ t : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d),
      t ^ 2 * secondOrderRemainder V.U V.z t ξ =
        V.U (V.z + t • ξ) - V.U V.z - t ^ 2 * modelPotential V ξ) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin d),
      V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r →
      ∀ t ∈ Icc (0 : ℝ) (Real.sqrt (ε : ℝ)),
        |secondOrderRemainder V.U V.z t ξ| ≤ modelPhase V ξ / 8 ∧
        |iteratedDeriv k (fun s => secondOrderRemainder V.U V.z s ξ) t| ≤ C * ‖ξ‖ ^ (k + 2)) := by
  have hV := potential_assumptions V
  have hlam := (saddleAxis_spec V).1
  obtain ⟨r', hrr', hR, -⟩ := r.property.exists_box
  have hr' : 0 < r' := r.property.pos.trans hrr'
  -- The potential is bounded above on the larger box. Its quadratic growth gives a
  -- fixed compact ball containing the whole box.
  obtain ⟨c, hc, B, hB⟩ := hV.quadratic_lower
  let L := Real.sqrt (max 0 ((V.U V.z + 9 / 4 * r' + B) / c))
  have hball : neckBox V r' ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L := by
    intro x hx
    have hG := hx.2
    have hg : 0 ≤ saddleLongQuad V (saddleS V x) :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hupper := (abs_le.mp (hR x hx)).2
    rw [saddleRemainder] at hupper
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ Real.sqrt (max 0 ((V.U V.z + 9 / 4 * r' + B) / c))
    rw [Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
    apply le_max_of_le_right
    apply (le_div_iff₀ hc).2
    linarith only [hB x, hupper, hG, hg]
  have hz : V.z ∈ neckBox V r' := by
    change saddleLongQuad V (saddleS V V.z) < 5 * r' ∧
      saddleTransQuad V (saddleY V V.z) < 2 * r'
    simp only [saddleS, saddleY, sub_self, inner_zero_right, zero_smul, saddleLongQuad,
      saddleTransQuad, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨hsmooth, hidentity, hderiv, -⟩ :=
    rescaled_taylor_continuation_and_remainder V.U hV.smooth V.z _
      (isCompact_closedBall _ _) (convex_closedBall _ _) (hball hz)
  have htaylor (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
      taylorValue V.U V.z 2 (t • ξ) = V.U V.z + t ^ 2 * modelPotential V ξ := by
    have hcrit : fderiv ℝ V.U V.z = 0 :=
      (hV.fderiv_eq_zero_iff V.z).2 (Or.inr (Or.inr rfl))
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, hcrit,
      zero_apply, modelPotential, quadraticPhase_eq_dotProduct,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth,
      WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  have hid (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
      t ^ 2 * secondOrderRemainder V.U V.z t ξ =
        V.U (V.z + t • ξ) - V.U V.z - t ^ 2 * modelPotential V ξ := by
    rw [hidentity, htaylor, sub_add_eq_sub_sub]
  refine ⟨hsmooth, hid, fun k _ => ?_⟩
  obtain ⟨C, -, hC⟩ := hderiv k
  refine ⟨C, fun ε ξ hneck t ht => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  have hδ : 0 < δ := Real.sqrt_pos.2 ε.property.1
  have hg (a : ℝ) : saddleLongQuad V (saddleS V (V.z + a • ξ)) =
      a ^ 2 * saddleLongQuad V (saddleS V (V.z + ξ)) := by
    simp only [saddleS, add_sub_cancel_left, inner_smul_right, saddleLongQuad]
    ring
  have hG (a : ℝ) : saddleTransQuad V (saddleY V (V.z + a • ξ)) =
      a ^ 2 * saddleTransQuad V (saddleY V (V.z + ξ)) := by
    have hy : saddleY V (V.z + a • ξ) = a • saddleY V (V.z + ξ) := by
      simp only [saddleY, saddleS, add_sub_cancel_left, inner_smul_right, smul_sub, smul_smul]
    rw [hy, saddleTransQuad_smul]
  have hphase (a : ℝ) :
      (saddleLongQuad V (saddleS V (V.z + a • ξ)) +
        saddleTransQuad V (saddleY V (V.z + a • ξ))) / 8 =
      a ^ 2 * (modelPhase V ξ / 8) := by
    rw [hg, hG, ← mul_add, add_comm (saddleLongQuad V _),
      ← (saddle_quadratic_parts V ξ).2, mul_div_assoc]
  have hsegment (a : ℝ) (ha : a ∈ Icc (0 : ℝ) δ) : V.z + a • ξ ∈ neckBox V r' := by
    have hscale : a ^ 2 / δ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hδ)).2
      ((sq_le_sq₀ ha.1 hδ.le).2 ha.2)
    have hcompare (Q b : ℝ) (hb : 0 ≤ b) (hQ : δ ^ 2 * Q ≤ b) : a ^ 2 * Q ≤ b := by
      calc a ^ 2 * Q = (a ^ 2 / δ ^ 2) * (δ ^ 2 * Q) := by field_simp
        _ ≤ (a ^ 2 / δ ^ 2) * b := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ ≤ b := mul_le_of_le_one_left hb hscale
    have hne := hneck
    change saddleLongQuad V (saddleS V (V.z + δ • ξ)) < 4 * (r : ℝ) ∧
      saddleTransQuad V (saddleY V (V.z + δ • ξ)) < (r : ℝ) at hne
    rw [hg, hG] at hne
    change saddleLongQuad V (saddleS V (V.z + a • ξ)) < 5 * r' ∧
      saddleTransQuad V (saddleY V (V.z + a • ξ)) < 2 * r'
    rw [hg, hG]
    exact ⟨(hcompare _ _ (mul_nonneg (by norm_num) r.property.pos.le) hne.1.le).trans_lt
      (by linarith only [hrr', hr']),
      (hcompare _ _ r.property.pos.le hne.2.le).trans_lt (by linarith only [hrr', hr'])⟩
  have hbound (a : ℝ) (ha : a ∈ Icc (0 : ℝ) δ) (ha₀ : a ≠ 0) :
      |secondOrderRemainder V.U V.z a ξ| ≤ modelPhase V ξ / 8 := by
    have h := hR _ (hsegment a ha)
    have hquad := (saddle_quadratic_parts V (a • ξ)).1
    rw [hG, hg, ← mul_sub, ← (saddle_quadratic_parts V ξ).1] at hquad
    have hrem : saddleRemainder V (V.z + a • ξ) =
        a ^ 2 * secondOrderRemainder V.U V.z a ξ := by
      rw [hid, saddleRemainder, ← hquad, (saddle_quadratic_parts V (a • ξ)).1]
      ring
    rw [hrem, abs_mul, abs_of_nonneg (sq_nonneg _), hphase] at h
    exact le_of_mul_le_mul_left h (sq_pos_of_ne_zero ha₀)
  refine ⟨?_, hC ξ t (hball (hsegment t ht))⟩
  by_cases ht₀ : t = 0
  · subst t
    -- In every direction a small positive displacement lies in an admissible box.
    -- The neck remainder bound there implies that the phase in this direction is nonnegative.
    obtain ⟨r₀, hr₀, hscale⟩ := exists_isNeckScale V
    obtain ⟨ρ, hρ, hR₀, -⟩ := (hscale r₀ ⟨hr₀, le_rfl⟩).exists_box
    have hρpos := hr₀.trans hρ
    have hsmall (Q b : ℝ) (hb : 0 < b) : ∀ᶠ a in 𝓝 (0 : ℝ), a ^ 2 * Q < b := by
      have hc : ContinuousAt (fun a : ℝ => a ^ 2 * Q) 0 := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simpa only [zero_pow two_ne_zero, zero_mul])
    have hnear : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), V.z + a • ξ ∈ neckBox V ρ := by
      filter_upwards [hsmall (saddleLongQuad V (saddleS V (V.z + ξ))) (5 * ρ) (by positivity),
        hsmall (saddleTransQuad V (saddleY V (V.z + ξ))) (2 * ρ) (by positivity)] with a ha hA
      change saddleLongQuad V (saddleS V (V.z + a • ξ)) < 5 * ρ ∧
        saddleTransQuad V (saddleY V (V.z + a • ξ)) < 2 * ρ
      rw [hg, hG]
      exact ⟨ha, hA⟩
    have hpos : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨a, ha, habox⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
    have hnonneg := (abs_nonneg _).trans (hR₀ _ habox)
    rw [hphase] at hnonneg
    have hphase₀ := nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos (mem_Ioi.mp ha))
    simpa only [secondOrderRemainder, mul_zero, zero_smul, add_zero, sub_self,
      intervalIntegral.integral_zero, abs_zero] using hphase₀
  · exact hbound t ht ht₀

/-- For `0 ≤ t ≤ √ε` and `V.z + √ε • ξ` in the neck, the parameter derivative of `weight V t ξ`
of order `k ≥ 1` is bounded in absolute value by a constant times
`(1 + ‖ξ‖)^(3*k) * exp(modelPhase V ξ / 8)`. -/
theorem weight_derivatives {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
      V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r →
      ∀ t ∈ Icc (0 : ℝ) (Real.sqrt (ε : ℝ)),
        |iteratedDeriv k (fun s => weight V s ξ) t| ≤
          C * (1 + ‖ξ‖) ^ (3 * k) * Real.exp (modelPhase V ξ / 8) := by
  classical
  obtain ⟨hsmooth, -, hderiv⟩ := taylor_continuation V r
  choose A hA using fun j : ℕ => hderiv (j + 1) (by omega)
  intro k hk
  let K : ℝ := 1 + ∑ j ∈ Finset.range k, |A j|
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨(Nat.factorial k : ℝ) * K ^ k, fun ε ξ hneck t ht => ?_⟩
  have hbase : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
  have hf : ContDiff ℝ k (fun s : ℝ => -secondOrderRemainder V.U V.z s ξ) :=
    ((hsmooth.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)).neg
  have hexp : ∀ j : ℕ, j ≤ k →
      ‖iteratedFDeriv ℝ j Real.exp (-secondOrderRemainder V.U V.z t ξ)‖ ≤
        Real.exp (modelPhase V ξ / 8) := by
    intro j _
    rw [TauCeti.norm_iteratedFDeriv_real_exp]
    exact Real.exp_le_exp.mpr
      ((neg_le_abs _).trans (hA 0 ε ξ hneck t ht).1)
  have hpower : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDeriv ℝ i (fun s : ℝ => -secondOrderRemainder V.U V.z s ξ) t‖ ≤
        (K * (1 + ‖ξ‖) ^ 3) ^ i := by
    intro i hi hik
    have hAi : A (i - 1) ≤ K := calc
      A (i - 1) ≤ |A (i - 1)| := le_abs_self _
      _ ≤ ∑ j ∈ Finset.range k, |A j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (A j))
          (Finset.mem_range.mpr (by omega))
      _ ≤ K := le_add_of_nonneg_left (by norm_num)
    have hRi := (hA (i - 1) ε ξ hneck t ht).2
    have hi' : i - 1 + 1 = i := by omega
    rw [hi'] at hRi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg,
      norm_neg, Real.norm_eq_abs]
    calc
      _ ≤ A (i - 1) * ‖ξ‖ ^ (i + 2) := hRi
      _ ≤ K * ‖ξ‖ ^ (i + 2) :=
        mul_le_mul_of_nonneg_right hAi (pow_nonneg (norm_nonneg _) _)
      _ ≤ K ^ i * (1 + ‖ξ‖) ^ (3 * i) := by
        apply mul_le_mul (le_self_pow₀ hK (by omega))
          ((pow_le_pow_left₀ (norm_nonneg ξ) (le_add_of_nonneg_left (by norm_num)) _).trans
            (pow_le_pow_right₀ hbase (by omega))) (by positivity) (by positivity)
      _ = (K * (1 + ‖ξ‖) ^ 3) ^ i := by rw [mul_pow, ← pow_mul]
  have h := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
    Real.contDiff_exp.contDiffAt hf.contDiffAt hexp hpower
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  change |iteratedDeriv k (fun s => weight V s ξ) t| ≤ _ at h
  calc
    _ ≤ (Nat.factorial k : ℝ) * Real.exp (modelPhase V ξ / 8) *
        (K * (1 + ‖ξ‖) ^ 3) ^ k := h
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end EyringKramer.CorrectorAnalysis

end
