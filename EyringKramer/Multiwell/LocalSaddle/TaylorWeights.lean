/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Lib.Calculus.RescaledTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.LocalSaddle.JetIdentities
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.LocalSaddle.WeightJets
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-! # Taylor continuation of the local weight -/

public section

open Matrix MvPolynomial Set
open scoped ContDiff RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

/-- At a critical point the integral weight exponent smoothly extends the negative rescaled
Taylor remainder. On a bounded star-convex region the quadratic bound transfers to the exponent,
and the scale derivatives satisfy uniform directional estimates. -/
theorem weight_exponent_continuation {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : EuclideanSpace ℝ (Fin d))
    (R : Set (EuclideanSpace ℝ (Fin d)))
    (hR : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) R) (hRb : Bornology.IsBounded R)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) (hc : fderiv ℝ u a = 0)
    (hrem : ∀ y ∈ R, |u (a + y) - u a - quadraticTerm u a y| ≤ precisionQuadratic S y / 8) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => weightExponent u a q.1 q.2) ∧
    (∀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      t ^ 2 * weightExponent u a t ξ = -(u (a + t • ξ) - u a - t ^ 2 * quadraticTerm u a ξ)) ∧
    (∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ ξ : EuclideanSpace ℝ (Fin d), δ • ξ ∈ R →
      ∀ t ∈ Icc (0 : ℝ) δ, |weightExponent u a t ξ| ≤ precisionQuadratic S ξ / 8) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ ξ : EuclideanSpace ℝ (Fin d), δ • ξ ∈ R →
      ∀ t ∈ Icc (0 : ℝ) δ,
        |iteratedDeriv k (fun s => weightExponent u a s ξ) t| ≤ C * ‖ξ‖ ^ (k + 2) := by
  obtain ⟨r, hr, hRr⟩ := hRb.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin d))
  have hball {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ R) : a + y ∈ Metric.closedBall a r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hRr hy
  obtain ⟨hsmooth, hidentity, hderiv, -⟩ :=
    rescaled_taylor_continuation_and_remainder u hu a _
      (isCompact_closedBall a r) (convex_closedBall a r) (Metric.mem_closedBall_self hr.le)
  have hquadratic (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
      quadraticTerm u a (t • ξ) = t ^ 2 * quadraticTerm u a ξ := by
    have hscale : iteratedFDeriv ℝ 2 u a (fun _ => t • ξ) =
        t ^ 2 * iteratedFDeriv ℝ 2 u a (fun _ => ξ) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (iteratedFDeriv ℝ 2 u a).map_smul_univ (fun _ => t) (fun _ => ξ)
    rw [quadraticTerm, quadraticTerm, hscale, mul_div_assoc]
  have htaylor (y : EuclideanSpace ℝ (Fin d)) :
      taylorValue u a 2 y = u a + quadraticTerm u a y := by
    rw [(smooth_taylor_jet_integral_remainder u hu a 2 _
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).1 y]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, eval_jet u hu a y 0,
      eval_jet u hu a y 1, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hc, zero_apply,
      jet_evaluation u hu a 2 le_rfl y, quadraticTerm]
    norm_num [Nat.factorial]
  have hid (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
      t ^ 2 * weightExponent u a t ξ =
        -(u (a + t • ξ) - u a - t ^ 2 * quadraticTerm u a ξ) := by
    rw [weightExponent, mul_neg, hidentity, htaylor, hquadratic, sub_add_eq_sub_sub]
  have hsegment {δ t : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} (hδ : 0 ≤ δ)
      (hξ : δ • ξ ∈ R) (ht : t ∈ Icc (0 : ℝ) δ) : t • ξ ∈ R := by
    rcases eq_or_lt_of_le hδ with rfl | hδpos
    · have ht₀ : t = 0 := le_antisymm ht.2 ht.1
      simpa only [ht₀] using hξ
    · have h := hR.smul_mem hξ (div_nonneg ht.1 hδ) ((div_le_one hδpos).2 ht.2)
      rwa [smul_smul, div_mul_cancel₀ _ hδpos.ne'] at h
  refine ⟨hsmooth.neg, hid, ?_, ?_⟩
  · intro δ hδ _ ξ hξ t ht
    by_cases ht₀ : t = 0
    · subst t
      have hnonneg : 0 ≤ precisionQuadratic S ξ := by
        apply div_nonneg _ (by norm_num)
        simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp ξ)
      simpa only [weightExponent, secondOrderRemainder, mul_zero, zero_smul, add_zero,
        sub_self, intervalIntegral.integral_zero, neg_zero, abs_zero] using
        (div_nonneg hnonneg (by norm_num : (0 : ℝ) ≤ 8))
    · have hprecision : precisionQuadratic S (t • ξ) = t ^ 2 * precisionQuadratic S ξ := by
        simpa only [quadraticPhase_eq_dotProduct, precisionQuadratic] using
          quadraticPhase_smul S t ξ
      have hscaled : |t ^ 2 * weightExponent u a t ξ| ≤ t ^ 2 * (precisionQuadratic S ξ / 8) := by
        rw [hid, abs_neg, ← hquadratic, ← mul_div_assoc, ← hprecision]
        exact hrem _ (hsegment hδ hξ ht)
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at hscaled
      exact le_of_mul_le_mul_left hscaled (sq_pos_of_ne_zero ht₀)
  · intro k _
    obtain ⟨C, hC, hbound⟩ := hderiv k
    refine ⟨C, hC, fun δ hδ _ ξ hξ t ht => ?_⟩
    simpa only [weightExponent, iteratedDeriv_fun_neg, abs_neg] using
      hbound ξ t (hball (hsegment hδ hξ ht))


/-- The Faà di Bruno bound on a bounded centered region. This generalizes the calculation
in `Correctors/Analysis/Taylor.lean`, including order zero and positive constants. -/
private theorem normalized_weight_derivatives {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : EuclideanSpace ℝ (Fin d)) (R : Set (EuclideanSpace ℝ (Fin d)))
    (hR : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) R) (hRb : Bornology.IsBounded R)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) (hc : fderiv ℝ u a = 0)
    (hrem : ∀ y ∈ R, |u (a + y) - u a - quadraticTerm u a y| ≤ precisionQuadratic S y / 8)
    (k : ℕ) : ∃ C > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∀ ξ : EuclideanSpace ℝ (Fin d), δ • ξ ∈ R → ∀ t ∈ Icc (0 : ℝ) δ,
        |iteratedDeriv k (fun s => normalizedWeight u a s ξ) t| ≤
          C * (1 + ‖ξ‖) ^ (3 * k) * Real.exp (precisionQuadratic S ξ / 8) := by
  classical
  obtain ⟨hsmooth, -, hvalue, hderiv⟩ :=
    weight_exponent_continuation u hu a R hR hRb S hS hc hrem
  by_cases hk : k = 0
  · subst k
    refine ⟨1, one_pos, fun δ hδ hδ₁ ξ hξ t ht => ?_⟩
    simp only [iteratedDeriv_zero, mul_zero, pow_zero, mul_one, one_mul, normalizedWeight,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hvalue δ hδ hδ₁ ξ hξ t ht))
  choose A hApos hA using fun j : ℕ => hderiv (j + 1) (by omega)
  let K : ℝ := 1 + ∑ j ∈ Finset.range k, A j
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => (hApos j).le)
  refine ⟨(k.factorial : ℝ) * K ^ k, by positivity, fun δ hδ hδ₁ ξ hξ t ht => ?_⟩
  have hbase : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
  have hpair : ContDiff ℝ k (fun s : ℝ => (s, ξ)) :=
    contDiff_id.prodMk contDiff_const
  have hf := (hsmooth.of_le (show (k : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp hpair
  change ContDiff ℝ k (fun s : ℝ => weightExponent u a s ξ) at hf
  have hexp : ∀ j : ℕ, j ≤ k →
      ‖iteratedFDeriv ℝ j Real.exp (weightExponent u a t ξ)‖ ≤
        Real.exp (precisionQuadratic S ξ / 8) := by
    intro j _
    rw [TauCeti.norm_iteratedFDeriv_real_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hvalue δ hδ hδ₁ ξ hξ t ht))
  have hpower : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDeriv ℝ i (fun s : ℝ => weightExponent u a s ξ) t‖ ≤
        (K * (1 + ‖ξ‖) ^ 3) ^ i := by
    intro i hi hik
    have hAi : A (i - 1) ≤ K :=
      (Finset.single_le_sum (fun j _ => (hApos j).le)
        (Finset.mem_range.mpr (by omega : i - 1 < k))).trans
          (le_add_of_nonneg_left zero_le_one)
    have hRi := hA (i - 1) δ hδ hδ₁ ξ hξ t ht
    rw [show i - 1 + 1 = i by omega] at hRi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    calc
      _ ≤ A (i - 1) * ‖ξ‖ ^ (i + 2) := hRi
      _ ≤ K ^ i * (1 + ‖ξ‖) ^ (3 * i) := by
        apply mul_le_mul (hAi.trans (le_self_pow₀ hK (by omega)))
          ((pow_le_pow_left₀ (norm_nonneg ξ) (le_add_of_nonneg_left zero_le_one) _).trans
            (pow_le_pow_right₀ hbase (by omega))) (by positivity) (by positivity)
      _ = (K * (1 + ‖ξ‖) ^ 3) ^ i := by rw [mul_pow, ← pow_mul]
  have h := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
    Real.contDiff_exp.contDiffAt hf.contDiffAt hexp hpower
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  change |iteratedDeriv k (fun s => normalizedWeight u a s ξ) t| ≤ _ at h
  calc
    _ ≤ (k.factorial : ℝ) * Real.exp (precisionQuadratic S ξ / 8) *
        (K * (1 + ‖ξ‖) ^ 3) ^ k := h
    _ = _ := by rw [mul_pow, ← pow_mul]; ring


/-- The normalized weight has the finite polynomial expansion with the fixed Gaussian majorant.
The local Taylor estimate is used only when `δ * (1 + ‖ξ‖)^3 ≤ 1`. -/
theorem normalized_weight_remainder {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : EuclideanSpace ℝ (Fin d))
    (R : Set (EuclideanSpace ℝ (Fin d)))
    (hR : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) R)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) (hc : fderiv ℝ u a = 0)
    (hrem : ∀ y ∈ R, |u (a + y) - u a - quadraticTerm u a y| ≤ precisionQuadratic S y / 8)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∀ ξ : EuclideanSpace ℝ (Fin d), δ • ξ ∈ R →
        |normalizedWeight u a δ ξ - ∑ m ∈ Finset.range (n + 1),
          δ ^ m * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) m)| ≤
            C * δ ^ (n + 1) * (1 + ‖ξ‖) ^ (3 * (n + 1)) *
              Real.exp (precisionQuadratic S ξ / 8) := by
  classical
  by_cases hR₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ R
  swap
  · refine ⟨1, one_pos, fun δ _ _ ξ hξ => False.elim (hR₀ ?_)⟩
    simpa only [zero_smul] using hR.smul_mem hξ (le_refl (0 : ℝ)) zero_le_one
  let B := R ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ B :=
    ⟨hR₀, Metric.mem_closedBall_self zero_le_one⟩
  have hBstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) B :=
    hR.inter ((convex_closedBall _ _).starConvex hB₀.2)
  have hBb : Bornology.IsBounded B :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).isBounded.subset inter_subset_right
  have hBrem : ∀ y ∈ B,
      |u (a + y) - u a - quadraticTerm u a y| ≤ precisionQuadratic S y / 8 :=
    fun y hy => hrem y hy.1
  choose A hApos hA using normalized_weight_derivatives u hu a B hBstar hBb S hS hc hBrem
  let c := fun j => A j / (j.factorial : ℝ)
  have hcpos (j : ℕ) : 0 < c j := div_pos (hApos j) (by positivity)
  let C₁ := c (n + 1)
  let C₂ := 1 + ∑ j ∈ Finset.range (n + 1), c j
  have hC₂ : 0 < C₂ := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => (hcpos j).le)
  refine ⟨C₁ + C₂, add_pos (hcpos _) hC₂, fun δ hδ hδ₁ ξ hξ => ?_⟩
  let b := 1 + ‖ξ‖
  let X := δ * b ^ 3
  let E := Real.exp (precisionQuadratic S ξ / 8)
  have hb : 1 ≤ b := le_add_of_nonneg_right (norm_nonneg ξ)
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hX (j : ℕ) : X ^ j = δ ^ j * b ^ (3 * j) := by
    dsimp only [X]
    rw [mul_pow, ← pow_mul]
  have hpoly : taylorValue (fun t => normalizedWeight u a t ξ) 0 n δ =
      ∑ j ∈ Finset.range (n + 1),
        δ ^ j * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j) := by
    rw [taylorValue_real_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← normalized_weight_coefficient u hu a hc j ξ]
    ring
  have hgoal : (C₁ + C₂) * δ ^ (n + 1) * b ^ (3 * (n + 1)) * E =
      (C₁ + C₂) * X ^ (n + 1) * E := by rw [hX]; ring
  change _ ≤ (C₁ + C₂) * δ ^ (n + 1) * b ^ (3 * (n + 1)) * E
  rw [hgoal]
  by_cases hsmall : X ≤ 1
  · have hnorm : ‖δ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
      calc
        δ * ‖ξ‖ ≤ δ * b ^ 3 := mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hb (by decide))) hδ
        _ ≤ 1 := hsmall
    have hξB : δ • ξ ∈ B := ⟨hξ, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, ξ)) :=
      contDiff_id.prodMk contDiff_const
    have hsmooth := Real.contDiff_exp.comp
      ((weight_exponent_continuation u hu a B hBstar hBb S hS hc hBrem).1.comp hpair)
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => normalizedWeight u a t ξ) at hsmooth
    have hTaylor := (rescaled_taylor_continuation_and_remainder u hu a {a}
      isCompact_singleton (convex_singleton a) (mem_singleton a)).2.2.2
    have hbound := hTaylor (fun t => normalizedWeight u a t ξ) n 0 δ
      (A (n + 1) * b ^ (3 * (n + 1)) * E)
      (fun t _ => (hsmooth.of_le (by simp)).contDiffAt)
      (fun t ht => hA (n + 1) δ hδ hδ₁ ξ hξB t (by rwa [uIcc_of_le hδ] at ht))
    rw [sub_zero, hpoly, abs_of_nonneg hδ] at hbound
    calc
      _ ≤ (A (n + 1) * b ^ (3 * (n + 1)) * E) * δ ^ (n + 1) /
          ((n + 1).factorial : ℝ) := hbound
      _ = C₁ * X ^ (n + 1) * E := by rw [hX]; dsimp only [C₁, c]; ring
      _ ≤ (C₁ + C₂) * X ^ (n + 1) * E := by
        gcongr
        exact le_add_of_nonneg_right hC₂.le
  · have hlarge : 1 ≤ X := (lt_of_not_ge hsmall).le
    have hweight : |normalizedWeight u a δ ξ| ≤ E := by
      let r := ‖δ • ξ‖
      let T := R ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      have hTstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) T :=
        hR.inter ((convex_closedBall _ _).starConvex
          (Metric.mem_closedBall_self (norm_nonneg _)))
      have hTb : Bornology.IsBounded T :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).isBounded.subset
          inter_subset_right
      have hξT : δ • ξ ∈ T := ⟨hξ, by
        rw [Metric.mem_closedBall, dist_zero_right]⟩
      have hvalue := (weight_exponent_continuation u hu a T hTstar hTb S hS hc
        (fun y hy => hrem y hy.1)).2.2.1 δ hδ hδ₁ ξ hξT δ ⟨hδ, le_rfl⟩
      rw [normalizedWeight, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans hvalue)
    have hcoeff (j : ℕ) (hj : j ≤ n) :
        |δ ^ j * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j)| ≤
          c j * X ^ (n + 1) * E := by
      have hder := hA j 0 (le_refl _) zero_le_one ξ
        (by simpa only [zero_smul] using hB₀) 0 ⟨le_refl _, le_refl _⟩
      have hjbound : |eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j)| ≤
          c j * b ^ (3 * j) * E := by
        rw [← normalized_weight_coefficient u hu a hc j ξ, abs_div,
          abs_of_pos (by positivity : 0 < (j.factorial : ℝ))]
        exact (div_le_div_of_nonneg_right hder (by positivity)).trans_eq (by dsimp [c]; ring)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hδ _)]
      calc
        _ ≤ δ ^ j * (c j * b ^ (3 * j) * E) :=
          mul_le_mul_of_nonneg_left hjbound (pow_nonneg hδ _)
        _ = c j * X ^ j * E := by rw [hX]; ring
        _ ≤ c j * X ^ (n + 1) * E :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlarge (by omega))
              (hcpos j).le) hE
    have hsum :
        |∑ j ∈ Finset.range (n + 1),
          δ ^ j * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j)| ≤
            (∑ j ∈ Finset.range (n + 1), c j) * X ^ (n + 1) * E := by
      calc
        _ ≤ ∑ j ∈ Finset.range (n + 1),
            |δ ^ j * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n + 1), c j * X ^ (n + 1) * E :=
          Finset.sum_le_sum fun j hj => hcoeff j (by
            have := Finset.mem_range.mp hj; omega)
        _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
    calc
      _ ≤ |normalizedWeight u a δ ξ| +
          |∑ j ∈ Finset.range (n + 1),
            δ ^ j * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j)| := abs_sub _ _
      _ ≤ E + (∑ j ∈ Finset.range (n + 1), c j) * X ^ (n + 1) * E :=
        add_le_add hweight hsum
      _ ≤ X ^ (n + 1) * E +
          (∑ j ∈ Finset.range (n + 1), c j) * X ^ (n + 1) * E := by
        refine add_le_add ?_ le_rfl
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n + 1) hlarge) hE
      _ = C₂ * X ^ (n + 1) * E := by dsimp only [C₂]; ring
      _ ≤ (C₁ + C₂) * X ^ (n + 1) * E := by
        gcongr
        exact le_add_of_nonneg_left (hcpos (n + 1)).le

/-- On the rescaled saddle box, the exponent and inverse weight obey the Gaussian bound,
and the exponent derivatives and finite weight expansion are uniform in the noise. -/
theorem saddle_weight_remainder {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z) :
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d), z.val + Real.sqrt (ε : ℝ) • ξ ∈ N.domain →
        ∀ t ∈ Icc (0 : ℝ) (Real.sqrt (ε : ℝ)),
          |iteratedDeriv k (fun s => weightExponent U.U z.val s ξ) t| ≤ C * ‖ξ‖ ^ (k + 2)) ∧
    (∀ ε : Ioc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d), z.val + Real.sqrt (ε : ℝ) • ξ ∈ N.domain →
        (∀ t ∈ Icc (0 : ℝ) (Real.sqrt (ε : ℝ)),
          |weightExponent U.U z.val t ξ| ≤ precisionQuadratic z.precision ξ / 8) ∧
        (normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ)⁻¹ ≤
          Real.exp (precisionQuadratic z.precision ξ / 8)) ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d), z.val + Real.sqrt (ε : ℝ) • ξ ∈ N.domain →
        |normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ - ∑ m ∈ Finset.range (n + 1),
          (Real.sqrt (ε : ℝ)) ^ m * eval (WithLp.ofLp ξ) (weightPoly F.data.P m)| ≤
            C * (Real.sqrt (ε : ℝ)) ^ (n + 1) * (1 + ‖ξ‖) ^ (3 * (n + 1)) *
              Real.exp (precisionQuadratic z.precision ξ / 8) := by
  let R : Set (EuclideanSpace ℝ (Fin d)) := {y | z.val + y ∈ N.domain}
  have hquad := (scaled_profile_identification F).1
  have hphase (y : EuclideanSpace ℝ (Fin d)) :
      precisionQuadratic z.precision y =
        (saddleQuadratics z (z.val + y)).1 + (saddleQuadratics z (z.val + y)).2 := by
    have hform := hquad y
    rw [quadraticTerm, iteratedFDeriv_two_apply,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth] at hform
    simp only [precisionQuadratic, HeightSaddle.precision, add_mulVec, smul_mulVec,
      vecMulVec_mulVec, dotProduct_add, dotProduct_smul, IsCentralScalar.op_smul_eq_smul,
      smul_eq_mul, saddleQuadratics, add_sub_cancel_left, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm (WithLp.ofLp y) (WithLp.ofLp z.axis)] at hform ⊢
    linear_combination hform
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) R := by
    refine starConvex_zero_iff.mpr fun y hy t ht₀ ht₁ => ?_
    obtain ⟨hg, hj⟩ : z.val + y ∈ N.domain := hy
    have hs : (t ^ 2 : ℝ) ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ ht₀ ht₁ 2
    have hg₀ : 0 ≤ (saddleQuadratics z (z.val + y)).1 := by
      simp only [saddleQuadratics, add_sub_cancel_left]
      exact div_nonneg (mul_nonneg F.lam_pos.le (sq_nonneg _)) (by norm_num)
    have hj₀ : 0 ≤ (saddleQuadratics z (z.val + y)).2 := by
      apply div_nonneg _ (by norm_num)
      simpa only [star_trivial] using F.posDef.posSemidef.dotProduct_mulVec_nonneg _
    have hscale : saddleQuadratics z (z.val + t • y) =
        (t ^ 2 * (saddleQuadratics z (z.val + y)).1,
          t ^ 2 * (saddleQuadratics z (z.val + y)).2) := by
      simp only [saddleQuadratics, add_sub_cancel_left, real_inner_smul_left]
      congr 1
      · ring
      · rw [← smul_smul, ← smul_sub]
        simpa only [quadraticPhase_eq_dotProduct] using
          quadraticPhase_smul z.precision t (y - ⟪y, z.axis⟫ • z.axis)
    change (saddleQuadratics z (z.val + t • y)).1 < 4 * N.r ∧
      (saddleQuadratics z (z.val + t • y)).2 < N.r
    rw [hscale]
    exact ⟨(mul_le_of_le_one_left hg₀ hs).trans_lt hg,
      (mul_le_of_le_one_left hj₀ hs).trans_lt hj⟩
  have hbounded : Bornology.IsBounded R := by
    obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticPhase z.precision F.posDef
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (5 * N.r / c), ?_⟩
    intro y hy
    obtain ⟨hg, hj⟩ : z.val + y ∈ N.domain := hy
    have hr : 0 ≤ 5 * N.r / c := div_nonneg
      (mul_nonneg (by norm_num) N.radius_pos.le) hc.le
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hr,
      le_div_iff₀ hc, mul_comm]
    have hybound := hcoerc y
    rw [quadraticPhase_eq_dotProduct, ← precisionQuadratic, hphase] at hybound
    linarith only [hybound, hg, hj]
  have hrem : ∀ y ∈ R,
      |U.U (z.val + y) - U.U z.val - quadraticTerm U.U z.val y| ≤
        precisionQuadratic z.precision y / 8 := by
    intro y hy
    obtain ⟨hg, hj⟩ : z.val + y ∈ N.domain := hy
    have hcenter : U.U z.val + quadraticTerm U.U z.val y =
        L.H - (saddleQuadratics z (z.val + y)).1 + (saddleQuadratics z (z.val + y)).2 := by
      rw [z.property.2, hquad y]
      ring
    rw [sub_sub, hcenter, hphase]
    exact N.taylor _ hg.le hj.le
  obtain ⟨-, -, hvalue, hderiv⟩ :=
    weight_exponent_continuation U.U U.smooth z.val R hstar hbounded _ F.posDef z.property.1 hrem
  have hsqrt (ε : Ioc (0 : ℝ) 1) : Real.sqrt (ε : ℝ) ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
  refine ⟨?_, ?_, fun n => ?_⟩
  · intro k hk
    obtain ⟨C, hC, hbound⟩ := hderiv k hk
    exact ⟨C, hC, fun ε ξ hξ => hbound _ (Real.sqrt_nonneg _) (hsqrt ε) ξ hξ⟩
  · intro ε ξ hξ
    have hbound := hvalue _ (Real.sqrt_nonneg _) (hsqrt ε) ξ hξ
    refine ⟨hbound, ?_⟩
    rw [normalizedWeight, ← Real.exp_neg, Real.exp_le_exp]
    exact (neg_le_abs _).trans (hbound _ ⟨Real.sqrt_nonneg _, le_rfl⟩)
  · obtain ⟨C, hC, hbound⟩ :=
      normalized_weight_remainder U.U U.smooth z.val R hstar _ F.posDef z.property.1 hrem n
    exact ⟨C, hC, fun ε ξ hξ => hbound _ (Real.sqrt_nonneg _) (hsqrt ε) ξ hξ⟩

end EyringKramer.Multiwell.LocalSaddle
