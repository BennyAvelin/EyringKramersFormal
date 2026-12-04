/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.Energy
import EyringKramer.Correctors.Analysis.EnergyParity
import EyringKramer.Correctors.Analysis.ModelMeasure
import EyringKramer.Correctors.Analysis.PolynomialMoments
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Finite energy expansion for the corrector trial

Expand the weight in the scaled energy integral and use the parity of the Gaussian moments to
obtain a polynomial in `ε` for the normalized trial energy.
-/

public noncomputable section

open Finset MeasureTheory MvPolynomial Set
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The coefficient of total degree `l` when the weight is truncated at degree `L`. -/
private def taylorEnergyPolynomial (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (M L l : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ range (M + 1), ∑ j ∈ range (M + 1),
    if k + j ≤ l ∧ l - k - j ≤ L then
      weightPoly D.P (l - k - j) * ∑ i, correctorField D p k i * correctorField D p j i
    else 0

private theorem taylorEnergyPolynomial_eq_energyPolynomial (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M L l : ℕ) (hl : l ≤ L) :
    taylorEnergyPolynomial D p M L l = energyPolynomial D p M l := by
  simp only [taylorEnergyPolynomial, energyPolynomial,
    show ∀ k j : ℕ, l - k - j ≤ L from fun k j => by omega, and_true]

/-- Collect the weighted squared field by total degree. -/
private theorem eval_taylorEnergyPolynomial_sum (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M L : ℕ) (t : ℝ) (ξ : E[d]) :
    (∑ w ∈ range (L + 1), t ^ w * eval (WithLp.ofLp ξ) (weightPoly D.P w)) *
        ‖∑ k ∈ range (M + 1), t ^ k • evalVec (correctorField D p k) ξ‖ ^ 2 =
      ∑ l ∈ range (L + 2 * M + 1), t ^ l * eval (WithLp.ofLp ξ)
        (taylorEnergyPolynomial D p M L l) := by
  classical
  let W := fun w => eval (WithLp.ofLp ξ) (weightPoly D.P w)
  let R := fun k j => ∑ i, eval (WithLp.ofLp ξ) (correctorField D p k i) *
    eval (WithLp.ofLp ξ) (correctorField D p j i)
  have hinner (k j : ℕ) :
      ⟪evalVec (correctorField D p k) ξ, evalVec (correctorField D p j) ξ⟫ = R k j := by
    simp only [R, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, evalVec,
      dotProduct, mul_comm]
  calc
    _ = ∑ k ∈ range (M + 1), ∑ j ∈ range (M + 1), ∑ w ∈ range (L + 1),
          t ^ (w + k + j) * (W w * R k j) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hinner, mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      simp only [W, pow_add]
      ring
    _ = ∑ k ∈ range (M + 1), ∑ j ∈ range (M + 1), ∑ l ∈ range (L + 2 * M + 1),
          t ^ l * (if k + j ≤ l ∧ l - k - j ≤ L then W (l - k - j) * R k j else 0) := by
      refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
      simp only [mul_ite, mul_zero, ← sum_filter]
      refine sum_bij (fun w _ => w + k + j) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [mem_filter, Finset.mem_range] at hk hj hw ⊢
        omega
      · intro w _ w' _ h
        omega
      · intro l hl
        simp only [mem_filter, Finset.mem_range] at hl
        refine ⟨l - k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro w _
        rw [show w + k + j - k - j = w by omega]
    _ = _ := by
      rw [sum_comm_cycle]
      refine sum_congr rfl fun l _ => ?_
      simp only [taylorEnergyPolynomial, eval_sum, mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      split <;> simp only [W, R, eval_mul, eval_sum, map_zero, mul_sum]

private def cutoffMoment (V : EKPotential d) (r : ℝ) (χs : ℝ → ℝ)
    (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hS : (saddleAbsHessian V).PosDef)
    (P : MvPolynomial (Fin d) ℝ) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ ξ in {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r},
    cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
      ∂saddleGaussian V hS

/-- All moments of the cutoff polynomial are bounded by the uncut absolute moments. -/
private theorem cutoffMoment_integrable_and_bound (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) (hS : (saddleAbsHessian V).PosDef)
    (P : MvPolynomial (Fin d) ℝ) (ε : Ioc (0 : ℝ) 1) :
    IntegrableOn (fun ξ : E[d] =>
      cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P)
      {ξ | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r} (saddleGaussian V hS) ∧
    |cutoffMoment V r χs χy hS P ε| ≤
      ∫ ξ, |eval (WithLp.ofLp ξ) P| ∂saddleGaussian V hS := by
  obtain ⟨hData, _, hmass, hweight, hmeasure, _⟩ := model_measure V
  let ρ := fun ξ : E[d] => (saddleLam V / (2 * Real.pi) / modelMass V) *
    Real.exp (-quadraticPhase (saddleAbsHessian V) ξ)
  have hdensity : saddleGaussian V hS = volume.withDensity (fun ξ => ENNReal.ofReal (ρ ξ)) := by
    rw [hmeasure]
    congr 1
    funext ξ
    rw [hweight]
    congr 1
    simp only [ρ, modelPhase]
    ring
  have hρ : Measurable ρ := by
    unfold ρ quadraticPhase
    fun_prop
  have hρ₀ : ∀ ξ, 0 ≤ ρ ξ := fun ξ =>
    mul_nonneg (div_nonneg (div_nonneg hData.1.le (by positivity)) hmass.le) (Real.exp_nonneg _)
  have hP : Integrable (fun ξ : E[d] => |eval (WithLp.ofLp ξ) P|) (saddleGaussian V hS) := by
    rw [hdensity, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρ.aemeasurable
      (ae_of_all _ hρ₀)]
    have hi := ((polynomial_gaussian_integrable _ hS P 1 zero_lt_one).1).const_mul
      (saddleLam V / (2 * Real.pi) / modelMass V)
    refine hi.congr (ae_of_all _ fun ξ => ?_)
    simp only [smul_eq_mul, ρ, neg_one_mul]
    ring
  let s := {ξ : E[d] | V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r}
  let χ := fun ξ : E[d] => cutoff V χs χy (V.z + Real.sqrt (ε : ℝ) • ξ)
  let f := fun ξ : E[d] => χ ξ ^ 2 * eval (WithLp.ofLp ξ) P
  have hχcont : Continuous χ := (continuous_cutoff V hχ).comp (by fun_prop)
  have heval : Continuous (fun ξ : E[d] => eval (WithLp.ofLp ξ) P) :=
    P.continuous_eval.comp (PiLp.continuous_ofLp 2 _)
  have hfcont : Continuous f := (hχcont.pow 2).mul heval
  have hpoint (ξ : E[d]) : ‖f ξ‖ ≤ |eval (WithLp.ofLp ξ) P| := by
    have hχξ := cutoff_mem_Icc V hχ (V.z + Real.sqrt (ε : ℝ) • ξ)
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (χ ξ))]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hχξ.1 hχξ.2)
  have hf : IntegrableOn f s (saddleGaussian V hS) :=
    hP.integrableOn.mono' hfcont.aestronglyMeasurable (ae_of_all _ hpoint)
  refine ⟨hf, ?_⟩
  calc
    |cutoffMoment V r χs χy hS P ε| ≤ ∫ ξ in s, ‖f ξ‖ ∂saddleGaussian V hS := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in s, |eval (WithLp.ofLp ξ) P| ∂saddleGaussian V hS :=
      integral_mono_ae hf.norm hP.integrableOn (ae_of_all _ hpoint)
    _ ≤ ∫ ξ, |eval (WithLp.ofLp ξ) P| ∂saddleGaussian V hS :=
      setIntegral_le_integral hP (ae_of_all _ fun _ => abs_nonneg _)

/-- Write the exact Taylor integral as a finite sum of normalized cutoff moments. -/
private theorem taylorEnergy_eq_sum (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
    (M L : ℕ) (ε : Ioc (0 : ℝ) 1) :
    taylorEnergy V r χs χy (saddleCorrectorData V hS) p M L ε =
      ∑ l ∈ range (L + 2 * M + 1), (Real.sqrt (ε : ℝ)) ^ l *
        cutoffMoment V r χs χy hS.2.2
          (taylorEnergyPolynomial (saddleCorrectorData V hS) p M L l) ε := by
  obtain ⟨_, hgrad⟩ := hasGradientAt_correctorProfile V
  obtain ⟨_, _, hmass, _, hmeasure, _⟩ := model_measure V
  let D := saddleCorrectorData V hS
  let t := Real.sqrt (ε : ℝ)
  let s := {ξ : E[d] | V.z + t • ξ ∈ neck V r}
  let χ := fun ξ : E[d] => cutoff V χs χy (V.z + t • ξ)
  let f := fun ξ : E[d] => leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫
  let ρ := fun ξ : E[d] => Real.exp (-modelPotential V ξ) * f ξ ^ 2 / modelMass V
  let P := taylorEnergyPolynomial D p M L
  let F := fun l (ξ : E[d]) => χ ξ ^ 2 * eval (WithLp.ofLp ξ) (P l)
  have hρ : Measurable ρ := by
    unfold ρ f modelPotential quadraticPhase leadingProfileDeriv
    fun_prop
  have hρ₀ (ξ : E[d]) : 0 ≤ ρ ξ :=
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) hmass.le
  have hpoint (ξ : E[d]) :
      (∑ w ∈ range (L + 1), t ^ w * eval (WithLp.ofLp ξ) (weightPoly D.P w)) *
          ‖gradient (profileSum D p M t) ξ‖ ^ 2 =
        f ξ ^ 2 * (∑ l ∈ range (L + 2 * M + 1), t ^ l * eval (WithLp.ofLp ξ) (P l)) := by
    have hd (k : ℕ) := (hgrad p hp k ξ).differentiableAt
    have hfderiv := fderiv_fun_sum (u := range (M + 1))
      (A := fun k (x : E[d]) => t ^ k * correctorProfile D p k x)
      (fun k _ => (hd k).const_mul (t ^ k))
    have hg : gradient (profileSum D p M t) ξ =
        f ξ • ∑ k ∈ range (M + 1), t ^ k • evalVec (correctorField D p k) ξ := by
      apply (InnerProductSpace.toDual ℝ E[d]).injective
      rw [toDual_gradient]
      change fderiv ℝ (fun x => ∑ k ∈ range (M + 1), t ^ k * correctorProfile D p k x) ξ = _
      rw [hfderiv, Finset.smul_sum, map_sum]
      refine sum_congr rfl fun k _ => ?_
      have hk : HasGradientAt (correctorProfile D p k)
          (f ξ • evalVec (correctorField D p k) ξ) ξ := hgrad p hp k ξ
      rw [← smul_comm, map_smul]
      exact (hk.hasFDerivAt.const_mul (t ^ k)).fderiv
    rw [hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← eval_taylorEnergyPolynomial_sum D p M L t ξ]
    ring
  calc
    _ = ∫ ξ in s, ∑ l ∈ range (L + 2 * M + 1), t ^ l * F l ξ
          ∂saddleGaussian V hS.2.2 := by
      rw [hmeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul' s
        hρ.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      unfold taylorEnergy
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      simp only [ENNReal.toReal_ofReal (hρ₀ ξ), smul_eq_mul]
      change (modelMass V)⁻¹ * (χ ξ ^ 2 * Real.exp (-modelPotential V ξ) *
        (∑ w ∈ range (L + 1), t ^ w * eval (WithLp.ofLp ξ) (weightPoly D.P w)) *
          ‖gradient (profileSum D p M t) ξ‖ ^ 2) =
        ρ ξ * (∑ l ∈ range (L + 2 * M + 1), t ^ l * F l ξ)
      rw [mul_assoc (χ ξ ^ 2 * Real.exp (-modelPotential V ξ)), hpoint]
      simp only [ρ, F, div_eq_mul_inv]
      simp_rw [show ∀ l, t ^ l * (χ ξ ^ 2 * eval (WithLp.ofLp ξ) (P l)) =
        χ ξ ^ 2 * (t ^ l * eval (WithLp.ofLp ξ) (P l)) from fun _ => by ring, ← mul_sum]
      ring
    _ = _ := by
      rw [integral_finsetSum]
      · simp only [integral_const_mul, F, cutoffMoment]
        rfl
      · intro l _
        exact (cutoffMoment_integrable_and_bound V r χs χy hχ hS.2.2 (P l) ε).1.const_mul _

private theorem exponential_error_to_power {c : ℝ} (hc : 0 < c) (m : ℕ)
    (ε : Ioc (0 : ℝ) 1) :
    Real.exp (-c / (ε : ℝ)) ≤ ((m.factorial : ℝ) / c ^ m) * (ε : ℝ) ^ m := by
  have h := TauCeti.pow_mul_exp_neg_mul_le hc (inv_nonneg.mpr ε.property.1.le) m
  rw [inv_pow, ← div_eq_mul_inv, inv_mul_eq_div,
    div_le_iff₀ (pow_pos ε.property.1 _)] at h
  exact h

/-- The Taylor energy has the same integer-power expansion as the full trial energy. -/
private theorem taylorEnergy_error (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
    (M : ℕ) :
    ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      |taylorEnergy V r χs χy (saddleCorrectorData V hS) p M (2 * M + 1) ε -
        (∑ n ∈ range (M + 1), energyCoeff (saddleCorrectorData V hS) p M n * (ε : ℝ) ^ n)| ≤
        C * (ε : ℝ) ^ (M + 1) := by
  classical
  obtain ⟨_, hcut⟩ := coefficient_cutoff_removal V r χs χy hχ
  obtain ⟨_, hpar⟩ := energy_polynomial_parity V
  let D := saddleCorrectorData V hS
  let L := 2 * M + 1
  let P := taylorEnergyPolynomial D p M L
  let μ := saddleGaussian V hS.2.2
  let B := fun l => ∫ ξ, |eval (WithLp.ofLp ξ) (P l)| ∂μ
  let A := fun l => gaussMean (saddleAbsHessian V) hS.2.2 (energyPolynomial D p M l)
  have hlow (l : ℕ) :
      ∃ C : ℝ, l ≤ L → ∀ ε : Ioc (0 : ℝ) 1,
        |cutoffMoment V r χs χy hS.2.2 (P l) ε - A l| ≤ C * (ε : ℝ) ^ (M + 1) := by
    by_cases hl : l ≤ L
    · obtain ⟨c, hc, C, hC⟩ := hcut p hp M l hl
      refine ⟨|C| * ((Nat.factorial (M + 1) : ℝ) / c ^ (M + 1)), fun _ ε => ?_⟩
      rw [show P l = energyPolynomial D p M l from
        taylorEnergyPolynomial_eq_energyPolynomial D p M L l hl, mul_assoc]
      calc
        _ ≤ C * Real.exp (-c / (ε : ℝ)) := hC ε
        _ ≤ |C| * Real.exp (-c / (ε : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_error_to_power hc _ ε) (abs_nonneg _)
    · exact ⟨0, fun h => (hl h).elim⟩
  choose C hC using hlow
  refine ⟨(∑ l ∈ range (L + 1), C l) + ∑ j ∈ range (2 * M), B (L + 1 + j), fun ε => ?_⟩
  let t := Real.sqrt (ε : ℝ)
  let E := fun l => cutoffMoment V r χs χy hS.2.2 (P l) ε
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
  have htsq : t ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have ht_order : t ^ (L + 1) = (ε : ℝ) ^ (M + 1) := by
    rw [show L + 1 = 2 * (M + 1) by dsimp [L]; omega, pow_mul, htsq]
  have hparity :
      (∑ l ∈ range (L + 1), t ^ l * A l) =
        ∑ n ∈ range (M + 1), energyCoeff D p M n * (ε : ℝ) ^ n := by
    rw [show L + 1 = 2 * (M + 1) by dsimp [L]; omega, sum_range_two_mul]
    have hodd (n : ℕ) (hn : n ∈ range (M + 1)) : A (2 * n + 1) = 0 := by
      have hn' := mem_range.mp hn
      exact ((hpar p hp M).1 (2 * n + 1) (by omega)).2 ⟨n, by omega⟩
    rw [sum_eq_zero (fun n hn => mul_eq_zero_of_right _ (hodd n hn)), add_zero]
    refine sum_congr rfl fun n _ => ?_
    rw [pow_mul, htsq, mul_comm]
    rfl
  have hdiff :
      (∑ l ∈ range (L + 1), t ^ l * E l) - (∑ l ∈ range (L + 1), t ^ l * A l) =
        ∑ l ∈ range (L + 1), t ^ l * (E l - A l) := by
    rw [← sum_sub_distrib]
    simp only [mul_sub]
  have hlow_sum :
      |∑ l ∈ range (L + 1), t ^ l * (E l - A l)| ≤
        (∑ l ∈ range (L + 1), C l) * (ε : ℝ) ^ (M + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun l hl => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht₁)).trans
      (hC l (Nat.le_of_lt_succ (mem_range.mp hl)) ε)
  have hhigh_sum :
      |∑ j ∈ range (2 * M), t ^ (L + 1 + j) * E (L + 1 + j)| ≤
        (∑ j ∈ range (2 * M), B (L + 1 + j)) * (ε : ℝ) ^ (M + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _), pow_add, ht_order, mul_assoc, mul_comm (B _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ε.property.1.le _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht₁)).trans
      (cutoffMoment_integrable_and_bound V r χs χy hχ hS.2.2 (P (L + 1 + j)) ε).2
  rw [← hparity, taylorEnergy_eq_sum V r χs χy hχ hS p hp]
  change |(∑ l ∈ range (L + 2 * M + 1), t ^ l * E l) -
    (∑ l ∈ range (L + 1), t ^ l * A l)| ≤ _
  rw [show L + 2 * M + 1 = L + 1 + 2 * M by omega, sum_range_add, add_sub_right_comm,
    hdiff, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hlow_sum hhigh_sum)

/-- For each corrector sequence and truncation order `M`, the trial energy divided by `saddleK V ε`
differs from the degree `M` polynomial with coefficients `energyCoeff` by `O(ε^(M+1))` as `ε`
decreases to zero. -/
theorem trial_energy_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p), ∀ M : ℕ,
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε)
              (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) / saddleK V ε -
            (∑ n ∈ range (M + 1), energyCoeff (saddleCorrectorData V hS) p M n * (ε : ℝ) ^ n)| ≤
            C * (ε : ℝ) ^ (M + 1) := by
  obtain ⟨hS, hscaled⟩ := trial_scaled_energy V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, htaylor⟩ := integrated_weight_remainder V Tm r hN ς hς q hq Z χs χy hχ
  refine ⟨hS, fun p hp M => ?_⟩
  obtain ⟨c, hc, C₁, ε₁, hε₁, h₁⟩ := hscaled p hp M
  obtain ⟨C₂, ε₂, hε₂, h₂⟩ := htaylor p hp M
  obtain ⟨C₃, h₃⟩ := taylorEnergy_error V r χs χy hχ hS p hp M
  let B := (Nat.factorial (M + 1) : ℝ) / c ^ (M + 1)
  refine ⟨|C₁| * B + C₂ + C₃, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  let D := saddleCorrectorData V hS
  let g := trialGradient Z χs χy D p M ε
  let trialEnergy := energyForm V ε g g / saddleK V ε
  let scaled := scaledEnergy V r χs χy D p M ε
  let taylor := taylorEnergy V r χs χy D p M (2 * M + 1) ε
  let series := ∑ n ∈ range (M + 1), energyCoeff D p M n * (ε : ℝ) ^ n
  have hscaled_power : |trialEnergy - scaled| ≤ (|C₁| * B) * (ε : ℝ) ^ (M + 1) := by
    calc
      _ ≤ C₁ * Real.exp (-c / (ε : ℝ)) := h₁ ε (hε.trans (min_le_left _ _))
      _ ≤ |C₁| * Real.exp (-c / (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (exponential_error_to_power hc _ ε) (abs_nonneg _)
  have htaylor_bound := h₂ ε (hε.trans (min_le_right _ _))
  change |trialEnergy - series| ≤ _
  rw [add_mul, add_mul]
  calc
    _ ≤ |trialEnergy - taylor| + |taylor - series| := abs_sub_le trialEnergy taylor series
    _ ≤ (|trialEnergy - scaled| + |scaled - taylor|) + |taylor - series| :=
      add_le_add (abs_sub_le trialEnergy scaled taylor) le_rfl
    _ ≤ _ := add_le_add (add_le_add hscaled_power htaylor_bound) (h₃ ε)

end EyringKramer.CorrectorAnalysis

end
