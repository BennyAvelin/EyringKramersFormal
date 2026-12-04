/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.EKPotential
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.WeightPoly

/-!
# Evaluation and parity of the minimum weight coefficients

Evaluation commutes with the formal exponential defining the weights. At the minimum,
the coefficient of order `j` has parity `j` under reflection.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer.Time

private theorem jet_eval_neg {d : ℕ} (V : EKPotential d) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp (-ξ)) (jet V.U V.isEKPotential.smooth V.mA j) =
      (-1 : ℝ) ^ j * eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.mA j) := by
  classical
  simp only [jet, eval_sum, eval_mul, eval_C, eval_prod, eval_X]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

private theorem exponent_hasSubst {R : Type*} [CommRing R] (P : ℕ → R) (m : ℕ) :
    PowerSeries.HasSubst
      (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2))) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  simp only [map_neg, map_sum]
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro l hl
  have hl0 : l ≠ 0 := by
    have := (Finset.mem_Icc.mp hl).1
    omega
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial,
    ite_eq_right (Ne.symm hl0)]

/-- Evaluating a weight polynomial commutes with the formal exponential defining it. -/
theorem eval_weightPoly {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) (m : ℕ)
    (ξ : Fin d → ℝ) :
    eval ξ (weightPoly P m) = PowerSeries.coeff m
      (PowerSeries.subst
        (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (eval ξ (P (l + 2))))
        (PowerSeries.exp ℝ)) := by
  classical
  rw [weightPoly, ← PowerSeries.coeff_map]
  have h := PowerSeries.map_subst (exponent_hasSubst P m)
    (h := eval ξ) (PowerSeries.exp (MvPolynomial (Fin d) ℝ))
  change PowerSeries.coeff m
    (MvPowerSeries.map (eval ξ)
      (PowerSeries.subst
        (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2)))
        (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))) = _
  rw [h, PowerSeries.map_exp]
  congr 2
  simp only [map_neg, map_sum, PowerSeries.monomial, MvPowerSeries.map_monomial]

private theorem rescale_subst (a f : PowerSeries ℝ) (ha : PowerSeries.HasSubst a) :
    PowerSeries.rescale (-1 : ℝ) (PowerSeries.subst a f) =
      PowerSeries.subst (PowerSeries.rescale (-1 : ℝ) a) f := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply ha
    (PowerSeries.HasSubst.smul_X' (-1 : ℝ)), ← PowerSeries.rescale_eq_subst]

private theorem rescale_monomial (l : ℕ) (c : ℝ) :
    PowerSeries.rescale (-1 : ℝ) (PowerSeries.monomial l c) =
      PowerSeries.monomial l ((-1 : ℝ) ^ l * c) := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_monomial]
  split_ifs with h
  · rw [h]
  · exact mul_zero _

/-- The order `j` minimum weight coefficient has parity `j` under `ξ ↦ -ξ`. -/
theorem minimum_weight_parity {d : ℕ} (V : EKPotential d) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp (-ξ)) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) =
      (-1 : ℝ) ^ j *
        eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) := by
  classical
  have ha := exponent_hasSubst
    (fun l => eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.mA l)) j
  rw [eval_weightPoly, eval_weightPoly, ← PowerSeries.coeff_rescale,
    rescale_subst _ _ ha]
  congr 2
  simp only [map_neg, map_sum, rescale_monomial, jet_eval_neg]
  simp only [pow_add, neg_one_sq, mul_one]

end EyringKramer.Time

end
