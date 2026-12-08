/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.WeightPoly
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Time.MinimumWeights
import TauCeti.RingTheory.PowerSeries.Rescale

/-! # Evaluation of Taylor jets and the formal weight coefficients -/

public section

open MvPolynomial

namespace EyringKramer.Multiwell.LocalSaddle

-- The statement retains `hk`, although the shared identity holds at every order.
set_option linter.unusedVariables false in
/-- The order-`k` Taylor jet evaluates to the diagonal `k`th derivative divided by `k!`. -/
theorem jet_evaluation {d : ℕ} (u : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 2 ≤ k)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp ξ) (jet u hu a k) =
      iteratedFDeriv ℝ k u a (fun _ => ξ) / (k.factorial : ℝ) :=
  EyringKramer.eval_jet u hu a ξ k

/-- The formal exponential defines the weight coefficients, with zeroth weight one. -/
theorem weight_polynomial_formula {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) :
    weightPoly P 0 = 1 ∧ ∀ m : ℕ,
      weightPoly P m = PowerSeries.coeff m
        (PowerSeries.subst
          (- ∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2)))
          (PowerSeries.exp (MvPolynomial (Fin d) ℝ))) :=
  ⟨(EyringKramer.weightPoly_first_five P).1, fun _ => rfl⟩

-- The statement retains `hc`; reflection holds at every base point.
set_option linter.unusedVariables false in
/-- The weight of order `m` has parity `(-1)^m` under spatial reflection. -/
theorem weight_polynomial_parity {d : ℕ} (u : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : EuclideanSpace ℝ (Fin d))
    (hc : fderiv ℝ u a = 0) :
    ∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)),
      eval (WithLp.ofLp (-ξ)) (weightPoly (jet u hu a) m) =
        (-1 : ℝ) ^ m * eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) m) := by
  classical
  intro m ξ
  by_cases hm : m = 0
  · subst m
    simp only [(weight_polynomial_formula (jet u hu a)).1, map_one, pow_zero, one_mul]
  -- Generalize the formal reflection calculation in `Time.minimum_weight_parity`.
  have hjet (l : ℕ) :
      eval (WithLp.ofLp (-ξ)) (jet u hu a (l + 2)) =
        (-1 : ℝ) ^ l * eval (WithLp.ofLp ξ) (jet u hu a (l + 2)) := by
    rw [jet_evaluation u hu a (l + 2) (by omega),
      jet_evaluation u hu a (l + 2) (by omega)]
    have h := (iteratedFDeriv ℝ (l + 2) u a).map_smul_univ
      (fun _ => (-1 : ℝ)) (fun _ => ξ)
    simpa only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, pow_add, neg_one_sq, mul_one, mul_div_assoc] using
      congrArg (fun r : ℝ => r / ((l + 2).factorial : ℝ)) h
  have ha : PowerSeries.HasSubst
      (-∑ l ∈ Finset.Icc 1 m,
        PowerSeries.monomial l (eval (WithLp.ofLp ξ) (jet u hu a (l + 2)))) := by
    exact (PowerSeries.HasSubst.ideal (S := ℝ)).neg_mem <|
      (PowerSeries.HasSubst.ideal (S := ℝ)).sum_mem fun l hl =>
        PowerSeries.HasSubst.monomial' (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1) _
  rw [EyringKramer.Time.eval_weightPoly, EyringKramer.Time.eval_weightPoly,
    ← PowerSeries.coeff_rescale, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply ha (PowerSeries.HasSubst.smul_X' (-1 : ℝ)),
    ← PowerSeries.rescale_eq_subst]
  congr 2
  simp only [map_neg, map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro l _
  simp only [hjet, PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow,
    PowerSeries.rescale_C, PowerSeries.rescale_X, mul_pow, mul_assoc, mul_comm]

end EyringKramer.Multiwell.LocalSaddle
