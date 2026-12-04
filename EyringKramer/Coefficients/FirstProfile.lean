/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Algebra.Recursion

/-!
# The first corrector as a negative inverse

At index one the nonlinear recurrence sum is empty. Negating the first corrector
therefore solves the positive source equation. Bounded-degree injectivity of the
shifted OU operator gives uniqueness among all polynomials.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

/-- The first corrector is the negative of the unique polynomial inverse of the
directional derivative of the cubic jet. -/
theorem correctorSeq_one_eq_neg_inverse {d : ℕ} (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq D p) :
    ouOperator D.lam D.S (-p 1) = ∑ i, C (D.e i) * pderiv i (D.P 3) ∧
      ∀ q : MvPolynomial (Fin d) ℝ,
        ouOperator D.lam D.S q = ∑ i, C (D.e i) * pderiv i (D.P 3) → q = -p 1 := by
  classical
  have hrec : ouOperator D.lam D.S (p 1) =
      -(∑ i, C (D.e i) * pderiv i (D.P 3)) := by
    simpa only [IsCorrectorSeq, Finset.Ico_self, Finset.sum_empty, sub_zero] using
      hp 1 le_rfl
  have hneg : ouOperator D.lam D.S (-p 1) = -ouOperator D.lam D.S (p 1) := by
    simp only [ouOperator, map_neg, mul_neg, Finset.sum_neg_distrib]
    abel
  have hsource : ouOperator D.lam D.S (-p 1) =
      ∑ i, C (D.e i) * pderiv i (D.P 3) := by
    rw [hneg, hrec, neg_neg]
  refine ⟨hsource, ?_⟩
  intro q hq
  let N := max q.totalDegree (-p 1).totalDegree
  apply ((ouOperator_triangular_existsUnique_correctorSeq D).2.1 N).injOn
  · exact (mem_restrictTotalDegree _ _ _).mpr (le_max_left _ _)
  · exact (mem_restrictTotalDegree _ _ _).mpr (le_max_right _ _)
  · exact hq.trans hsource.symm

end EyringKramer

end
