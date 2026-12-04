/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Coefficients.FirstProfile
import EyringKramer.Coefficients.SecondCoefficient
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Examples.Sharpness.SaddleJets

/-! # The first two correctors of the coupled model

The model has a mixed-quartic saddle jet and vanishing saddle jets of orders three,
five, and six. The Ornstein–Uhlenbeck equation for the derivative of the quartic
determines the second corrector, while the first corrector vanishes.
-/

public section

open Matrix MvPolynomial

namespace EyringKramer.Sharpness

/-- The unstable curvature magnitude and axis are `a` and `e₀`, and the positive
absolute saddle Hessian is `diag(a, b)`. The third, fifth, and sixth jets vanish and
the fourth is `quarticPoly M.c`. The saddle Ornstein–Uhlenbeck operator maps
`inverseQuarticSource a b c` to the longitudinal derivative of this quartic.
Every compatible corrector sequence has first corrector zero and second corrector
`-inverseQuarticSource a b c`. -/
theorem saddle_jets_and_correctors (M : Model) :
    ∃ hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef,
      saddleLam M.V = M.profile.a ∧
      saddleAxis M.V = EuclideanSpace.single 0 1 ∧
      saddleAbsHessian M.V = diagonal ![M.profile.a, M.b] ∧
      jet M.V.U M.V.isEKPotential.smooth M.V.z 3 = 0 ∧
      jet M.V.U M.V.isEKPotential.smooth M.V.z 4 = quarticPoly M.c ∧
      jet M.V.U M.V.isEKPotential.smooth M.V.z 5 = 0 ∧
      jet M.V.U M.V.isEKPotential.smooth M.V.z 6 = 0 ∧
      ouOperator (saddleLam M.V) (saddleAbsHessian M.V)
        (inverseQuarticSource M.profile.a M.b M.c) = pderiv 0 (quarticPoly M.c) ∧
      ∀ p : ℕ → MvPolynomial (Fin 2) ℝ, IsCorrectorSeq (saddleCorrectorData M.V hS) p →
        p 1 = 0 ∧ p 2 = -(inverseQuarticSource M.profile.a M.b M.c) := by
  obtain ⟨hlam, he, hdiag⟩ := saddle_data M
  obtain ⟨h3, h4, h5, h6⟩ := saddle_jets M
  obtain ⟨hS, htwo⟩ := ouOperator_saddleCorrector_two M.V
  have hsource : ouOperator (saddleLam M.V) (saddleAbsHessian M.V)
      (inverseQuarticSource M.profile.a M.b M.c) = pderiv 0 (quarticPoly M.c) := by
    rw [hlam, hdiag]
    apply MvPolynomial.funext
    intro x
    have hderiv_two (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 :=
      (pderiv i).map_natCast 2
    simp [ouOperator, inverseQuarticSource, quarticPoly, Fin.sum_univ_two, pderiv_X,
      Pi.single_apply, hderiv_two]
    field_simp [M.profile.a_pos.ne', (add_pos M.profile.a_pos M.b_pos).ne']
    ring
  refine ⟨hS, hlam, he, hdiag, h3, h4, h5, h6, hsource, ?_⟩
  intro p hp
  let D := saddleCorrectorData M.V hS
  have hp1 : p 1 = 0 := by
    have h := (correctorSeq_one_eq_neg_inverse D p hp).2 0 (by
      change ouOperator (saddleLam M.V) (saddleAbsHessian M.V) 0 =
        ∑ i, C (saddleAxis M.V i) * pderiv i (jet M.V.U M.V.isEKPotential.smooth M.V.z 3)
      rw [h3, ← ouLinear_apply, map_zero]
      simp only [map_zero, mul_zero, Finset.sum_const_zero])
    exact neg_eq_zero.mp h.symm
  refine ⟨hp1, ?_⟩
  have hp2 : ouOperator (saddleLam M.V) (saddleAbsHessian M.V) (p 2) =
      -pderiv 0 (quarticPoly M.c) := by
    simpa [he, h3, h4, hp1, Fin.sum_univ_two] using htwo p hp
  apply ouLinear_injective_of_bijOn D.lam D.S
    (ouOperator_triangular_existsUnique_correctorSeq D).2.1
  change ouLinear (saddleLam M.V) (saddleAbsHessian M.V) (p 2) =
    ouLinear (saddleLam M.V) (saddleAbsHessian M.V)
      (-(inverseQuarticSource M.profile.a M.b M.c))
  rw [map_neg, ouLinear_apply, ouLinear_apply, hp2, hsource]

end EyringKramer.Sharpness

end
