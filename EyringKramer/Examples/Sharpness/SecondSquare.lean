/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Coefficients.EnergyIdentities
import EyringKramer.Coefficients.SaddleFirstCoefficient
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Examples.Sharpness.Correctors
import EyringKramer.Examples.Sharpness.Moments
import EyringKramer.Frozen.Thm.CapCoeffTwo
import EyringKramer.Frozen.Thm.WeightPolyExplicit
import EyringKramer.Lib.Gaussian.IntegrationByParts

/-! # The Gaussian square for the second capacity coefficient of the coupled model

Gaussian integration by parts expresses the corrector contribution as the energy of
the polynomial solving the saddle Ornstein–Uhlenbeck equation with the longitudinal
derivative of the quartic as its right-hand side. This gives an explicit second
capacity coefficient.
-/

public section

open Matrix MvPolynomial

namespace EyringKramer.Sharpness

/-- For the positive canonical saddle data and every compatible corrector sequence,
`capCoeff` at order two is the Gaussian mean of half the squared saddle quartic
minus the mean of its longitudinal derivative times `inverseQuarticSource a b c`. -/
theorem capCoeff_two_eq_source_square (M : Model) :
    ∃ hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef,
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData M.V hS) p),
        capCoeff (saddleCorrectorData M.V hS) p hp 2 =
          gaussMean (saddleAbsHessian M.V) hS.2.2 (C (1 / 2) * quarticPoly M.c ^ 2) -
            gaussMean (saddleAbsHessian M.V) hS.2.2
              (pderiv 0 (quarticPoly M.c) * inverseQuarticSource M.profile.a M.b M.c) := by
  obtain ⟨hS, hlam, he, hdiag, h3, h4, h5, h6, hsource, hcorrectors⟩ :=
    saddle_jets_and_correctors M
  refine ⟨hS, fun p hp => ?_⟩
  let D := saddleCorrectorData M.V hS
  let P := quarticPoly M.c
  let u := inverseQuarticSource M.profile.a M.b M.c
  let G := gaussMeanLinear D.S D.posDef
  let F := correctorFieldOf D (p 2)
  let r := ∑ i, C (D.e i) * F i
  obtain ⟨hp1, hp2⟩ := hcorrectors p hp
  change p 2 = -u at hp2
  change D.lam = M.profile.a at hlam
  change D.e = EuclideanSpace.single 0 1 at he
  change D.S = diagonal ![M.profile.a, M.b] at hdiag
  change D.P 3 = 0 at h3
  change D.P 4 = P at h4
  change D.P 5 = 0 at h5
  change D.P 6 = 0 at h6
  change ouOperator D.lam D.S u = pderiv 0 P at hsource
  obtain ⟨-, -, hw2, -, hw4⟩ := weightPoly_explicit D.P
  have hF1 (i : Fin 2) : correctorField D p 1 i = 0 := by
    rw [correctorField_eq_correctorFieldOf D p Nat.one_ne_zero, hp1]
    simp only [correctorFieldOf, map_zero, mul_zero, zero_mul, sub_zero]
  have hF2 : correctorField D p 2 = F :=
    correctorField_eq_correctorFieldOf D p (by decide)
  have hcap : capCoeff D p hp 2 =
      G (C (1 / 2) * P ^ 2 - C 2 * (P * r) + ∑ i, F i ^ 2) := by
    simp only [h3, h4, h5, h6, neg_zero, zero_pow two_ne_zero, zero_pow (by decide : 4 ≠ 0),
      mul_zero, zero_mul, zero_add, sub_zero, add_zero, zero_sub] at hw2 hw4
    rw [capCoeff_two, hw2, hw4, hF2]
    simp only [hF1, mul_zero, zero_mul, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero,
      zero_add]
    change G (C (1 / 2) * P ^ 2 + -P * (2 * r) + ∑ i, F i ^ 2) = _
    apply congrArg G
    rw [map_ofNat]
    ring
  have hA : ouOperator D.lam D.S (p 2) = -pderiv 0 P := by
    rw [hp2, ← ouLinear_apply, map_neg, ouLinear_apply, hsource]
  obtain ⟨hE1, hE2, -, -⟩ := gaussMean_correctorFieldOf_identities D
    (saddleAbsHessian_mulVec_saddleAxis M.V) (p 2)
  have henergy : G (∑ i, F i ^ 2) = G (pderiv 0 P * u) := by
    change gaussMean D.S D.posDef (∑ i, correctorFieldOf D (p 2) i ^ 2) = _
    rw [hE1.trans hE2, hA, hp2, neg_mul_neg, mul_comm u]
    rfl
  have hr : r = pderiv 0 (p 2) - C D.lam * X 0 * p 2 := by
    simp only [r, F, correctorFieldOf, he, Fin.sum_univ_two, PiLp.single_apply, ite_true,
      ite_eq_right (Fin.zero_ne_one : (0 : Fin 2) ≠ 1).symm, map_zero, map_one, zero_mul, one_mul,
      mul_one, add_zero]
  have hdrift : (∑ j, C (D.S 0 j) * X j) = C D.lam * X 0 := by
    simp only [Fin.sum_univ_two, hdiag, hlam, diagonal_apply_eq, cons_val_zero,
      diagonal_apply_ne _ Fin.zero_ne_one, map_zero, zero_mul, add_zero]
  -- Move the axis derivative of the corrector onto the quartic weight.
  have hIBP : G (pderiv 0 (p 2) * P) =
      G (p 2 * (C D.lam * X 0 * P - pderiv 0 P)) := by
    simpa only [G, hdrift, gaussMeanLinear_apply] using
      (gaussMean_pderiv_mul D.S D.posDef (p 2) P 0).2
  have hcross : G (P * r) = G (pderiv 0 P * u) := by
    rw [hr, mul_sub, map_sub, mul_comm P (pderiv 0 (p 2)), hIBP, mul_sub, map_sub,
      show p 2 * (C D.lam * X 0 * P) = P * (C D.lam * X 0 * p 2) by ring]
    rw [hp2, neg_mul, map_neg, mul_comm u]
    ring
  change capCoeff D p hp 2 = G (C (1 / 2) * P ^ 2) - G (pderiv 0 P * u)
  rw [hcap, map_add, map_sub, henergy, ← smul_eq_C_mul (P * r) 2, map_smul, smul_eq_mul, hcross]
  ring

/-- For the positive canonical saddle data and every compatible corrector sequence,
`capCoeff` at order two is the Gaussian mean of half the squared saddle quartic
minus the mean of its longitudinal derivative times `inverseQuarticSource a b c`.
Evaluating the two means gives `c² (5b - 3a) / (2a²b²(a + b))`. -/
theorem capCoeff_two_via_square (M : Model) :
    ∃ hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef,
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData M.V hS) p),
        capCoeff (saddleCorrectorData M.V hS) p hp 2 =
            gaussMean (saddleAbsHessian M.V) hS.2.2 (C (1 / 2) * quarticPoly M.c ^ 2) -
              gaussMean (saddleAbsHessian M.V) hS.2.2
                (pderiv 0 (quarticPoly M.c) * inverseQuarticSource M.profile.a M.b M.c) ∧
          capCoeff (saddleCorrectorData M.V hS) p hp 2 =
            M.c ^ 2 * (5 * M.b - 3 * M.profile.a) /
              (2 * M.profile.a ^ 2 * M.b ^ 2 * (M.profile.a + M.b)) := by
  obtain ⟨hS, hsquare⟩ := capCoeff_two_eq_source_square M
  obtain ⟨_, hweight, hsource⟩ := quartic_gaussian_moments M
  refine ⟨hS, fun p hp => ⟨hsquare p hp, ?_⟩⟩
  rw [hsquare p hp, hweight, hsource]
  field_simp [M.profile.a_pos.ne', M.b_pos.ne', (add_pos M.profile.a_pos M.b_pos).ne']
  ring

end EyringKramer.Sharpness

end
