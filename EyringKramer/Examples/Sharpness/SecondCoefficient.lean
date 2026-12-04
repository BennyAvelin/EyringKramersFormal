/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Examples.Sharpness.Correctors
import EyringKramer.Examples.Sharpness.Moments
import EyringKramer.Frozen.Thm.CapCoeffTwo
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Frozen.Thm.WeightPolyExplicit
import EyringKramer.Lib.Gaussian.IntegrationByParts
import EyringKramer.Lib.Gaussian.Moments

/-! # The second capacity coefficient of the coupled model

Collecting the polynomial terms and taking Gaussian means gives the second capacity
coefficient of the coupled model for every saddle corrector sequence.
-/

public section

open Matrix MeasureTheory MvPolynomial

namespace EyringKramer.Sharpness

/-- Even mixed moments of the centered Gaussian with diagonal precision `diag(a, b)`. -/
private theorem gaussMean_diagonal_monomial (a b : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.PosDef) (hSd : S = diagonal ![a, b]) (k : ℝ) (m n : ℕ) :
    gaussMean S hS (C k * (X 0 ^ (2 * m) * X 1 ^ (2 * n))) =
      k * ((Nat.factorial (2 * m) : ℝ) * a⁻¹ ^ m / (2 ^ m * (m.factorial : ℝ))) *
        ((Nat.factorial (2 * n) : ℝ) * b⁻¹ ^ n / (2 ^ n * (n.factorial : ℝ))) := by
  obtain ⟨-, -, hmom, hfac, -⟩ := gaussian_polynomial_moments S hS
  have hprod := hfac ![a, b] hSd ![2 * m, 2 * n]
  simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one] at hprod
  have hinv : S⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
    have hu : IsUnit (![a, b] : Fin 2 → ℝ) := by
      apply Pi.isUnit_iff.mpr
      intro i
      exact isUnit_iff_ne_zero.mpr (by simpa only [hSd, diagonal_apply_eq] using
        (hS.diag_pos (i := i)).ne')
    rw [hSd, Matrix.inv_diagonal]
    congr 1
    funext i
    have hi := hu.map_ringInverse (Pi.evalRingHom (fun _ : Fin 2 => ℝ) i)
    change (Ring.inverse (![a, b] : Fin 2 → ℝ)) i =
      Ring.inverse ((![a, b] : Fin 2 → ℝ) i) at hi
    rw [hi, Ring.inverse_eq_inv]
    fin_cases i <;> rfl
  rw [gaussMean_eq_integral]
  simp only [map_mul, eval_C, map_pow, eval_X]
  rw [integral_const_mul, mul_assoc]
  congr 1
  change (∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ (2 * m) * x 1 ^ (2 * n)
    ∂gaussianOfPrecision S hS) = _
  rw [hprod, hmom 0 m, hmom 1 n, hinv]
  simp

/-- For the positive canonical saddle data and every compatible corrector sequence,
`capCoeff` at order two is the Gaussian mean of half the squared saddle quartic
minus the mean of its longitudinal derivative times `inverseQuarticSource a b c`.
Collecting the polynomial terms yields `c² (5b - 3a) / (2a²b²(a + b))`. -/
theorem capCoeff_two_via_collected (M : Model) :
    ∃ hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef,
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData M.V hS) p),
        capCoeff (saddleCorrectorData M.V hS) p hp 2 =
            gaussMean (saddleAbsHessian M.V) hS.2.2 (C (1 / 2) * quarticPoly M.c ^ 2) -
              gaussMean (saddleAbsHessian M.V) hS.2.2
                (pderiv 0 (quarticPoly M.c) * inverseQuarticSource M.profile.a M.b M.c) ∧
          capCoeff (saddleCorrectorData M.V hS) p hp 2 =
            M.c ^ 2 * (5 * M.b - 3 * M.profile.a) /
              (2 * M.profile.a ^ 2 * M.b ^ 2 * (M.profile.a + M.b)) := by
  obtain ⟨hS, hlam, he, hSd, h3, h4, h5, h6, -, hcorrectors⟩ :=
    saddle_jets_and_correctors M
  obtain ⟨_, hE1, hE2⟩ := quartic_gaussian_moments M
  refine ⟨hS, fun p hp => ?_⟩
  let D := saddleCorrectorData M.V hS
  let a := M.profile.a
  let b := M.b
  let c := M.c
  change D.lam = a at hlam
  change D.e = EuclideanSpace.single 0 1 at he
  change D.S = diagonal ![a, b] at hSd
  change D.P 3 = 0 at h3
  change D.P 4 = quarticPoly c at h4
  change D.P 5 = 0 at h5
  change D.P 6 = 0 at h6
  have ha_pos : 0 < a := by
    rw [← hlam]
    exact (saddleAxis_spec M.V).1
  have ha : a ≠ 0 := ha_pos.ne'
  have hb : b ≠ 0 := M.b_pos.ne'
  have hab : a + b ≠ 0 := (add_pos ha_pos M.b_pos).ne'
  obtain ⟨hp1, hp2⟩ := hcorrectors p hp
  change p 2 = -inverseQuarticSource a b c at hp2
  obtain ⟨-, hw1, hw2, hw3, hw4⟩ := weightPoly_explicit D.P
  have hmono := gaussMean_diagonal_monomial a b D.S D.posDef hSd
  set k := c / (a + b) with hk
  have hcap : capCoeff D p hp 2 =
      c ^ 2 * (5 * b - 3 * a) / (2 * a ^ 2 * b ^ 2 * (a + b)) := by
    calc
      capCoeff D p hp 2 = gaussMean D.S D.posDef
          (C (c ^ 2 / 2 - 2 * c * k * a + k ^ 2 * a ^ 2) * (X 0 ^ (2 * 2) * X 1 ^ (2 * 2)) +
            C (2 * c * k - 2 * a * k ^ 2) * (X 0 ^ (2 * 1) * X 1 ^ (2 * 2)) +
            C (k ^ 2) * (X 0 ^ (2 * 0) * X 1 ^ (2 * 2)) +
            C (-2 * c * k + 2 * a * k ^ 2) * (X 0 ^ (2 * 2) * X 1 ^ (2 * 1)) +
            C (2 * c * k / a) * (X 0 ^ (2 * 1) * X 1 ^ (2 * 1)) +
            C (2 * k ^ 2 / a) * (X 0 ^ (2 * 0) * X 1 ^ (2 * 1)) +
            C (k ^ 2) * (X 0 ^ (2 * 2) * X 1 ^ (2 * 0)) +
            C (-2 * k ^ 2 / a) * (X 0 ^ (2 * 1) * X 1 ^ (2 * 0)) +
            C (k ^ 2 / a ^ 2) * (X 0 ^ (2 * 0) * X 1 ^ (2 * 0))) := by
        rw [capCoeff_two D p hp]
        congr 1
        rw [hw1, hw2, hw3, hw4, h3, h4, h5, h6]
        apply MvPolynomial.funext
        intro x
        simp [correctorField, hp1, hp2, he, hlam, Fin.sum_univ_two, inverseQuarticSource,
          quarticPoly, pderiv_X, Pi.single_apply, Derivation.leibniz, Derivation.leibniz_pow, hk]
        field_simp
        ring
      _ = _ := by
        rw [← gaussMeanLinear_apply]
        simp only [(gaussMeanLinear D.S D.posDef).map_add, gaussMeanLinear_apply, hmono]
        norm_num [Nat.factorial, hk]
        field_simp
        ring
  refine ⟨?_, hcap⟩
  rw [hcap, hE1, hE2]
  change c ^ 2 * (5 * b - 3 * a) / (2 * a ^ 2 * b ^ 2 * (a + b)) =
    9 * c ^ 2 / (2 * a ^ 2 * b ^ 2) - 2 * c ^ 2 * (3 * a + b) / (a ^ 2 * b ^ 2 * (a + b))
  field_simp
  ring

/-- For the positive canonical saddle data and every compatible corrector sequence,
`capCoeff` at order two is `c² (5b - 3a) / (2a²b²(a + b))`. It is also the Gaussian
mean of half the squared saddle quartic minus the mean of its longitudinal derivative
times `inverseQuarticSource a b c`. -/
theorem capCoeff_two_explicit (M : Model) :
    ∃ hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef,
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData M.V hS) p),
        capCoeff (saddleCorrectorData M.V hS) p hp 2 =
            gaussMean (saddleAbsHessian M.V) hS.2.2 (C (1 / 2) * quarticPoly M.c ^ 2) -
              gaussMean (saddleAbsHessian M.V) hS.2.2
                (pderiv 0 (quarticPoly M.c) * inverseQuarticSource M.profile.a M.b M.c) ∧
          capCoeff (saddleCorrectorData M.V hS) p hp 2 =
            M.c ^ 2 * (5 * M.b - 3 * M.profile.a) /
              (2 * M.profile.a ^ 2 * M.b ^ 2 * (M.profile.a + M.b)) := by
  exact capCoeff_two_via_collected M

end EyringKramer.Sharpness

end
