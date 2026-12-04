/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Coefficients.CubicExample
import EyringKramer.Coefficients.FirstCoefficient

/-!
# The first capacity coefficient for a cubic example

Polynomial corrector solvability and Gaussian moments give the capacity correction for
the two-dimensional cubic jet `β x₀ x₁²` with identity precision and zero quartic jet.
-/

public noncomputable section

open Matrix MvPolynomial

namespace EyringKramer.Provider

/-- For `λ = 1`, axis `(1, 0)`, identity precision, cubic jet `β x₀ x₁²` and zero quartic
jet, a corrector sequence exists. Every such sequence has first corrector
`-(β / 3) * (x₁² + 2)`. The weight and saved energy means are `3β² / 2` and `5β² / 3`,
so the first capacity coefficient is `-β² / 6`. -/
theorem capCoeff_one_example (D : CorrectorData 2) (β : ℝ) (hlam : D.lam = 1)
    (he : D.e = EuclideanSpace.single 0 1) (hS : D.S = 1) (hP3 : D.P 3 = C β * X 0 * X 1 ^ 2)
    (hP4 : D.P 4 = 0) :
    (∃ p, IsCorrectorSeq D p) ∧
      ∀ p (hp : IsCorrectorSeq D p),
        p 1 = -(C (β / 3) * (X 1 ^ 2 + 2)) ∧
        gaussMean D.S D.posDef (C (1 / 2) * D.P 3 ^ 2) = 3 / 2 * β ^ 2 ∧
        gaussMean D.S D.posDef (pderiv 0 (D.P 3) * -p 1) = 5 / 3 * β ^ 2 ∧
        capCoeff D p hp 1 = -β ^ 2 / 6 := by
  constructor
  · obtain ⟨p, hp, _⟩ := (ouOperator_triangular_existsUnique_correctorSeq D).2.2
    exact ⟨p, hp⟩
  · intro p hp
    obtain ⟨hfirst, hmoment, henergy⟩ :=
      cubicExample_firstProfile_moments D β hlam he hS hP3 hP4 p hp
    refine ⟨hfirst, hmoment, henergy, ?_⟩
    have hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e := by
      rw [hS, hlam, Matrix.one_mulVec, one_smul]
    rw [capCoeff_one_eq_of_precision_axis D hSe p hp, hP4, sub_zero, hmoment]
    have hsource : (∑ i, C (D.e i) * pderiv i (D.P 3)) = pderiv 0 (D.P 3) := by
      norm_num [he, Fin.sum_univ_two]
    rw [hsource, henergy]
    ring

end EyringKramer.Provider

end
