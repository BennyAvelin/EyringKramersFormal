/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.OuTriangular
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrame
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.OuOperator
import EyringKramer.Correctors.Algebra.Recursion

/-! # The polynomial Ornstein–Uhlenbeck operator at a height saddle -/

public section

open Matrix MvPolynomial

namespace EyringKramer.Multiwell.LocalSaddle

/-- The shifted Ornstein–Uhlenbeck operator is `λ - Δ + (S ξ) · ∇`, with the
canonical reflected saddle precision as `S`. -/
theorem ou_operator_formula {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (_F : SaddleFrame z) (q : MvPolynomial (Fin d) ℝ) :
    ouOperator z.lam z.precision q = C z.lam * q -
      (∑ i, pderiv i (pderiv i q) -
        ∑ i, ∑ j, C (z.precision i j) * MvPolynomial.X j * pderiv i q) :=
  rfl

/-- In every orthonormal precision eigenbasis, the saddle operator is triangular with positive
diagonal. It is bijective on polynomials of each bounded total degree. -/
theorem ou_triangular_invertible {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) :
    (∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
      (∀ i, z.precision *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) →
        (∀ α : Fin d →₀ ℕ, 0 < z.lam + ∑ i, ν i * α i) ∧
          IsOuTriangular z.lam z.precision b ν) ∧
    ∀ n : ℕ, Set.BijOn (ouOperator z.lam z.precision) (restrictTotalDegree (Fin d) ℝ n)
      (restrictTotalDegree (Fin d) ℝ n) := by
  obtain ⟨htriangular, hbijective, _⟩ := ouOperator_triangular_existsUnique_correctorSeq F.data
  exact ⟨htriangular, hbijective⟩

/-- The saddle corrector recursion admits a sequence unique at every positive index. -/
theorem corrector_sequence_exists_unique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) :
    ∃ p : ℕ → MvPolynomial (Fin d) ℝ, IsCorrectorSeq F.data p ∧
      ∀ q : ℕ → MvPolynomial (Fin d) ℝ, IsCorrectorSeq F.data q →
        ∀ k : ℕ, 1 ≤ k → q k = p k :=
  (ouOperator_triangular_existsUnique_correctorSeq F.data).2.2

end EyringKramer.Multiwell.LocalSaddle

end
