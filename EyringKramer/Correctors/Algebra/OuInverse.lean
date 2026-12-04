/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Recursion
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Correctors.Algebra.Eigenbasis
import EyringKramer.Setting.SaddleTaylor

/-!
# Polynomial invertibility at the saddle

The canonical saddle precision has positive eigenvalues in every orthonormal eigenbasis.
The positive shift gives strictly positive diagonal entries on the corresponding
monomials. The shifted operator is triangular and bijective on polynomials of bounded
total degree.
-/

public section

open Matrix MvPolynomial
open scoped BigOperators

namespace EyringKramer

/-- The saddle OU operator is triangular with positive diagonal in every orthonormal
eigenbasis and bijective on every bounded-degree polynomial space. -/
theorem ouOperator_triangular_bijOn {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      (∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        (∀ i, (saddleCorrectorData V hS).S *ᵥ WithLp.ofLp (b i) =
          ν i • WithLp.ofLp (b i)) →
        (∀ α : Fin d →₀ ℕ, 0 < (saddleCorrectorData V hS).lam + ∑ i, ν i * α i) ∧
          IsOuTriangular (saddleCorrectorData V hS).lam (saddleCorrectorData V hS).S b ν) ∧
      ∀ N : ℕ, Set.BijOn
        (ouOperator (saddleCorrectorData V hS).lam (saddleCorrectorData V hS).S)
        (restrictTotalDegree (Fin d) ℝ N) (restrictTotalDegree (Fin d) ℝ N) := by
  classical
  let hS := (saddle_precision_posDef V).1
  obtain ⟨b₀, μ, heig₀, hμ⟩ := exists_orthonormal_eigenbasis_of_posDef hS.2.2
  have hdiag : (saddleAbsHessian V).toEuclideanLin =
      (diagonal μ).toLin b₀.toBasis b₀.toBasis := by
    apply b₀.toBasis.ext
    intro i
    apply WithLp.ofLp_injective
    rw [(hasEigenvector_toLin_diagonal μ i b₀.toBasis).apply_eq_smul]
    exact heig₀ i
  have h := ouOperator_triangular_existsUnique_correctorSeq (saddleCorrectorData V hS)
  refine ⟨hS, ?_, h.2.1⟩
  intro b ν heig
  refine ⟨?_, (h.1 b ν heig).2⟩
  have hν (i : Fin d) : 0 < ν i := by
    have heigen : Module.End.HasEigenvalue
        ((diagonal μ).toLin b₀.toBasis b₀.toBasis) (ν i) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, b.orthonormal.ne_zero i⟩
      rw [← hdiag]
      apply WithLp.ofLp_injective
      exact heig i
    obtain ⟨j, hj⟩ := (hasEigenvalue_toLin_diagonal_iff μ b₀.toBasis).mp heigen
    exact hj ▸ hμ j
  exact ou_diagonal_pos hS.1 hν

end EyringKramer
