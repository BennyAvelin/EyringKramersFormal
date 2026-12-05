/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.TimeCoeff
public import EyringKramer.Frozen.Defs.MassCoeff
import EyringKramer.Coefficients.CubicSource
import EyringKramer.Coefficients.LaplaceCorrection
import EyringKramer.Coefficients.SaddleFirstCoefficient
import EyringKramer.Coefficients.InverseBasis
import EyringKramer.Coefficients.TimeCoefficients
import EyringKramer.Frozen.Thm.MassCoeffExplicit
import EyringKramer.Setting.HessianTests

/-!
# First coefficient formulas in derivatives

The cubic source decomposes in any orthonormal precision eigenbasis.
`gaussMean_firstSource_inverse_eigenmodes` gives the capacity correction, and the
quotient recurrence gives the mean-time correction.
-/

public noncomputable section

open MvPolynomial Matrix

namespace EyringKramer

/-- For every corrector sequence for `saddleCorrectorData V hS`, `capCoeff` at order one is
the `laplaceTerm` at `V.z` with covariance `(saddleAbsHessian V)⁻¹`, minus the inverse-mode
correction. The correction uses `saddleLam V` and the third derivative at `V.z` with one slot
fixed at `saddleAxis V`. The other two slots are evaluated in an orthonormal eigenbasis of
`saddleAbsHessian V`. Such a basis exists, and the formula holds for every choice of it. -/
theorem saddleCapCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          ∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        (∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 V.U V.z ![saddleAxis V, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          capCoeff (saddleCorrectorData V hS) p hp 1 =
            laplaceTerm V.U V.isEKPotential.smooth V.z (saddleAbsHessian V)⁻¹ -
              (s₀ ^ 2 / saddleLam V +
                ∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (saddleLam V + 2 * ν i)) +
                ∑ i, ∑ j, if i < j then
                  4 * M i j ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) else 0) :=
  by
    classical
    obtain ⟨hS, hcap⟩ := saddleCapCoeff_one V
    refine ⟨hS, ?_, ?_⟩
    · exact ⟨hS.2.2.isHermitian.eigenvectorBasis, hS.2.2.isHermitian.eigenvalues,
        hS.2.2.isHermitian.mulVec_eigenvectorBasis⟩
    · intro v ν hv p hp
      dsimp only
      rw [hcap p hp, gaussMean_first_weight_eq_laplaceTerm]
      congr 1
      let M : Fin d → Fin d → ℝ := fun i j =>
        (1 / 2) * iteratedFDeriv ℝ 3 V.U V.z ![saddleAxis V, v i, v j]
      let s₀ : ℝ := ∑ i, M i i / ν i
      have hdecomp := directional_jet_three_decomposition V.U V.isEKPotential.smooth
        V.z (saddleAxis V) v ν
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ :=
        gaussMean_firstSource_inverse_eigenmodes (saddleCorrectorData V hS) p hp v ν hv
          s₀ (fun i => M i i) (fun i j => 2 * M i j) hdecomp
      have hb (i j : Fin d) :
          (2 * M i j) ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) =
            4 * M i j ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) := by ring
      simpa only [saddleCorrectorData, hb] using h

/-- For every corrector sequence, `timeCoeff` at order one is the difference of the
`laplaceTerm` at `V.mA` with inverse Hessian covariance and the `laplaceTerm` at `V.z`
with covariance `(saddleAbsHessian V)⁻¹`, plus the inverse-mode correction from
`saddleCapCoeff_one_eq_laplaceTerm`. -/
theorem meanTimeCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          ∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        (∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 V.U V.z ![saddleAxis V, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          timeCoeff
              (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                (jet V.U V.isEKPotential.smooth V.mA))
              (capCoeff (saddleCorrectorData V hS) p hp) 1 =
            laplaceTerm V.U V.isEKPotential.smooth V.mA
                (hessianMatrix V.U V.isEKPotential.smooth V.mA)⁻¹ -
              laplaceTerm V.U V.isEKPotential.smooth V.z (saddleAbsHessian V)⁻¹ +
              (s₀ ^ 2 / saddleLam V +
                ∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (saddleLam V + 2 * ν i)) +
                ∑ i, ∑ j, if i < j then
                  4 * M i j ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) else 0) :=
  by
    obtain ⟨hS, hbasis, hcap⟩ := saddleCapCoeff_one_eq_laplaceTerm V
    let hHa := (minima_hessian_posDef V).1
    refine ⟨hS, hHa, hbasis, ?_⟩
    intro v ν hv p hp
    dsimp only
    rw [(timeCoeff_one_two _ _).1, (EyringKramer.massCoeff_explicit _ _ _).1,
      gaussMean_first_weight_eq_laplaceTerm, hcap v ν hv p hp]
    ring

end EyringKramer

end
