/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.GaussMean
public import EyringKramer.Frozen.Defs.OuOperator
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
import EyringKramer.Coefficients.CubicSource
import EyringKramer.Coefficients.InverseBasis
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Correctors.Algebra.Eigenbasis
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.LocalSaddle.GaussianContractions
import EyringKramer.Setting.HessianTests
import Mathlib.Analysis.Matrix.Spectrum

/-! # Quadratic modes of the directional cubic source at a saddle -/

public noncomputable section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

-- Retain the prescribed Hessian hypotheses; this polynomial identity holds for any basis.
set_option linter.unusedVariables false in
/-- Decompose the directional cubic jet into constant, centered square and mixed modes. -/
theorem directional_cubic_mode_decomposition {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (F : SaddleFrame z)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (μ : Fin d → ℝ)
    (hH : ∀ i, hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp (v i) =
      μ i • WithLp.ofLp (v i)) (hν : ∀ i, ν i = |μ i|) :
    let ℓ : Fin d → MvPolynomial (Fin d) ℝ :=
      fun i => ∑ k, C (v i k) * MvPolynomial.X k
    let M : Fin d → Fin d → ℝ :=
      fun i j => (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
    (∑ i, C (z.axis i) * pderiv i (F.data.P 3)) =
      C (∑ i, M i i / ν i) + ∑ i, C (M i i) * (ℓ i ^ 2 - C (ν i)⁻¹) +
        ∑ i, ∑ j, if i < j then C (2 * M i j) * ℓ i * ℓ j else 0 := by
  exact directional_jet_three_decomposition U.U U.smooth z.val z.axis v ν

/-- The reflected precision takes the absolute value of each Hessian eigenvalue. -/
private theorem precision_mulVec_of_hessian_eigenvector {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (w : EuclideanSpace ℝ (Fin d))
    (hw : ‖w‖ = 1) (μ : ℝ)
    (hμ : hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp w = μ • WithLp.ofLp w) :
    z.precision *ᵥ WithLp.ofLp w = |μ| • WithLp.ofLp w := by
  classical
  let H := hessianMatrix U.U U.smooth z.val
  obtain ⟨hlam, _, haxis, hneg, hline, _⟩ := Geometry.height_saddle_axis_spec z
  obtain ⟨_, hflip, hstable⟩ := Geometry.height_saddle_precision_posDef z
  by_cases hμneg : μ < 0
  · have hw₀ : WithLp.ofLp w ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).not.mpr (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero))
    have hroot : H.charpoly.IsRoot μ := by
      rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hμ, hw₀⟩)
    have hmem : μ ∈ H.charpoly.roots.filter (fun r => r < 0) :=
      Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr hroot, hμneg⟩
    change H.charpoly.roots.filter (fun r => r < 0) = {-z.lam} at hneg
    rw [hneg, Multiset.mem_singleton] at hmem
    rw [hmem, abs_neg, abs_of_pos hlam]
    rcases hline w hw (hmem ▸ hμ) with rfl | rfl
    · exact hflip
    · simpa only [WithLp.ofLp_neg, Matrix.mulVec_neg, smul_neg] using congrArg Neg.neg hflip
  · have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth z.val
    have hwmem : w ∈ Module.End.eigenspace H.toEuclideanLin μ :=
      Module.End.mem_eigenspace_iff.mpr ((WithLp.ofLp_injective 2) hμ)
    have he : z.axis ∈ Module.End.eigenspace H.toEuclideanLin (-z.lam) :=
      Module.End.mem_eigenspace_iff.mpr ((WithLp.ofLp_injective 2) haxis)
    have hne : μ ≠ -z.lam := ((neg_lt_zero.mpr hlam).trans_le (le_of_not_gt hμneg)).ne'
    have horth : ⟪w, z.axis⟫ = 0 :=
      (isSymmetric_toEuclideanLin_iff.mpr hH).orthogonalFamily_eigenspaces.pairwise
        hne.symm he w hwmem
    rw [hstable w horth, hμ, abs_of_nonneg (le_of_not_gt hμneg)]

/-- The shifted Ornstein–Uhlenbeck operator acts diagonally on the quadratic saddle modes. -/
theorem quadratic_mode_eigenvalues {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (μ : Fin d → ℝ)
    (hH : ∀ i, hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp (v i) =
      μ i • WithLp.ofLp (v i)) (hν : ∀ i, ν i = |μ i|) :
    let ℓ : Fin d → MvPolynomial (Fin d) ℝ :=
      (fun i => ∑ k, C (v i k) * MvPolynomial.X k);
    ouOperator z.lam z.precision 1 = C z.lam ∧
      (∀ i, ouOperator z.lam z.precision (ℓ i ^ 2 - C (ν i)⁻¹) =
        C (z.lam + 2 * ν i) * (ℓ i ^ 2 - C (ν i)⁻¹)) ∧
      ∀ i j, i < j → ouOperator z.lam z.precision (ℓ i * ℓ j) =
        C (z.lam + ν i + ν j) * (ℓ i * ℓ j) := by
  have hv (i : Fin d) : F.data.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i) := by
    rw [hν i]
    exact precision_mulVec_of_hessian_eigenvector (v i) (v.norm_eq_one i) (μ i) (hH i)
  obtain ⟨p, hp, _⟩ := (ouOperator_triangular_existsUnique_correctorSeq F.data).2.2
  let M (i j : Fin d) := (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
  obtain ⟨_, hone, hsquare, hcross, _⟩ := gaussMean_firstSource_inverse_eigenmodes F.data p hp
    v ν hv (∑ i, M i i / ν i) (fun i => M i i) (fun i j => 2 * M i j)
    (directional_cubic_mode_decomposition F v ν μ hH hν)
  exact ⟨hone.trans (mul_one _), hsquare, hcross⟩

/-- Gaussian orthogonality and squared norms of the constant and quadratic saddle modes. -/
theorem quadratic_mode_orthogonality {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (hv : ∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) :
    let ℓ : Fin d → MvPolynomial (Fin d) ℝ :=
      fun i => ∑ k, C (v i k) * MvPolynomial.X k
    gaussMean z.precision F.posDef 1 = 1 ∧
      (∀ i, gaussMean z.precision F.posDef (ℓ i ^ 2 - C (ν i)⁻¹) = 0) ∧
      (∀ i j, i < j → gaussMean z.precision F.posDef (ℓ i * ℓ j) = 0) ∧
      (∀ i j, gaussMean z.precision F.posDef
        ((ℓ i ^ 2 - C (ν i)⁻¹) * (ℓ j ^ 2 - C (ν j)⁻¹)) =
          if i = j then 2 / (ν i) ^ 2 else 0) ∧
      (∀ i j k, j < k →
        gaussMean z.precision F.posDef ((ℓ i ^ 2 - C (ν i)⁻¹) * (ℓ j * ℓ k)) = 0) ∧
      ∀ i j k l, i < j → k < l →
        gaussMean z.precision F.posDef ((ℓ i * ℓ j) * (ℓ k * ℓ l)) =
          if i = k ∧ j = l then 1 / (ν i * ν j) else 0 := by
  exact ((gaussian_contractions_and_modes z.precision F.posDef).2 v ν hv).2

/-- The saddle correction is the sum of the inverse-weighted quadratic Gaussian modes. -/
theorem saddle_correction_mode_sum {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (μ : Fin d → ℝ)
    (hH : ∀ i, hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp (v i) =
      μ i • WithLp.ofLp (v i)) (hν : ∀ i, ν i = |μ i|) :
    let M : Fin d → Fin d → ℝ :=
      fun i j => (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
    let s₀ : ℝ := ∑ i, M i i / ν i
    saddleCorrection F p hp = s₀ ^ 2 / z.lam +
      (∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (z.lam + 2 * ν i))) +
      ∑ i, ∑ j, if i < j then
        4 * M i j ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) else 0 := by
  have hv (i : Fin d) : F.data.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i) := by
    rw [hν i]
    exact precision_mulVec_of_hessian_eigenvector (v i) (v.norm_eq_one i) (μ i) (hH i)
  dsimp only
  let M (i j : Fin d) := (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ :=
    gaussMean_firstSource_inverse_eigenmodes F.data p hp v ν hv
      (∑ i, M i i / ν i) (fun i => M i i) (fun i j => 2 * M i j)
      (directional_cubic_mode_decomposition F v ν μ hH hν)
  have hb (i j : Fin d) :
      (2 * M i j) ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) =
        4 * M i j ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) := by ring
  simpa only [saddleCorrection, SaddleFrame.data, hb] using h

/-- The spectral correction formula holds in every precision eigenbasis, with the canonical
unstable axis fixed independently of that basis. -/
theorem saddle_correction_every_precision_basis {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ)
    (hv : ∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) :
    let M : Fin d → Fin d → ℝ :=
      fun i j => (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
    let s₀ : ℝ := ∑ i, M i i / ν i
    saddleCorrection F p hp = s₀ ^ 2 / z.lam +
      (∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (z.lam + 2 * ν i))) +
      ∑ i, ∑ j, if i < j then
        4 * M i j ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) else 0 := by
  dsimp only
  let M (i j : Fin d) := (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ :=
    gaussMean_firstSource_inverse_eigenmodes F.data p hp v ν hv
      (∑ i, M i i / ν i) (fun i => M i i) (fun i j => 2 * M i j)
      (directional_jet_three_decomposition U.U U.smooth z.val z.axis v ν)
  simpa only [saddleCorrection, SaddleFrame.data, M, mul_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- The first saddle correction has the spectral formula in every precision eigenbasis. -/
theorem saddle_correction_spectral {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    ∃ F : SaddleFrame z,
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        ∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p),
        ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          (∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          saddleCorrection F p hp =
            s₀ ^ 2 / z.lam + (∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (z.lam + 2 * ν i))) +
              ∑ i, ∑ j, if i < j then
                4 * M i j ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) else 0 := by
  obtain ⟨hlam, hnorm, _, _, _, _, hS, _⟩ := Geometry.height_saddle_axis_spec z
  let F : SaddleFrame z := ⟨hlam, hnorm, hS⟩
  obtain ⟨v, ν, hv, _⟩ := exists_orthonormal_eigenbasis_of_posDef F.posDef
  refine ⟨F, ⟨v, ν, hv⟩, ?_⟩
  intro p hp v ν hv
  exact saddle_correction_every_precision_basis F p hp v ν hv

end EyringKramer.Multiwell.LocalSaddle

end
