/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.GaussMean
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Coefficients.CorrectedField
public import EyringKramer.Frozen.Defs.OuOperator
import EyringKramer.Coefficients.FirstCoefficient
import EyringKramer.Coefficients.LaplaceCorrection
import EyringKramer.Coefficients.EnergyIdentities
import EyringKramer.Lib.Gaussian.IntegrationByParts
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Mass.FirstCoefficient

/-! # The first Laplace and saddle coefficients -/

public section

open Matrix MvPolynomial

namespace EyringKramer.Multiwell.LocalSaddle

/-- The first Laplace correction is the contraction of the cubic and quartic derivative tensors
with the covariance matrix `Q`. -/
theorem laplace_term_eq_contraction {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    laplaceTerm u hu a Q =
      (1 / 8) * ∑ k, ∑ l, (∑ i, ∑ j, derivTensor u hu a 3 ![i, j, k] * Q i j) * Q k l *
        (∑ i, ∑ j, derivTensor u hu a 3 ![i, j, l] * Q i j) +
      (1 / 12) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        derivTensor u hu a 3 ![i, j, k] * derivTensor u hu a 3 ![l, m, n] * Q i l * Q j m * Q k n -
      (1 / 8) * ∑ i, ∑ j, ∑ k, ∑ l, derivTensor u hu a 4 ![i, j, k, l] * Q i j * Q k l :=
  rfl

/-- The first Gaussian weight correction is the sum of the cubic and quartic
derivative-tensor contractions with the inverse precision. -/
theorem laplace_term_contractions {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    let Q := S⁻¹
    let T : Fin d → Fin d → Fin d → ℝ := fun i j k => derivTensor u hu a 3 ![i, j, k]
    let D₄ : Fin d → Fin d → Fin d → Fin d → ℝ :=
      fun i j k l => derivTensor u hu a 4 ![i, j, k, l]
    let t : Fin d → ℝ := fun k => ∑ i, ∑ j, T i j k * Q i j
    gaussMean S hS (C (1 / 2) * jet u hu a 3 ^ 2 - jet u hu a 4) =
      (1 / 8) * ∑ k, ∑ l, t k * Q k l * t l +
      (1 / 12) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        T i j k * T l m n * Q i l * Q j m * Q k n -
      (1 / 8) * ∑ i, ∑ j, ∑ k, ∑ l, D₄ i j k l * Q i j * Q k l :=
  (gaussMean_first_weight_eq_laplaceTerm u hu a S hS).trans
    (laplace_term_eq_contraction u hu a S⁻¹)

/-- Gaussian integration by parts identifies the corrected-field energy with the shifted
OU form and moves the axial corrected field onto the cubic jet. -/
theorem corrected_field_gaussian_identities {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (F : SaddleFrame z)
    (q : MvPolynomial (Fin d) ℝ) :
    gaussMean z.precision F.posDef (∑ i, correctorFieldOf F.data q i ^ 2) =
      gaussMean z.precision F.posDef (q * ouOperator z.lam z.precision q) ∧
    gaussMean z.precision F.posDef (q * ouOperator z.lam z.precision q) =
      z.lam * gaussMean z.precision F.posDef (q ^ 2) +
        gaussMean z.precision F.posDef (∑ i, pderiv i q ^ 2) ∧
    gaussMean z.precision F.posDef
      (F.data.P 3 * ∑ i, C (z.axis i) * correctorFieldOf F.data q i) =
      -gaussMean z.precision F.posDef
        ((∑ i, C (z.axis i) * pderiv i (F.data.P 3)) * q) := by
  have hSe : F.data.S *ᵥ WithLp.ofLp F.data.e = F.data.lam • WithLp.ofLp F.data.e :=
    (Geometry.height_saddle_precision_posDef z).2.1
  obtain ⟨hEnergy, hOU, hCubic, _⟩ := gaussMean_correctorFieldOf_identities F.data hSe q
  refine ⟨hEnergy.trans hOU, ?_, hCubic⟩
  refine hOU.symm.trans ?_
  change gaussMeanLinear z.precision F.posDef _ = _
  rw [map_add, ← smul_eq_C_mul, map_smul]
  exact add_comm _ _

/-- The first saddle coefficient is the Laplace correction minus the Gaussian correction
from the first saddle corrector. -/
theorem first_saddle_coefficient {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    capCoeff F.data p hp 1 =
      laplaceTerm U.U U.smooth z.val z.precision⁻¹ - saddleCorrection F p hp ∧
    gaussMean z.precision F.posDef
      (p 1 * ouOperator z.lam z.precision (p 1) +
        C 2 * (∑ i, C (z.axis i) * pderiv i (F.data.P 3)) * p 1) = -saddleCorrection F p hp := by
  have hSe : F.data.S *ᵥ WithLp.ofLp F.data.e = F.data.lam • WithLp.ofLp F.data.e :=
    (Geometry.height_saddle_precision_posDef z).2.1
  refine ⟨?_, ?_⟩
  · have hWeight :
        gaussMean F.data.S F.data.posDef (C (1 / 2) * F.data.P 3 ^ 2 - F.data.P 4) =
          laplaceTerm U.U U.smooth z.val z.precision⁻¹ :=
      gaussMean_first_weight_eq_laplaceTerm U.U U.smooth z.val z.precision F.posDef
    rw [capCoeff_one_eq_of_precision_axis F.data hSe p hp, hWeight, saddleCorrection]
  · obtain ⟨-, hSquare, -, hZero⟩ :=
      gaussMean_trialEnergy_completed_square F.data hSe p hp (p 1)
    rw [hZero.mpr rfl, add_zero, sub_eq_add_neg] at hSquare
    simpa only [map_ofNat, saddleCorrection, SaddleFrame.data] using add_left_cancel hSquare

/-- The explicit first corrections at the minima and at every height saddle. -/
theorem first_local_coefficients {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) :
    (∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      ∀ m : ↥A.minima,
        massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
          laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
    ∀ z : HeightSaddle L, ∃ F : SaddleFrame z, ∀ p (hp : IsCorrectorSeq F.data p),
      capCoeff F.data p hp 1 = laplaceTerm U.U U.smooth z.val z.precision⁻¹ -
        saddleCorrection F p hp := by
  constructor
  · let Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef := fun m =>
      Geometry.hessian_posDef_of_isLocalMin U m.val ((A.mem_minima m.val).mp m.property)
    exact ⟨Q, fun m => Mass.minimum_massCoeff_one A m (Q m)⟩
  · intro z
    obtain ⟨hlam, hnorm, _, _, _, _, hpos, _⟩ := Geometry.height_saddle_axis_spec z
    let F : SaddleFrame z := ⟨hlam, hnorm, hpos⟩
    exact ⟨F, fun p hp => (first_saddle_coefficient F p hp).1⟩

end EyringKramer.Multiwell.LocalSaddle

end
