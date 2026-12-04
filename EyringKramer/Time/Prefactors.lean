/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.EkTime
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Time.Objects
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Time.GaussianMoments
import EyringKramer.Time.Precisions
import EyringKramer.Time.SaddleDeterminant

/-!
# The leading Eyring–Kramers time prefactor

The leading mass coefficient is one. The quotient `wellMassLeading V ε / saddleK V ε`
equals the classical Eyring–Kramers time `ekTime V ε`.
-/

public section

open Matrix MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Time

/-- The minimum weight starts at one, and its leading mass divided by the saddle prefactor
is the classical Eyring–Kramers time. -/
theorem well_mass_leading_div_saddleK {d : ℕ} (V : EKPotential d) :
    ∃ hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef,
      massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
          (jet V.U V.isEKPotential.smooth V.mA) 0 = 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, wellMassLeading V ε / saddleK V ε = ekTime V ε := by
  obtain ⟨⟨hLam, _, _⟩, hHa⟩ := minimum_and_saddle_precisions V
  refine ⟨hHa, ?_, ?_⟩
  · rw [massCoeff, Nat.mul_zero, (weightPoly_first_five _).1]
    simp only [gaussMean, map_one, integral_const, probReal_univ, one_smul]
  obtain ⟨⟨O, hO⟩, _, _, _, _, _, hframes⟩ := saddle_taylor V
  let Q := frameTransverseHessian V O
  have hQ : Q.PosDef := (hframes O 1 hO).1
  have hdet : |(hessianMatrix V.U V.isEKPotential.smooth V.z).det| =
      saddleLam V * Q.det := by
    rw [det_saddle_hessian V O hO, abs_mul, abs_neg, abs_of_pos hLam,
      abs_of_pos hQ.det_pos]
  intro ε
  have hε : 0 < (ε : ℝ) := ε.property.1
  obtain ⟨hI, _, _⟩ := (saddle_model_integrals V O 1 hO).2.2.2.2 ε
  let b := 2 * Real.pi * (ε : ℝ)
  have hb : 0 < b := mul_pos (mul_pos two_pos Real.pi_pos) hε
  have hIval : saddleI V ε = Real.sqrt (b / saddleLam V) := by
    rw [hI]
    convert integral_gaussian (saddleLam V / (2 * ε)) using 1
    · congr 1
      funext s
      congr 1
      rw [saddleLongQuad]
      ring
    · dsimp [b]
      field_simp
  have hZval : saddleZ V ε = quadraticNormalization Q ε :=
    saddleZ_eq_quadraticNormalization V O 1 hO ε
  have hd := V.isEKPotential.two_le_dim
  have hexp : (d : ℝ) / 2 = ((d - 1 : ℕ) : ℝ) / 2 + 1 / 2 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    ring
  have hpower : b ^ ((d : ℝ) / 2) = b ^ (((d - 1 : ℕ) : ℝ) / 2) * Real.sqrt b := by
    rw [hexp, Real.rpow_add hb, Real.sqrt_eq_rpow]
  have hbarrier : Real.exp ((V.U V.z - V.U V.mA) / ε) =
      Real.exp (-V.U V.mA / ε) / Real.exp (-V.U V.z / ε) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [wellMassLeading, saddleK, hZval, hIval, ekTime, hdet, hbarrier, quadraticNormalization,
    quadraticNormalization]
  change (b ^ ((d : ℝ) / 2) / _ * _) /
    ((ε : ℝ) * _ * (b ^ (((d - 1 : ℕ) : ℝ) / 2) / _) / _) = _
  rw [hpower, Real.sqrt_div hb.le, Real.sqrt_div (mul_pos hLam hQ.det_pos).le,
    Real.sqrt_mul hLam.le]
  have hbpow := Real.rpow_pos_of_pos hb (((d - 1 : ℕ) : ℝ) / 2)
  have hLamsqrt := Real.sqrt_pos.2 hLam
  have hQsqrt := Real.sqrt_pos.2 hQ.det_pos
  have hMassNormalization := (gaussian_moments_and_rescaled_tails _ hHa).1
  have hHasqrt : 0 < Real.sqrt (hessianMatrix V.U V.isEKPotential.smooth V.mA).det := by
    rw [quadraticNormalization] at hMassNormalization
    exact (div_pos_iff_of_pos_left
      (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) zero_lt_one) _)).mp
        hMassNormalization
  field_simp [hε.ne', hLam.ne', hbpow.ne', hLamsqrt.ne', hQsqrt.ne', hHasqrt.ne',
    (Real.sqrt_pos.2 hb).ne', (Real.exp_pos _).ne']
  rw [Real.sq_sqrt hb.le, Real.sq_sqrt hLam.le]
  dsimp [b]
  ring

end EyringKramer.Time

end
