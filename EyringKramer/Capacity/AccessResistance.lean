/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Flow
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Capacity.AccessGaussian
import EyringKramer.Capacity.AccessTransport
import EyringKramer.Capacity.Normalization
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # Exponentially small resistance of the access portions

The access potential gap absorbs the Gaussian polynomial prefactor, making the access resistance
exponentially small relative to the inverse saddle capacity.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

private theorem saddleK_le_exponential {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : Ioc (0 : ℝ) 1,
      saddleK V ε ≤ A * Real.exp (-V.U V.z / ε) := by
  let A := ((2 * Real.pi) ^ ((d : ℝ) / 2) / (2 * Real.pi)) *
    (saddleLam V / Real.sqrt |(hessianMatrix V.U V.isEKPotential.smooth V.z).det|)
  have hLam : 0 ≤ saddleLam V := (saddleAxis_spec V).1.le
  have hA : 0 ≤ A := mul_nonneg (by positivity)
    (div_nonneg hLam (Real.sqrt_nonneg _))
  refine ⟨A, hA, fun ε => ?_⟩
  have hscale : saddleK V ε =
      A * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-V.U V.z / ε) := by
    rw [saddle_capacity_normalization Tm ε,
      Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) ε.property.1.le]
    dsimp only [A]
    ring
  rw [hscale]
  have hpow : (ε : ℝ) ^ ((d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one ε.property.1.le ε.property.2 (by positivity)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hpow hA).trans_eq (mul_one A)) (Real.exp_pos _).le

/--
The access resistance has the Gaussian bound in the capacity estimate and is exponentially small
relative to the inverse saddle capacity.
-/
theorem access_resistance_exponentially_small {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
        ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
          ∃ C₁ C₂ C₃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
            ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
              flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) ≤
                ENNReal.ofReal (C₁ / (ε : ℝ) * Real.exp ((V.U V.z - T.δa) / ε) *
                  (∫ y in neckY V r, (transverseFluxDensity V r χ ε y) ^ 2)) ∧
              C₁ / (ε : ℝ) * Real.exp ((V.U V.z - T.δa) / ε) *
                  (∫ y in neckY V r, (transverseFluxDensity V r χ ε y) ^ 2) ≤
                C₂ * (ε : ℝ) ^ (-((d : ℝ) + 1) / 2) *
                  Real.exp ((V.U V.z - T.δa) / ε) ∧
              flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
                  ENNReal.ofReal (saddleK V ε) ≤
                ENNReal.ofReal (C₃ * Real.exp (-c / ε)) := by
  refine ⟨1, zero_lt_one, fun r _ ς hς T χ hχ => ?_⟩
  obtain ⟨C₁, hC₁, htransport⟩ := access_resistance_transport_bound Tm r ς hς T χ hχ
  obtain ⟨B, ε₀, hB, hε₀, hL₂⟩ := transverseFluxDensity_l2_bound r χ hχ
  obtain ⟨A, hA, hK⟩ := saddleK_le_exponential Tm
  let σ : ℝ := ((d : ℝ) + 1) / 2
  obtain ⟨M, hM, hpoly⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (show 0 ≤ σ by dsimp only [σ]; positivity) (half_pos T.δa_pos)
  refine ⟨C₁, C₁ * B, C₁ * B * A * M, T.δa / 2, ε₀,
    half_pos T.δa_pos, hε₀, fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  obtain ⟨hi, hL₂ε⟩ := hL₂ ε hεsmall
  have hfirst := htransport ε hi
  have hpow : (ε : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) / (ε : ℝ) =
      (ε : ℝ) ^ (-((d : ℝ) + 1) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε]
    congr 1
    have hd : 1 ≤ d := le_trans (by norm_num) V.isEKPotential.two_le_dim
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  have hsecond : C₁ / (ε : ℝ) * Real.exp ((V.U V.z - T.δa) / ε) *
      (∫ y in neckY V r, (transverseFluxDensity V r χ ε y) ^ 2) ≤
      (C₁ * B) * (ε : ℝ) ^ (-((d : ℝ) + 1) / 2) *
        Real.exp ((V.U V.z - T.δa) / ε) := by
    calc
      _ ≤ C₁ / (ε : ℝ) * Real.exp ((V.U V.z - T.δa) / ε) *
          (B * (ε : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hL₂ε (by positivity)
      _ = (C₁ * B) * ((ε : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) / ε) *
          Real.exp ((V.U V.z - T.δa) / ε) := by ring
      _ = _ := by rw [hpow]
  refine ⟨hfirst, hsecond, ?_⟩
  have hpol : (ε : ℝ) ^ (-((d : ℝ) + 1) / 2) *
      Real.exp (-(T.δa / 2) / ε) ≤ M := by
    have h := hpoly ((ε : ℝ)⁻¹) (inv_nonneg.mpr hε.le)
    simpa only [σ, neg_div, Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv, neg_mul] using h
  have hexp : Real.exp ((V.U V.z - T.δa) / ε) * Real.exp (-V.U V.z / ε) =
      Real.exp (-(T.δa / 2) / ε) * Real.exp (-(T.δa / 2) / ε) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  let Y := (C₁ * B) * (ε : ℝ) ^ (-((d : ℝ) + 1) / 2) *
    Real.exp ((V.U V.z - T.δa) / ε)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hres : flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) ≤
      ENNReal.ofReal Y := hfirst.trans (ENNReal.ofReal_le_ofReal hsecond)
  calc
    _ ≤ ENNReal.ofReal Y * ENNReal.ofReal (saddleK V ε) := mul_le_mul_left hres _
    _ ≤ ENNReal.ofReal Y * ENNReal.ofReal (A * Real.exp (-V.U V.z / ε)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (hK ε)) _
    _ = ENNReal.ofReal (Y * (A * Real.exp (-V.U V.z / ε))) :=
      (ENNReal.ofReal_mul hY).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (C₁ * B * A) * ((ε : ℝ) ^ (-((d : ℝ) + 1) / 2) *
            Real.exp (-(T.δa / 2) / ε)) * Real.exp (-(T.δa / 2) / ε) := by
          dsimp only [Y]
          calc
            _ = (C₁ * B * A) * (ε : ℝ) ^ (-((d : ℝ) + 1) / 2) *
                (Real.exp ((V.U V.z - T.δa) / ε) * Real.exp (-V.U V.z / ε)) := by ring
            _ = _ := by rw [hexp]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpol (by positivity)) (Real.exp_pos _).le

end EyringKramer
