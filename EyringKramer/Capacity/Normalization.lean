/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Frozen.Defs.Terminals
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Time.SaddleDeterminant

/-! # Determinant normalization of the saddle capacity

The saddle-frame determinant identity expresses `saddleK V ε` in terms of the unstable
eigenvalue and the determinant of the Hessian at the saddle.
-/

public section

open MeasureTheory Set Matrix

namespace EyringKramer

/--
For a potential with a terminal pair and `0 < ε ≤ 1`, express `saddleK V ε` as the Gaussian
factor `(2 * π * ε) ^ (d / 2) / (2 * π)`, times `saddleLam V` divided by the square root of the
absolute Hessian determinant at `V.z`, times `exp (-V.U V.z / ε)`.
-/
theorem saddle_capacity_normalization {d : ℕ} {V : EKPotential d}
    (_Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    saddleK V ε = ((2 * Real.pi * (ε : ℝ)) ^ ((d : ℝ) / 2) / (2 * Real.pi)) *
      (saddleLam V / Real.sqrt |(hessianMatrix V.U V.isEKPotential.smooth V.z).det|) *
      Real.exp (-V.U V.z / ε) := by
  obtain ⟨O, hO⟩ := (saddle_taylor V).1
  obtain ⟨_, _, _, _, hframes⟩ := (saddle_taylor V).2.2
  have hLam_pos := (saddle_precision_posDef V).1.1
  let Q := frameTransverseHessian V O
  have hQ : Q.PosDef := (hframes O 1 hO).1
  have hε : 0 < (ε : ℝ) := ε.property.1
  let b := 2 * Real.pi * (ε : ℝ)
  have hb : 0 < b := mul_pos (mul_pos two_pos Real.pi_pos) hε
  obtain ⟨hI, _, _⟩ := (saddle_model_integrals V O 1 hO).2.2.2.2 ε
  have hI_eval : saddleI V ε = Real.sqrt b / Real.sqrt (saddleLam V) := by
    rw [hI]
    have hphase (s : ℝ) : -(saddleLam V / 2 * s ^ 2) / (ε : ℝ) =
        -(saddleLam V / (2 * (ε : ℝ))) * s ^ 2 := by ring
    simp only [saddleLongQuad, hphase]
    rw [integral_gaussian, div_div_eq_mul_div,
      show Real.pi * (2 * (ε : ℝ)) = b by dsimp only [b]; ring,
      Real.sqrt_div hb.le]
  have hZ_eval : saddleZ V ε = b ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.sqrt Q.det :=
    saddleZ_eq_quadraticNormalization V O 1 hO ε
  have hdet : Real.sqrt |(hessianMatrix V.U V.isEKPotential.smooth V.z).det| =
      Real.sqrt (saddleLam V) * Real.sqrt Q.det := by
    rw [det_saddle_hessian V O hO, neg_mul, abs_neg, abs_of_pos (mul_pos hLam_pos hQ.det_pos),
      Real.sqrt_mul hLam_pos.le]
  have hpow : b ^ ((d : ℝ) / 2) = b ^ (((d - 1 : ℕ) : ℝ) / 2) * Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    have hd : 1 ≤ d := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1))
      V.isEKPotential.two_le_dim
    congr 1
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  have hscale : (ε : ℝ) / Real.sqrt b = Real.sqrt b / (2 * Real.pi) := by
    apply (div_eq_div_iff (Real.sqrt_ne_zero'.2 hb) (mul_pos two_pos Real.pi_pos).ne').2
    rw [← sq, Real.sq_sqrt hb.le]
    dsimp only [b]
    ring
  have hlam : Real.sqrt (saddleLam V) / Real.sqrt Q.det =
      saddleLam V / (Real.sqrt (saddleLam V) * Real.sqrt Q.det) := by
    have hq := Real.sqrt_ne_zero'.2 hQ.det_pos
    apply (div_eq_div_iff hq (mul_ne_zero (Real.sqrt_ne_zero'.2 hLam_pos) hq)).2
    rw [← mul_assoc, ← sq, Real.sq_sqrt hLam_pos.le]
  rw [saddleK, hI_eval, hZ_eval, hdet, hpow]
  calc
    _ = ((ε : ℝ) / Real.sqrt b) * b ^ (((d - 1 : ℕ) : ℝ) / 2) *
        (Real.sqrt (saddleLam V) / Real.sqrt Q.det) * Real.exp (-V.U V.z / ε) := by
      rw [div_div_eq_mul_div]
      ring
    _ = _ := by rw [hscale, hlam]; ring

end EyringKramer

end
