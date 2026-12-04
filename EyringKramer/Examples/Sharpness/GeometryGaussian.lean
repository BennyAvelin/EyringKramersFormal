/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Lib.Gaussian.Tails
import EyringKramer.Geometry.AxisGaussian

/-! # Gaussian truncation at the relative geometric scale

Truncating a Gaussian to a fixed measurable neighborhood gives an exponentially small
relative mass error. A fixed potential gap absorbs the inverse square root of the
noise in the one-dimensional Gaussian normalization.
-/

public noncomputable section

open Set Matrix MeasureTheory

namespace EyringKramer.Sharpness

/-- A fixed measurable neighborhood loses exponentially little normalized Gaussian mass. -/
theorem gaussian_relative_truncation {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (D : Set (EuclideanSpace ℝ (Fin n))) (hD : MeasurableSet D)
    (hD0 : D ∈ nhds (0 : EuclideanSpace ℝ (Fin n))) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |(∫ x in D, quadraticDensity S ε x) / quadraticNormalization S ε - 1| ≤
        C * Real.exp (-δ / (ε : ℝ)) := by
  obtain ⟨C, hC, δ, hδ, htail⟩ :=
    quadratic_gaussian_polynomial_tails S hS D hD hD0 0 0 (by norm_num)
  refine ⟨C, hC, δ, hδ, fun ε => ?_⟩
  obtain ⟨hi, hZ, htotal⟩ := (quadratic_gaussian_integral_and_l2_bound S hS).1
    ε ε.property.1
  let f := fun x => quadraticDensity S ε x / quadraticNormalization S ε
  have hf : Integrable f := hi.div_const _
  have hprob : (∫ x, f x) = 1 := by
    rw [integral_div, htotal, div_self hZ.ne']
  have hratio : (∫ x in D, quadraticDensity S ε x) / quadraticNormalization S ε =
      ∫ x in D, f x := (integral_div _ _).symm
  have hcompl : 1 - (∫ x in D, f x) = ∫ x in Dᶜ, f x := by
    rw [setIntegral_compl hD hf, hprob]
  have hnonneg (x) : 0 ≤ f x := div_nonneg (Real.exp_pos _).le hZ.le
  rw [hratio, abs_sub_comm, hcompl, abs_of_nonneg (integral_nonneg hnonneg)]
  simpa only [pow_zero, one_mul] using (htail ε).1.2

/-- A fixed exponential gap absorbs a Gaussian factor of dimension one. -/
theorem exponential_gap_over_sqrt {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      Real.exp (-δ / (ε : ℝ)) ≤
        Real.sqrt (2 * Real.pi * ε / a) * C * Real.exp (-(δ / 2) / (ε : ℝ)) := by
  let b := Real.sqrt (2 * Real.pi / a)
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos Real.pi_pos) ha)
  have hc : 0 < δ / 2 := half_pos hδ
  refine ⟨1 / (b * (δ / 2)), by positivity, fun ε => ?_⟩
  have hε := ε.property.1
  have hroot : Real.sqrt (2 * Real.pi * (ε : ℝ) / a) = b * Real.sqrt (ε : ℝ) := by
    rw [show 2 * Real.pi * (ε : ℝ) / a = (2 * Real.pi / a) * ε by ring,
      Real.sqrt_mul (by positivity)]
  have hεroot : (ε : ℝ) ≤ Real.sqrt (ε : ℝ) := Real.le_sqrt_of_sq_le
    (by nlinarith only [hε, ε.property.2])
  have hsmall := (exp_neg_div_le_div hc hε).trans
    (div_le_div_of_nonneg_right hεroot hc.le)
  rw [show -δ / (ε : ℝ) = -(δ / 2) / (ε : ℝ) + -(δ / 2) / (ε : ℝ) by ring,
    Real.exp_add, hroot]
  calc
    _ ≤ (Real.sqrt (ε : ℝ) / (δ / 2)) * Real.exp (-(δ / 2) / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ = _ := by field_simp

/-- The one-dimensional Gaussian loses exponentially little mass on a fixed interval. -/
theorem gaussian_interval_relative_truncation {a j : ℝ} (ha : 0 < a) (hj : 0 < j) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |(∫ s in (-j)..j, Real.exp (-(a / 2 * s ^ 2) / ε)) /
          Real.sqrt (2 * Real.pi * ε / a) - 1| ≤ C * Real.exp (-δ / (ε : ℝ)) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := diagonal (fun _ => a)
  have hS : S.PosDef := posDef_diagonal_iff.mpr (fun _ => ha)
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-j) j}
  have hD : MeasurableSet D := measurableSet_Ioo.preimage (by fun_prop)
  have hD0 : D ∈ nhds (0 : EuclideanSpace ℝ (Fin 1)) :=
    (isOpen_Ioo.preimage (by fun_prop)).mem_nhds ⟨neg_neg_of_pos hj, hj⟩
  obtain ⟨C, hC, δ, hδ, htail⟩ := gaussian_relative_truncation S hS D hD hD0
  refine ⟨C, hC, δ, hδ, fun ε => ?_⟩
  have hε := ε.property.1
  have hZ : quadraticNormalization S ε = Real.sqrt (2 * Real.pi * ε / a) := by
    simp only [quadraticNormalization, S, det_fin_one, diagonal_apply_eq, Nat.cast_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * (ε : ℝ))]
  have hphase (x : EuclideanSpace ℝ (Fin 1)) :
      quadraticDensity S ε x = Real.exp (-(a / 2 * (x 0) ^ 2) / ε) := by
    simp only [quadraticDensity, quadraticPhase, S, Fin.sum_univ_one, diagonal_apply_eq]
    congr 1
    ring
  have htransport :
      MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0) volume volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  have hemb := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.measurableEmbedding
  have hvalue : (∫ x in D, quadraticDensity S ε x) =
      ∫ s in (-j)..j, Real.exp (-(a / 2 * s ^ 2) / ε) := by
    simp only [hphase]
    rw [intervalIntegral.integral_of_le (neg_lt_self hj).le,
      integral_Ioc_eq_integral_Ioo]
    exact htransport.setIntegral_preimage_emb hemb
      (fun s : ℝ => Real.exp (-(a / 2 * s ^ 2) / ε)) (Ioo (-j) j)
  simpa only [hZ, hvalue] using htail ε

end EyringKramer.Sharpness

end
