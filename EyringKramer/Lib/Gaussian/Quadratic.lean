/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Density

/-! # Gaussian integrals for positive definite quadratic forms

The L² estimate uses `0 < quadraticDensity S ε x ≤ 1` and bounds the integral of the
normalized square by the reciprocal normalization. The resulting constant is
`(quadraticNormalization S 1)⁻¹`.
The integral of the unnormalized density is `quadraticNormalization S ε`.
-/

public noncomputable section

open MeasureTheory
open scoped MatrixOrder

namespace EyringKramer

private theorem quadraticPhase_eq_sqrt_norm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) (z : EuclideanSpace ℝ (Fin N)) :
    quadraticPhase Q z = (1 / 2 : ℝ) *
      ‖(Matrix.toEuclideanLin (CFC.sqrt Q) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) z‖ ^ 2 := by
  let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt Q
  have hSsymm : S.transpose = S := by
    have hSpsd : S.PosSemidef := by
      apply Matrix.nonneg_iff_posSemidef.mp
      exact CFC.sqrt_nonneg Q
    exact hSpsd.isHermitian.isSymm.eq
  have hSsq : S * S = Q := by
    dsimp [S]
    have hQnonneg : 0 ≤ Q := Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef
    simpa only [pow_two] using CFC.sq_sqrt Q hQnonneg
  have hnorm :
      ‖(Matrix.toEuclideanLin S :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) z‖ ^ 2 =
        dotProduct z.ofLp (Q.mulVec z.ofLp) := by
    calc
      ‖(Matrix.toEuclideanLin S :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) z‖ ^ 2 =
          ∑ i, (S.mulVec z.ofLp i) ^ 2 := by
            change ‖WithLp.toLp 2 (S.mulVec z.ofLp)‖ ^ 2 = _
            rw [EuclideanSpace.real_norm_sq_eq]
      _ = S.mulVec z.ofLp ⬝ᵥ S.mulVec z.ofLp := by
        simp only [dotProduct, sq]
      _ = z.ofLp ⬝ᵥ S.transpose.mulVec (S.mulVec z.ofLp) := by
        rw [Matrix.dotProduct_transpose_mulVec]
      _ = dotProduct z.ofLp (Q.mulVec z.ofLp) := by
        rw [hSsymm, Matrix.mulVec_mulVec, hSsq]
  have hsum : (∑ i, ∑ j, z i * Q i j * z j) = dotProduct z.ofLp (Q.mulVec z.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc]
  rw [quadraticPhase, hnorm, hsum]
  ring

private theorem det_sqrt_linearMap {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    LinearMap.det
        (Matrix.toEuclideanLin (CFC.sqrt Q) :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      (CFC.sqrt Q).det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin N) ℝ).toBasis (CFC.sqrt Q)

/-- The square-root substitution gives the determinant normalization. -/
private theorem integral_quadratic_density {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) {ε : ℝ} (hε : 0 < ε) :
    Integrable (quadraticDensity Q ε) ∧
      (∫ z, quadraticDensity Q ε z) = quadraticNormalization Q ε := by
  let b : ℝ := 1 / (2 * ε)
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanLin (CFC.sqrt Q)
  let f := fun z : EuclideanSpace ℝ (Fin N) => Real.exp (-quadraticPhase Q z / ε)
  let g := fun z : EuclideanSpace ℝ (Fin N) => Real.exp (-b * ‖z‖ ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hdetL : LinearMap.det L = Real.sqrt Q.det := by
    rw [det_sqrt_linearMap Q]
    simpa only [RCLike.sqrt_real] using hQ.posSemidef.det_sqrt
  have hdetLpos : 0 < LinearMap.det L := by
    rw [hdetL]
    exact Real.sqrt_pos.2 hQ.det_pos
  have hdetLne : LinearMap.det L ≠ 0 := ne_of_gt hdetLpos
  have hmap :
      Measure.map (fun z : EuclideanSpace ℝ (Fin N) => L z) volume =
        ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdetLne
  have hfactor_pos : 0 < ENNReal.ofReal |(LinearMap.det L)⁻¹| := by
    apply ENNReal.ofReal_pos.mpr
    exact abs_pos.mpr (inv_ne_zero hdetLne)
  have hfactor_top : ENNReal.ofReal |(LinearMap.det L)⁻¹| < ⊤ := ENNReal.ofReal_lt_top
  have hbaseInt : Integrable g volume := integrable_isotropic_gaussian hb
  have hscaledInt :
      Integrable g (ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume) := by
    rw [integrable_smul_measure (ne_of_gt hfactor_pos) hfactor_top.ne]
    exact hbaseInt
  have hmapInt : Integrable g (Measure.map (fun z : EuclideanSpace ℝ (Fin N) => L z) volume) := by
    rw [hmap]
    exact hscaledInt
  have hLmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin N) => L z) volume :=
    L.continuous_of_finiteDimensional.measurable.aemeasurable
  have hcompInt : Integrable (fun z => g (L z)) volume := by
    exact (integrable_map_measure hmapInt.aestronglyMeasurable hLmeas).mp hmapInt
  have hkernel : ∀ z, f z = g (L z) := by
    intro z
    dsimp [f, g, b]
    rw [quadraticPhase_eq_sqrt_norm Q hQ z]
    congr 1
    field_simp [ne_of_gt hε]
    ring
  have hIntegralChange :
      (∫ z, g (L z) ∂volume) =
        (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal * ∫ z, g z ∂volume := by
    calc
      (∫ z, g (L z) ∂volume) = ∫ y, g y ∂Measure.map (fun z => L z) volume :=
        (integral_map hLmeas hmapInt.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂(ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume) := by rw [hmap]
      _ = (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal * ∫ z, g z ∂volume := by
        rw [integral_smul_measure, smul_eq_mul]
  have hbaseIntegral :
      (∫ z : EuclideanSpace ℝ (Fin N), g z ∂volume) =
        Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin N)) hb
    simp only [finrank_euclideanSpace_fin] at h
    have hbval : Real.pi / b = 2 * Real.pi * ε := by
      dsimp [b]
      field_simp [ne_of_gt hε]
    change (∫ z : EuclideanSpace ℝ (Fin N), Real.exp (-b * ‖z‖ ^ 2) ∂volume) = _
    rw [h, hbval]
    exact (Real.rpow_eq_pow (2 * Real.pi * ε) ((N : ℝ) / 2)).symm
  have hfactor :
      (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal = (Real.sqrt Q.det)⁻¹ := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hdetLpos), hdetL]
  have hmain :
      (∫ z, f z ∂volume) =
        Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) / Real.sqrt Q.det := by
    calc
      (∫ z, f z ∂volume) = ∫ z, g (L z) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hkernel
      _ = (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal * ∫ z, g z ∂volume := hIntegralChange
      _ = Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) / Real.sqrt Q.det := by
        rw [hfactor, hbaseIntegral]
        ring
  refine ⟨?_, hmain⟩
  apply Integrable.congr hcompInt
  exact ae_of_all _ fun z => (hkernel z).symm

/-- For positive definite `S` and every `ε > 0`, the quadratic density is integrable and
its integral is the positive determinant normalization. The normalized density is square
integrable with squared `L²` norm at most `C * ε ^ (-d / 2)` for a constant `C > 0`
independent of `ε`. -/
theorem quadratic_gaussian_integral_and_l2_bound {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    (∀ ε : ℝ, 0 < ε → Integrable (quadraticDensity S ε) ∧
      0 < quadraticNormalization S ε ∧
      (∫ x, quadraticDensity S ε x) = quadraticNormalization S ε) ∧
    ∃ C > 0, ∀ ε : ℝ, 0 < ε →
      Integrable (fun x => (quadraticDensity S ε x / quadraticNormalization S ε) ^ 2) ∧
      (∫ x, (quadraticDensity S ε x / quadraticNormalization S ε) ^ 2) ≤
        C * ε ^ (-(d : ℝ) / 2) := by
  have hnormal (ε : ℝ) (hε : 0 < ε) :
      Integrable (quadraticDensity S ε) ∧ 0 < quadraticNormalization S ε ∧
      (∫ x, quadraticDensity S ε x) = quadraticNormalization S ε := by
    obtain ⟨hi, hv⟩ := integral_quadratic_density S hS hε
    exact ⟨hi, quadraticNormalization_pos S hS hε, hv⟩
  refine ⟨hnormal, (quadraticNormalization S 1)⁻¹,
    inv_pos.mpr (hnormal 1 zero_lt_one).2.1, ?_⟩
  intro ε hε
  obtain ⟨hi, _, hv⟩ := hnormal ε hε
  have hc : Continuous (quadraticDensity S ε) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  have hunit (x : EuclideanSpace ℝ (Fin d)) : quadraticDensity S ε x ≤ 1 := by
    rw [quadraticDensity, Real.exp_le_one_iff]
    have hp : 0 ≤ quadraticPhase S x := by
      rw [quadraticPhase_eq_sqrt_norm S hS x]
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hε.le
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      (quadraticDensity S ε x / quadraticNormalization S ε) ^ 2 ≤
        quadraticDensity S ε x / quadraticNormalization S ε ^ 2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hp : 0 ≤ quadraticDensity S ε x := (Real.exp_pos _).le
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hunit x) hp
  have hdom := hi.div_const (quadraticNormalization S ε ^ 2)
  have hi2 : Integrable
      (fun x => (quadraticDensity S ε x / quadraticNormalization S ε) ^ 2) := by
    apply hdom.mono' ((hc.div_const _).pow 2).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hi2, ?_⟩
  have hscale : quadraticNormalization S ε =
      quadraticNormalization S 1 * ε ^ ((d : ℝ) / 2) := by
    unfold quadraticNormalization
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hε.le]
    simp only [mul_one]
    ring
  calc
    (∫ x, (quadraticDensity S ε x / quadraticNormalization S ε) ^ 2) ≤
        ∫ x, quadraticDensity S ε x / quadraticNormalization S ε ^ 2 :=
      integral_mono hi2 hdom hpoint
    _ = (quadraticNormalization S ε)⁻¹ := by
      rw [integral_div, hv]
      field_simp
    _ = (quadraticNormalization S 1)⁻¹ * ε ^ (-(d : ℝ) / 2) := by
      rw [hscale, mul_inv, neg_div, Real.rpow_neg hε.le]

end EyringKramer

end
