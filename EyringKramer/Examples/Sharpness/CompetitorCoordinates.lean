/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.SaddleJets
public import EyringKramer.Capacity.Trial
import EyringKramer.Setting.ModelIntegrals
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-! # Physical and intrinsic coordinates for the variational competitors

The canonical saddle coordinates are the physical coordinates of the planar model.
The longitudinal and transverse Gaussian factors are `√(2πε/a)` and `√(2πε/b)`.
-/

public noncomputable section

open Set Matrix MeasureTheory
open scoped RealInnerProductSpace

namespace EyringKramer.Sharpness.Competitor

/-- The longitudinal saddle coordinate `saddleS M.V x` equals `x 0`. -/
theorem saddleS_eq_apply_zero (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleS M.V x = x 0 :=
  (model_saddle_coordinates M x).1

/-- The transverse saddle projection `saddleY M.V x` equals `point 0 (x 1)`. -/
theorem saddleY_eq_point (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleY M.V x = point 0 (x 1) :=
  (model_saddle_coordinates M x).2

/-- A transverse vector has zero first physical coordinate. -/
theorem transverse_zero (M : Model) (y : (ℝ ∙ saddleAxis M.V)ᗮ) :
    (y : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  have haxis := (saddle_data M).2.1
  simp only [haxis, EuclideanSpace.inner_single_left] at h
  simpa only [map_one, one_mul] using h

/-- The ambient transverse quadratic form in physical coordinates. -/
theorem transverse_quad (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleTransQuad M.V x = (-M.profile.a * (x 0) ^ 2 + M.b * (x 1) ^ 2) / 2 := by
  rw [saddleTransQuad]
  exact model_saddle_hessian_quadratic M x

/-- For `0 < ε ≤ 1`, the factors `saddleI` and `saddleZ` are
`√(2πε/a)` and `√(2πε/b)`, respectively. -/
theorem gaussian_normalizations (M : Model) (ε : Ioc (0 : ℝ) 1) :
    saddleI M.V ε = Real.sqrt (2 * Real.pi * ε / M.profile.a) ∧
      saddleZ M.V ε = Real.sqrt (2 * Real.pi * ε / M.b) := by
  have hI : saddleI M.V ε = Real.sqrt (2 * Real.pi * ε / M.profile.a) := by
    rw [saddleI, (saddle_data M).1]
    have hphase (s : ℝ) : -(M.profile.a / 2 * s ^ 2) / (ε : ℝ) =
        -(M.profile.a / (2 * (ε : ℝ))) * s ^ 2 := by ring
    simp only [hphase]
    rw [integral_gaussian]
    congr 1
    field_simp
  let O := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  have hO : IsSaddleFrame M.V O 1 := by
    refine ⟨Or.inl rfl, ?_⟩
    simp only [O, one_smul, (saddle_data M).2.1]
    rfl
  have hQ : frameTransverseHessian M.V O = diagonal (fun _ : Fin 1 => M.b) := by
    ext i j
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i
    subst j
    simp [frameTransverseHessian, O, transverseIdx, hessianMatrix_saddle,
      dotProduct]
  have hZ := ((saddle_model_integrals M.V O 1 hO).2.2.2.2 ε).2.1
  rw [hQ] at hZ
  have hphase (y : EuclideanSpace ℝ (Fin 1)) :
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ diagonal (fun _ : Fin 1 => M.b) *ᵥ y.ofLp) =
        M.b / 2 * (y 0) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_one, mulVec_diagonal]
    ring
  simp only [hphase] at hZ
  have htransport :
      MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0) volume volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  have hemb := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.measurableEmbedding
  have hvalue : (∫ y : EuclideanSpace ℝ (Fin 1),
      Real.exp (-(M.b / 2 * (y 0) ^ 2) / ε)) =
      ∫ s : ℝ, Real.exp (-(M.b / 2 * s ^ 2) / ε) :=
    htransport.integral_comp hemb (fun s : ℝ => Real.exp (-(M.b / 2 * s ^ 2) / ε))
  rw [hvalue] at hZ
  have hphase' (s : ℝ) : -(M.b / 2 * s ^ 2) / (ε : ℝ) =
      -(M.b / (2 * (ε : ℝ))) * s ^ 2 := by ring
  simp only [hphase'] at hZ
  rw [integral_gaussian] at hZ
  refine ⟨hI, hZ.trans ?_⟩
  congr 1
  field_simp

/-- Vertical physical coordinates give an isometry onto the transverse hyperplane. -/
@[expose] def transverseEquiv (M : Model) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ saddleAxis M.V)ᗮ where
  toFun s := ⟨point 0 s, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [(saddle_data M).2.1, EuclideanSpace.inner_single_left]
    simp [point]⟩
  invFun y := (y : EuclideanSpace ℝ (Fin 2)) 1
  left_inv s := rfl
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact (transverse_zero M y).symm
    · rfl
  map_add' s t := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [point]
  map_smul' a s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [point]
  norm_map' s := by
    change ‖point 0 s‖ = ‖s‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [point, Real.norm_eq_abs]

/-- The oriented saddle chart has longitudinal coordinate `q.1 * ς` and transverse
coordinate given by the second physical component of `q.2`. -/
theorem chart_point (M : Model) (ς : ℝ) (q : ℝ × (ℝ ∙ saddleAxis M.V)ᗮ) :
    saddleChart M.V ς q = point (q.1 * ς) ((q.2 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [saddleChart, model_z_eq_zero, zero_add]
  ext i
  fin_cases i <;> simp [point, transverse_zero, (saddle_data M).2.1]

/-- The lifted transverse cutoff pulls back along the saddle chart to `χ q.2`. -/
theorem chart_cutoff (M : Model) (ς : ℝ) (χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ)
    (q : ℝ × (ℝ ∙ saddleAxis M.V)ᗮ) :
    liftedCutoff M.V χ (saddleChart M.V ς q) = χ q.2 := by
  simp only [liftedCutoff, saddleChart, add_assoc, add_sub_cancel_left, map_add,
    map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    smul_zero, zero_add]

/-- On the transverse subspace, the quadratic form is `b / 2` times the square
of the second physical coordinate. -/
theorem transverse_quad_subtype (M : Model) (y : (ℝ ∙ saddleAxis M.V)ᗮ) :
    saddleTransQuad M.V y = M.b / 2 * (y : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 := by
  rw [transverse_quad, transverse_zero]
  ring

/-- The longitudinal and transverse saddle forms are the weighted squares
of the first and second physical coordinates, respectively. -/
theorem saddle_quadratics (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleLongQuad M.V (saddleS M.V x) = M.profile.a / 2 * (x 0) ^ 2 ∧
      saddleTransQuad M.V (saddleY M.V x) = M.b / 2 * (x 1) ^ 2 := by
  rw [saddleLongQuad, saddleS_eq_apply_zero, (saddle_data M).1, saddleY_eq_point, transverse_quad]
  simp only [point, PiLp.toLp_apply, cons_val_zero, cons_val_one]
  exact ⟨trivial, by ring⟩

/-- Both Gaussian factors in the saddle normalization are positive. -/
theorem factors_pos (M : Model) (ε : Set.Ioc (0 : ℝ) 1) :
    0 < saddleI M.V ε ∧ 0 < saddleZ M.V ε := by
  rw [(gaussian_normalizations M ε).1, (gaussian_normalizations M ε).2]
  have hε := ε.property.1
  exact ⟨Real.sqrt_pos.mpr (div_pos (by positivity) M.profile.a_pos),
    Real.sqrt_pos.mpr (div_pos (by positivity) M.b_pos)⟩

/-- The saddle capacity normalization `saddleK M.V ε` is positive for `0 < ε ≤ 1`. -/
theorem saddleK_pos (M : Model) (ε : Set.Ioc (0 : ℝ) 1) : 0 < saddleK M.V ε := by
  obtain ⟨hI, hZ⟩ := factors_pos M ε
  exact div_pos (mul_pos (mul_pos ε.property.1 (Real.exp_pos _)) hZ) hI

end EyringKramer.Sharpness.Competitor

end
