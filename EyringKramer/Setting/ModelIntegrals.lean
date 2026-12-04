/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.FrameCoordinates
public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Geometry.FlatMeasure

/-!
# Saddle model integrals in an orthogonal frame

An orthogonal saddle frame identifies the canonical transverse hyperplane and its
surface measure with Euclidean coordinates. In these coordinates the model masses
are Gaussian integrals, and the transverse mass has a determinant formula.
-/

public section

open MeasureTheory Set Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- In every saddle frame, `frameTransverse` is an isometry onto the hyperplane orthogonal
to `saddleAxis V` and sends Euclidean volume to its surface measure. The saddle Hessian
pulls back to `frameTransverseHessian V O`. For each `ε ∈ (0, 1]`, `saddleI` and `saddleZ`
are the longitudinal and transverse Gaussian integrals, and `saddleK` is their transverse
to longitudinal ratio multiplied by `ε exp(-V.U V.z / ε)`. -/
theorem saddle_model_integrals {d : ℕ} (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ς : ℝ) (hO : IsSaddleFrame V O ς) :
    Isometry (frameTransverse O) ∧
      Set.range (frameTransverse O) =
        ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∧
      Measure.map (frameTransverse O) volume =
        (μHE[d - 1]).restrict ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ y : EuclideanSpace ℝ (Fin (d - 1)),
        WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ WithLp.ofLp y =
          WithLp.ofLp (frameTransverse O y) ⬝ᵥ
            hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (frameTransverse O y)) ∧
      ∀ ε : Ioc (0 : ℝ) 1,
        saddleI V ε = (∫ s : ℝ, Real.exp (-saddleLongQuad V s / ε)) ∧
        saddleZ V ε = (∫ y : EuclideanSpace ℝ (Fin (d - 1)),
          Real.exp (-(1 / 2 * (WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ
            WithLp.ofLp y)) / ε)) ∧
        saddleK V ε = ε * Real.exp (-V.U V.z / ε) * (∫ y : EuclideanSpace ℝ (Fin (d - 1)),
          Real.exp (-(1 / 2 * (WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ
            WithLp.ofLp y)) / ε)) / (∫ s : ℝ, Real.exp (-saddleLongQuad V s / ε)) := by
  let e (j : Fin (d - 1)) := EuclideanSpace.single (transverseIdx j) (1 : ℝ)
  have he : Orthonormal ℝ e :=
    EuclideanSpace.orthonormal_single.comp _ transverseIdx_injective
  let L : EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := transverseInsert
      map_add' := fun x y => by
        simp only [transverseInsert, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp only [RingHom.id_apply, transverseInsert, PiLp.smul_apply, smul_eq_mul,
          Finset.smul_sum, smul_smul] }
  let ι := O.toLinearIsometry.comp (L.isometryOfInner fun x y => by
    change ⟪∑ j, x j • e j, ∑ j, y j • e j⟫ = ⟪x, y⟫
    rw [he.inner_sum, PiLp.inner_apply]
    simp only [RCLike.inner_apply'])
  have hι : (ι : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)) =
      frameTransverse O := rfl
  have hIso : Isometry (frameTransverse O) := hι ▸ ι.isometry
  have hdim : Module.finrank ℝ (ℝ ∙ saddleAxis V)ᗮ = d - 1 := by
    have hn := (saddle_precision_posDef V).1.2.1
    have hne : saddleAxis V ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin]
    have := V.isEKPotential.two_le_dim
    omega
  have hrange : Set.range (frameTransverse O) =
      ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← hι]
    change SetLike.coe (LinearMap.range ι.toLinearMap) = _
    apply congrArg SetLike.coe
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (inner_saddleAxis_frameTransverse V hO y)
    · rw [LinearMap.finrank_range_of_inj ι.injective, finrank_euclideanSpace_fin, hdim]
  have hmap : Measure.map (frameTransverse O) volume =
      (μHE[d - 1]).restrict ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← hrange, ← hι, ← LinearIsometry.coe_toAffineIsometry]
    exact (hausdorffMeasure_affine_isometry_image
      ι.toAffineIsometry univ MeasurableSet.univ).2.symm
  have hquad := frameTransverseHessian_dotProduct_mulVec V O
  refine ⟨hIso, hrange, hmap, hquad, fun ε => ⟨saddleI_eq V ε, ?_⟩⟩
  have hZ : saddleZ V ε = (∫ y : EuclideanSpace ℝ (Fin (d - 1)),
      Real.exp (-(1 / 2 * (WithLp.ofLp y ⬝ᵥ frameTransverseHessian V O *ᵥ
        WithLp.ofLp y)) / ε)) := by
    rw [saddleZ_eq, ← hmap, hIso.isClosedEmbedding.integral_map]
    simp only [saddleTransQuad, hquad, frameTransverse]
  refine ⟨hZ, ?_⟩
  rw [saddleK, hZ, saddleI_eq]

/-- In any saddle frame `O` and for `ε ∈ (0, 1]`, the transverse mass `saddleZ V ε`
equals the Gaussian normalization `quadraticNormalization (frameTransverseHessian V O) ε`. -/
theorem saddleZ_eq_quadraticNormalization {d : ℕ} (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ς : ℝ) (hO : IsSaddleFrame V O ς) (ε : Ioc (0 : ℝ) 1) :
    saddleZ V ε = quadraticNormalization (frameTransverseHessian V O) ε := by
  obtain ⟨_, _, _, _, hframes⟩ := (saddle_taylor V).2.2
  have hQ := (hframes O ς hO).1
  rw [((saddle_model_integrals V O ς hO).2.2.2.2 ε).2.1]
  have h := ((quadratic_gaussian_integral_and_l2_bound _ hQ).1 ε ε.property.1).2.2
  simpa only [quadraticDensity, quadraticPhase_eq_dotProduct, one_div_mul_eq_div] using h

end EyringKramer

end
