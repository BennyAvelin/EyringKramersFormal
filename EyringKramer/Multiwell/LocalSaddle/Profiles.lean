/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Correctors.Algebra.Profile
import EyringKramer.Correctors.Algebra.Frame
import EyringKramer.Correctors.Algebra.Generator
import EyringKramer.Multiwell.LocalSaddle.JetIdentities
import EyringKramer.Lib.LinearAlgebra.Spectral
import EyringKramer.Setting.HessianTests
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Cdf

/-! # Identification of the increasing quadratic saddle profile -/

public section

open MeasureTheory Set Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

open ProbabilityTheory in
private theorem gaussian_profile_reuse {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    increasingProfile lam s = 1 - leadingProfile lam s ∧
      HasDerivAt (increasingProfile lam) (profileDerivative lam s) s := by
  let v : NNReal := ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩
  have hv : v ≠ 0 := by
    intro h
    have hv0 : lam⁻¹ = 0 := congrArg (fun x : NNReal => (x : ℝ)) h
    exact (inv_ne_zero hlam.ne') hv0
  have hval : (v : ℝ) = lam⁻¹ := rfl
  have hnorm : (2 * Real.pi * lam⁻¹)⁻¹ = lam / (2 * Real.pi) := by
    field_simp [hlam.ne', Real.pi_ne_zero]
  have hpdf : profileDerivative lam = gaussianPDFReal 0 v := by
    funext t
    rw [profileDerivative, gaussianPDFReal, hval, ← Real.sqrt_inv, hnorm, sub_zero]
    congr 2
    field_simp [hlam.ne']
  have hlow : increasingProfile lam = cdf (gaussianReal 0 v) := by
    funext t
    rw [cdf_eq_real, TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral 0 hv,
      integral_Iic_eq_integral_Iio, ← hpdf]
    simp only [increasingProfile, profileDerivative, MeasureTheory.integral_const_mul]
  have hup : leadingProfile lam s = (gaussianReal 0 v).real (Ioi s) := by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral 0 hv, ← hpdf]
    have he (t : ℝ) : -lam * t ^ 2 / 2 = -(lam * t ^ 2 / 2) := by ring
    simp only [leadingProfile, profileDerivative, MeasureTheory.integral_const_mul, he]
  constructor
  · rw [congrFun hlow s, hup, Measure.measureReal_Ioi_eq_one_sub_cdf]
    ring
  · rw [hlow, hpdf]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv s

private theorem profileDerivative_eq_neg (lam s : ℝ) :
    profileDerivative lam s = -leadingProfileDeriv lam s := by
  simp only [profileDerivative, leadingProfileDeriv, neg_neg, neg_mul, neg_div]

-- The spectral calculation follows the index-one projection argument in
-- `EyringKramer/Setting/SaddleSpectrum.lean`, at the supplied common-height saddle.
private theorem hessian_axis_eigenpair {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (F : SaddleFrame z) :
    hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis =
      (-z.lam) • WithLp.ofLp z.axis := by
  classical
  let H := hessianMatrix U.U U.smooth z.val
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth z.val
  obtain ⟨O, ν, hOtO, _, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  have hcard := L.index_one z.val z.property.1 z.property.2
  rw [hroots, Multiset.filter_map, Multiset.card_map] at hcard
  change (Multiset.filter (fun i => ν i < 0) Finset.univ.val).card = 1 at hcard
  obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp hcard
  have hindicator : (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) ∘ ν =
      Pi.single j 1 := by
    funext i
    have hi : ν i < 0 ↔ i = j := by
      have h := Multiset.mem_filter (a := i) (p := fun i => ν i < 0)
        (s := (Finset.univ : Finset (Fin d)).val)
      rw [hj, Multiset.mem_singleton] at h
      simpa only [Finset.mem_val, Finset.mem_univ, true_and] using h.symm
    simp only [Function.comp_apply, hi, Pi.single_apply]
  have hP : z.proj = O * diagonal (Pi.single j 1) * Oᵀ := by
    change cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H = _
    rw [hcfc, hindicator]
  have hHP : H * z.proj = (ν j) • z.proj := by
    have hHO : H * O = O * diagonal ν := by
      rw [hdiag, Matrix.mul_assoc, hOtO, Matrix.mul_one]
    rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHO,
      Matrix.mul_assoc O, diagonal_mul_diagonal]
    have hd : (fun i => ν i * (Pi.single j 1 : Fin d → ℝ) i) =
        (ν j) • (Pi.single j 1 : Fin d → ℝ) := by
      ext i
      by_cases hi : i = j
      · subst i
        simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
      · simp only [Pi.single_eq_of_ne hi, Pi.smul_apply, smul_eq_mul, mul_zero]
    rw [hd, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  let e := WithLp.ofLp z.axis
  have heig : H *ᵥ e = (ν j) • e := by
    dsimp only [e]
    unfold HeightSaddle.axis
    simp only [WithLp.ofLp_smul, mulVec_smul,
      Matrix.mulVec_mulVec, hHP, smul_mulVec, smul_smul]
    rw [mul_comm]
  have hee : e ⬝ᵥ e = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, F.norm_axis,
      one_pow] using (real_inner_self_eq_norm_sq z.axis)
  have hlam : -z.lam = ν j := by
    change -(-(e ⬝ᵥ H *ᵥ e)) = _
    rw [neg_neg, heig, dotProduct_smul, smul_eq_mul, hee, mul_one]
  exact hlam ▸ heig

/-- The quadratic Taylor term and the increasing Gaussian profile use the canonical saddle data. -/
theorem scaled_profile_identification {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) :
    (∀ ξ : EuclideanSpace ℝ (Fin d), quadraticTerm U.U z.val ξ =
      -(saddleQuadratics z (z.val + ξ)).1 + (saddleQuadratics z (z.val + ξ)).2) ∧
    (∀ s : ℝ, increasingProfile z.lam s = 1 - leadingProfile z.lam s) ∧
    (∀ s : ℝ, HasDerivAt (increasingProfile z.lam) (profileDerivative z.lam s) s) ∧
    (∀ s : ℝ, profileDerivative z.lam s = -leadingProfileDeriv z.lam s) := by
  refine ⟨?_, fun s => (gaussian_profile_reuse F.lam_pos s).1,
    fun s => (gaussian_profile_reuse F.lam_pos s).2, profileDerivative_eq_neg z.lam⟩
  intro ξ
  classical
  let H := hessianMatrix U.U U.smooth z.val
  let e := WithLp.ofLp z.axis
  let x := WithLp.ofLp ξ
  let s : ℝ := ⟪ξ, z.axis⟫
  have heig : H *ᵥ e = (-z.lam) • e := hessian_axis_eigenpair F
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth z.val
  have hs : x ⬝ᵥ e = s := by
    simp only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x, e]
    exact dotProduct_comm _ _
  have hee : e ⬝ᵥ e = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, F.norm_axis,
      one_pow] using (real_inner_self_eq_norm_sq z.axis)
  have hye : e ⬝ᵥ (x - s • e) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm e x, hs,
      hee, mul_one, sub_self]
  have hxe : x ⬝ᵥ H *ᵥ e = -z.lam * s := by
    rw [heig, dotProduct_smul, smul_eq_mul, hs]
  have hex : e ⬝ᵥ H *ᵥ x = -z.lam * s := by
    simpa only [star_trivial, hxe] using hH.star_dotProduct_mulVec_comm e x
  have heHe : e ⬝ᵥ H *ᵥ e = -z.lam := by
    rw [heig, dotProduct_smul, smul_eq_mul, hee, mul_one]
  have hSy : z.precision *ᵥ (x - s • e) = H *ᵥ (x - s • e) := by
    change (H + (2 * z.lam) • vecMulVec e e) *ᵥ (x - s • e) = _
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, hye,
      IsCentralScalar.op_smul_eq_smul, zero_smul, smul_zero, add_zero]
  have hjet : eval x (jet U.U U.smooth z.val 2) = quadraticTerm U.U z.val ξ := by
    simpa only [quadraticTerm, Nat.factorial_two, Nat.cast_ofNat] using
      jet_evaluation U.U U.smooth z.val 2 le_rfl ξ
  rw [← hjet]
  -- Evaluate the quadratic polynomial in Hessian coordinates, as in
  -- `Setting/JetHessian.lean`, without its private two-well interface.
  have hjetH : eval x (jet U.U U.smooth z.val 2) = (x ⬝ᵥ H *ᵥ x) / 2 := by
    simp only [jet, eval_sum, eval_mul, eval_C, eval_X,
      iteratedFDeriv_two_apply, Fin.prod_univ_two]
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin d)).symm]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.sum_prod_type]
    norm_num only [Nat.factorial_two, Nat.cast_ofNat]
    simp only [H, hessianMatrix, Matrix.of_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (fderiv ℝ (fderiv ℝ U.U) z.val (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) / 2) * (x i * x j) = _
    ring
  rw [hjetH]
  simp only [saddleQuadratics, add_sub_cancel_left, WithLp.ofLp_sub, WithLp.ofLp_smul]
  change (x ⬝ᵥ H *ᵥ x) / 2 =
    -(z.lam * s ^ 2 / 2) +
      ((x - s • e) ⬝ᵥ z.precision *ᵥ (x - s • e)) / 2
  rw [hSy]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hxe, hex, heHe]
  ring

-- The statement retains `hp`; differentiation applies to any polynomial sequence.
set_option linter.unusedVariables false in
/-- The increasing profile gradient is the Gaussian density times the corrector field. -/
theorem profile_gradient {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}
    (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) :
    (∀ k : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin d), HasGradientAt (profile F.data p k)
      (profileDerivative z.lam ⟪ξ, z.axis⟫ • WithLp.toLp 2
        (fun i => eval (WithLp.ofLp ξ) (correctorField F.data p k i))) ξ) ∧
    (∀ i, correctorField F.data p 0 i = C (z.axis i)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i, correctorField F.data p k i =
      pderiv i (p k) - C z.lam * (∑ j, C (z.axis j) * MvPolynomial.X j) * p k * C (z.axis i)) ∧
    (∀ ε : Ioc (0 : ℝ) 1,
      energyScale d L.H ε = (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) := by
  refine ⟨?_, ?_, ?_, fun _ => rfl⟩
  · intro k ξ
    by_cases hk : k = 0
    · subst k
      have haxis : WithLp.toLp 2 (fun i => eval (WithLp.ofLp ξ) (correctorField F.data p 0 i)) =
          z.axis := by
        ext i
        simp only [correctorField, ite_true, eval_C, SaddleFrame.data]
      have hfun : profile F.data p 0 = fun x => increasingProfile z.lam ⟪z.axis, x⟫ := by
        funext x
        rw [profile_zero]
        exact congrArg (increasingProfile z.lam) (real_inner_comm z.axis x)
      rw [haxis, hfun, real_inner_comm z.axis ξ]
      exact ((scaled_profile_identification F).2.2.1 ⟪z.axis, ξ⟫).comp_hasGradientAt
        (TauCeti.hasGradientAt_inner_const_left z.axis ξ)
    · -- Adapt the product-rule calculation in `Correctors/Algebra/GradientFields.lean`.
      have hsign : -leadingProfileDeriv z.lam = profileDerivative z.lam :=
        funext fun s => (profileDerivative_eq_neg z.lam s).symm
      have hf : HasDerivAt (profileDerivative z.lam)
          (-z.lam * ⟪z.axis, ξ⟫ * profileDerivative z.lam ⟪z.axis, ξ⟫)
          ⟪z.axis, ξ⟫ := by
        rw [← hsign]
        simpa only [Pi.neg_apply, mul_neg] using
          (hasDerivAt_leadingProfileDeriv z.lam ⟪z.axis, ξ⟫).neg
      have hpoly : DifferentiableAt ℝ
          (fun x : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp x) (p k)) ξ :=
        (MvPolynomial.contDiff_eval_euclidean_algebraMap
          (𝕜 := ℝ) (k := 1) (p k)).differentiable one_ne_zero ξ
      have hprod : HasFDerivAt
          (fun x => profileDerivative z.lam ⟪z.axis, x⟫ * eval (WithLp.ofLp x) (p k)) _ ξ :=
        (hf.comp_hasFDerivAt ξ (innerSL ℝ z.axis).hasFDerivAt).mul hpoly.hasFDerivAt
      have hfun : profile F.data p k =
          fun x => profileDerivative z.lam ⟪z.axis, x⟫ * eval (WithLp.ofLp x) (p k) := by
        funext x
        simp only [profile, ite_eq_right hk, SaddleFrame.data, real_inner_comm z.axis x]
      rw [hfun, real_inner_comm z.axis ξ]
      convert hprod.differentiableAt.hasGradientAt using 1
      ext i
      rw [TauCeti.gradient_apply_eq_fderiv_apply_single, hprod.fderiv]
      simp only [PiLp.smul_apply, smul_eq_mul, eval_sub, eval_mul, eval_C,
        eval_sum_C_mul_X, add_apply, smul_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
        one_mul, MvPolynomial.fderiv_eval_euclidean_single, Function.comp_apply,
        correctorField, ite_eq_right hk, SaddleFrame.data]
      ring
  · intro i
    simp only [correctorField, ite_true, SaddleFrame.data]
  · intro k hk i
    simp only [correctorField, ite_eq_right (Nat.ne_zero_of_lt hk), SaddleFrame.data]

end EyringKramer.Multiwell.LocalSaddle
