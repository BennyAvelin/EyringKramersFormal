/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Correctors.Algebra.Frame
import EyringKramer.Correctors.Algebra.Generator
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Setting.HessianTests
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Multiwell.LocalSaddle.ProfileCalculus
import EyringKramer.Multiwell.LocalSaddle.WeightJets
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-! # Cancellation of the local saddle generator and divergence of the currents

The Gaussian conjugation is the generic calculation in `Correctors/Algebra/Generator.lean`.
The coefficient cancellation below adapts `Correctors/Algebra/GeneratorCancellation.lean`
to a common-height saddle and the increasing profile convention.
The divergence proof adapts the coefficient and product calculations from
`Correctors/Analysis/Current.lean`.
-/

public noncomputable section

open Matrix MvPolynomial InnerProductSpace
open scoped ContDiff Laplacian RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

private theorem generator_quadratic_gradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a ξ : EuclideanSpace ℝ (Fin d)) :
    gradient (quadraticTerm u a) ξ =
      WithLp.toLp 2 (hessianMatrix u hu a *ᵥ WithLp.ofLp ξ) := by
  let A := (hessianMatrix u hu a).toEuclideanLin.toContinuousLinearMap
  have hA : A.toLinearMap.IsSymmetric := by
    simpa only [A, LinearMap.coe_toContinuousLinearMap] using
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hessianMatrix u hu a)
  have hfun : quadraticTerm u a = fun x => A.reApplyInnerSelf x * (2 : ℝ)⁻¹ := by
    funext x
    rw [quadraticTerm, iteratedFDeriv_two_apply, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix
      u hu a, div_eq_mul_inv, ContinuousLinearMap.reApplyInnerSelf_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [hfun]
  change gradient _ ξ = A ξ
  suffices h : HasGradientAt (fun x => A.reApplyInnerSelf x * (2 : ℝ)⁻¹) (A ξ) ξ
    from h.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt _ (innerSL ℝ (A ξ)) ξ
  have hd := (hA.hasStrictFDerivAt_reApplyInnerSelf ξ).hasFDerivAt.mul_const (2 : ℝ)⁻¹
  refine hd.congr_fderiv ?_
  ext x
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- The quadratic generator annihilates the leading profile, conjugates the Gaussian
polynomial profiles to the OU operator, and cancels every coefficient of a corrector sequence. -/
theorem profile_generator_cancellation {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    (∀ ξ : EuclideanSpace ℝ (Fin d), Δ (profile F.data p 0) ξ -
      ⟪gradient (quadraticTerm U.U z.val) ξ, gradient (profile F.data p 0) ξ⟫ = 0) ∧
    (∀ (q : MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      Δ (fun y => profileDerivative z.lam ⟪y, z.axis⟫ * eval (WithLp.ofLp y) q) ξ -
        ⟪gradient (quadraticTerm U.U z.val) ξ,
          gradient (fun y => profileDerivative z.lam ⟪y, z.axis⟫ *
            eval (WithLp.ofLp y) q) ξ⟫ =
        -profileDerivative z.lam ⟪ξ, z.axis⟫ *
          eval (WithLp.ofLp ξ) (ouOperator z.lam z.precision q)) ∧
    ∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)), Δ (profile F.data p m) ξ -
      ⟪gradient (quadraticTerm U.U z.val) ξ, gradient (profile F.data p m) ξ⟫ -
      ∑ l ∈ Finset.Icc 1 m,
        ⟪gradient (fun y => eval (WithLp.ofLp y) (F.data.P (l + 2))) ξ,
          gradient (profile F.data p (m - l)) ξ⟫ = 0 := by
  classical
  let D := F.data
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => profileDerivative z.lam ⟪z.axis, x⟫
  have hH : modelHessian D = hessianMatrix U.U U.smooth z.val := by
    simp only [modelHessian, D, SaddleFrame.data, HeightSaddle.precision,
      add_sub_cancel_right]
  have hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e :=
    (Geometry.height_saddle_precision_posDef z).2.1
  have hquad (x : EuclideanSpace ℝ (Fin d)) :
      gradient (quadraticTerm U.U z.val) x =
        WithLp.toLp 2 (modelHessian D *ᵥ WithLp.ofLp x) := by
    rw [hH]
    exact generator_quadratic_gradient U.U U.smooth z.val x
  have hg (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      gradient (profile D p j) x = f x • evalVec (correctorField D p j) x := by
    simpa only [f, evalVec, D, real_inner_comm z.axis x] using
      ((profile_gradient F p hp).1 j x).gradient
  have hzero (ξ : EuclideanSpace ℝ (Fin d)) :
      Δ (profile D p 0) ξ -
        ⟪gradient (quadraticTerm U.U z.val) ξ, gradient (profile D p 0) ξ⟫ = 0 := by
    let q := profile D p 0
    have hg₀ (x : EuclideanSpace ℝ (Fin d)) : gradient q x = f x • z.axis := by
      rw [hg]
      congr 1
      ext i
      simp only [correctorField, evalVec, ite_true, PiLp.toLp_apply, eval_C,
        D, SaddleFrame.data]
    have hprofile : q = increasingProfile z.lam ∘ innerSL ℝ z.axis := by
      funext x
      change profile D p 0 x = _
      rw [profile_zero]
      simp only [Function.comp_apply, innerSL_apply_apply, D, SaddleFrame.data,
        real_inner_comm x z.axis]
    have hderiv : deriv (increasingProfile z.lam) = profileDerivative z.lam :=
      funext fun s => ((scaled_profile_identification F).2.2.1 s).deriv
    have hs : profileDerivative z.lam = -leadingProfileDeriv z.lam :=
      funext (scaled_profile_identification F).2.2.2
    have hd : HasDerivAt (profileDerivative z.lam)
        (-z.lam * ⟪z.axis, ξ⟫ * f ξ) ⟪z.axis, ξ⟫ := by
      rw [hs]
      simpa only [f, hs, Pi.neg_apply, mul_neg] using
        (hasDerivAt_leadingProfileDeriv z.lam ⟪z.axis, ξ⟫).neg
    have hsmooth : ContDiff ℝ 2 (increasingProfile z.lam) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hderiv]
      refine ⟨fun s => ((scaled_profile_identification F).2.2.1 s).differentiableAt, ?_, ?_⟩
      · simp
      · unfold profileDerivative
        fun_prop
    have hgrad : gradient (innerSL ℝ z.axis) ξ = z.axis :=
      (TauCeti.hasGradientAt_inner_const_left z.axis ξ).gradient
    have hlap : Δ q ξ = -z.lam * ⟪z.axis, ξ⟫ * f ξ := by
      rw [hprofile, hsmooth.contDiffAt.laplacian_comp
        (innerSL ℝ z.axis).contDiff.contDiffAt, hderiv, hgrad, F.norm_axis,
        ContinuousLinearMap.laplacian, Pi.zero_apply, innerSL_apply_apply, hd.deriv,
        one_pow, mul_one, mul_zero, add_zero]
    have hdrift : ⟪WithLp.toLp 2 (modelHessian D *ᵥ WithLp.ofLp ξ), z.axis⟫ =
        -z.lam * ⟪z.axis, ξ⟫ := by
      rw [hH]
      have heig := (Geometry.height_saddle_canonical_axis z).2.2.1
      have h := (isHermitian_hessianMatrix U.U U.smooth z.val).star_dotProduct_mulVec_comm
        (WithLp.ofLp z.axis) (WithLp.ofLp ξ)
      simp only [star_trivial] at h
      change ∑ i, z.axis i * (hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp ξ) i = _
      simp only [dotProduct, heig, Pi.smul_apply] at h
      rw [h, PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
    change Δ q ξ - ⟪gradient (quadraticTerm U.U z.val) ξ, gradient q ξ⟫ = 0
    rw [hlap, hg₀, hquad, inner_smul_right, hdrift]
    ring
  have hconj (q : MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
      Δ (fun y => profileDerivative z.lam ⟪y, z.axis⟫ * eval (WithLp.ofLp y) q) ξ -
        ⟪gradient (quadraticTerm U.U z.val) ξ,
          gradient (fun y => profileDerivative z.lam ⟪y, z.axis⟫ *
            eval (WithLp.ofLp y) q) ξ⟫ =
        -profileDerivative z.lam ⟪ξ, z.axis⟫ *
          eval (WithLp.ofLp ξ) (ouOperator z.lam z.precision q) := by
    let g := fun y : EuclideanSpace ℝ (Fin d) =>
      leadingProfileDeriv D.lam ⟪D.e, y⟫ * eval (WithLp.ofLp y) q
    have hfun : (fun y => profileDerivative z.lam ⟪y, z.axis⟫ *
        eval (WithLp.ofLp y) q) = -g := by
      funext y
      simp only [g, D, SaddleFrame.data, (scaled_profile_identification F).2.2.2,
        Pi.neg_apply, neg_mul, real_inner_comm z.axis y]
    rw [hfun, laplacian_neg, Pi.neg_apply, TauCeti.gradient_neg, hquad, inner_neg_right]
    have hc := quadGenerator_leadingProfileDeriv_mul D hSe q ξ
    rw [quadGenerator] at hc
    change -Δ g ξ - -⟪_, gradient g ξ⟫ = _
    rw [sub_neg_eq_add]
    have heq : -Δ g ξ + ⟪WithLp.toLp 2 (modelHessian D *ᵥ WithLp.ofLp ξ),
        gradient g ξ⟫ = -(quadGenerator (modelHessian D) g ξ) := by
      rw [quadGenerator]
      ring
    rw [heq]
    change -(Δ g ξ - ⟪_, gradient g ξ⟫) = _
    rw [hc]
    simp only [D, SaddleFrame.data, (scaled_profile_identification F).2.2.2,
      real_inner_comm z.axis ξ]
    ring
  refine ⟨hzero, hconj, ?_⟩
  intro m ξ
  by_cases hm : m = 0
  · subst m
    simpa only [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
      sub_zero] using hzero ξ
  · have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hrec : -ouOperator D.lam D.S (p m) =
        ∑ j ∈ Finset.Icc 1 m, ∑ i, pderiv i (D.P (j + 2)) *
          correctorField D p (m - j) i := by
      have hpD : IsCorrectorSeq D p := hp
      rw [hpD m hm', neg_sub, sub_neg_eq_add, add_comm, Finset.Icc_eq_cons_Ico hm',
        Finset.sum_cons, Nat.sub_self]
      congr 1
      · simp only [correctorField, ite_true]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : m - j ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_Ico.mp hj).2
        simp only [correctorField, ite_eq_right hne, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    have hprof : profile D p m = fun y =>
        profileDerivative z.lam ⟪y, z.axis⟫ * eval (WithLp.ofLp y) (p m) := by
      funext y
      exact ite_eq_right hm
    rw [hprof, hconj]
    apply sub_eq_zero.mpr
    rw [neg_mul, ← mul_neg]
    simp only [real_inner_comm z.axis ξ]
    change f ξ * -eval (WithLp.ofLp ξ) (ouOperator D.lam D.S (p m)) = _
    rw [← map_neg, hrec, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, inner_smul_right]
    congr 1
    simp only [map_sum, map_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      evalVec, TauCeti.gradient_apply_eq_fderiv_apply_single,
      MvPolynomial.fderiv_eval_euclidean_single]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private abbrev CurrentSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev timeCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (n : ℕ) : F :=
  (n.factorial : ℝ)⁻¹ • iteratedDeriv n f 0

private theorem fderiv_slice_snd_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) (v : E) :
    fderiv ℝ (fun y => f (t, y)) x v = fderiv ℝ f (t, x) (0, v) := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
    DFunLike.congr_fun (TauCeti.fderiv_slice_right hf) v

private theorem iteratedDeriv_slice_fst
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (x : E) :
    iteratedDeriv n (fun t => f (t, x)) 0 =
      iteratedFDeriv ℝ n f (0, x) (fun _ => (1, 0)) := by
  have h : ContDiffAt ℝ n f ((0, x) + (0 : ℝ) • (1, 0)) :=
    hf.contDiffAt.of_le (by simp)
  simpa only [zero_smul, add_zero, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
    Prod.mk_add_mk, zero_add] using h.iteratedDeriv_comp_add_smul

/-- A spatial directional derivative of a time coefficient is the time coefficient
of the corresponding spatial derivative. -/
private theorem fderiv_timeCoeff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (x v : E) :
    fderiv ℝ (fun y => timeCoeff (fun t => f (t, y)) n) x v =
      timeCoeff (fun t => fderiv ℝ f (t, x) (0, v)) n := by
  let g := iteratedFDeriv ℝ n f
  let u : Fin n → ℝ × E := fun _ => (1, 0)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.iteratedFDeriv_right (by simp)
  have hgu : ContDiff ℝ (⊤ : ℕ∞) (fun z => g z u) :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ u).contDiff.comp hg
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun y => g (0, y) u) :=
    hgu.comp₂ contDiff_const contDiff_id
  have hdir : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ f z (0, v)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  simp only [timeCoeff, iteratedDeriv_slice_fst hf n, iteratedDeriv_slice_fst hdir n]
  change fderiv ℝ (fun y => (n.factorial : ℝ)⁻¹ • g (0, y) u) x v = _
  rw [fderiv_fun_const_smul (hslice.differentiable (by simp) x),
    smul_apply,
    fderiv_slice_snd_apply (hgu.differentiable (by simp) (0, x)),
    fderiv_continuousMultilinear_apply_const_apply (hg.differentiable (by simp) (0, x)),
    hf.iteratedFDeriv_fderiv_apply (by simp) (0, v) (0, x)]

private theorem timeCoeff_mul {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    timeCoeff (fun t => f t * g t) n =
      ∑ j ∈ Finset.range (n + 1), timeCoeff f (n - j) * timeCoeff g j := by
  rw [← Finset.sum_range_reflect
    (fun j => timeCoeff f (n - j) * timeCoeff g j) (n + 1)]
  simp only [timeCoeff, smul_eq_mul, Nat.add_sub_cancel]
  rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.sub_sub_self h, Nat.cast_choose ℝ h]
  field_simp [Nat.factorial_ne_zero]

private def currentPhase {d : ℕ} (u : CurrentSpace d → ℝ) (a : CurrentSpace d)
    (q : ℝ × CurrentSpace d) : ℝ :=
  quadraticTerm u a q.2 - weightExponent u a q.1 q.2

private def currentPhaseCoeff {d : ℕ} (u : CurrentSpace d → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : CurrentSpace d) (j : ℕ) : CurrentSpace d → ℝ :=
  if j = 0 then quadraticTerm u a else fun x => eval (WithLp.ofLp x) (jet u hu a (j + 2))

private def currentWeightCoeff {d : ℕ} (u : CurrentSpace d → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : CurrentSpace d) (j : ℕ)
    (x : CurrentSpace d) : ℝ :=
  Real.exp (-quadraticTerm u a x) * eval (WithLp.ofLp x) (weightPoly (jet u hu a) j)

private theorem quadraticTerm_contDiff {d : ℕ} (u : CurrentSpace d → ℝ)
    (a : CurrentSpace d) : ContDiff ℝ (⊤ : ℕ∞) (quadraticTerm u a) := by
  unfold quadraticTerm
  simp_rw [iteratedFDeriv_two_apply]
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (fderiv ℝ u) a x) :=
    contDiff_const.clm_apply contDiff_id
  exact (h.clm_apply contDiff_id).div_const 2

/-- Division by the squared scale shifts the Taylor coefficients by two. -/
private theorem currentPhase_coefficients {d : ℕ} {u : CurrentSpace d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {a : CurrentSpace d} (ha : fderiv ℝ u a = 0)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ContDiff ℝ (⊤ : ℕ∞) (currentPhase u a) ∧
      ∀ j x, timeCoeff (fun t => currentPhase u a (t, x)) j = currentPhaseCoeff u hu a j x := by
  obtain ⟨hs, he, -⟩ := weight_exponent_continuation u hu a {0}
    ((convex_singleton _).starConvex (Set.mem_singleton _)) Bornology.isBounded_singleton S hS ha
    (by
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      have hzero : iteratedFDeriv ℝ 2 u a (fun _ => 0) = 0 :=
        (iteratedFDeriv ℝ 2 u a).map_coord_zero (m := fun _ => 0) 0 rfl
      simp [quadraticTerm, precisionQuadratic, hzero])
  have hphase : ContDiff ℝ (⊤ : ℕ∞) (currentPhase u a) :=
    ((quadraticTerm_contDiff u a).comp contDiff_snd).sub hs
  refine ⟨hphase, fun j x => ?_⟩
  have hprod : (fun t => t ^ 2 * currentPhase u a (t, x)) = fun t => u (a + t • x) - u a := by
    funext t
    rw [currentPhase, mul_sub, he]
    ring
  have hslice : ContDiffAt ℝ (↑(2 + j) : ℕ∞ω)
      (fun t => currentPhase u a (t, x)) 0 :=
    (hphase.comp₂ contDiff_id contDiff_const).contDiffAt.of_le (by simp)
  have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 2 j hslice
  simp only [sub_zero, smul_eq_mul, ← div_eq_inv_mul] at hshift
  rw [hprod] at hshift
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => a + t • x) := by fun_prop
  have hpath : ContDiffAt ℝ (↑(2 + j) : ℕ∞ω) (fun t : ℝ => u (a + t • x)) 0 :=
    (hu.fun_comp harg).contDiffAt.of_le (by simp)
  rw [iteratedDeriv_fun_sub hpath contDiffAt_const, iteratedDeriv_const,
    ite_eq_right (by omega : 2 + j ≠ 0), sub_zero] at hshift
  have hline : iteratedDeriv (2 + j) (fun t : ℝ => u (a + t • x)) 0 =
      iteratedFDeriv ℝ (2 + j) u a (fun _ => x) := by
    have h : ContDiffAt ℝ (2 + j : ℕ) u (a + (0 : ℝ) • x) :=
      hu.contDiffAt.of_le (by simp)
    simpa only [zero_smul, add_zero] using h.iteratedDeriv_comp_add_smul
  rw [hline] at hshift
  rw [timeCoeff, smul_eq_mul, ← div_eq_inv_mul, ← hshift]
  by_cases hj : j = 0
  · subst j
    simp [currentPhaseCoeff, quadraticTerm, Nat.factorial]
  · rw [currentPhaseCoeff, ite_eq_right hj, eval_jet, Nat.add_comm]

/-- The spatial derivative of a weighted coefficient is the convolution of the
weight coefficients with the negative spatial derivatives of the phase coefficients. -/
private theorem fderiv_currentWeightCoeff {d : ℕ} {u : CurrentSpace d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {a : CurrentSpace d} (ha : fderiv ℝ u a = 0)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (n : ℕ) (x v : CurrentSpace d) :
    fderiv ℝ (currentWeightCoeff u hu a n) x v =
      -∑ j ∈ Finset.range (n + 1), currentWeightCoeff u hu a (n - j) x *
        ⟪gradient (currentPhaseCoeff u hu a j) x, v⟫ := by
  obtain ⟨hΦ, hΦcoeff⟩ := currentPhase_coefficients hu ha hS
  let W : ℝ × CurrentSpace d → ℝ := fun q => Real.exp (-currentPhase u a q)
  let B : ℝ → ℝ := fun t => fderiv ℝ (currentPhase u a) (t, x) (0, v)
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hΦ.neg.exp
  have hB : ContDiff ℝ (⊤ : ℕ∞) B :=
    ((hΦ.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  have hWcoeff (j : ℕ) (y : CurrentSpace d) :
      timeCoeff (fun t => W (t, y)) j = currentWeightCoeff u hu a j y := by
    have he : (fun t => W (t, y)) = fun t =>
        Real.exp (-quadraticTerm u a y) * normalizedWeight u a t y := by
      funext t
      change Real.exp (-(quadraticTerm u a y - weightExponent u a t y)) =
        Real.exp (-quadraticTerm u a y) * Real.exp (weightExponent u a t y)
      rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add]
    rw [he]
    simp only [timeCoeff, currentWeightCoeff, iteratedDeriv_const_mul_field,
      smul_eq_mul, mul_left_comm ((j.factorial : ℝ)⁻¹), ← div_eq_inv_mul,
      normalized_weight_coefficient u hu a ha]
  have hD : (fun t => fderiv ℝ W (t, x) (0, v)) = fun t => W (t, x) * (-B t) := by
    funext t
    have h := ((hΦ.differentiable (by simp) (t, x)).hasFDerivAt.neg).exp
    change fderiv ℝ (fun q => Real.exp ((-currentPhase u a) q)) (t, x) (0, v) = _
    rw [h.fderiv, smul_apply, smul_eq_mul, neg_apply]
    rfl
  have hBcoeff (j : ℕ) :
      timeCoeff B j = ⟪gradient (currentPhaseCoeff u hu a j) x, v⟫ := by
    rw [inner_gradient_left, ← funext (hΦcoeff j), fderiv_timeCoeff hΦ]
  have hWx : ContDiff ℝ (⊤ : ℕ∞) (fun t => W (t, x)) :=
    hW.comp₂ contDiff_id contDiff_const
  rw [← funext (hWcoeff n), fderiv_timeCoeff hW, hD, timeCoeff_mul hWx hB.neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hWcoeff, show timeCoeff (fun t => -B t) j = -timeCoeff B j by
    rw [timeCoeff, timeCoeff, iteratedDeriv_fun_neg, smul_neg], hBcoeff, mul_neg]

/-- Every Taylor current of the increasing profiles has zero quadratic-weighted divergence. -/
theorem current_divergence_eq_zero {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) (m : ℕ) :
    ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∑ i, fderiv ℝ (fun y => (Real.exp (-quadraticTerm U.U z.val y) •
        current F.data p m y) i) ξ (EuclideanSpace.single i 1)) = 0 := by
  intro ξ
  let G := fun k => gradient (profile F.data p k)
  let w := currentWeightCoeff U.U U.smooth z.val
  let b := fun j => gradient (currentPhaseCoeff U.U U.smooth z.val j) ξ
  have hG (k : ℕ) : Differentiable ℝ (G k) :=
    (profile_gradient_contDiff F p hp k).differentiable (by simp)
  have hw (k : ℕ) : Differentiable ℝ (w k) := by
    have hpoly : ContDiff ℝ 1 (fun x : CurrentSpace d =>
        eval (WithLp.ofLp x) (weightPoly F.data.P k)) :=
      MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1) _
    have hq : ContDiff ℝ 1 (quadraticTerm U.U z.val) :=
      (quadraticTerm_contDiff U.U z.val).of_le (by simp)
    exact (hq.neg.exp.mul hpoly).differentiable one_ne_zero
  have hfield : (fun y => Real.exp (-quadraticTerm U.U z.val y) • current F.data p m y) =
      fun y => ∑ k ∈ Finset.range (m + 1), w (m - k) y • G k y := by
    funext y
    simp only [current, Finset.smul_sum, smul_smul, w, currentWeightCoeff, SaddleFrame.data, G]
  have hdiff : DifferentiableAt ℝ
      (fun y => ∑ k ∈ Finset.range (m + 1), w (m - k) y • G k y) ξ :=
    DifferentiableAt.fun_sum fun k _ => (hw (m - k) ξ).smul (hG k ξ)
  have htrace (k : ℕ) :
      LinearMap.trace ℝ (CurrentSpace d) (fderiv ℝ (G k) ξ).toLinearMap =
        Δ (profile F.data p k) ξ := by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  have hcancel (n : ℕ) :
      Δ (profile F.data p n) ξ = ∑ k ∈ Finset.range (n + 1), ⟪b (n - k), G k ξ⟫ := by
    rw [← Finset.sum_range_reflect (fun k => ⟪b (n - k), G k ξ⟫) (n + 1)]
    simp only [Nat.add_sub_cancel]
    have hreflect :
        (∑ j ∈ Finset.range (n + 1), ⟪b (n - (n - j)), G (n - j) ξ⟫) =
          ∑ j ∈ Finset.range (n + 1), ⟪b j, G (n - j) ξ⟫ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hreflect, ← Finset.sum_range_add_sum_Ico (fun j => ⟪b j, G (n - j) ξ⟫)
        (Nat.succ_le_succ (Nat.zero_le n))]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have hc := (profile_generator_cancellation F p hp).2.2 n ξ
    have hb (j : ℕ) (hj : 0 < j) : b j =
        gradient (fun y => eval (WithLp.ofLp y) (F.data.P (j + 2))) ξ := by
      simp only [b, currentPhaseCoeff, ite_eq_right hj.ne', SaddleFrame.data]
    rw [show b 0 = gradient (quadraticTerm U.U z.val) ξ by
      simp only [b, currentPhaseCoeff, ite_true]]
    rw [← Finset.Ico_add_one_right_eq_Icc] at hc
    rw [show (∑ j ∈ Finset.Ico 1 (n + 1), ⟪b j, G (n - j) ξ⟫) =
        ∑ j ∈ Finset.Ico 1 (n + 1),
          ⟪gradient (fun y => eval (WithLp.ofLp y) (F.data.P (j + 2))) ξ, G (n - j) ξ⟫ from
      Finset.sum_congr rfl fun j hj => by rw [hb j (Finset.mem_Ico.mp hj).1]]
    exact eq_add_of_sub_eq' (sub_eq_zero.mp hc)
  have hweighted := hfield.symm ▸ hdiff
  rw [← TauCeti.trace_fderiv_eq_sum_fderiv_apply_single hweighted, hfield,
    fderiv_fun_sum (A := fun k y => w (m - k) y • G k y)
      (fun k _ => (hw (m - k) ξ).smul (hG k ξ)),
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hdiv (k : ℕ) :
      LinearMap.trace ℝ (CurrentSpace d)
          (fderiv ℝ (fun y => w (m - k) y • G k y) ξ).toLinearMap =
        w (m - k) ξ * Δ (profile F.data p k) ξ -
          ∑ j ∈ Finset.range (m - k + 1), w (m - k - j) ξ * ⟪b j, G k ξ⟫ := by
    rw [TauCeti.trace_fderiv_smul (hw (m - k) ξ) (hG k ξ), htrace, sub_eq_add_neg]
    congr 1
    exact fderiv_currentWeightCoeff U.smooth z.property.1 F.posDef (m - k) ξ (G k ξ)
  simp_rw [hdiv, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  -- Both sums run over the pairs of profile and drift orders whose sum is at most `m`.
  let term := fun k j => w (m - k - j) ξ * ⟪b j, G k ξ⟫
  calc
    _ = ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), term k (n - k) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hcancel n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hn' := Finset.mem_range.mp hn
      have hk' := Finset.mem_range.mp hk
      dsimp only [term]
      rw [show m - k - (n - k) = m - n by omega]
    _ = _ := by
      rw [Finset.sum_range_diag_flip]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [show m + 1 - k = m - k + 1 by omega]

end EyringKramer.Multiwell.LocalSaddle
