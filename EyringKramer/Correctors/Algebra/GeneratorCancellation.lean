/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Frame
public import EyringKramer.Correctors.Algebra.Profile
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Coefficients.SaddleFirstCoefficient
import EyringKramer.Correctors.Algebra.Generator
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Frozen.Thm.CorrectorSeqExistsUnique
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Calculus.RescaledTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Setting.HessianTests
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Taylor coefficients of the saddle generator

Differentiating the homogeneous Taylor polynomials expands the rescaled drift.
The saddle-axis equation gives cancellation on the leading profile. At positive orders
the generator conjugation identity reduces cancellation to the corrector recursion.
-/

public noncomputable section

open Set Matrix MvPolynomial
open scoped Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private theorem eval_pderiv_jet_succ (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (a ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin d) :
    eval (WithLp.ofLp ξ) (pderiv i (jet U hU a (n + 1))) =
      iteratedFDeriv ℝ n (fun x => fderiv ℝ U x (EuclideanSpace.single i 1)) a
        (fun _ => ξ) / (n.factorial : ℝ) := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let A := iteratedFDeriv ℝ (n + 1) U a
  let w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := Function.update (fun _ => ξ) 0 v
  have hslot (j : Fin (n + 1)) : A (Function.update (fun _ => ξ) j v) = A w := by
    have hperm : w ∘ Equiv.swap j 0 = Function.update (fun _ => ξ) j v := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self, w]
      · have hk' : Equiv.swap j 0 k ≠ 0 := by
          intro h
          apply hk
          exact (Equiv.swap j 0).injective (h.trans (Equiv.swap_apply_left j 0).symm)
        simp only [Function.comp_apply, w, Function.update_of_ne hk, Function.update_of_ne hk']
    rw [← hperm]
    exact hU.contDiffAt.iteratedFDeriv_comp_perm_of_minSmoothness (by simp) w _
  have hright : A w =
      iteratedFDeriv ℝ n (fun x => fderiv ℝ U x v) a (fun _ => ξ) := by
    rw [hU.iteratedFDeriv_fderiv_apply (by simp)]
    have hw : w = Fin.cons v (fun _ => ξ) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Function.update_self, Fin.cons_zero, w]
      · simp [w, Fin.succ_ne_zero]
    rw [hw]
    simp only [A, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  have hdiag : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => A (fun _ => x))
      (∑ j, A.toContinuousLinearMap (fun _ => ξ) j) ξ := by
    simpa only [ContinuousLinearMap.comp_id, id_eq] using
      (HasFDerivAt.multilinear_comp (f := A) fun _ => hasFDerivAt_id ξ)
  have heval (x : EuclideanSpace ℝ (Fin d)) :
      eval (WithLp.ofLp x) (jet U hU a (n + 1)) =
        ((n + 1).factorial : ℝ)⁻¹ * A (fun _ => x) := by
    rw [eval_jet, div_eq_inv_mul]
  rw [← MvPolynomial.fderiv_eval_euclidean_single]
  change fderiv ℝ (fun x => eval (WithLp.ofLp x) (jet U hU a (n + 1))) ξ v = _
  simp_rw [heval]
  rw [(hdiag.const_mul ((n + 1).factorial : ℝ)⁻¹).fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, hslot, hright, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, v]
  field_simp

private theorem saddle_rescaled_gradient_remainder (V : EKPotential d) (M : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖t⁻¹ • gradient V.U (V.z + t • ξ) -
        (WithLp.toLp 2 (hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp ξ) +
          ∑ j ∈ Finset.Icc 1 M, t ^ j •
            evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) ξ)‖ ≤
        C * t ^ (M + 1) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun s => gradient V.U (V.z + s • ξ)
  let A (n : ℕ) := (n.factorial : ℝ)⁻¹ • iteratedDeriv n F 0
  have hU := V.isEKPotential.smooth
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (hU.gradient_right (by simp only [ENat.coe_top_add_one, Std.le_refl])).comp (by fun_prop)
  have hF' (n : ℕ) : ContDiff ℝ n F := hF.of_le (by simp)
  have hcoord (n : ℕ) (i : Fin d) :
      iteratedDeriv n F 0 i =
        iteratedFDeriv ℝ n (fun x => fderiv ℝ V.U x (EuclideanSpace.single i 1)) V.z
          (fun _ => ξ) := by
    have hproj :
        (EuclideanSpace.proj i ∘ F) =
          fun s : ℝ => fderiv ℝ V.U (V.z + s • ξ) (EuclideanSpace.single i 1) := by
      funext s
      exact TauCeti.gradient_apply_eq_fderiv_apply_single V.U _ i
    have hd : ContDiff ℝ n
        (fun x => fderiv ℝ V.U x (EuclideanSpace.single i 1)) :=
      (hU.fderiv_right (by simp)).clm_apply contDiff_const
    have hd₀ : ContDiffAt ℝ n
        (fun x => fderiv ℝ V.U x (EuclideanSpace.single i 1)) (V.z + (0 : ℝ) • ξ) :=
      hd.contDiffAt
    change EuclideanSpace.proj i (iteratedDeriv n F 0) = _
    rw [← (EuclideanSpace.proj i).iteratedDeriv_comp_left (hF' n).contDiffAt le_rfl, hproj]
    simpa only [zero_smul, add_zero] using hd₀.iteratedDeriv_comp_add_smul
  have hA₀ : A 0 = 0 := by
    have hz : fderiv ℝ V.U V.z = 0 :=
      (V.isEKPotential.fderiv_eq_zero_iff V.z).2 (Or.inr (Or.inr rfl))
    simp only [A, F, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero,
      zero_smul, add_zero, gradient, hz, map_zero]
  have hA₁ : A 1 =
      WithLp.toLp 2 (hessianMatrix V.U hU V.z *ᵥ WithLp.ofLp ξ) := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ V.U) V.z :=
      ((hU.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) V.z
    have hsym : IsSymmSndFDerivAt ℝ V.U V.z :=
      hU.contDiffAt.isSymmSndFDerivAt (by simp)
    have hfirst : A 1 = iteratedDeriv 1 F 0 := by norm_num [A]
    rw [hfirst]
    ext i
    rw [hcoord, iteratedFDeriv_one_apply]
    have h := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp
      V.z hfd.hasFDerivAt
    have he := congrArg (fun L : _ →L[ℝ] ℝ => L ξ) h.fderiv
    change fderiv ℝ (fun x => fderiv ℝ V.U x (EuclideanSpace.single i 1)) V.z ξ =
      fderiv ℝ (fderiv ℝ V.U) V.z ξ (EuclideanSpace.single i 1) at he
    rw [he, hsym ξ (EuclideanSpace.single i 1)]
    let L := fderiv ℝ (fderiv ℝ V.U) V.z (EuclideanSpace.single i 1)
    change L ξ = _
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ξ]
    simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, hessianMatrix, of_apply, mulVec, dotProduct, L,
      mul_comm (ξ _)]
  have hA (j : ℕ) : A (j + 1) =
      evalVec (fun i => pderiv i (jet V.U hU V.z (j + 2))) ξ := by
    ext i
    simp only [A, evalVec, PiLp.toLp_apply, WithLp.ofLp_smul, Pi.smul_apply, hcoord,
      eval_pderiv_jet_succ, smul_eq_mul, div_eq_inv_mul]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) ((hF' (M + 2)).continuous_iteratedDeriv' (M + 2)).continuousOn
  have hTaylor := (rescaled_taylor_continuation_and_remainder V.U hU V.z {V.z}
    isCompact_singleton (convex_singleton _) (mem_singleton _)).2.2.2
  refine ⟨B / ((M + 2).factorial : ℝ), fun t ht => ?_⟩
  let T := WithLp.toLp 2 (hessianMatrix V.U hU V.z *ᵥ WithLp.ofLp ξ) +
    ∑ j ∈ Finset.Icc 1 M, t ^ j • evalVec (fun i => pderiv i (jet V.U hU V.z (j + 2))) ξ
  have hsum : (∑ n ∈ Finset.range (M + 1 + 1), t ^ n • A n) = t • T := by
    rw [Finset.sum_range_succ', hA₀, smul_zero, add_zero, Finset.sum_range_succ']
    simp only [zero_add, hA₁, pow_one, T, smul_add, Finset.smul_sum]
    rw [add_comm]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1, pow_succ', mul_smul, hA]
  -- Pass the scalar Taylor estimate through a norming functional for the vector error.
  obtain ⟨g, hg, hgT⟩ := exists_dual_vector'' ℝ (F t - t • T)
  change g (F t - t • T) = ‖F t - t • T‖ at hgT
  have hderiv (n : ℕ) (s : ℝ) : iteratedDeriv n (g ∘ F) s = g (iteratedDeriv n F s) :=
    g.iteratedDeriv_comp_left (hF' n).contDiffAt le_rfl
  have hpoly : taylorValue (g ∘ F) 0 (M + 1) t = g (t • T) := by
    rw [← hsum, taylorValue, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hderiv, A, map_smul, smul_eq_mul, div_eq_inv_mul]
    ring
  have hrem := hTaylor (g ∘ F) (M + 1) 0 t B
    (fun s _ => g.contDiff.contDiffAt.comp s (hF' (M + 2)).contDiffAt) (fun s hs => by
      rw [uIcc_of_le ht.1.le] at hs
      rw [hderiv, ← Real.norm_eq_abs]
      calc
        ‖g (iteratedDeriv (M + 2) F s)‖ ≤ ‖g‖ * ‖iteratedDeriv (M + 2) F s‖ :=
          g.le_opNorm _
        _ ≤ 1 * ‖iteratedDeriv (M + 2) F s‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hB s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [sub_zero, hpoly, Function.comp_apply, ← map_sub, hgT, abs_of_nonneg (norm_nonneg _),
    abs_of_pos ht.1] at hrem
  change ‖t⁻¹ • F t - T‖ ≤ _
  rw [← inv_smul_smul₀ ht.1.ne' T, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
  calc
    t⁻¹ * ‖F t - t • T‖ ≤ t⁻¹ * (B * t ^ (M + 2) / ((M + 2).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr ht.1.le)
    _ = _ := by
      rw [show M + 2 = M + 1 + 1 from rfl, pow_succ]
      field_simp [ht.1.ne']

/-- For every truncation order `M` and fixed `ξ`, the rescaled saddle drift has the Hessian
term and differentiated Taylor jets through order `M + 2`, with remainder bounded by
`C t^(M+1)` for `0 < t ≤ 1`. For any solution of the saddle corrector recursion, the
coefficients of the generator applied to the corresponding profiles vanish at each
order `k ≤ M` and every `ξ`. -/
theorem saddleGenerator_taylor_cancellation {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        (M : ℕ),
        (∀ ξ : EuclideanSpace ℝ (Fin d), ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖t⁻¹ • gradient V.U (V.z + t • ξ) -
            (WithLp.toLp 2 (hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp ξ) +
              ∑ j ∈ Finset.Icc 1 M, t ^ j •
                evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) ξ)‖ ≤
            C * t ^ (M + 1)) ∧
        ∀ k ≤ M, ∀ ξ : EuclideanSpace ℝ (Fin d),
          quadGenerator (hessianMatrix V.U V.isEKPotential.smooth V.z)
              (correctorProfile (saddleCorrectorData V hS) p k) ξ -
            ∑ j ∈ Finset.Icc 1 k,
              ⟪evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) ξ,
                gradient (correctorProfile (saddleCorrectorData V hS) p (k - j)) ξ⟫ = 0 := by
  obtain ⟨hS, _⟩ := correctorSeq_existsUnique V
  obtain ⟨_, hgrad⟩ := hasGradientAt_correctorProfile V
  let D := saddleCorrectorData V hS
  have hH : modelHessian D = hessianMatrix V.U V.isEKPotential.smooth V.z := by
    simp only [modelHessian, D, saddleCorrectorData, saddleAbsHessian, add_sub_cancel_right]
  have hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e :=
    saddleAbsHessian_mulVec_saddleAxis V
  refine ⟨hS, fun p hp M => ⟨saddle_rescaled_gradient_remainder V M, ?_⟩⟩
  intro k _ ξ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => leadingProfileDeriv D.lam ⟪D.e, x⟫
  have hg (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      gradient (correctorProfile D p j) x = f x • evalVec (correctorField D p j) x :=
    (hgrad p hp j x).gradient
  change quadGenerator (hessianMatrix V.U V.isEKPotential.smooth V.z)
    (correctorProfile D p k) ξ - ∑ j ∈ Finset.Icc 1 k,
      ⟪evalVec (fun i => pderiv i (D.P (j + 2))) ξ,
        gradient (correctorProfile D p (k - j)) ξ⟫ = 0
  by_cases hk : k = 0
  · subst k
    simp only [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, sub_zero]
    let q := correctorProfile D p 0
    have hg₀ (x : EuclideanSpace ℝ (Fin d)) : gradient q x = f x • D.e := by
      rw [hg]
      congr 1
      ext i
      simp only [correctorField, evalVec, ite_true, PiLp.toLp_apply, eval_C]
    have hfd : fderiv ℝ q = fun x => f x • innerSL ℝ D.e := by
      funext x
      rw [← toDual_gradient, hg₀, map_smul]
      rfl
    have hf : HasFDerivAt f ((-D.lam * ⟪D.e, ξ⟫ * f ξ) • innerSL ℝ D.e) ξ := by
      exact (hasDerivAt_leadingProfileDeriv D.lam ⟪D.e, ξ⟫).comp_hasFDerivAt ξ
        (innerSL ℝ D.e).hasFDerivAt
    have hnorm : (∑ i, ⟪D.e, EuclideanSpace.single i 1⟫ ^ 2) = 1 := by
      simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul,
        EuclideanSpace.real_norm_sq_eq, one_pow] using congrArg (· ^ (2 : ℕ)) D.norm_e
    have hlap : Δ q ξ = -D.lam * ⟪D.e, ξ⟫ * f ξ := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis
        (EuclideanSpace.basisFun (Fin d) ℝ), hfd]
      simp only [(hf.smul_const (innerSL ℝ D.e)).fderiv, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, mul_assoc, ← pow_two, ← Finset.mul_sum, hnorm, mul_one]
    have heig := (saddleAxis_spec V).2.2.1
    have hherm : (hessianMatrix V.U V.isEKPotential.smooth V.z).IsHermitian :=
      (hessian_tests V.U V.z (V.isEKPotential.smooth.of_le (by simp)).contDiffAt).1
    have hdrift :
        ⟪WithLp.toLp 2 (hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp ξ),
          D.e⟫ = -D.lam * ⟪D.e, ξ⟫ := by
      have h := hherm.star_dotProduct_mulVec_comm (WithLp.ofLp D.e) (WithLp.ofLp ξ)
      simp only [star_trivial] at h
      change ∑ i, D.e i * (hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp ξ) i = _
      change hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp D.e =
        (-D.lam) • WithLp.ofLp D.e at heig
      simp only [dotProduct, heig, Pi.smul_apply] at h
      rw [h, PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
    change quadGenerator _ q ξ = 0
    rw [quadGenerator, hlap, hg₀, inner_smul_right, hdrift]
    ring
  · have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hrec : -ouOperator D.lam D.S (p k) =
        ∑ j ∈ Finset.Icc 1 k, ∑ i, pderiv i (D.P (j + 2)) * correctorField D p (k - j) i := by
      have hpD : IsCorrectorSeq D p := hp
      rw [hpD k hk', neg_sub, sub_neg_eq_add, add_comm, Finset.Icc_eq_cons_Ico hk',
        Finset.sum_cons, Nat.sub_self]
      congr 1
      · simp only [correctorField, ite_true]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : k - j ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_Ico.mp hj).2
        simp only [correctorField, ite_eq_right hne, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hH, show correctorProfile D p k = fun x => f x * eval (WithLp.ofLp x) (p k) from
      funext fun x => ite_eq_right hk, quadGenerator_leadingProfileDeriv_mul D hSe]
    apply sub_eq_zero.mpr
    change f ξ * -eval (WithLp.ofLp ξ) (ouOperator D.lam D.S (p k)) = _
    rw [← map_neg, hrec, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, inner_smul_right]
    congr 1
    simp only [map_sum, map_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      evalVec]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end EyringKramer

end
