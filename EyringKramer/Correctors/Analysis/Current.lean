/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Algebra.GeneratorCancellation
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Correctors.Analysis.Taylor
import EyringKramer.Correctors.Analysis.WeightCoefficients
import EyringKramer.Frozen.Thm.CorrectorSeqExistsUnique
import EyringKramer.Passage.NeckScaleChoice
import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.MvPolynomial.Jacobian

/-! # Divergence of the finite saddle current

Spatial differentiation commutes with the finite Taylor coefficients of the rescaled Gibbs factor.
Convolving with the unweighted generator cancellation identities gives the divergence-free weighted
currents.
-/

public noncomputable section

open Asymptotics Filter InnerProductSpace Matrix MvPolynomial Set
open scoped Laplacian RealInnerProductSpace Topology

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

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

private def rescaledPhase (V : EKPotential d) (z : ℝ × Space d) : ℝ :=
  modelPotential V z.2 + secondOrderRemainder V.U V.z z.1 z.2

private theorem modelPotential_smooth (V : EKPotential d) :
    ContDiff ℝ (⊤ : ℕ∞) (modelPotential V) := by
  unfold modelPotential quadraticPhase
  fun_prop

private theorem rescaledPhase_smooth (V : EKPotential d) :
    ContDiff ℝ (⊤ : ℕ∞) (rescaledPhase V) ∧
      ∀ t x, t ^ 2 * rescaledPhase V (t, x) = V.U (V.z + t • x) - V.U V.z := by
  obtain ⟨r₀, hr₀, hscale⟩ := exists_isNeckScale V
  let r : {r : ℝ // IsNeckScale V r} := ⟨r₀, hscale r₀ ⟨hr₀, le_rfl⟩⟩
  obtain ⟨hR, hidentity, -⟩ := taylor_continuation V r
  refine ⟨((modelPotential_smooth V).comp contDiff_snd).add hR, fun t x => ?_⟩
  rw [rescaledPhase, mul_add, hidentity]
  ring

private def driftCoeff (V : EKPotential d) (x : Space d) (j : ℕ) : Space d :=
  if j = 0 then
    WithLp.toLp 2 (hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp x)
  else evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) x

private theorem sum_range_eq_zero_add_sum_Icc {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ (Nat.zero_le n))]
  simp only [Nat.succ_eq_add_one, zero_add, Finset.range_one, Finset.sum_singleton]

private theorem drift_hasAsymptoticExpansion (V : EKPotential d) (x : Space d) :
    HasAsymptoticExpansion (𝓝[>] (0 : ℝ)) (fun n t => t ^ n) (driftCoeff V x)
      (fun t => t⁻¹ • gradient V.U (V.z + t • x)) := by
  obtain ⟨hS, hc⟩ := saddleGenerator_taylor_cancellation V
  obtain ⟨_, ⟨p, hp, _⟩, _⟩ := correctorSeq_existsUnique V
  have hp' : IsCorrectorSeq (saddleCorrectorData V hS) p := hp
  have hlimit : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply (isAsymptoticScale_pow hlimit).hasAsymptoticExpansion_iff_isLittleO.mpr
  intro n
  obtain ⟨C, hC⟩ := (hc p hp' n).1 x
  have hO : (fun t : ℝ => t⁻¹ • gradient V.U (V.z + t • x) -
      ∑ j ∈ Finset.range (n + 1), t ^ j • driftCoeff V x j)
      =O[𝓝[>] 0] fun t => t ^ (n + 1) := by
    refine IsBigO.of_bound C ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioc (0 : ℝ) 1)
    rw [Real.norm_of_nonneg (pow_nonneg ht.1.le _), sum_range_eq_zero_add_sum_Icc]
    have hsum : (∑ j ∈ Finset.Icc 1 n, t ^ j • driftCoeff V x j) =
        ∑ j ∈ Finset.Icc 1 n, t ^ j •
          evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [driftCoeff, ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)]
    rw [pow_zero, one_smul, hsum]
    exact hC t ht
  exact hO.trans_isLittleO ((isAsymptoticScale_pow hlimit).isLittleO n)

private theorem timeCoeff_drift (V : EKPotential d) (x : Space d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => gradient (fun y => rescaledPhase V (t, y)) x) ∧
      (fun j => timeCoeff (fun t => gradient (fun y => rescaledPhase V (t, y)) x) j) =
        driftCoeff V x := by
  obtain ⟨hA, heq⟩ := rescaledPhase_smooth V
  let B : ℝ → Space d := fun t => gradient (fun y => rescaledPhase V (t, y)) x
  have hD (t : ℝ) (v : Space d) :
      fderiv ℝ (fun y => rescaledPhase V (t, y)) x v =
        fderiv ℝ (rescaledPhase V) (t, x) (0, v) :=
    fderiv_slice_snd_apply (hA.differentiable (by simp) (t, x)) v
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    change ContDiff ℝ (⊤ : ℕ∞) (fun t => B t i)
    simp only [B, TauCeti.gradient_apply_eq_fderiv_apply_single, hD]
    exact ((hA.fderiv_right (by simp)).comp
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun t => (t, x)))).clm_apply contDiff_const
  have hEq : B =ᶠ[𝓝[>] (0 : ℝ)] fun t => t⁻¹ • gradient V.U (V.z + t • x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hslice : DifferentiableAt ℝ (fun y => rescaledPhase V (t, y)) x :=
      (hA.comp₂ contDiff_const contDiff_id).differentiable (by simp) x
    have hU := V.isEKPotential.smooth.differentiable (by simp)
    have harg : HasFDerivAt (fun y : Space d => V.z + t • y)
        (t • ContinuousLinearMap.id ℝ (Space d)) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t).const_add V.z
    have hcom := ((hU (V.z + t • x)).hasFDerivAt.comp x harg).sub_const (V.U V.z)
    have hs := (hslice.hasFDerivAt.const_mul (t ^ 2)).fderiv
    rw [funext (heq t)] at hs
    have he := hs.symm.trans hcom.fderiv
    have he' : (t ^ 2) • B t = t • gradient V.U (V.z + t • x) := by
      apply (toDual ℝ (Space d)).injective
      simp only [map_smul, B, gradient, LinearIsometryEquiv.apply_symm_apply]
      ext v
      simpa only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul] using
        congrArg (fun L : Space d →L[ℝ] ℝ => L v) he
    apply (smul_right_injective (M := Space d) (pow_ne_zero 2 ht.ne'))
    change (t ^ 2) • B t = (t ^ 2) • (t⁻¹ • gradient V.U (V.z + t • x))
    rw [he', smul_smul, pow_two, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  have hlimit : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let hscale := isAsymptoticScale_pow hlimit
  have hTaylor : HasAsymptoticExpansion (𝓝[>] (0 : ℝ)) (fun n t => t ^ n)
      (timeCoeff B) B := by
    apply hscale.hasAsymptoticExpansion_iff_isLittleO.mpr
    intro n
    have ht := (taylor_isLittleO_univ (x₀ := 0)
      (hB.of_le (by simp) : ContDiff ℝ n B)).mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine (ht.congr_left fun t => ?_).congr_right fun t => by simp only [sub_zero]
    simp only [taylor_within_apply, sub_zero, timeCoeff, iteratedDerivWithin_univ,
      smul_smul, mul_comm (t ^ _)]
  refine ⟨hB, hTaylor.unique hscale ?_ ((drift_hasAsymptoticExpansion V x).congr' hEq.symm)⟩
  intro n
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact pow_ne_zero n ht.ne'

private def weightedCoeff (V : EKPotential d) (n : ℕ) (x : Space d) : ℝ :=
  Real.exp (-modelPotential V x) *
    eval (WithLp.ofLp x) (weightPoly (jet V.U V.isEKPotential.smooth V.z) n)

private theorem timeCoeff_exp_neg_rescaledPhase (V : EKPotential d) (n : ℕ) (x : Space d) :
    timeCoeff (fun t => Real.exp (-rescaledPhase V (t, x))) n = weightedCoeff V n x := by
  have heq : (fun t => Real.exp (-rescaledPhase V (t, x))) =
      fun t => Real.exp (-modelPotential V x) * weight V t x := by
    funext t
    simp only [rescaledPhase, weight, neg_add_rev, Real.exp_add, mul_comm]
  rw [heq]
  simp only [timeCoeff, iteratedDeriv_const_mul_field, weightedCoeff,
    (weight_coefficients V n).1 x, smul_eq_mul]
  ring

private theorem fderiv_weightedCoeff (V : EKPotential d) (n : ℕ) (x v : Space d) :
    fderiv ℝ (weightedCoeff V n) x v =
      -∑ j ∈ Finset.range (n + 1), weightedCoeff V (n - j) x * ⟪driftCoeff V x j, v⟫ := by
  let W := fun z => Real.exp (-rescaledPhase V z)
  let B : ℝ → Space d := fun t => gradient (fun y => rescaledPhase V (t, y)) x
  let L : Space d →L[ℝ] ℝ := -(innerSL ℝ v)
  have hL (u : Space d) : L u = -⟪u, v⟫ := by
    simp only [L, neg_apply, innerSL_apply_apply, real_inner_comm]
  have hA := (rescaledPhase_smooth V).1
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hA.neg.exp
  obtain ⟨hB, hcoeff⟩ := timeCoeff_drift V x
  have hD : (fun t => fderiv ℝ W (t, x) (0, v)) = fun t => W (t, x) * (L ∘ B) t := by
    funext t
    have h := ((hA.differentiable (by simp) (t, x)).hasFDerivAt.neg).exp
    change fderiv ℝ (fun z => Real.exp ((-rescaledPhase V) z)) (t, x) (0, v) =
      W (t, x) * L (B t)
    rw [h.fderiv, smul_apply, neg_apply, hL,
      ← fderiv_slice_snd_apply (hA.differentiable (by simp) (t, x)), ← inner_gradient_left]
    rfl
  have hcoeffL (j : ℕ) : timeCoeff (L ∘ B) j = -⟪driftCoeff V x j, v⟫ := by
    have h : iteratedDeriv j (L ∘ B) 0 = L (iteratedDeriv j B 0) := L.iteratedDeriv_comp_left
      ((hB.of_le (by simp) : ContDiff ℝ j B).contDiffAt (x := 0)) le_rfl
    calc
      _ = L (timeCoeff B j) := by simp only [timeCoeff, h, map_smul]
      _ = _ := by rw [congrFun hcoeff j, hL]
  have hWx : ContDiff ℝ (⊤ : ℕ∞) (fun t => W (t, x)) :=
    hW.comp₂ contDiff_id contDiff_const
  have hLB : ContDiff ℝ (⊤ : ℕ∞) (L ∘ B) := L.contDiff.comp hB
  rw [← show (fun y => timeCoeff (fun t => W (t, y)) n) = weightedCoeff V n from
      funext (timeCoeff_exp_neg_rescaledPhase V n),
    fderiv_timeCoeff hW, hD, timeCoeff_mul hWx hLB, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show timeCoeff (fun t => W (t, x)) (n - j) = weightedCoeff V (n - j) x from
      timeCoeff_exp_neg_rescaledPhase V _ x, hcoeffL, mul_neg]

/-- For any corrector sequence and Taylor order `l`, `exp(-modelPotential V) • current` has zero
spatial divergence at every point. -/
theorem divergence_current {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        ∀ l : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin d),
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun η => Real.exp (-modelPotential V η) •
              current (saddleCorrectorData V hS) p l η) ξ).toLinearMap = 0 := by
  obtain ⟨hS, hc⟩ := saddleGenerator_taylor_cancellation V
  obtain ⟨_, hg⟩ := hasGradientAt_correctorProfile V
  refine ⟨hS, fun p hp l ξ => ?_⟩
  let D := saddleCorrectorData V hS
  let h := correctorProfile D p
  let G := fun k => gradient (h k)
  let w := weightedCoeff V
  let b := driftCoeff V ξ
  have hG (k : ℕ) : Differentiable ℝ (G k) := by
    have heq : G k = fun x =>
        leadingProfileDeriv D.lam ⟪D.e, x⟫ • evalVec (correctorField D p k) x :=
      funext fun x => (hg p hp k x).gradient
    have hf : ContDiff ℝ 1 (fun x => leadingProfileDeriv D.lam ⟪D.e, x⟫) := by
      unfold leadingProfileDeriv
      change ContDiff ℝ 1 (fun x =>
        -(Real.sqrt (D.lam / (2 * Real.pi)) * Real.exp (-(D.lam * (innerSL ℝ D.e x) ^ 2 / 2))))
      fun_prop
    have hv : ContDiff ℝ 1 (evalVec (correctorField D p k)) :=
      (contDiff_piLp 2).mpr fun i => MvPolynomial.contDiff_eval_euclidean_algebraMap
        (𝕜 := ℝ) (k := 1) (correctorField D p k i)
    rw [heq]
    exact (hf.smul hv).differentiable one_ne_zero
  have hw (k : ℕ) : Differentiable ℝ (w k) := by
    have hp : ContDiff ℝ 1 (fun x : Space d => eval (WithLp.ofLp x)
        (weightPoly (jet V.U V.isEKPotential.smooth V.z) k)) :=
      MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1) _
    have hm : ContDiff ℝ 1 (modelPotential V) := (modelPotential_smooth V).of_le (by simp)
    exact (hm.neg.exp.mul hp).differentiable one_ne_zero
  have hfield : (fun η => Real.exp (-modelPotential V η) • current D p l η) =
      fun η => ∑ k ∈ Finset.range (l + 1), w (l - k) η • G k η := by
    funext η
    simp only [current, Finset.smul_sum, smul_smul, w, weightedCoeff, D, saddleCorrectorData, G, h]
  have htrace (k : ℕ) :
      LinearMap.trace ℝ (Space d) (fderiv ℝ (G k) ξ).toLinearMap = Δ (h k) ξ := by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  have hcancel (n : ℕ) (hn : n ≤ l) :
      Δ (h n) ξ = ∑ k ∈ Finset.range (n + 1), ⟪b (n - k), G k ξ⟫ := by
    rw [← Finset.sum_range_reflect (fun k => ⟪b (n - k), G k ξ⟫) (n + 1),
      sum_range_eq_zero_add_sum_Icc]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self]
    have hgen := (hc p hp l).2 n hn ξ
    rw [quadGenerator, sub_eq_zero] at hgen
    change Δ (h n) ξ - ⟪b 0, G n ξ⟫ =
      ∑ j ∈ Finset.Icc 1 n,
        ⟪evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) ξ,
          G (n - j) ξ⟫ at hgen
    have hpositive :
        (∑ j ∈ Finset.Icc 1 n, ⟪b (n - (n - j)), G (n - j) ξ⟫) =
          ∑ j ∈ Finset.Icc 1 n,
            ⟪evalVec (fun i => pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) ξ,
              G (n - j) ξ⟫ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hmem := Finset.mem_Icc.mp hj
      rw [Nat.sub_sub_self hmem.2]
      dsimp only [b, driftCoeff]
      rw [ite_eq_right (Nat.ne_of_gt hmem.1)]
    rw [hpositive]
    exact eq_add_of_sub_eq' hgen
  change LinearMap.trace ℝ (Space d)
    (fderiv ℝ (fun η => Real.exp (-modelPotential V η) • current D p l η) ξ).toLinearMap = 0
  rw [hfield, fderiv_fun_sum (A := fun k y => w (l - k) y • G k y)
    (fun k _ => (hw (l - k) ξ).smul (hG k ξ)),
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hdiv (k : ℕ) :
      LinearMap.trace ℝ (Space d) (fderiv ℝ (fun y => w (l - k) y • G k y) ξ).toLinearMap =
        w (l - k) ξ * Δ (h k) ξ -
          ∑ j ∈ Finset.range (l - k + 1), w (l - k - j) ξ * ⟪b j, G k ξ⟫ := by
    rw [TauCeti.trace_fderiv_smul (hw (l - k) ξ) (hG k ξ), htrace, sub_eq_add_neg]
    congr 1
    exact fderiv_weightedCoeff V (l - k) ξ (G k ξ)
  simp_rw [hdiv, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  let F := fun k j => w (l - k - j) ξ * ⟪b j, G k ξ⟫
  change (∑ n ∈ Finset.range (l + 1), w (l - n) ξ * Δ (h n) ξ) =
    ∑ k ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (l - k + 1), F k j
  calc
    _ = ∑ n ∈ Finset.range (l + 1), ∑ k ∈ Finset.range (n + 1), F k (n - k) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hcancel n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      dsimp only [F]
      rw [show l - k - (n - k) = l - n by omega]
    _ = _ := by
      rw [Finset.sum_range_diag_flip]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [show l + 1 - k = l - k + 1 by omega]

end EyringKramer.CorrectorAnalysis

end
