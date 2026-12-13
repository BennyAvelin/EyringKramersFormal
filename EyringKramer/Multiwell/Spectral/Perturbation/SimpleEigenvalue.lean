/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Perturbation.OrderedEigenvalue
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
import EyringKramer.Multiwell.Spectral.Perturbation.AdjugateEigenpair
import EyringKramer.Multiwell.Spectral.Perturbation.AnalyticImplicit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Spectrum

/-! # Perturbation bounds for increasing eigenvalues

Weyl's inequality bounds the movement of the increasing eigenvalues in the Euclidean
operator norm. For simple eigenvalues, polynomial approximations give compatible Taylor
coefficients.
-/

public section

namespace EyringKramer.Multiwell.Spectral

open Set Filter Matrix
open scoped Topology ContDiff
open scoped Matrix.Norms.Elementwise

/-- Weyl's inequality for the increasing eigenvalues of real symmetric matrices. -/
theorem Perturbation.ordered_eigenvalue_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℝ) (hX : X.IsSymm) (hY : Y.IsSymm)
    (k : Fin (Fintype.card I)) :
    |Perturbation.orderedEigenvalue X hX k - Perturbation.orderedEigenvalue Y hY k| ≤
      ‖(Matrix.toEuclideanLin (X - Y)).toContinuousLinearMap‖ := by
  simpa only [Perturbation.orderedEigenvalue, Matrix.IsHermitian.eigenvalues₀, map_sub] using
    LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hX))
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hY))
      finrank_euclideanSpace k.rev

set_option linter.unusedVariables false in
/-- The increasing eigenvalues differ from their initial values by at most a constant times `t`. -/
theorem Perturbation.simple_first_order {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (A₀ : Matrix I I ℝ) (bar : ℝ) (hbar : 0 < bar)
    (hA : ∀ t : ℝ, t ∈ Ioc 0 bar → (A t).IsSymm) (hA₀ : A₀.IsSymm)
    (AN : ℕ → ℝ → Matrix I I ℝ) (r error : ℕ → ℝ) (hr : ∀ N, 0 < r N)
    (hAN : ∀ N t, |t| < r N → (AN N t).IsSymm)
    (hanalytic : ∀ N, AnalyticOnNhd ℝ (AN N) (Ioo (-(r N)) (r N)))
    (hinitial : ∀ N, AN N 0 = A₀)
    (happrox : ∀ N t, t ∈ Ioc 0 bar → t < r N →
      ‖(Matrix.toEuclideanLin (A t - AN N t)).toContinuousLinearMap‖ ≤ error N * t ^ (N + 1))
    (hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Ioc 0 bar →
      ‖(Matrix.toEuclideanLin (A t)).toContinuousLinearMap‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (Fintype.card I)) (t : ℝ) (ht : t ∈ Ioc 0 bar),
      |Perturbation.orderedEigenvalue (A t) (hA t ht) k -
        Perturbation.orderedEigenvalue (A₀) (hA₀) k| ≤ C * t := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := I) (n := I)).trans
    LinearMap.toContinuousLinearMap
  have hdiff : DifferentiableAt ℝ (fun t => L (AN 0 t)) 0 :=
    L.toLinearMap.toContinuousLinearMap.differentiableAt.comp 0
      (hanalytic 0 0 ⟨neg_lt_zero.mpr (hr 0), hr 0⟩).differentiableAt
  obtain ⟨K, hK⟩ := hdiff.isBigO_sub.bound
  obtain ⟨s, hs, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp hK
  obtain ⟨B, hB⟩ := hbounded
  let δ := min s (r 0)
  have hδ : 0 < δ := lt_min hs (hr 0)
  let C := max 1 (max (error 0 + K) ((B + ‖L A₀‖) / δ))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro k t ht
  refine (Perturbation.ordered_eigenvalue_sub_le (A t) A₀ (hA t ht) hA₀ k).trans ?_
  change ‖L (A t - A₀)‖ ≤ C * t
  rw [map_sub]
  by_cases hnear : t < δ
  · have htr := hnear.trans_le (min_le_right s (r 0))
    have hball : t ∈ Metric.ball (0 : ℝ) s := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1] using
        hnear.trans_le (min_le_left s (r 0))
    have happ := happrox 0 t ht htr
    change ‖L (A t - AN 0 t)‖ ≤ error 0 * t ^ (0 + 1 : ℕ) at happ
    rw [map_sub, Nat.zero_add, pow_one] at happ
    have hvariation : ‖L (AN 0 t) - L A₀‖ ≤ K * t := by
      simpa only [hinitial 0, sub_zero, Real.norm_of_nonneg ht.1.le] using hlocal t hball
    calc
      ‖L (A t) - L A₀‖ ≤ ‖L (A t) - L (AN 0 t)‖ + ‖L (AN 0 t) - L A₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ error 0 * t + K * t := add_le_add happ hvariation
      _ = (error 0 + K) * t := (add_mul _ _ _).symm
      _ ≤ C * t := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) ht.1.le
  · have hbound : ‖L (A t)‖ ≤ B := hB t ht
    calc
      ‖L (A t) - L A₀‖ ≤ ‖L (A t)‖ + ‖L A₀‖ := norm_sub_le _ _
      _ ≤ B + ‖L A₀‖ := add_le_add hbound (le_refl _)
      _ = ((B + ‖L A₀‖) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ C * δ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hδ.le
      _ ≤ C * t := mul_le_mul_of_nonneg_left (le_of_not_gt hnear) hC.le

set_option linter.unusedVariables false in
/-- A simple increasing eigenvalue has an analytic eigenpair on each approximant. -/
theorem Perturbation.simple_analytic_eigenpair {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (A₀ : Matrix I I ℝ) (bar : ℝ) (hbar : 0 < bar)
    (hA : ∀ t : ℝ, t ∈ Ioc 0 bar → (A t).IsSymm) (hA₀ : A₀.IsSymm)
    (AN : ℕ → ℝ → Matrix I I ℝ) (r error : ℕ → ℝ) (hr : ∀ N, 0 < r N)
    (hAN : ∀ N t, |t| < r N → (AN N t).IsSymm)
    (hanalytic : ∀ N, AnalyticOnNhd ℝ (AN N) (Ioo (-(r N)) (r N)))
    (hinitial : ∀ N, AN N 0 = A₀)
    (happrox : ∀ N t, t ∈ Ioc 0 bar → t < r N →
      ‖(Matrix.toEuclideanLin (A t - AN N t)).toContinuousLinearMap‖ ≤ error N * t ^ (N + 1))
    (hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Ioc 0 bar →
      ‖(Matrix.toEuclideanLin (A t)).toContinuousLinearMap‖ ≤ B)
    (hI : 2 ≤ Fintype.card I) (k : Fin (Fintype.card I))
    (hsimple : ∀ j, Perturbation.orderedEigenvalue (A₀) (hA₀) j =
      Perturbation.orderedEigenvalue (A₀) (hA₀) k → j = k) :
    ∀ N, ∃ (δ : ℝ) (ell : ℝ → ℝ) (u : ℝ → I → ℝ), 0 < δ ∧ δ < r N ∧
      AnalyticOnNhd ℝ (ell) (Ioo (-(δ)) (δ)) ∧ AnalyticOnNhd ℝ (u) (Ioo (-(δ)) (δ)) ∧
      (ell) 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
      ∀ t : ℝ, |t| < δ → ∃ ht : |t| < r N,
        AN N t *ᵥ (u) t = (ell) t • (u) t ∧ (u) t ≠ 0 ∧
        (ell) t = Perturbation.orderedEigenvalue (AN N t) (hAN N t ht) k := by
  intro N
  have hinit := hinitial N
  subst A₀
  have hzero := hAN N 0 (by simpa only [abs_zero] using hr N)
  let ell₀ := Perturbation.orderedEigenvalue (AN N 0) hzero k
  let hH := Matrix.isHermitian_iff_isSymm.mpr hzero
  let i : I := Fintype.equivOfCardEq (Fintype.card_fin _) k.rev
  let u₀ : I → ℝ := ⇑(hH.eigenvectorBasis i)
  have hu₀ : u₀ ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have heigen : AN N 0 *ᵥ u₀ = ell₀ • u₀ := by
    simpa only [u₀, ell₀, Matrix.IsHermitian.eigenvalues, i, Equiv.symm_apply_apply,
      Perturbation.orderedEigenvalue] using hH.mulVec_eigenvectorBasis i
  obtain ⟨hderiv, _, d, η, hd, hdr, hη, e, _, _, hu, _, hlocal⟩ :=
    Perturbation.analytic_adjugate_eigenpair hI (AN N) (r N) (hr N) (hanalytic N) (hAN N)
      hzero k hsimple u₀ hu₀ heigen
  let u := fun t => (AN N t - e t • (1 : Matrix I I ℝ)).adjugate *ᵥ u₀
  let F : ℝ × ℝ → ℝ := fun p => (p.2 • (1 : Matrix I I ℝ) - AN N p.1).det
  have hdet (B : Matrix I I ℝ) (hB : B.IsSymm) :
      (Perturbation.orderedEigenvalue B hB k • (1 : Matrix I I ℝ) - B).det = 0 := by
    simpa only [Perturbation.orderedEigenvalue, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal, RCLike.ofReal_real_eq_id, id_eq] using
      (Matrix.isHermitian_iff_isSymm.mpr hB).det_scalar_eigenvalues₀_sub_eq_zero k.rev
  have hA0 := hanalytic N 0 ⟨neg_lt_zero.mpr (hr N), hr N⟩
  have hF : AnalyticAt ℝ F (0, ell₀) := by
    apply ContDiffAt.analyticAt
    apply ContDiffAt.matrix_det (n := ω)
    intro a b
    apply AnalyticAt.contDiffAt
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (analyticAt_snd.mul analyticAt_const).sub
      ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA0 a) b).comp_of_eq analyticAt_fst rfl)
  obtain ⟨s, _, hs, _, ell, hell, hell0, hroot⟩ :=
    Perturbation.analytic_implicit_root F ell₀ hF (hdet (AN N 0) hzero) hderiv
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := I) (n := I)).trans
    LinearMap.toContinuousLinearMap
  have hcont : ContinuousAt (fun t => L (AN N t - AN N 0)) 0 :=
    L.toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp
      (hA0.continuousAt.sub continuousAt_const)
  have hnorm : ∀ᶠ t in 𝓝 (0 : ℝ), ‖L (AN N t - AN N 0)‖ < η :=
    hcont.norm.eventually_lt continuousAt_const
      (by simpa only [sub_self, map_zero, norm_zero] using hη)
  have hellNear : ∀ᶠ t in 𝓝 (0 : ℝ), |ell t - ell₀| < η := by
    have hc := (hell 0 ⟨neg_lt_zero.mpr hs, hs⟩).continuousAt
    have hc' : ContinuousAt (fun t => |ell t - ell₀|) 0 :=
      (hc.sub continuousAt_const).abs
    exact hc'.eventually_lt continuousAt_const (by simpa only [hell0, sub_self, abs_zero] using hη)
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp (hnorm.and hellNear)
  let δ := min (min d s) b
  have hδd : δ ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hδs : δ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ, ell, u, lt_min (lt_min hd hs) hb, hδd.trans_lt hdr,
    hell.mono (Ioo_subset_Ioo (neg_le_neg hδs) hδs),
    hu.mono (Ioo_subset_Ioo (neg_le_neg hδd) hδd), hell0, ?_⟩
  intro t ht
  have htd := ht.trans_le hδd
  have htr := htd.trans hdr
  have htball : t ∈ Metric.ball (0 : ℝ) b := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht.trans_le (min_le_right _ _)
  obtain ⟨hsmall, hclose⟩ := hball htball
  obtain ⟨_, hvec, hnonzero, _, hunique⟩ := hlocal t htd
  have hmatch : ell t = e t :=
    (hunique (ell t) hclose).mp (hroot t (ht.trans_le hδs)).2.1
  have hw := Perturbation.ordered_eigenvalue_sub_le (AN N t) (AN N 0) (hAN N t htr) hzero k
  have hordered : Perturbation.orderedEigenvalue (AN N t) (hAN N t htr) k = e t :=
    (hunique _ (hw.trans_lt hsmall)).mp (hdet (AN N t) (hAN N t htr))
  refine ⟨htr, ?_, hnonzero, hmatch.trans hordered.symm⟩
  rw [hmatch]
  exact hvec

private theorem scalar_jet_eq {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) {N : ℕ}
    (hfg : (fun t => f t - g t) =O[𝓝[>] 0] (fun t => t ^ (N + 1)))
    {n : ℕ} (hn : n ≤ N) : iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have ha := hf.fun_sub hg
  have hord : (N + 1 : ℕ) ≤ analyticOrderAt (fun t => f t - g t) 0 := by
    by_contra! hlt
    have hne : analyticOrderAt (fun t => f t - g t) 0 ≠ ⊤ := ne_top_of_lt hlt
    have hm : analyticOrderNatAt (fun t => f t - g t) 0 < N + 1 := by
      exact_mod_cast (Nat.cast_analyticOrderNatAt hne).trans_lt hlt
    have htheta := (ha.isTheta_pow_sub hne).mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [sub_zero] at htheta
    have hsmall := hfg.trans_isLittleO
      ((Asymptotics.isLittleO_pow_pow hm).mono nhdsWithin_le_nhds)
    have hnonzero : ∃ᶠ t : ℝ in 𝓝[>] 0,
        t ^ analyticOrderNatAt (fun t => f t - g t) 0 ≠ 0 := by
      apply Filter.Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero _ (ne_of_gt ht)
    exact Asymptotics.isLittleO_irrefl hnonzero
      (htheta.symm.isBigO.trans_isLittleO hsmall)
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp hord n
    (Nat.lt_succ_of_le hn)
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt] at hz
  exact sub_eq_zero.mp hz

private theorem scalar_taylor_remainder {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (N : ℕ) :
    (fun t => f t - ∑ n ∈ Finset.range (N + 1),
      iteratedDeriv n f 0 / (n.factorial : ℝ) * t ^ n) =O[𝓝 0]
        (fun t => t ^ (N + 1)) := by
  simpa only [zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul, mul_comm, ← norm_pow, Asymptotics.isBigO_norm_right] using
    hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (N + 1)

private theorem scalar_ordered_eigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Unique I] (X : Matrix I I ℝ) (hX : X.IsSymm) (k : Fin (Fintype.card I))
    (i : I) : Perturbation.orderedEigenvalue X hX k = X i i := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hX
  have hd := hH.det_eq_prod_eigenvalues
  simp only [Matrix.det_unique, Fintype.prod_unique, RCLike.ofReal_real_eq_id,
    id_eq] at hd
  have hk : hH.eigenvalues default = Perturbation.orderedEigenvalue X hX k := by
    unfold Matrix.IsHermitian.eigenvalues Perturbation.orderedEigenvalue
    congr 1
    exact Fin.ext (by have := k.isLt; have := Fintype.card_unique (α := I); omega)
  rw [hk] at hd
  simpa only [Subsingleton.elim (default : I) i] using hd.symm

set_option linter.unusedVariables false in
/-- In dimension one, the analytic branches are the sole entries of the approximants. -/
theorem Perturbation.simple_scalar {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (A₀ : Matrix I I ℝ) (bar : ℝ) (hbar : 0 < bar)
    (hA : ∀ t : ℝ, t ∈ Ioc 0 bar → (A t).IsSymm) (hA₀ : A₀.IsSymm)
    (AN : ℕ → ℝ → Matrix I I ℝ) (r error : ℕ → ℝ) (hr : ∀ N, 0 < r N)
    (hAN : ∀ N t, |t| < r N → (AN N t).IsSymm)
    (hanalytic : ∀ N, AnalyticOnNhd ℝ (AN N) (Ioo (-(r N)) (r N)))
    (hinitial : ∀ N, AN N 0 = A₀)
    (happrox : ∀ N t, t ∈ Ioc 0 bar → t < r N →
      ‖(Matrix.toEuclideanLin (A t - AN N t)).toContinuousLinearMap‖ ≤
        error N * t ^ (N + 1))
    (hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Ioc 0 bar →
      ‖(Matrix.toEuclideanLin (A t)).toContinuousLinearMap‖ ≤ B)
    (hI : Fintype.card I = 1) (k : Fin (Fintype.card I)) :
    ∃ i : I, ∃ (b : ℕ → ℝ) (δ : ℕ → ℝ),
      let ell := fun N t => AN N t i i
      let u := fun (_ : ℕ) (_ : ℝ) (_ : I) => (1 : ℝ)
      b 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
      (∀ N, 0 < δ N ∧ δ N < r N ∧
        AnalyticOnNhd ℝ (ell N) (Ioo (-(δ N)) (δ N)) ∧
        AnalyticOnNhd ℝ (u N) (Ioo (-(δ N)) (δ N)) ∧
        (ell N) 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
        ∀ t : ℝ, |t| < δ N → ∃ ht : |t| < r N,
          AN N t *ᵥ (u N) t = (ell N) t • (u N) t ∧ (u N) t ≠ 0 ∧
          (ell N) t = Perturbation.orderedEigenvalue (AN N t) (hAN N t ht) k) ∧
      (∀ N n, n ≤ N → iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) = b n) ∧
      (∀ N, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
        ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
          |Perturbation.orderedEigenvalue (A t) (hA t ht) k - ell N t| ≤
            C * t ^ (N + 1)) ∧
      ∀ N, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
        ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
          |Perturbation.orderedEigenvalue (A t) (hA t ht) k -
            ∑ n ∈ Finset.range (N + 1), b n * t ^ n| ≤ C * t ^ (N + 1) := by
  classical
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hI
  let : Unique I := inst
  let i : I := default
  let ell : ℕ → ℝ → ℝ := fun N t => AN N t i i
  let b : ℕ → ℝ := fun n => iteratedDeriv n (ell n) 0 / (n.factorial : ℝ)
  let δ : ℕ → ℝ := fun N => r N / 2
  have han N : AnalyticOnNhd ℝ (ell N) (Ioo (-(r N)) (r N)) :=
    analyticOnNhd_pi_iff.mp (analyticOnNhd_pi_iff.mp (hanalytic N) i) i
  have han0 N : AnalyticAt ℝ (ell N) 0 :=
    han N 0 ⟨neg_lt_zero.mpr (hr N), hr N⟩
  have hz N : ell N 0 = Perturbation.orderedEigenvalue A₀ hA₀ k := by
    dsimp only [ell]
    rw [hinitial N, scalar_ordered_eigenvalue A₀ hA₀ k i]
  have hO N : (fun t => A t i i - ell N t) =O[𝓝[>] 0]
      (fun t => t ^ (N + 1)) := by
    apply Asymptotics.IsBigOWith.isBigO (c := error N)
    apply Asymptotics.IsBigOWith.of_bound
    filter_upwards [Ioo_mem_nhdsGT hbar, Ioo_mem_nhdsGT (hr N)] with t htb htr
    have ht : t ∈ Ioc 0 bar := ⟨htb.1, htb.2.le⟩
    have ht' : |t| < r N := by
      rw [abs_of_pos htb.1]
      exact htr.2
    have hw := (Perturbation.ordered_eigenvalue_sub_le (A t) (AN N t)
      (hA t ht) (hAN N t ht') k).trans (happrox N t ht htr.2)
    rw [scalar_ordered_eigenvalue (A t) (hA t ht) k i,
      scalar_ordered_eigenvalue (AN N t) (hAN N t ht') k i] at hw
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos htb.1 (N + 1))] using hw
  have hcoh N n (hn : n ≤ N) : iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) = b n := by
    have hp : (fun t : ℝ => t ^ (N + 1)) =O[𝓝[>] 0] (fun t => t ^ (n + 1)) := by
      rcases hn.eq_or_lt with heq | hlt
      · subst N
        exact Asymptotics.isBigO_refl _ _
      · exact (Asymptotics.isLittleO_pow_pow (Nat.succ_lt_succ hlt)).isBigO.mono
          nhdsWithin_le_nhds
    have hdiff := (hO n).sub ((hO N).trans hp)
    have hdiff' : (fun t => ell N t - ell n t) =O[𝓝[>] 0]
        (fun t => t ^ (n + 1)) := by
      convert hdiff using 1
      ext t
      ring
    exact congrArg (fun x : ℝ => x / (n.factorial : ℝ))
      (scalar_jet_eq (han0 N) (han0 n) hdiff' (le_refl n))
  have htransfer (f : ℝ → ℝ) (N : ℕ)
      (hf : (fun t => A t i i - f t) =O[𝓝[>] 0] (fun t => t ^ (N + 1))) :
      ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
        ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
          |Perturbation.orderedEigenvalue (A t) (hA t ht) k - f t| ≤ C * t ^ (N + 1) := by
    obtain ⟨C, hC, hbound⟩ := hf.exists_pos
    obtain ⟨s, hs, hlocal⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hbound.bound
    refine ⟨C, min s bar, hC, lt_min hs hbar, min_le_right _ _, ?_⟩
    intro t ht htη
    rw [scalar_ordered_eigenvalue (A t) (hA t ht) k i]
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs,
      abs_of_pos (pow_pos ht.1 (N + 1))] using
      hlocal ⟨ht.1, htη.trans (min_le_left _ _)⟩
  refine ⟨i, b, δ, ?_, ?_, hcoh, fun N => htransfer (ell N) N (hO N), ?_⟩
  · simpa only [b, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hz 0
  · intro N
    have hδ : 0 < δ N := half_pos (hr N)
    have hδr : δ N < r N := half_lt_self (hr N)
    refine ⟨hδ, hδr, (han N).mono ?_, ?_, hz N, ?_⟩
    · intro t ht
      exact ⟨(neg_lt_neg hδr).trans ht.1, ht.2.trans hδr⟩
    · exact analyticOnNhd_const
    · intro t ht
      refine ⟨ht.trans hδr, ?_, ?_, ?_⟩
      · ext j
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, mul_one,
          Pi.smul_apply, smul_eq_mul]
        rw [Subsingleton.elim j i, Subsingleton.elim (default : I) i]
      · intro hzero
        have hone := congrFun hzero i
        norm_num at hone
      · exact (scalar_ordered_eigenvalue (AN N t) (hAN N t (ht.trans hδr)) k i).symm
  · intro N
    apply htransfer (fun t => ∑ n ∈ Finset.range (N + 1), b n * t ^ n) N
    have hrem := (scalar_taylor_remainder (han0 N) N).mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hsum : (fun t => ∑ n ∈ Finset.range (N + 1),
        iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) * t ^ n) =
        (fun t => ∑ n ∈ Finset.range (N + 1), b n * t ^ n) := by
      funext t
      apply Finset.sum_congr rfl
      intro n hn
      rw [hcoh N n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    have hrem' := hrem.congr_left fun t => by rw [congrFun hsum t]
    convert (hO N).add hrem' using 1
    ext t
    ring

/-- The analytic branches of a simple eigenvalue have compatible Taylor coefficients. -/
theorem Perturbation.simple_coefficient_coherence {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (A₀ : Matrix I I ℝ) (bar : ℝ) (hbar : 0 < bar)
    (hA : ∀ t : ℝ, t ∈ Ioc 0 bar → (A t).IsSymm) (hA₀ : A₀.IsSymm)
    (AN : ℕ → ℝ → Matrix I I ℝ) (r error : ℕ → ℝ) (hr : ∀ N, 0 < r N)
    (hAN : ∀ N t, |t| < r N → (AN N t).IsSymm)
    (hanalytic : ∀ N, AnalyticOnNhd ℝ (AN N) (Ioo (-(r N)) (r N)))
    (hinitial : ∀ N, AN N 0 = A₀)
    (happrox : ∀ N t, t ∈ Ioc 0 bar → t < r N →
      ‖(Matrix.toEuclideanLin (A t - AN N t)).toContinuousLinearMap‖ ≤ error N * t ^ (N + 1))
    (hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Ioc 0 bar →
      ‖(Matrix.toEuclideanLin (A t)).toContinuousLinearMap‖ ≤ B)
    (hI : 2 ≤ Fintype.card I) (k : Fin (Fintype.card I))
    (hsimple : ∀ j, Perturbation.orderedEigenvalue (A₀) (hA₀) j =
      Perturbation.orderedEigenvalue (A₀) (hA₀) k → j = k) :
    ∃ (b : ℕ → ℝ) (δ : ℕ → ℝ) (ell : ℕ → ℝ → ℝ) (u : ℕ → ℝ → I → ℝ),
      b 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
      (∀ N, 0 < δ N ∧ δ N < r N ∧
        AnalyticOnNhd ℝ (ell N) (Ioo (-(δ N)) (δ N)) ∧
        AnalyticOnNhd ℝ (u N) (Ioo (-(δ N)) (δ N)) ∧
        (ell N) 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
        ∀ t : ℝ, |t| < δ N → ∃ ht : |t| < r N,
          AN N t *ᵥ (u N) t = (ell N) t • (u N) t ∧ (u N) t ≠ 0 ∧
          (ell N) t = Perturbation.orderedEigenvalue (AN N t) (hAN N t ht) k) ∧
      (∀ N n, n ≤ N → iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) = b n) ∧
      (∀ N, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
        ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
          |Perturbation.orderedEigenvalue (A t) (hA t ht) k - ell N t| ≤ C * t ^ (N + 1)) ∧
      ∀ N, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
        ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
          |Perturbation.orderedEigenvalue (A t) (hA t ht) k -
            ∑ n ∈ Finset.range (N + 1), b n * t ^ n| ≤ C * t ^ (N + 1) := by
  choose δ ell u hbranch using
    Perturbation.simple_analytic_eigenpair A A₀ bar hbar hA hA₀ AN r error hr hAN
      hanalytic hinitial happrox hbounded hI k hsimple
  let b : ℕ → ℝ := fun n => iteratedDeriv n (ell n) 0 / (n.factorial : ℝ)
  let value (t : ℝ) : ℝ :=
    if ht : t ∈ Ioc 0 bar then Perturbation.orderedEigenvalue (A t) (hA t ht) k else 0
  have hvalue (t : ℝ) (ht : t ∈ Ioc 0 bar) :
      value t = Perturbation.orderedEigenvalue (A t) (hA t ht) k := dite_eq_left ht
  have han0 N : AnalyticAt ℝ (ell N) 0 :=
    (hbranch N).2.2.1 0 ⟨neg_lt_zero.mpr (hbranch N).1, (hbranch N).1⟩
  have hO N : (fun t => value t - ell N t) =O[𝓝[>] 0] (fun t => t ^ (N + 1)) := by
    apply Asymptotics.IsBigOWith.isBigO (c := error N)
    apply Asymptotics.IsBigOWith.of_bound
    filter_upwards [Ioo_mem_nhdsGT hbar, Ioo_mem_nhdsGT (hbranch N).1] with t htb htd
    have ht : t ∈ Ioc 0 bar := ⟨htb.1, htb.2.le⟩
    obtain ⟨htr, _, _, hmatch⟩ :=
      (hbranch N).2.2.2.2.2 t (by simpa only [abs_of_pos htd.1] using htd.2)
    have hw := (Perturbation.ordered_eigenvalue_sub_le (A t) (AN N t)
      (hA t ht) (hAN N t htr) k).trans (happrox N t ht ((le_abs_self t).trans_lt htr))
    simpa only [hvalue t ht, hmatch, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 (N + 1))]
      using hw
  have hcoh N n (hn : n ≤ N) : iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) = b n := by
    have hp : (fun t : ℝ => t ^ (N + 1)) =O[𝓝[>] 0] (fun t => t ^ (n + 1)) := by
      rcases hn.eq_or_lt with heq | hlt
      · subst N
        exact Asymptotics.isBigO_refl _ _
      · exact (Asymptotics.isLittleO_pow_pow (Nat.succ_lt_succ hlt)).isBigO.mono
          nhdsWithin_le_nhds
    have hdiff : (fun t => ell N t - ell n t) =O[𝓝[>] 0] (fun t => t ^ (n + 1)) :=
      ((hO n).sub ((hO N).trans hp)).congr_left fun t => by
        change (value t - ell n t) - (value t - ell N t) = ell N t - ell n t
        ring
    exact congrArg (fun x : ℝ => x / (n.factorial : ℝ))
      (scalar_jet_eq (han0 N) (han0 n) hdiff (le_refl n))
  have htransfer (f : ℝ → ℝ) (N : ℕ)
      (hf : (fun t => value t - f t) =O[𝓝[>] 0] (fun t => t ^ (N + 1))) :
      ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
        ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
          |Perturbation.orderedEigenvalue (A t) (hA t ht) k - f t| ≤ C * t ^ (N + 1) := by
    obtain ⟨C, hC, hbound⟩ := hf.exists_pos
    obtain ⟨s, hs, hlocal⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hbound.bound
    refine ⟨C, min s bar, hC, lt_min hs hbar, min_le_right _ _, ?_⟩
    intro t ht htη
    simpa only [Set.mem_ofPred_eq, hvalue t ht, Real.norm_eq_abs,
      abs_of_pos (pow_pos ht.1 (N + 1))] using
      hlocal ⟨ht.1, htη.trans (min_le_left _ _)⟩
  refine ⟨b, δ, ell, u, ?_, hbranch, hcoh, fun N => htransfer (ell N) N (hO N), ?_⟩
  · simpa only [b, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
      (hbranch 0).2.2.2.2.1
  · intro N
    apply htransfer (fun t => ∑ n ∈ Finset.range (N + 1), b n * t ^ n) N
    have hrem := (scalar_taylor_remainder (han0 N) N).mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hsum (t : ℝ) : (∑ n ∈ Finset.range (N + 1),
        iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) * t ^ n) =
        ∑ n ∈ Finset.range (N + 1), b n * t ^ n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hcoh N n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    exact ((hO N).add (hrem.congr_left fun t => by rw [hsum t])).congr_left
      fun t => sub_add_sub_cancel _ _ _

set_option linter.unusedVariables false in
/-- Simple ordered eigenvalues admit coherent asymptotic expansions to every order. -/
theorem Perturbation.simple_eigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (A₀ : Matrix I I ℝ) (bar : ℝ) (hbar : 0 < bar)
    (hA : ∀ t : ℝ, t ∈ Ioc 0 bar → (A t).IsSymm) (hA₀ : A₀.IsSymm)
    (AN : ℕ → ℝ → Matrix I I ℝ) (r error : ℕ → ℝ) (hr : ∀ N, 0 < r N)
    (hAN : ∀ N t, |t| < r N → (AN N t).IsSymm)
    (hanalytic : ∀ N, AnalyticOnNhd ℝ (AN N) (Ioo (-(r N)) (r N)))
    (hinitial : ∀ N, AN N 0 = A₀)
    (happrox : ∀ N t, t ∈ Ioc 0 bar → t < r N →
      ‖(Matrix.toEuclideanLin (A t - AN N t)).toContinuousLinearMap‖ ≤ error N * t ^ (N + 1))
    (hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Ioc 0 bar →
      ‖(Matrix.toEuclideanLin (A t)).toContinuousLinearMap‖ ≤ B) :
    (∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (Fintype.card I)) (t : ℝ) (ht : t ∈ Ioc 0 bar),
      |Perturbation.orderedEigenvalue (A t) (hA t ht) k -
        Perturbation.orderedEigenvalue (A₀) (hA₀) k| ≤ C * t) ∧
      ∀ (k : Fin (Fintype.card I))
        (hsimple : ∀ j, Perturbation.orderedEigenvalue (A₀) (hA₀) j =
          Perturbation.orderedEigenvalue (A₀) (hA₀) k → j = k),
        ∃ (b : ℕ → ℝ) (δ : ℕ → ℝ) (ell : ℕ → ℝ → ℝ) (u : ℕ → ℝ → I → ℝ),
          b 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
          (∀ N, 0 < δ N ∧ δ N < r N ∧
            AnalyticOnNhd ℝ (ell N) (Ioo (-(δ N)) (δ N)) ∧
            AnalyticOnNhd ℝ (u N) (Ioo (-(δ N)) (δ N)) ∧
            (ell N) 0 = Perturbation.orderedEigenvalue (A₀) (hA₀) k ∧
            ∀ t : ℝ, |t| < δ N → ∃ ht : |t| < r N,
              AN N t *ᵥ (u N) t = (ell N) t • (u N) t ∧ (u N) t ≠ 0 ∧
              (ell N) t = Perturbation.orderedEigenvalue (AN N t) (hAN N t ht) k) ∧
          (∀ N n, n ≤ N → iteratedDeriv n (ell N) 0 / (n.factorial : ℝ) = b n) ∧
          (∀ N, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
            ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
              |Perturbation.orderedEigenvalue (A t) (hA t ht) k - ell N t| ≤ C * t ^ (N + 1)) ∧
          ∀ N, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ bar ∧
            ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 bar, t ≤ η →
              |Perturbation.orderedEigenvalue (A t) (hA t ht) k -
                ∑ n ∈ Finset.range (N + 1), b n * t ^ n| ≤ C * t ^ (N + 1) := by
  constructor
  · exact Perturbation.simple_first_order A A₀ bar hbar hA hA₀ AN r error hr hAN
      hanalytic hinitial happrox hbounded
  · intro k hsimple
    by_cases hI : Fintype.card I = 1
    · obtain ⟨i, b, δ, hbranch⟩ :=
        Perturbation.simple_scalar A A₀ bar hbar hA hA₀ AN r error hr hAN
          hanalytic hinitial happrox hbounded hI k
      exact ⟨b, δ, (fun N t => AN N t i i), (fun _ _ _ => 1), hbranch⟩
    · have hdim : 2 ≤ Fintype.card I := by
        have hk := k.isLt
        omega
      exact Perturbation.simple_coefficient_coherence A A₀ bar hbar hA hA₀ AN r error hr hAN
        hanalytic hinitial happrox hbounded hdim k hsimple

end EyringKramer.Multiwell.Spectral
