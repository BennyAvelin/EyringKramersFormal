/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
public import EyringKramer.Multiwell.Hierarchy.Analytic.MinimumAverages
public import EyringKramer.Multiwell.Hierarchy.Analytic.SquareBounds
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers

import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Hierarchy.Analytic.LocalizationPatches
import EyringKramer.Multiwell.Hierarchy.Geometry.MinimumFlow
import EyringKramer.Multiwell.Hierarchy.Analytic.PinnedEnergySpace
import EyringKramer.Multiwell.Hierarchy.Comparison.CompactLabels
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Spectral.Analytic.GaussianBounds
import EyringKramer.Multiwell.Spectral.Local.CubeChains
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Quadratic normalization and weighted energy localization -/

public section

open Filter Metric Set Topology MeasureTheory
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Noise Point)

/-- Normalize the cutoffs of a finite localization cover to obtain a smooth quadratic
partition of unity with a uniform gradient bound. -/
theorem exists_normalized_localizers {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (R : ℝ) (n : ℕ) (K O : Fin n → Set (Point d)) (ext : Point d → ℝ)
    (hcover : (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ K i ⊆ O i ∧ IsCompact (closure (O i))) ∧
      Metric.closedBall (0 : Point d) (R + 1) ⊆ ⋃ i, K i ∧
      (∀ i, (∃ m : Minimum U, closure (O i) ⊆ Metric.ball m.val (A.radius m)) ∨
        (∃ b : ℝ, 0 < b ∧ ∀ x ∈ closure (O i), b ≤ ‖gradient U.U x‖) ∨
        (∃ (e : Point d) (γ : ℝ), ‖e‖ = 1 ∧ 0 < γ ∧
          ∀ x ∈ closure (O i), directionalCurvature U e x ≤ -γ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) ext ∧ (∀ x, ext x ∈ Icc 0 1) ∧
      tsupport ext ⊆ {x | R ≤ ‖x‖} ∧ EqOn ext 1 {x | R + 1 ≤ ‖x‖}) :
    ∃ (b : Fin n → Point d → ℝ) (ζ : Option (Fin n) → Point d → ℝ) (c C : ℝ),
      0 < c ∧ 0 < C ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i) ∧ tsupport (b i) ⊆ O i ∧ EqOn (b i) 1 (K i) ∧
        HasCompactSupport (b i) ∧ ∀ x, b i x ∈ Icc 0 1) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ζ i) ∧ ∀ x, ‖gradient (ζ i) x‖ ≤ C) ∧
      (∀ i, tsupport (ζ (some i)) ⊆ O i) ∧ tsupport (ζ none) ⊆ tsupport ext ∧
      ∀ x, let s := (ext x) ^ 2 + ∑ i, (b i x) ^ 2;
        c ≤ s ∧ ζ none x = ext x / Real.sqrt s ∧
          (∀ i, ζ (some i) x = b i x / Real.sqrt s) ∧ ∑ i, (ζ i x) ^ 2 = 1 := by
  classical
  obtain ⟨hpatch, hcore, _, hext, _, _, hplateau⟩ := hcover
  obtain ⟨W, b, _, _, hb, _⟩ := compact_label_bumps K O
    (fun i => (hpatch i).1) (fun i => (hpatch i).2.1) (fun i => (hpatch i).2.2.1)
  have hbump (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (b i) ∧ tsupport (b i) ⊆ O i ∧
      EqOn (b i) 1 (K i) ∧ HasCompactSupport (b i) ∧ ∀ x, b i x ∈ Icc 0 1 := by
    obtain ⟨_, hKW, _, _, hsmooth, hcompact, hsupp, hone, hrange⟩ := hb i
    exact ⟨hsmooth, hsupp, hone.mono hKW, hcompact, fun x => (hrange x).1⟩
  let a (i : Option (Fin n)) : Point d → ℝ := i.elim ext b
  let s (x : Point d) : ℝ := (ext x) ^ 2 + ∑ i, (b i x) ^ 2
  have hsum (x : Point d) : ∑ i, (a i x) ^ 2 = s x := Fintype.sum_option _
  have hs (x : Point d) : 1 ≤ s x := by
    by_cases hx : x ∈ closedBall (0 : Point d) (R + 1)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcore hx)
      have hle : (b i x) ^ 2 ≤ ∑ j, (b j x) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (b j x)) (Finset.mem_univ i)
      rw [(hbump i).2.2.1 hi, Pi.one_apply, one_pow] at hle
      exact hle.trans (le_add_of_nonneg_left (sq_nonneg (ext x)))
    · have h : ext x = 1 := hplateau (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hx))
      simpa only [s, h, one_pow, le_add_iff_nonneg_right] using
        (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (b i x))
  have hspos (x : Point d) : 0 < s x := zero_lt_one.trans_le (hs x)
  have hsdiff : ContDiff ℝ (⊤ : ℕ∞) s :=
    (hext.pow 2).add (ContDiff.sum fun i _ => (hbump i).1.pow 2)
  let ζ (i : Option (Fin n)) (x : Point d) : ℝ := a i x / Real.sqrt (s x)
  have hζ (i : Option (Fin n)) : ContDiff ℝ (⊤ : ℕ∞) (ζ i) := by
    have ha : ContDiff ℝ (⊤ : ℕ∞) (a i) := by cases i; exacts [hext, (hbump _).1]
    exact ha.div (hsdiff.sqrt fun x => (hspos x).ne')
      (fun x => (Real.sqrt_pos.2 (hspos x)).ne')
  have hsupport (i : Option (Fin n)) : tsupport (ζ i) ⊆ tsupport (a i) := by
    simpa only [ζ, div_eq_mul_inv] using
      (tsupport_mul_subset_left (f := a i) (g := fun x => (Real.sqrt (s x))⁻¹))
  -- The localizers are constant on the complement of this common compact set.
  let S := closedBall (0 : Point d) (R + 1) ∪ ⋃ i, tsupport (b i)
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).union (isCompact_iUnion fun i => (hbump i).2.2.2.1)
  have hgrad_zero (i : Option (Fin n)) (x : Point d) (hx : x ∉ S) : gradient (ζ i) x = 0 := by
    have hloc : ζ i =ᶠ[𝓝 x] fun _ => i.elim (1 : ℝ) (fun _ => 0) := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have he : ext y = 1 := hplateau <| le_of_not_ge fun h =>
        hy (Or.inl (mem_closedBall_zero_iff.mpr h))
      have hz (j : Fin n) : b j y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hj => hy (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))
      have hs_one : s y = 1 := by
        simp only [s, he, hz, one_pow, zero_pow (by decide : 2 ≠ 0),
          Finset.sum_const_zero, add_zero]
      cases i <;> simp only [ζ, a, Option.elim_none, Option.elim_some, he, hz, hs_one,
        Real.sqrt_one, div_one]
    rw [hloc.gradient_eq, gradient_fun_const]
  let g (x : Point d) : ℝ := ∑ i, ‖gradient (ζ i) x‖
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((hζ i).continuous_gradient (by simp)).norm
  obtain ⟨M, hM⟩ := hS.bddAbove_image hg.continuousOn
  refine ⟨b, ζ, 1, max M 1, zero_lt_one, zero_lt_one.trans_le (le_max_right M 1), hbump,
    ?_, fun i => (hsupport (some i)).trans (hbump i).2.1, hsupport none, ?_⟩
  · intro i
    refine ⟨hζ i, fun x => ?_⟩
    by_cases hx : x ∈ S
    · calc
        ‖gradient (ζ i) x‖ ≤ g x :=
          Finset.single_le_sum (fun j _ => norm_nonneg (gradient (ζ j) x)) (Finset.mem_univ i)
        _ ≤ M := hM (mem_image_of_mem g hx)
        _ ≤ max M 1 := le_max_left M 1
    · rw [hgrad_zero i x hx, norm_zero]
      exact zero_le_one.trans (le_max_right M 1)
  · intro x
    refine ⟨hs x, rfl, fun _ => rfl, ?_⟩
    simp only [ζ, div_pow, ← Finset.sum_div, hsum, Real.sq_sqrt (hspos x).le,
      div_self (hspos x).ne']

/-- The quadratic partition localizes weighted Sobolev pairs with the exact gradient error. -/
theorem weighted_quadratic_partition_identity {d : ℕ} (U : MorsePotential d)
    {I : Type} [Fintype I] (O : I → Set (Point d)) (ζ : I → Point d → ℝ)
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ζ i) ∧ tsupport (ζ i) ⊆ O i)
    (hbound : ∃ C : ℝ, ∀ i x, ‖gradient (ζ i) x‖ ≤ C)
    (hunit : ∀ x, ∑ i, (ζ i x) ^ 2 = 1) (ε : Noise)
    (f : Point d → ℝ) (g : Point d → Point d) (hf : MemWeightedH1 U.U ε f g) :
    let w : I → Point d → ℝ := fun i x => ζ i x * f x
    let wg : I → Point d → Point d :=
      fun i x => ζ i x • g x + f x • gradient (ζ i) x
    (∀ i, MemWeightedH1 U.U ε (w i) (wg i) ∧ tsupport (w i) ⊆ O i) ∧
      (∑ i, gibbsEnergy U.U ε (wg i) (wg i)) = gibbsEnergy U.U ε g g +
        (ε : ℝ) * (∫ x, (f x) ^ 2 * (∑ i, ‖gradient (ζ i) x‖ ^ 2) ∂gibbs U.U ε) := by
  classical
  dsimp only
  obtain ⟨C, hC⟩ := hbound
  have hζ (i : I) (x : Point d) : |ζ i x| ≤ 1 := by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (ζ j x))
      (Finset.mem_univ i)
    rw [hunit] at hle
    exact (sq_le_one_iff_abs_le_one _).mp hle
  have hpair (i : I) : MemWeightedH1 U.U ε (fun x => ζ i x * f x)
      (fun x => ζ i x • g x + f x • gradient (ζ i) x) :=
    weightedPair_smoothMultiplier U ε (ζ i) f g hf (hs i).1
      ⟨max 1 C, fun x => ⟨(hζ i x).trans (le_max_left _ _),
        (hC i x).trans (le_max_right _ _)⟩⟩
  refine ⟨fun i => ⟨hpair i, (tsupport_mul_subset_left.trans (hs i).2)⟩, ?_⟩
  have hcross (x : Point d) :
      ∑ i, ζ i x * ⟪gradient (ζ i) x, g x⟫ = 0 := by
    simpa only [inner_gradient_left] using
      TauCeti.sum_mul_fderiv_apply_eq_zero_of_sum_sq_eventuallyEq_const
        (A := Finset.univ) (J := ζ)
        (fun i _ => ((hs i).1.differentiable (by simp)).differentiableAt)
        (Filter.Eventually.of_forall hunit) (g x)
  have hpoint (x : Point d) :
      (∑ i, ‖ζ i x • g x + f x • gradient (ζ i) x‖ ^ 2) =
        ‖g x‖ ^ 2 + (f x) ^ 2 * ∑ i, ‖gradient (ζ i) x‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    simp only [Finset.sum_add_distrib]
    have heach (i : I) : 2 * (f x * (ζ i x * ⟪g x, gradient (ζ i) x⟫)) =
        (2 * f x) * (ζ i x * ⟪gradient (ζ i) x, g x⟫) := by
      rw [real_inner_comm (g x)]
      ring
    simp_rw [heach]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hunit x, hcross x]
    ring
  have hgi : Integrable (fun x => ‖g x‖ ^ 2) (gibbs U.U ε) :=
    hf.2.2.norm.integrable_sq
  have hwi (i : I) :
      Integrable (fun x => ‖ζ i x • g x + f x • gradient (ζ i) x‖ ^ 2)
        (gibbs U.U ε) := (hpair i).2.2.norm.integrable_sq
  have herr : Integrable (fun x => (f x) ^ 2 * ∑ i, ‖gradient (ζ i) x‖ ^ 2)
      (gibbs U.U ε) := by
    have hsum := (integrable_finsetSum Finset.univ (fun i _ => hwi i)).sub hgi
    refine hsum.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [hpoint x]
    ring
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hwi i)]
  simp_rw [hpoint]
  rw [integral_add hgi herr, mul_add]

/-- A zero volume mean on a shrinking minimum cube gives a uniform Gibbs energy bound. -/
theorem zero_mean_minimum_cube_estimate {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (L : ℝ) (hL : 0 < L) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      ∀ m : Minimum U, ∀ (f : Point d → ℝ) (g : Point d → Point d),
        MemWeightedH1 U.U ε f g → minimumAverages (U := U) L hL ε f m = 0 →
        (∫ x in (minimumCube m L hL ε).set, (f x) ^ 2 ∂gibbs U.U ε) ≤
          C * gibbsEnergyOn U.U ε (minimumCube m L hL ε).set g g := by
  obtain ⟨hd, hsmooth, _⟩ := standing_potential_and_noise U
  have hC2 : ContDiff ℝ 2 U.U := hsmooth.of_le (by norm_num)
  obtain ⟨δ, hδ, hδone, hfit⟩ := minimum_cubes_fit A L hL
  let Λ (m : Minimum U) := (1 / 2 : ℝ) * sSup
    ((fun x => ‖iteratedFDeriv ℝ 2 U.U x‖) '' closedBall m.val (A.radius m))
  obtain ⟨M, hM⟩ := Finite.bddAbove_range Λ
  let K := max M 0 * (((d : ℝ) + 1) * L) ^ 2
  let P := (d : ℝ) / 2 * (2 * L) ^ 2
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨Real.exp (2 * K) * P, δ, mul_pos (Real.exp_pos _) hP, hδ, hδone, ?_⟩
  intro ε hε m f g hf hmean
  let Q := minimumCube m L hL ε
  let B := closedBall m.val (A.radius m)
  have hQB : Q.set ⊆ B :=
    (subset_closure.trans (hfit ε hε m)).trans ball_subset_closedBall
  have hm : IsLocalMin U.U m.val := by
    simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.val_mem_minima
  have hcrit : fderiv ℝ U.U m.val = 0 := hm.fderiv_eq_zero
  have hneg : fderiv ℝ (-U.U) m.val = 0 := by rw [fderiv_neg, hcrit, neg_zero]
  -- The two Taylor bounds use the same Hessian norm.
  have hosc (x : Point d) (hx : x ∈ Q.set) : |U.U x - U.U m.val| ≤ K * (ε : ℝ) := by
    have hupper : U.U x ≤ U.U m.val + Λ m * ‖x - m.val‖ ^ 2 :=
      Spectral.Analytic.taylor_upper_at_critical hd U.U hC2 m.val hcrit
        (A.radius m) (A.radius_pos m).le x (hQB hx)
    have hlower : -U.U x ≤ -U.U m.val + Λ m * ‖x - m.val‖ ^ 2 := by
      simpa only [Λ, iteratedFDeriv_neg_apply, norm_neg, Pi.neg_apply] using
        (Spectral.Analytic.taylor_upper_at_critical hd (-U.U) hC2.neg m.val hneg
          (A.radius m) (A.radius_pos m).le x (hQB hx))
    have hdist : ‖x - m.val‖ ≤ ((d : ℝ) + 1) * (L * Real.sqrt (ε : ℝ)) := by
      change ‖x - Q.center‖ ≤ ((d : ℝ) + 1) * Q.radius
      simpa only [Metric.mem_closedBall, dist_eq_norm] using Poisson.cube_subset_closedBall Q hx
    have hsq : ‖x - m.val‖ ^ 2 ≤ (((d : ℝ) + 1) * L) ^ 2 * (ε : ℝ) := by
      rw [← Real.sq_sqrt ε.property.1.le, ← mul_pow, mul_assoc]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    calc
      _ ≤ Λ m * ‖x - m.val‖ ^ 2 := abs_le.mpr
        ⟨by linarith only [hlower], by linarith only [hupper]⟩
      _ ≤ max M 0 * ‖x - m.val‖ ^ 2 := mul_le_mul_of_nonneg_right
        ((hM (mem_range_self m)).trans (le_max_left _ _)) (sq_nonneg _)
      _ ≤ K * (ε : ℝ) := by
        dsimp only [K]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (le_max_right _ _)
  let b := -U.U m.val / (ε : ℝ)
  have hweight (x : Point d) (hx : x ∈ Q.set) :
      Real.exp (b - K) ≤ Real.exp (-U.U x / (ε : ℝ)) ∧
        Real.exp (-U.U x / (ε : ℝ)) ≤ Real.exp (b + K) := by
    have hscaled : |(U.U m.val - U.U x) / (ε : ℝ)| ≤ K := by
      rw [abs_div, abs_of_pos ε.property.1, abs_sub_comm, div_le_iff₀ ε.property.1]
      exact hosc x hx
    have heq : -U.U x / (ε : ℝ) = b + (U.U m.val - U.U x) / (ε : ℝ) := by
      dsimp only [b]; ring
    rw [heq, Real.exp_le_exp, Real.exp_le_exp]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hscaled
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  let ν := volume.restrict Q.set
  let μ := (gibbs U.U ε).restrict Q.set
  have hQ : MeasurableSet Q.set := (Poisson.cube_isOpen Q).measurableSet
  have hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (-U.U x / (ε : ℝ)))) := by
    exact restrict_withDensity hQ _
  have hμle : μ ≤ ENNReal.ofReal (Real.exp (b + K)) • ν := by
    rw [hμ, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hQ] with x hx
    exact ENNReal.ofReal_le_ofReal (hweight x hx).2
  have hμge : ENNReal.ofReal (Real.exp (b - K)) • ν ≤ μ := by
    rw [hμ, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hQ] with x hx
    exact ENNReal.ofReal_le_ofReal (hweight x hx).1
  have hlocal := (weightedPair_volumeLocalH1 U ε f g hf).2
  have hfν : Integrable (fun x => (f x) ^ 2) ν :=
    ((hlocal.2 B (isCompact_closedBall _ _) (subset_univ _)).1.mono_measure
      (Measure.restrict_mono_set _ hQB)).integrable_sq
  have hgμ : Integrable (fun x => ‖g x‖ ^ 2) μ := hf.2.2.norm.integrable_sq.integrableOn
  have hmass : (∫ x, (f x) ^ 2 ∂μ) ≤ Real.exp (b + K) * (∫ x, (f x) ^ 2 ∂ν) := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using
      integral_mono_measure hμle (ae_of_all _ fun x => sq_nonneg (f x))
        (hfν.smul_measure ENNReal.ofReal_ne_top)
  have hgrad : Real.exp (b - K) * (∫ x, ‖g x‖ ^ 2 ∂ν) ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using
      integral_mono_measure hμge (ae_of_all _ fun x => sq_nonneg ‖g x‖) hgμ
  have hside : (2 * Q.radius) ^ 2 = (2 * L) ^ 2 * (ε : ℝ) := by
    change (2 * (L * Real.sqrt (ε : ℝ))) ^ 2 = _
    rw [← mul_assoc, mul_pow, Real.sq_sqrt ε.property.1.le]
  have hpoincare : (∫ x, (f x) ^ 2 ∂ν) ≤ (P * (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂ν) := by
    change Comparison.referenceMean Q.set f = 0 at hmean
    simpa only [hmean, sub_zero, hside, ← mul_assoc, P] using
      Spectral.cube_poincare_sharp hd Q f g hlocal
  -- The density at the center cancels in the ratio of the two bounds.
  have hexp : Real.exp (b + K) = Real.exp (2 * K) * Real.exp (b - K) := by
    rw [← Real.exp_add, show b + K = 2 * K + (b - K) by ring]
  rw [gibbsEnergyOn]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ ≤ Real.exp (b + K) * ((P * (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂ν)) :=
      hmass.trans (mul_le_mul_of_nonneg_left hpoincare (Real.exp_pos _).le)
    _ = (Real.exp (2 * K) * P * (ε : ℝ)) *
        (Real.exp (b - K) * (∫ x, ‖g x‖ ^ 2 ∂ν)) := by rw [hexp]; ring
    _ ≤ (Real.exp (2 * K) * P * (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hgrad
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le hP.le) ε.property.1.le)
    _ = _ := mul_assoc _ _ _

private theorem gapbound_ball_bounds {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    ∃ c M : Minimum U → ℝ, ∀ m, 0 < c m ∧ 0 ≤ M m ∧
      ∀ x ∈ closedBall m.val (A.radius m),
        c m * ‖x - m.val‖ ≤ ‖gradient U.U x‖ ∧ |Δ U.U x| ≤ M m := by
  have hC2 : ContDiff ℝ 2 U.U := U.smooth.of_le (by norm_num)
  have hball (m : Minimum U) : ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      ∀ x ∈ closedBall m.val (A.radius m),
        c * ‖x - m.val‖ ≤ ‖gradient U.U x‖ ∧ |Δ U.U x| ≤ M := by
    obtain ⟨c, hc, hH⟩ := A.convex m
    obtain ⟨M, hM⟩ := (isCompact_closedBall m.val (A.radius m)).bddAbove_image
      hC2.continuous_laplacian.abs.continuousOn
    refine ⟨c, max M 0, hc, le_max_right _ _, fun x hx => ⟨?_, ?_⟩⟩
    · have hm : IsLocalMin U.U m.val := by
        simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.property
      have hrad := radial_gradient_bound_of_curvature U.U U.smooth m.val hm
        (A.radius m) c (A.radius_pos m) hc hH x hx
      have hCS := real_inner_le_norm (x - m.val) (gradient U.U x)
      by_cases hz : ‖x - m.val‖ = 0
      · rw [hz, mul_zero]; exact norm_nonneg _
      · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
          (by nlinarith only [hrad, hCS])
    · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  choose c M h using hball
  exact ⟨c, M, h⟩

private theorem gapbound_width {d : ℕ} {U : MorsePotential d}
    (c M : Minimum U → ℝ) (hc : ∀ m, 0 < c m) (hM : ∀ m, 0 ≤ M m) :
    ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      ∀ m, 1 ≤ (c m) ^ 2 * L ^ 2 / 4 - M m / 2 := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun m => 2 * Real.sqrt (1 + M m / 2) / c m)
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun L hL m => ?_⟩
  have hb : 2 * Real.sqrt (1 + M m / 2) ≤ c m * L := by
    have := (div_le_iff₀ (hc m)).mp
      ((hB (mem_range_self m)).trans ((le_max_left _ _).trans hL))
    simpa only [mul_comm L] using this
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt (1 + M m / 2)) hb 2
  rw [mul_pow, Real.sq_sqrt (by linarith only [hM m])] at hsq
  nlinarith only [hsq]

/-- Zero averages on sufficiently wide shrinking cubes give a uniform positive energy gap. -/
theorem zero_minimum_averages_gap {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) :
    ∃ L₀ > (0 : ℝ), ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
        ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
          minimumAverages (U := U) L hL ε f = 0 →
          (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤ C * gibbsEnergy U.U ε g g := by
  classical
  obtain ⟨c, M, hcurv⟩ := gapbound_ball_bounds A
  obtain ⟨L₀, hL₀, hwidth⟩ := gapbound_width c M (fun m => (hcurv m).1)
    (fun m => (hcurv m).2.1)
  refine ⟨L₀, hL₀, fun L hL hlarge => ?_⟩
  obtain ⟨δm, hδm, hδmone, hmin⟩ := minimum_patch_energy_lower A c M hcurv L hL
    (hwidth L hlarge)
  obtain ⟨Cq, δq, hCq, hδq, _, hcube⟩ := zero_mean_minimum_cube_estimate A L hL
  obtain ⟨R₀, hR₀, hout⟩ := weighted_gradient_square_bound U
  let oneNoise : Noise := ⟨1, zero_lt_one, le_rfl⟩
  obtain ⟨R, _, hR, n, K, O, ext, hcover⟩ := exists_localization_cover A R₀
    (zero_lt_one.trans_le hR₀) (fun x hx => by
      simpa only [effectivePotential, oneNoise, mul_one] using (hout oneNoise).1 x hx)
  obtain ⟨b, ζ, _, G, _, hG, _, hζ, hsupp, hext, hunit⟩ :=
    exists_normalized_localizers A R n K O ext hcover
  let V : Option (Fin n) → Set (Point d) := fun i => i.elim {x | R₀ ≤ ‖x‖} O
  have hsub : ∀ i, tsupport (ζ i) ⊆ V i := by
    rintro (_ | i)
    · exact hext.trans (hcover.2.2.2.2.2.1.trans fun _ hx => hR.trans hx)
    · exact hsupp i
  have hsum (x : Point d) : ∑ i, (ζ i x) ^ 2 = 1 := (hunit x).2.2.2
  have habs (i : Option (Fin n)) (x : Point d) : |ζ i x| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (ζ j x))
      (Finset.mem_univ i)
    rwa [hsum] at this
  let w (i : Option (Fin n)) (f : Point d → ℝ) (x : Point d) := ζ i x * f x
  let wg (i : Option (Fin n)) (f : Point d → ℝ) (g : Point d → Point d) (x : Point d) :=
    ζ i x • g x + f x • gradient (ζ i) x
  have hpair (i : Option (Fin n)) (ε : Noise) (f : Point d → ℝ)
      (g : Point d → Point d) (hf : MemWeightedH1 U.U ε f g) :
      MemWeightedH1 U.U ε (w i f) (wg i f g) ∧ tsupport (w i f) ⊆ V i :=
    (weighted_quadratic_partition_identity U V ζ (fun i => ⟨(hζ i).1, hsub i⟩)
      ⟨G, fun i => (hζ i).2⟩ hsum ε f g hf).1 i
  have hpatch (i : Option (Fin n)) : ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ f g, MemWeightedH1 U.U ε f g →
        minimumAverages (U := U) L hL ε f = 0 →
        (∫ x, (w i f x) ^ 2 ∂gibbs U.U ε) ≤
          B * (gibbsEnergy U.U ε (wg i f g) (wg i f g) + gibbsEnergy U.U ε g g) := by
    cases i with
    | none =>
      refine ⟨1, 1, zero_lt_one, zero_lt_one, le_rfl, fun ε _ f g hf _ => ?_⟩
      have hw := ((hout ε).2.2 (w none f) (wg none f g)
        (hpair none ε f g hf).1).2.2 (hpair none ε f g hf).2
      have hE := Spectral.gibbsEnergy_self_nonneg U ε g
      simpa only [one_mul] using hw.trans (le_add_of_nonneg_right hE)
    | some i =>
      rcases hcover.2.2.1 i with hm | hr | hn
      · obtain ⟨m, hm⟩ := hm
        let D := (1 + M m / 2) * Cq
        have hD : 0 ≤ D := mul_nonneg (by linarith only [(hcurv m).2.1]) hCq.le
        refine ⟨1 + D, min δm δq, by positivity, lt_min hδm hδq,
          (min_le_left _ _).trans hδmone, ?_⟩
        intro ε hε f g hf hz
        have hw := hpair (some i) ε f g hf
        have hs : tsupport (w (some i) f) ⊆ closedBall m.val (A.radius m) :=
          hw.2.trans (subset_closure.trans (hm.trans ball_subset_closedBall))
        have hp := hmin ε (hε.trans (min_le_left _ _)) m _ _ hw.1 hs
        have hz' : minimumAverages (U := U) L hL ε f m = 0 := congrFun hz m
        have hq := hcube ε (hε.trans (min_le_right _ _)) m f g hf hz'
        have hE := Spectral.gibbsEnergy_self_nonneg U ε g
        have hW := Spectral.gibbsEnergy_self_nonneg U ε (wg (some i) f g)
        have hlocal : gibbsEnergyOn U.U ε (minimumCube m L hL ε).set g g ≤
            gibbsEnergy U.U ε g g := by
          simp only [gibbsEnergyOn, gibbsEnergy, real_inner_self_eq_norm_sq]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hf.2.2.norm.integrable_sq
              (ae_of_all _ fun x => sq_nonneg ‖g x‖)) ε.property.1.le
        have hmass : (∫ x in (minimumCube m L hL ε).set,
            (w (some i) f x) ^ 2 ∂gibbs U.U ε) ≤
            ∫ x in (minimumCube m L hL ε).set, (f x) ^ 2 ∂gibbs U.U ε := by
          apply integral_mono hw.1.2.1.integrable_sq.integrableOn
            hf.2.1.integrable_sq.integrableOn
          intro x
          dsimp only [w]
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            ((sq_le_one_iff_abs_le_one _).mpr (habs (some i) x))
        have hb : (∫ x, (w (some i) f x) ^ 2 ∂gibbs U.U ε) ≤
            gibbsEnergy U.U ε (wg (some i) f g) (wg (some i) f g) +
              D * gibbsEnergy U.U ε g g := by
          have hcoef : 0 ≤ 1 + M m / 2 := by linarith only [(hcurv m).2.1]
          have hcore := mul_le_mul_of_nonneg_left (hmass.trans (hq.trans
            (mul_le_mul_of_nonneg_left hlocal hCq.le))) hcoef
          have hb := hp.trans (add_le_add (le_refl _) hcore)
          simpa only [D, mul_assoc] using hb
        nlinarith only [hb, mul_nonneg hD hW, hE]
      · obtain ⟨a, ha, hr⟩ := hr
        obtain ⟨δ, hδ, hδone, hreg⟩ := regular_patch_energy_lower U (closure (O i))
          (hcover.1 i).2.2.2 (fun x hx hz => by
            have hg : gradient U.U x = 0 := TauCeti.gradient_eq_zero_iff.mpr hz
            have := hr x hx
            rw [hg, norm_zero] at this
            exact (not_le_of_gt ha) this)
        refine ⟨1, δ, zero_lt_one, hδ, hδone, fun ε hε f g hf _ => ?_⟩
        have hw := hpair (some i) ε f g hf
        have hb := (hreg ε hε).2 _ _ hw.1 (hw.2.trans subset_closure)
        simpa only [one_mul] using
          hb.trans (le_add_of_nonneg_right (Spectral.gibbsEnergy_self_nonneg U ε g))
      · obtain ⟨e, γ, he, hγ, hn⟩ := hn
        refine ⟨1 / γ, 1, div_pos zero_lt_one hγ, zero_lt_one, le_rfl,
          fun ε _ f g hf _ => ?_⟩
        have hw := hpair (some i) ε f g hf
        have hs : HasCompactSupport (w (some i) f) :=
          (hcover.1 i).2.2.2.of_isClosed_subset (isClosed_tsupport _)
            (hw.2.trans subset_closure)
        have hb := negative_patch_energy_lower U (O i) (hcover.1 i).2.1 e he γ hγ
          (fun x hx => hn x (subset_closure hx)) ε _ _ hw.1 hs hw.2
        have hb' := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm γ] using hb)
        calc
          _ ≤ gibbsEnergy U.U ε (wg (some i) f g) (wg (some i) f g) / γ := hb'
          _ ≤ _ := by
            rw [one_div, div_eq_mul_inv, mul_comm _ γ⁻¹]
            exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (Spectral.gibbsEnergy_self_nonneg U ε g))
              (inv_nonneg.mpr hγ.le)
  choose B δ hB hδ hδone hpatch using hpatch
  obtain ⟨T, hT⟩ := Finite.bddAbove_range B
  let P := max T 1
  have hP : 0 < P := zero_lt_one.trans_le (le_max_right _ _)
  have hBP (i) : B i ≤ P := (hT (mem_range_self i)).trans (le_max_left _ _)
  obtain ⟨δ₀, hδ₀, hδall⟩ := (finite_range δ).isCompact.exists_forall_le'
    continuous_id.continuousOn (fun _ hx => by obtain ⟨i, rfl⟩ := hx; exact hδ i)
  let N := (Fintype.card (Option (Fin n)) : ℝ)
  let J := N * G ^ 2
  have hJ : 0 < J := mul_pos (by dsimp only [N]; positivity) (sq_pos_of_pos hG)
  let δ₁ := min 1 (min δ₀ (1 / (2 * P * J)))
  refine ⟨2 * P * (1 + N), δ₁, by positivity,
    lt_min zero_lt_one (lt_min hδ₀ (by positivity)), min_le_left _ _, ?_⟩
  intro ε hε f g hf hz
  have hsmall : (ε : ℝ) ≤ 1 / (2 * P * J) :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεall (i) : (ε : ℝ) ≤ δ i := hε.trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (hδall _ (mem_range_self i))))
  have hW (i) := Spectral.gibbsEnergy_self_nonneg U ε (wg i f g)
  have hE := Spectral.gibbsEnergy_self_nonneg U ε g
  have hmass : (∫ x, (f x) ^ 2 ∂gibbs U.U ε) =
      ∑ i, ∫ x, (w i f x) ^ 2 ∂gibbs U.U ε := by
    rw [← integral_finsetSum _ (fun i _ => (hpair i ε f g hf).1.2.1.integrable_sq)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [w, mul_pow, ← Finset.sum_mul, hsum, one_mul]
  have hbound := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    (hpatch i ε (hεall i) f g hf hz).trans
      (mul_le_mul_of_nonneg_right (hBP i) (add_nonneg (hW i) hE)))
  rw [← hmass, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hbound
  have hid := (weighted_quadratic_partition_identity U V ζ
    (fun i => ⟨(hζ i).1, hsub i⟩) ⟨G, fun i => (hζ i).2⟩ hsum ε f g hf).2
  have herror : (∫ x, (f x) ^ 2 * ∑ i, ‖gradient (ζ i) x‖ ^ 2 ∂gibbs U.U ε) ≤
      J * (∫ x, (f x) ^ 2 ∂gibbs U.U ε) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (hf.2.1.integrable_sq.const_mul J) (ae_of_all _ fun x => ?_)
    have hs : ∑ i, ‖gradient (ζ i) x‖ ^ 2 ≤ J := by
      calc
        _ ≤ ∑ _ : Option (Fin n), G ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) ((hζ i).2 x) 2
        _ = J := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, J, N]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (mul_comm _ _)
  rw [hid] at hbound
  have herr := mul_le_mul_of_nonneg_left herror ε.property.1.le
  have htotal := hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl _) herr) (le_refl _)) hP.le)
  have habsorb : P * (ε : ℝ) * J ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * P * J)).mp hsmall
    nlinarith only [this]
  have hmnonneg : 0 ≤ ∫ x, (f x) ^ 2 ∂gibbs U.U ε :=
    integral_nonneg fun _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right habsorb hmnonneg
  change (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤
    P * (gibbsEnergy U.U ε g g + (ε : ℝ) *
      (J * (∫ x, (f x) ^ 2 ∂gibbs U.U ε)) + N * gibbsEnergy U.U ε g g) at htotal
  nlinarith only [htotal, this]

end EyringKramer.Multiwell.Hierarchy
