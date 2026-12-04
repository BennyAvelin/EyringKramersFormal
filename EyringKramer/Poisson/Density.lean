/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.WeightedSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Basic

import EyringKramer.Poisson.Integration
import EyringKramer.Poisson.Sobolev
import EyringKramer.Setting.Assumptions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Smooth cutoffs and radial approximation

Compact sets admit smooth cutoffs inside any prescribed open neighborhood. Radial cutoffs
are obtained by composing the smooth transition with an affine function of the squared norm.
Dilating a fixed radial cutoff gives a gradient bound of order `1 / (n + 1)`.
Multiplication preserves the weighted terminal subspaces and converges in both `L²` components.
After truncation, local zero-trace approximation and mollification give smooth approximants
supported outside the terminals.
-/

public noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Poisson

-- Reuse the closed scalar-action instance in the cutoff derivative and product estimates.
private local instance (priority := 1100) instContinuousSMulDensityEuclideanSpace (d : ℕ) :
    ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)) := inferInstance

private theorem bounded_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, ‖gradient f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hs.fderiv ℝ).norm
  refine ⟨C, fun x => ?_⟩
  simpa only [gradient, LinearIsometryEquiv.norm_map] using hC (mem_range_self x)

/-- A compact set in an open neighborhood admits a smooth cutoff supported in the neighborhood
and equal to one near the compact set. For `0 < R < S`, there is also a smooth radial cutoff
equal to one on the closed ball of radius `R` and zero at radii at least `S`, with globally
bounded gradient. Both cutoffs have compact support and values in `[0, 1]`. -/
theorem smooth_cutoffs {d : ℕ} :
    (∀ (K O : Set (EuclideanSpace ℝ (Fin d))), IsCompact K → IsOpen O → K ⊆ O →
      ∃ θ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ O ∧
          (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ ∀ᶠ x in 𝓝ˢ K, θ x = 1) ∧
    ∀ R S : ℝ, 0 < R → R < S → ∃ θ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ R → θ x = 1) ∧
        (∀ x, S ≤ ‖x‖ → θ x = 0) ∧
        (∀ x y, ‖x‖ = ‖y‖ → θ x = θ y) ∧
        ∃ C : ℝ, ∀ x, ‖gradient θ x‖ ≤ C := by
  constructor
  · intro K O hK hO hKO
    obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
    obtain ⟨M, hM, hKM, hML⟩ := exists_compact_between hK isOpen_interior hKL
    obtain ⟨θ, hθ, hθrange, hθsupp, hθone⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
        isOpen_interior hM.isClosed hML
    have hθL : tsupport θ ⊆ L := by
      apply closure_minimal _ hL.isClosed
      rw [hθsupp]
      exact interior_subset
    refine ⟨θ, hθ, hL.of_isClosed_subset (isClosed_tsupport θ) hθL,
      hθL.trans hLO, fun x => hθrange (mem_range_self x), ?_⟩
    have hMK : M ∈ 𝓝ˢ K := subset_interior_iff_mem_nhdsSet.mp hKM
    filter_upwards [hMK] with x hx
    exact (hθone x).mp hx
  · intro R S hR hRS
    have hden : 0 < S ^ 2 - R ^ 2 := by
      nlinarith only [hR, hRS, sq_nonneg (S - R)]
    let θ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Real.smoothTransition ((S ^ 2 - ‖x‖ ^ 2) / (S ^ 2 - R ^ 2))
    have hθ : ContDiff ℝ (⊤ : ℕ∞) θ :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
    have hzero : ∀ x, S ≤ ‖x‖ → θ x = 0 := by
      intro x hx
      apply Real.smoothTransition.zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ hden.le
      nlinarith only [hR, hRS, hx, norm_nonneg x]
    have hsupp : tsupport θ ⊆ Metric.closedBall 0 S := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hx (hzero x (le_of_not_ge h))
    have hcompact : HasCompactSupport θ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) S).of_isClosed_subset
        (isClosed_tsupport θ) hsupp
    refine ⟨θ, hθ, hcompact, fun x =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ?_, hzero, ?_, bounded_gradient hθ hcompact⟩
    · intro x hx
      apply Real.smoothTransition.one_of_one_le
      apply (one_le_div hden).mpr
      nlinarith only [hx, norm_nonneg x, hR]
    · intro x y hxy
      simp only [θ, hxy]

private theorem isWeakGradient_mul {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    IsWeakGradient (fun x => θ x * u x)
      (fun x => θ x • g x + u x • gradient θ x) := by
  apply isWeakGradient_iff_hasWeakFDerivOn_top.mpr
  simpa only [smul_eq_mul] using
    (isWeakGradient_iff_hasWeakFDerivOn_top.mp hu).contDiff_smul_gradient hθ

private theorem tendsto_eLpNorm_two_zero {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {f : ℕ → X → F} {b : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : MemLp b 2 μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : MemLp (f n) 2 μ := hb.of_le (hf n) (hbound n)
  have hi : Integrable (fun x => ‖b x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb
  have hd (n : ℕ) : ∀ᵐ x ∂μ, ‖‖f n x‖ ^ 2‖ ≤ ‖b x‖ ^ 2 := by
    filter_upwards [hbound n] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f n x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hx.norm.pow 2)
  have hl := (dominated_integral_limit μ (fun n x => ‖f n x‖ ^ 2)
    (fun _ => 0) (fun x => ‖b x‖ ^ 2) (fun n => (hf n).norm.pow 2) hi hd hpoint).2
  simp only [integral_zero] at hl
  have ht := ENNReal.tendsto_ofReal
    (hl.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹))
  simp only [ENNReal.ofReal_zero] at ht
  convert ht using 1
  funext n
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hm n)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private theorem radial_sequence {d : ℕ} :
    ∃ θ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ n, ContDiff ℝ (⊤ : ℕ∞) (θ n) ∧ HasCompactSupport (θ n) ∧
        (∀ x, 0 ≤ θ n x ∧ θ n x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ (n : ℝ) → θ n x = 1) ∧
        (∀ x, 2 * ((n : ℝ) + 1) ≤ ‖x‖ → θ n x = 0) ∧
        (∀ x, ‖gradient (θ n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
        ∀ x y, ‖x‖ = ‖y‖ → θ n x = θ n y := by
  obtain ⟨ψ, hψ, hc, hr, h1, h0, hrad, K, hK⟩ :=
    (smooth_cutoffs (d := d)).2 1 2 (by norm_num) (by norm_num)
  let θ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x => ψ (((n : ℝ) + 1)⁻¹ • x)
  refine ⟨θ, |K| + 1, by positivity, fun n => ?_⟩
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn' : 0 ≤ ((n : ℝ) + 1)⁻¹ := (inv_pos.mpr hn).le
  have hnrm (x : EuclideanSpace ℝ (Fin d)) :
      ‖((n : ℝ) + 1)⁻¹ • x‖ = ‖x‖ / ((n : ℝ) + 1) := by
    rw [norm_smul, Real.norm_of_nonneg hn', div_eq_mul_inv, mul_comm]
  have hz : ∀ x, 2 * ((n : ℝ) + 1) ≤ ‖x‖ → θ n x = 0 := by
    intro x hx
    apply h0
    rw [hnrm, le_div_iff₀ hn]
    exact hx
  refine ⟨hψ.comp (contDiff_id.const_smul _), hc.comp_smul (inv_ne_zero hn.ne'),
    fun x => hr _, ?_, hz, ?_, ?_⟩
  · intro x hx
    apply h1
    rw [hnrm, div_le_iff₀ hn, one_mul]
    exact hx.trans (le_add_of_nonneg_right zero_le_one)
  · intro x
    have he : fderiv ℝ (θ n) x =
        ((n : ℝ) + 1)⁻¹ • fderiv ℝ ψ (((n : ℝ) + 1)⁻¹ • x) := by
      have hd := ((hψ.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹))).fderiv
      simpa only [Function.comp_def, Pi.smul_apply, id_eq, θ, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id] using hd
    have hk : ‖fderiv ℝ ψ (((n : ℝ) + 1)⁻¹ • x)‖ ≤ |K| + 1 := by
      have hh := hK (((n : ℝ) + 1)⁻¹ • x)
      simp only [gradient, LinearIsometryEquiv.norm_map] at hh
      exact hh.trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
    calc
      ‖gradient (θ n) x‖ = ‖fderiv ℝ (θ n) x‖ := by
        simp only [gradient, LinearIsometryEquiv.norm_map]
      _ = ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ ψ (((n : ℝ) + 1)⁻¹ • x)‖ := by
        rw [he, norm_smul, Real.norm_of_nonneg hn']
      _ ≤ ((n : ℝ) + 1)⁻¹ * (|K| + 1) := mul_le_mul_of_nonneg_left hk hn'
      _ = (|K| + 1) / ((n : ℝ) + 1) := by rw [div_eq_mul_inv, mul_comm]
  · intro x y hxy
    exact hrad _ _ (by rw [hnrm, hnrm, hxy])

private theorem memWeightedH1_mul {d : ℕ} {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hr : ∀ x, ‖θ x‖ ≤ 1) {C : ℝ}
    (hg : ∀ x, ‖gradient θ x‖ ≤ C) :
    MemWeightedH1 V ε (fun x => θ x * u x)
      (fun x => θ x • g x + u x • gradient θ x) := by
  have hdθ : Continuous (gradient θ) := hθ.continuous_gradient (by simp)
  refine ⟨isWeakGradient_mul hu.1 hθ,
    hu.2.1.of_le (hθ.continuous.aestronglyMeasurable.mul hu.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_), ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hr x) (norm_nonneg _)).trans_eq (one_mul _)
  · apply MemLp.add
    · apply hu.2.2.of_le
        (hθ.continuous.aestronglyMeasurable.smul hu.2.2.aestronglyMeasurable)
      filter_upwards with x
      rw [Pi.smul_apply', norm_smul]
      exact (mul_le_mul_of_nonneg_right (hr x) (norm_nonneg _)).trans_eq (one_mul _)
    · apply hu.2.1.of_le_mul (c := C)
        (hu.2.1.aestronglyMeasurable.smul hdθ.aestronglyMeasurable)
      filter_upwards with x
      rw [Pi.smul_apply', norm_smul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _)

/-- There is a sequence of smooth radial cutoffs with gradient bounded by `C / (n + 1)`
that works for every `ε ∈ (0, 1]`. Multiplication preserves `MemVB` and, when it holds,
`MemVD`. The truncated functions and their weak gradients converge in Gibbs-weighted `L²`. -/
theorem radial_cutoff_approximation {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ θ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, ∃ C : ℝ, 0 < C ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (θ n) ∧ HasCompactSupport (θ n) ∧
        (∀ x, 0 ≤ θ n x ∧ θ n x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ (n : ℝ) → θ n x = 1) ∧
        (∀ x, 2 * ((n : ℝ) + 1) ≤ ‖x‖ → θ n x = 0) ∧
        (∀ x, ‖gradient (θ n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
        ∀ x y, ‖x‖ = ‖y‖ → θ n x = θ n y) ∧
      ∀ ε : Ioc (0 : ℝ) 1,
        ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVB Tm ε u g →
        (∀ n, MemVB Tm ε (fun x => θ n x * u x)
          (fun x => θ n x • g x + u x • gradient (θ n) x)) ∧
        (MemVD Tm ε u g → ∀ n, MemVD Tm ε (fun x => θ n x * u x)
          (fun x => θ n x • g x + u x • gradient (θ n) x)) ∧
        Tendsto (fun n =>
          eLpNorm (fun x => θ n x * u x - u x) 2 (gibbs V ε) +
          eLpNorm (fun x => θ n x • g x + u x • gradient (θ n) x - g x)
            2 (gibbs V ε)) atTop (𝓝 0) := by
  obtain ⟨θ, C, hC, hθ⟩ := radial_sequence (d := d)
  have hr (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖θ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ((hθ n).2.2.1 x).1]
    exact ((hθ n).2.2.1 x).2
  have hg (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖gradient (θ n) x‖ ≤ C :=
    ((hθ n).2.2.2.2.2.1 x).trans
      (div_le_self hC.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
  have ht (x : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun n => θ n x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ((hθ n).2.2.2.1 x (hN.trans (by exact_mod_cast hn))).symm
  have hgt (x : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun n => gradient (θ n) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => (hθ n).2.2.2.2.2.1 x)
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  refine ⟨θ, C, hC, hθ, ?_⟩
  intro ε u g hu
  have hm (n : ℕ) : MemWeightedH1 V ε (fun x => θ n x * u x)
      (fun x => θ n x • g x + u x • gradient (θ n) x) :=
    memWeightedH1_mul hu.1 (hθ n).1 (hr n) (hg n)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨hm n, ?_⟩
    filter_upwards [hu.2] with x hx hB
    rw [hx hB, mul_zero]
  · intro hD n
    refine ⟨hm n, ?_, ?_⟩
    · filter_upwards [hD.2.1] with x hx hA
      rw [hx hA, mul_zero]
    · filter_upwards [hD.2.2] with x hx hB
      rw [hx hB, mul_zero]
  · have hmeas (n : ℕ) : AEStronglyMeasurable (gradient (θ n)) (gibbs V ε) :=
      ((hθ n).1.continuous_gradient (by simp)).aestronglyMeasurable
    have hl₁ : Tendsto (fun n => eLpNorm (fun x => θ n x * u x - u x)
        2 (gibbs V ε)) atTop (𝓝 0) := by
      apply tendsto_eLpNorm_two_zero
        (fun n => ((hθ n).1.continuous.aestronglyMeasurable.mul
          hu.1.2.1.aestronglyMeasurable).sub hu.1.2.1.aestronglyMeasurable)
        (hu.1.2.1.norm.const_mul 2)
      · intro n
        filter_upwards with x
        have hx : ‖θ n x * u x‖ ≤ ‖u x‖ := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hr n x) (norm_nonneg _)).trans_eq (one_mul _)
        calc
          ‖θ n x * u x - u x‖ ≤ ‖θ n x * u x‖ + ‖u x‖ := norm_sub_le _ _
          _ ≤ ‖u x‖ + ‖u x‖ := add_le_add hx le_rfl
          _ = ‖2 * ‖u x‖‖ := by
            rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg (u x)))]
            ring
      · filter_upwards with x
        simpa using ((ht x).mul_const (u x)).sub_const (u x)
    have hl₂ : Tendsto (fun n => eLpNorm
        (fun x => θ n x • g x + u x • gradient (θ n) x - g x)
        2 (gibbs V ε)) atTop (𝓝 0) := by
      apply tendsto_eLpNorm_two_zero
        (fun n => (((hθ n).1.continuous.aestronglyMeasurable.smul
          hu.1.2.2.aestronglyMeasurable).add
          (hu.1.2.1.aestronglyMeasurable.smul (hmeas n))).sub
            hu.1.2.2.aestronglyMeasurable)
        ((hu.1.2.2.norm.const_mul 2).add (hu.1.2.1.norm.const_mul C))
      · intro n
        filter_upwards with x
        have hx : ‖θ n x • g x‖ ≤ ‖g x‖ := by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right (hr n x) (norm_nonneg _)).trans_eq (one_mul _)
        have hy : ‖u x • gradient (θ n) x‖ ≤ ‖u x‖ * C := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hg n x) (norm_nonneg _)
        calc
          ‖θ n x • g x + u x • gradient (θ n) x - g x‖ ≤
              (‖θ n x • g x‖ + ‖u x • gradient (θ n) x‖) + ‖g x‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ (‖g x‖ + ‖u x‖ * C) + ‖g x‖ :=
            add_le_add (add_le_add hx hy) le_rfl
          _ = ‖2 * ‖g x‖ + C * ‖u x‖‖ := by
            rw [Real.norm_of_nonneg (add_nonneg
              (mul_nonneg (by norm_num) (norm_nonneg (g x)))
              (mul_nonneg hC.le (norm_nonneg (u x))))]
            ring
      · filter_upwards with x
        simpa using (((ht x).smul_const (g x)).add
          ((hgt x).const_smul (u x))).sub_const (g x)
    simpa only [add_zero] using hl₁.add hl₂

section ZeroTrace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private abbrev h1Seminorm (μ : Measure E) (u : E → ℝ) (g : E → E) : ℝ≥0∞ :=
  eLpNorm u 2 μ + eLpNorm g 2 μ

private theorem h1Seminorm_add_le (μ : Measure E) (u v : E → ℝ) (g h : E → E) :
    h1Seminorm μ (u + v) (g + h) ≤ h1Seminorm μ u g + h1Seminorm μ v h :=
  (add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le (by norm_num))).trans_eq
    (add_add_add_comm _ _ _ _)

private theorem h1Seminorm_sub_le (μ : Measure E) (u v w : E → ℝ) (g h k : E → E) :
    h1Seminorm μ (u - w) (g - k) ≤ h1Seminorm μ (u - v) (g - h) +
      h1Seminorm μ (v - w) (h - k) := by
  simpa only [sub_add_sub_cancel] using h1Seminorm_add_le μ (u - v) (v - w) (g - h) (h - k)

private abbrev cutoffGradient (θ u : E → ℝ) (g : E → E) : E → E :=
  θ • g + u • gradient θ

private theorem gibbs_le_smul_volume (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ gibbs V ε ≤ c • volume := by
  obtain ⟨a, ha, C, hC⟩ := (potential_assumptions V).quadratic_lower
  refine ⟨ENNReal.ofReal (Real.exp (C / ε)), ENNReal.ofReal_ne_top, ?_⟩
  rw [gibbs_eq_withDensity, ← withDensity_const]
  apply withDensity_mono
  filter_upwards with x
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (noise_pos ε).le
  linarith only [hC x, mul_nonneg ha.le (sq_nonneg ‖x‖)]

/-- Localizing the two Sobolev components only uses their norms on the cutoff's support. -/
private theorem cutoff_pair_estimate {θ : E → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hc : HasCompactSupport θ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {u : E → ℝ} {g : E → E},
      MemLp u 2 (volume.restrict (tsupport θ)) → MemLp g 2 (volume.restrict (tsupport θ)) →
      MemLp (θ * u) 2 volume ∧ MemLp (cutoffGradient θ u g) 2 volume ∧
        h1Seminorm volume (θ * u) (cutoffGradient θ u g) ≤
          C * h1Seminorm (volume.restrict (tsupport θ)) u g := by
  let S := tsupport θ
  let μ : Measure E := volume.restrict S
  have hS : MeasurableSet S := (isClosed_tsupport θ).measurableSet
  obtain ⟨A, hA⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨B, hB⟩ := bounded_gradient hθ hc
  have term_bound {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
      {f : E → F} {v : E → G} {M : ℝ} (hf : AEStronglyMeasurable f μ)
      (hv : MemLp v 2 μ) (hs : Function.support f ⊆ S)
      (h : ∀ x, ‖f x‖ ≤ M * ‖v x‖) :
      MemLp f 2 volume ∧ eLpNorm f 2 volume ≤ ENNReal.ofReal M * eLpNorm v 2 μ := by
    have hm := (hv.of_le_mul hf (.of_forall h)).of_restrict_of_support_subset
      hS.nullMeasurableSet hs
    refine ⟨hm, ?_⟩
    rw [← eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hs]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (.of_forall h) 2
  refine ⟨ENNReal.ofReal A + ENNReal.ofReal B,
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ?_⟩
  intro u g hu hg
  have hθm : AEStronglyMeasurable θ μ := hθ.continuous.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (gradient θ) μ :=
    (hθ.continuous_gradient (by simp)).aestronglyMeasurable
  have hvs : Function.support (θ * u) ⊆ S :=
    (subset_tsupport (θ * u)).trans (tsupport_mul_subset_left (f := θ) (g := u))
  obtain ⟨hv, hvle⟩ := term_bound (hθm.mul hu.aestronglyMeasurable) hu hvs (M := A)
    (fun x => by
      change ‖θ x * u x‖ ≤ A * ‖u x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _))
  obtain ⟨hg₁, hg₁le⟩ := term_bound (f := θ • g) (v := g)
    (hθm.smul hg.aestronglyMeasurable) hg
    ((subset_tsupport _).trans (tsupport_smul_subset_left θ g)) (M := A) (fun x => by
      rw [Pi.smul_apply', norm_smul]
      exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _))
  have hs : Function.support (u • gradient θ) ⊆ S := by
    intro x hx
    by_contra hxθ
    exact hx (by rw [Pi.smul_apply', TauCeti.gradient_of_notMem_tsupport hxθ, smul_zero])
  obtain ⟨hg₂, hg₂le⟩ := term_bound (hu.aestronglyMeasurable.smul hgm) hu hs (M := B)
    (fun x => by
      rw [Pi.smul_apply', norm_smul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
  refine ⟨hv, hg₁.add hg₂, ?_⟩
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm u 2 μ +
        (ENNReal.ofReal A * eLpNorm g 2 μ + ENNReal.ofReal B * eLpNorm u 2 μ) :=
      add_le_add hvle ((eLpNorm_add_le (by norm_num)).trans (add_le_add hg₁le hg₂le))
    _ = (ENNReal.ofReal A + ENNReal.ofReal B) * eLpNorm u 2 μ +
        ENNReal.ofReal A * eLpNorm g 2 μ := by
      rw [add_mul]
      ac_rfl
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      exact le_add_right le_rfl

private theorem exists_mollified_approximation {W : Opens E} {u : E → ℝ} {g : E → E}
    (hug : IsWeakGradient u g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ W) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ W ∧
      h1Seminorm volume (φ - u) (gradient φ - g) ≤ δ := by
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let φ (n : ℕ) := convolution ((ρ n).normed volume) u
    (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let G (n : ℕ) := convolution ((ρ n).normed volume) g
    (ContinuousLinearMap.lsmul ℝ ℝ) volume
  obtain ⟨hφ, ht⟩ := sobolev_mollification ρ (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
    W u g hug hu hg hc hs
  have hclose : ∀ᶠ n in atTop, h1Seminorm volume (φ n - u) (G n - g) ≤ δ :=
    ENNReal.tendsto_nhds_zero.mp ht δ hδ
  obtain ⟨n, ⟨hn, hnc, hns, hnw⟩, hna⟩ := (hφ.and hclose).exists
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (φ n)
      (fun x => innerSL ℝ (gradient (φ n) x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hn.of_le (by simp)).contDiffOn
  have heq : G n =ᵐ[volume] gradient (φ n) := by
    have h := (isWeakGradient_iff_hasWeakFDerivOn_top.mp hnw).ae_eq hweak
    rw [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    exact (innerSL_inj (𝕜 := ℝ)).mp hx
  refine ⟨φ n, hn, hnc, hns, ?_⟩
  rw [h1Seminorm, eLpNorm_congr_ae (heq.symm.sub EventuallyEq.rfl)]
  exact hna

/-- Localize the zero-trace approximants before mollifying in the prescribed open set. -/
private theorem exists_smooth_terminal_approximation {D O : Set E}
    (hD : IsSmoothBoundedDomain D) (hO : IsOpen O)
    {u : E → ℝ} {g : E → E} (hu : MemH1LocOn ⊤ u g)
    (hz : ∀ᵐ x, x ∈ D → u x = 0)
    {θ : E → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ O) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O \ closure D ∧
      h1Seminorm volume (φ - θ * u) (gradient φ - cutoffGradient θ u g) ≤ δ := by
  obtain ⟨uN, gN, hN, ht⟩ := local_zero_trace_density D hD u g hu hz
  obtain ⟨C, hC, hcut⟩ := cutoff_pair_estimate hθ hc
  let μ : Measure E := volume.restrict (tsupport θ)
  let v (n : ℕ) : E → ℝ := θ * uN n
  let G (n : ℕ) : E → E := cutoffGradient θ (uN n) (gN n)
  obtain ⟨hu₂, hg₂⟩ := hu.2 _ hc (subset_univ _)
  have hbound (n : ℕ) : h1Seminorm volume (v n - θ * u) (G n - cutoffGradient θ u g) ≤
      C * h1Seminorm μ (uN n - u) (gN n - g) := by
    obtain ⟨hvn, hgn⟩ := (hN n).1.2 _ hc (subset_univ _)
    have hb := (hcut (hvn.sub hu₂) (hgn.sub hg₂)).2.2
    simpa only [v, G, cutoffGradient, mul_sub, smul_sub, sub_smul, add_sub_add_comm] using hb
  have hlim : Tendsto (fun n => h1Seminorm volume (v n - θ * u)
      (G n - cutoffGradient θ u g)) atTop (𝓝 0) := by
    have ht' := ENNReal.Tendsto.const_mul (ht _ hc) (a := C) (Or.inr hC)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ht') (.of_forall fun _ => bot_le) (.of_forall hbound)
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hlim _ hhalf).exists
  obtain ⟨hvn, hgn⟩ := (hN n).1.2 _ hc (subset_univ _)
  obtain ⟨hv, hG, _⟩ := hcut hvn hgn
  have hw : IsWeakGradient (v n) (G n) :=
    isWeakGradient_mul (isWeakGradient_iff_hasWeakFDerivOn_top.mpr (hN n).1.1) hθ
  have hsupport : tsupport (v n) ⊆ O \ closure D := by
    intro x hx
    refine ⟨hs (tsupport_mul_subset_left hx), fun hxD => ?_⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp (hN n).2 x hxD] with y hy
    simp only [v, Pi.mul_apply, hy, mul_zero, Pi.zero_apply]
  obtain ⟨φ, hφ, hφc, hφs, hφclose⟩ := exists_mollified_approximation
    (W := ⟨O \ closure D, hO.sdiff isClosed_closure⟩) hw hv hG hc.mul_right hsupport hhalf
  refine ⟨φ, hφ, hφc, hφs, ?_⟩
  exact (h1Seminorm_sub_le volume φ (v n) (θ * u) (gradient φ) (G n)
    (cutoffGradient θ u g)).trans ((add_le_add hφclose hn).trans_eq (ENNReal.add_halves δ))

/-- If a Gibbs-weighted `H¹` function vanishes almost everywhere on the interior of `K`,
where `K` is either `Tm.B` or `Tm.A ∪ Tm.B`, it admits smooth approximants compactly
supported in `Kᶜ`. The functions and their gradients converge in Gibbs-weighted `L²`. -/
theorem zero_trace_smooth_density {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : K = Tm.A ∪ Tm.B ∨ K = Tm.B) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hu : MemWeightedH1 V ε u g)
    (hz : ∀ᵐ x, x ∈ interior K → u x = 0) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧
        tsupport (φ n) ⊆ Kᶜ) ∧
      Tendsto (fun n =>
        eLpNorm (φ n - u) 2 (gibbs V ε) +
          eLpNorm (gradient (φ n) - g) 2 (gibbs V ε)) atTop (𝓝 0) := by
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, hDb, hB⟩, hdis, _⟩ := terminals_assumptions Tm
  have hBK : Tm.B ⊆ K := by
    rcases hK with rfl | rfl
    · exact subset_union_right
    · exact Subset.rfl
  have hzB : ∀ᵐ x, x ∈ interior Tm.B → u x = 0 :=
    hz.mono fun _ hx hxB => hx (interior_mono hBK hxB)
  have hzDb : ∀ᵐ x, x ∈ Db → u x = 0 := by
    rw [hB] at hzB
    exact hzB.mono fun _ hx hxB => hx (interior_maximal subset_closure hDb.1 hxB)
  have hLoc := memH1LocOn_of_memWeightedH1 hu ⊤
  obtain ⟨θ, C, hC, hθ, hrad⟩ := radial_cutoff_approximation V Tm
  have hradial : Tendsto (fun n => h1Seminorm (gibbs V ε) (θ n * u - u)
      (cutoffGradient (θ n) u g - g)) atTop (𝓝 0) := (hrad ε u g ⟨hu, hzB⟩).2.2
  have happ (n : ℕ) (δ : ℝ≥0∞) (hδ : 0 < δ) :
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Kᶜ ∧
        h1Seminorm volume (φ - θ n * u) (gradient φ - cutoffGradient (θ n) u g) ≤ δ := by
    rcases hK with rfl | rfl
    · have hAc : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
      have hBc : IsClosed Tm.B := hB ▸ isClosed_closure
      have hzDa : ∀ᵐ x, x ∈ Da → u x = 0 := by
        have hsub : Da ⊆ interior (Tm.A ∪ Tm.B) := by
          rw [hA]
          exact interior_maximal (subset_closure.trans subset_union_left) hDa.1
        exact hz.mono fun _ hx hxA => hx (hsub hxA)
      obtain ⟨χ, hχ, _, hχB, _, hχone⟩ :=
        smooth_cutoffs.1 Tm.A Tm.Bᶜ hAc hBc.isOpen_compl (disjoint_left.mp hdis)
      have hχA : tsupport (1 - χ) ⊆ Tm.Aᶜ := by
        intro x hx hxA
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
        filter_upwards [eventually_nhdsSet_iff_forall.mp hχone x hxA] with y hy
        simp only [Pi.sub_apply, Pi.one_apply, hy, sub_self, Pi.zero_apply]
      let a := θ n * χ
      let b := θ n * (1 - χ)
      have ha : ContDiff ℝ (⊤ : ℕ∞) a := (hθ n).1.mul hχ
      have hb : ContDiff ℝ (⊤ : ℕ∞) b := (hθ n).1.mul (contDiff_const.sub hχ)
      have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
      obtain ⟨φa, hφa, hφac, hφas, hφaδ⟩ := exists_smooth_terminal_approximation
        hDa hBc.isOpen_compl hLoc hzDa ha (hθ n).2.1.mul_right
        (tsupport_mul_subset_right.trans hχB) hhalf
      obtain ⟨φb, hφb, hφbc, hφbs, hφbδ⟩ := exists_smooth_terminal_approximation
        hDb hAc.isClosed.isOpen_compl hLoc hzDb hb (hθ n).2.1.mul_right
        (tsupport_mul_subset_right.trans hχA) hhalf
      refine ⟨φa + φb, hφa.add hφb, hφac.add hφbc, ?_, ?_⟩
      · rw [compl_union]
        apply (tsupport_add φa φb).trans
        exact union_subset (by simpa only [← hA, sdiff_eq, inter_comm] using hφas)
          (by simpa only [← hB, sdiff_eq] using hφbs)
      · have hab : a + b = θ n := by
          funext x
          simp only [a, b, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
          ring
        have habg : gradient a + gradient b = gradient (θ n) := by
          rw [← hab]
          funext x
          exact (TauCeti.gradient_add (ha.differentiable (by simp) x)
            (hb.differentiable (by simp) x)).symm
        have hcut : cutoffGradient a u g + cutoffGradient b u g =
            cutoffGradient (θ n) u g := by
          simp only [cutoffGradient]
          rw [add_add_add_comm, ← add_smul, ← smul_add, hab, habg]
        have hφg : gradient (φa + φb) = gradient φa + gradient φb := by
          funext x
          exact TauCeti.gradient_add (hφa.differentiable (by simp) x)
            (hφb.differentiable (by simp) x)
        rw [hφg, ← hcut, ← hab, add_mul, add_sub_add_comm, add_sub_add_comm]
        exact (h1Seminorm_add_le volume _ _ _ _).trans
          ((add_le_add hφaδ hφbδ).trans_eq (ENNReal.add_halves δ))
    · obtain ⟨φ, hφ, hφc, hφs, hφδ⟩ := exists_smooth_terminal_approximation
        hDb isOpen_univ hLoc hzDb (hθ n).1 (hθ n).2.1 (subset_univ _) hδ
      exact ⟨φ, hφ, hφc, by simpa only [← hB, sdiff_eq, univ_inter] using hφs, hφδ⟩
  obtain ⟨c, hc, hμ⟩ := gibbs_le_smul_volume V ε
  let M := c ^ (1 / (2 : ℝ≥0∞)).toReal
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  have hcompare (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
      h1Seminorm (gibbs V ε) v G ≤ M * h1Seminorm volume v G := by
    rw [h1Seminorm, h1Seminorm, mul_add]
    exact add_le_add (eLpNorm_le_of_measure_le_smul hμ) (eLpNorm_le_of_measure_le_smul hμ)
  let η (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hη (n : ℕ) : 0 < η n := ENNReal.ofReal_pos.mpr (by positivity)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφc hφs hφclose using fun n => happ n (η n) (hη n)
  refine ⟨φ, fun n => ⟨hφ n, hφc n, hφs n⟩, ?_⟩
  have hbound (n : ℕ) :
      h1Seminorm (gibbs V ε) (φ n - u) (gradient (φ n) - g) ≤
        M * η n + h1Seminorm (gibbs V ε) (θ n * u - u) (cutoffGradient (θ n) u g - g) := by
    refine (h1Seminorm_sub_le (gibbs V ε) (φ n) (θ n * u) u
      (gradient (φ n)) (cutoffGradient (θ n) u g) g).trans (add_le_add ?_ le_rfl)
    exact (hcompare _ _).trans (by gcongr; exact hφclose n)
  have hMη : Tendsto (fun n => M * η n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hηlim (a := M) (Or.inr hM)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hMη.add hradial)
    (.of_forall fun _ => bot_le) (.of_forall hbound)

/-- A Gibbs-weighted `H¹` function vanishing almost everywhere on the interior of `K`,
where `K` is either `Tm.B` or `Tm.A ∪ Tm.B`, admits smooth approximants compactly supported
in `Kᶜ` that converge to it in unweighted `H¹` on any prescribed bounded open set. -/
theorem exists_w1p_tendsto_of_zero_trace (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {u : E → ℝ} {g : E → E} {K : Set E}
    (hK : K = Tm.A ∪ Tm.B ∨ K = Tm.B) (hu : MemWeightedH1 V ε u g)
    (hz : ∀ᵐ x, x ∈ interior K → u x = 0)
    (Ω : Opens E) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ (φ : ℕ → E → ℝ) (U : TauCeti.W1p volume Ω 2) (Uₙ : ℕ → TauCeti.W1p volume Ω 2),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Kᶜ) ∧
        (TauCeti.W1p.value U : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u ∧
        (∀ n, (TauCeti.W1p.value (Uₙ n) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] φ n) ∧
        Tendsto Uₙ atTop (𝓝 U) := by
  obtain ⟨φ, hφ, hlim⟩ := zero_trace_smooth_density V Tm ε K hK u g hu hz
  have hchar := (weighted_weak_gradient_closed (gibbsDensity V ε)
    (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε)).1.2.2.2.2
  obtain ⟨U, hUv, hUg⟩ := (hchar u g
    (by simpa only [← gibbs_eq_withDensity V ε] using hu.2.1)
    (by simpa only [← gibbs_eq_withDensity V ε] using hu.2.2)).mp hu.1 Ω hΩ
  have happrox (n : ℕ) : ∃ Uₙ : TauCeti.W1p volume Ω 2,
      (TauCeti.W1p.value Uₙ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] φ n ∧
      (TauCeti.W1p.gradient Uₙ : E → E)
        =ᵐ[volume.restrict (Ω : Set E)] gradient (φ n) :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      isOpen_univ ((hφ n).1.of_le (by simp)).contDiffOn hΩ.isCompact_closure
      subset_closure (subset_univ _)
  choose Uₙ hUₙv hUₙg using happrox
  obtain ⟨c, hcfin, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume
    hΩ.isCompact_closure (continuous_gibbsDensity V ε).continuousOn
    (fun x _ => gibbsDensity_pos V ε x)
  rw [← gibbs_eq_withDensity V ε] at hle
  have hleΩ : volume.restrict (Ω : Set E) ≤ c • gibbs V ε :=
    (Measure.restrict_mono subset_closure le_rfl).trans hle
  let D := c ^ ((1 / (2 : ENNReal)).toReal)
  have hD : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hcfin
  have hboundlim := ENNReal.Tendsto.const_mul hlim (a := D) (Or.inr hD)
  simp only [mul_zero] at hboundlim
  have hconv : Tendsto Uₙ atTop (𝓝 U) := by
    rw [TauCeti.W1p.tendsto_iff_value_gradient]
    constructor
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundlim
        (fun _ => zero_le) fun n => ?_
      rw [eLpNorm_congr_ae ((hUₙv n).sub hUv)]
      exact (eLpNorm_le_of_measure_le_smul hleΩ).trans
        (mul_le_mul_right le_self_add D)
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundlim
        (fun _ => zero_le) fun n => ?_
      rw [eLpNorm_congr_ae ((hUₙg n).sub hUg)]
      exact (eLpNorm_le_of_measure_le_smul hleΩ).trans
        (mul_le_mul_right le_add_self D)
  exact ⟨φ, U, Uₙ, hφ, hUv, hUₙv, hconv⟩

end ZeroTrace

end EyringKramer.Poisson

end
