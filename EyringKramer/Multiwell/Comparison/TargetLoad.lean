/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.LoadObjects
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.Variational
import EyringKramer.Multiwell.Comparison.TargetIdentity
import EyringKramer.Multiwell.Comparison.TargetPoisson
import EyringKramer.Multiwell.Comparison.TargetHarmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exponential suppression of the committor load in a target cut -/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Comparison

/-- The cutoff identity only samples potential levels above b, even when the target
contains minima below the starting depth. The depth restriction on β is retained for
comparison with the starting mass; the bound itself holds for every positive β. -/
theorem target_committor_integral_le_exp {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (t : ℝ) (hst : N.s < t) (htH : t < L.H)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : v ∈ P.D)
    (b : ℝ) (hsb : N.s < b) (hbt : b < t) (τ : ℝ → ℝ)
    (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hτ₀ : EqOn τ 0 (Iic b))
    (hτ₁ : ∀ᶠ y in 𝓝 t, τ y = 1) (β : ℝ) (hβ : 0 < β)
    (_hβb : β < b - P.h)
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (∫ x in perforatedTarget A v t, q ε x ∂(gibbs U.U ε)) ≤
        C * Real.exp (-(b-β) / ε) := by
  let D := perforatedTarget A v t
  let θ := τ ∘ U.U
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := hτ.comp U.smooth
  have hθ2 : ContDiff ℝ 2 θ := hθ.of_le (by simp)
  have hΔ : Continuous (Δ θ) := hθ2.continuous_laplacian
  have hdrift : Continuous (fun x => ⟪gradient U.U x, gradient θ x⟫) :=
    (U.smooth.continuous_gradient (by simp)).inner (hθ.continuous_gradient (by simp))
  have hD := (smooth_perforated_target_cut P N t hst htH v hv).2.2.2.1
  have hcompact := hD.2.1.isCompact_closure
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
    ((hθ.continuous.norm.add hΔ.norm).add hdrift.norm).continuousOn
  let K := max M 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hbounds (x) (hx : x ∈ D) :
      ‖θ x‖ + ‖Δ θ x‖ + ‖⟪gradient U.U x, gradient θ x⟫‖ ≤ K := by
    have hbnd := hM x (subset_closure hx)
    dsimp only [Pi.add_apply] at hbnd
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbnd
    exact hbnd.trans (le_max_left _ _)
  obtain ⟨W, hW, hWbound⟩ := exists_target_poisson_bound P N t hst htH v hv
  obtain ⟨CW, hCW, hCWbound⟩ := hWbound β hβ
  let C := (K + CW * K) * volume.real D + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ε => ?_⟩
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  obtain ⟨p, hp, hqp⟩ :=
    exists_target_harmonic_majorant P N t hst htH v hv ε (q ε) (gq ε) (hq ε)
  have hqpμ : ∀ᵐ x ∂(gibbs U.U ε).restrict D, 0 ≤ q ε x ∧ q ε x ≤ p x := by
    rw [ae_restrict_iff' hD.1.measurableSet]
    exact gibbs_absolutelyContinuous U.U ε hqp
  have hpi : IntegrableOn p D (gibbs U.U ε) :=
    (hp.1.integrableOn_compact hcompact).mono_set subset_closure
  have hidentity := (target_harmonic_integral_eq_poisson_cutoff P N t hst htH v hv
    b hsb hbt τ hτ hτ₀ hτ₁ ε p (W ε) hp ⟨(hW ε).1, (hW ε).2.2.1⟩).2
  have hgenbound (x) (hx : x ∈ D) : ‖gibbsGenerator U.U ε θ x‖ ≤ K := by
    calc
      ‖gibbsGenerator U.U ε θ x‖ ≤
          ‖(ε : ℝ) * Δ θ x‖ + ‖⟪gradient U.U x, gradient θ x⟫‖ := norm_sub_le _ _
      _ ≤ ‖Δ θ x‖ + ‖⟪gradient U.U x, gradient θ x⟫‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos ε.property.1]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ε.property.2) le_rfl
      _ ≤ K := by
        have := hbounds x hx
        linarith only [this, norm_nonneg (θ x)]
  have hθbound (x) (hx : x ∈ D) : ‖θ x‖ ≤ K := by
    have := hbounds x hx
    linarith only [this, norm_nonneg (Δ θ x),
      norm_nonneg ⟪gradient U.U x, gradient θ x⟫]
  have hexp : 1 ≤ Real.exp (β / (ε : ℝ)) :=
    Real.one_le_exp (div_nonneg hβ.le ε.property.1.le)
  have hweighted (x) (hx : x ∈ D) :
      ‖gibbsDensity U.U ε x *
        (θ x + W ε x * gibbsGenerator U.U ε θ x)‖ ≤
          (K + CW * K) * Real.exp (-(b-β) / ε) := by
    by_cases hxb : b ≤ U.U x
    · have hρ : gibbsDensity U.U ε x ≤ Real.exp (-b / (ε : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxb) ε.property.1.le)
      have hw : ‖W ε x‖ ≤ CW * Real.exp (β / (ε : ℝ)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hW ε).2.2.2 x)]
        exact hCWbound ε x hx
      have hf : ‖θ x + W ε x * gibbsGenerator U.U ε θ x‖ ≤
          (K + CW * K) * Real.exp (β / (ε : ℝ)) := by
        calc
          _ ≤ ‖θ x‖ + ‖W ε x‖ * ‖gibbsGenerator U.U ε θ x‖ := by
            simpa only [norm_mul] using norm_add_le (θ x)
              (W ε x * gibbsGenerator U.U ε θ x)
          _ ≤ K * Real.exp (β / (ε : ℝ)) +
              (CW * Real.exp (β / (ε : ℝ))) * K :=
            add_le_add ((hθbound x hx).trans (le_mul_of_one_le_right hK.le hexp))
              (mul_le_mul hw (hgenbound x hx) (norm_nonneg _) (by positivity))
          _ = _ := by ring
      calc
        _ = gibbsDensity U.U ε x *
            ‖θ x + W ε x * gibbsGenerator U.U ε θ x‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos _ _ _)]
        _ ≤ Real.exp (-b / (ε : ℝ)) *
            ((K + CW * K) * Real.exp (β / (ε : ℝ))) :=
          mul_le_mul hρ hf (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
    · have hlow : U.U x < b := lt_of_not_ge hxb
      have hnear : θ =ᶠ[𝓝 x] 0 := by
        filter_upwards [U.smooth.continuous.continuousAt.eventually (gt_mem_nhds hlow)]
          with y hy
        exact hτ₀ hy.le
      have hzero : gibbsGenerator U.U ε θ x = 0 := by
        rw [gibbsGenerator, (InnerProductSpace.laplacian_congr_nhds hnear).eq_of_nhds,
          hnear.gradient_eq]
        simp
      rw [hnear.eq_of_nhds, Pi.zero_apply, hzero, mul_zero, add_zero, mul_zero, norm_zero]
      positivity
  have hconvert : (∫ x in D, θ x + W ε x * gibbsGenerator U.U ε θ x ∂gibbs U.U ε) =
      ∫ x in D, gibbsDensity U.U ε x *
        (θ x + W ε x * gibbsGenerator U.U ε θ x) := by
    rw [gibbs, setIntegral_withDensity_eq_setIntegral_toReal_smul (s := D)
      (f := fun x => ENNReal.ofReal (gibbsDensity U.U ε x))
      (ENNReal.measurable_ofReal.comp (continuous_gibbsDensity U.smooth.continuous ε).measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hD.1.measurableSet]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos _ _ _).le, smul_eq_mul]
  calc
    (∫ x in D, q ε x ∂gibbs U.U ε) ≤ ∫ x in D, p x ∂gibbs U.U ε :=
      integral_mono_of_nonneg (hqpμ.mono fun _ hx => hx.1) hpi (hqpμ.mono fun _ hx => hx.2)
    _ = ∫ x in D, gibbsDensity U.U ε x *
        (θ x + W ε x * gibbsGenerator U.U ε θ x) := hidentity.trans hconvert
    _ ≤ ‖∫ x in D, gibbsDensity U.U ε x *
        (θ x + W ε x * gibbsGenerator U.U ε θ x)‖ := le_abs_self _
    _ ≤ ((K + CW * K) * Real.exp (-(b-β) / ε)) * volume.real D :=
      norm_setIntegral_le_of_norm_le_const_ae hD.2.1.measure_lt_top
        ((ae_restrict_iff' hD.1.measurableSet).mpr (Eventually.of_forall hweighted))
    _ ≤ C * Real.exp (-(b-β) / ε) := by
      dsimp only [C]
      nlinarith only [Real.exp_pos (-(b-β) / (ε : ℝ))]

end EyringKramer.Multiwell.Comparison

end
