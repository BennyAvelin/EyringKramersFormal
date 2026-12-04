/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects

import EyringKramer.Localization.Cutoffs
import EyringKramer.Poisson.Regularity
import EyringKramer.Poisson.Variational
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Lib.FunctionalAnalysis.Young
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.L2Space

/-! # The reciprocal Poisson test

The compact cutoff vanishes near the absorbing terminal. Interior regularity therefore
makes the reciprocal test smooth on the whole space, including across that terminal.
-/

public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Localization

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem reciprocal_test_and_energy (V : EKPotential d) (Tm : Terminals V)
    (χ : 𝓔 → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hsep : Disjoint (tsupport χ) Tm.B) (ε : Ioc (0 : ℝ) 1) (T : C(𝓔, ℝ))
    (g : 𝓔 → 𝓔) (hT : IsWeakPoissonSolution Tm ε T g) (δ : ℝ) (hδ : 0 < δ) :
    MemVB Tm ε (fun x => χ x ^ 2 / (T x + δ))
        (gradient (fun x => χ x ^ 2 / (T x + δ))) ∧
      (∫ x, χ x ^ 2 / (T x + δ) ∂gibbs V ε) + (ε : ℝ) / 2 *
        (∫ x, χ x ^ 2 * ‖gradient (poissonLog T δ) x‖ ^ 2 ∂gibbs V ε) ≤
          2 * (ε : ℝ) * (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs V ε) := by
  obtain ⟨S, hST, _, hS, _, _, _⟩ :=
    Poisson.weak_poisson_smooth_representative V Tm ε T g hT
  have hEq : (S : 𝓔 → ℝ) = T :=
    (Continuous.ae_eq_iff_eq volume S.continuous T.continuous).mp hST
  have hTs : ContDiffOn ℝ (⊤ : ℕ∞) T Tm.Bᶜ := hEq ▸ hS
  have hTnonneg : ∀ x, 0 ≤ T x :=
    (Continuous.ae_le_iff_le volume continuous_const T.continuous).mp
      ((ae_gibbs_iff V ε).mp (Poisson.weak_poisson_nonneg V Tm ε T g hT))
  have hden (x : 𝓔) : 0 < T x + δ := add_pos_of_nonneg_of_pos (hTnonneg x) hδ
  obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
  have hBo : IsOpen Tm.Bᶜ := (hB ▸ isClosed_closure).isOpen_compl
  have hinside : tsupport χ ⊆ Tm.Bᶜ := fun x hx hxB =>
    Set.disjoint_left.mp hsep hx hxB
  let ψ : 𝓔 → ℝ := fun x => χ x ^ 2 / (T x + δ)
  let F : 𝓔 → 𝓔 := fun x => χ x • gradient (poissonLog T δ) x
  have hψzero {x : 𝓔} (hx : x ∉ tsupport χ) : ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [ψ, hy, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_div]
  have hFzero {x : 𝓔} (hx : x ∉ tsupport χ) : F =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [F, hy, Pi.zero_apply, zero_smul]
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact (hχ.contDiffAt.pow 2).div
        ((hTs.contDiffAt (hBo.mem_nhds (hinside hx))).add contDiffAt_const) (hden x).ne'
    · exact contDiffAt_const.congr_of_eventuallyEq (hψzero hx)
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (poissonLog T δ) x :=
        ((hTs.contDiffAt (hBo.mem_nhds (hinside hx))).add contDiffAt_const).log (hden x).ne'
      exact hχ.continuous.continuousAt.smul
        ((hlog.gradient_right (m := 0) (by simp)).continuousAt)
    · exact continuousAt_const.congr (hFzero hx).symm
  have hψc : HasCompactSupport ψ := hc.mono fun x hx hzero => by
    exact hx (by simp only [ψ, hzero, zero_pow (by decide : 2 ≠ 0), zero_div])
  have hFcompact : HasCompactSupport F := hc.mono fun x hx hzero => by
    exact hx (by simp only [F, hzero, zero_smul])
  have hψweak : IsWeakGradient ψ (gradient ψ) := by
    have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      (μ := (volume : Measure 𝓔)) (Ω := ⊤) (hψ.of_le (by simp)).contDiffOn
    have hd := (hasWeakDifferentialOn_iff_hasWeakFDerivOn isOpen_univ).mpr hw
    refine ⟨hψ.continuous.locallyIntegrable,
      (hψ.continuous_gradient (by simp)).locallyIntegrable, ?_⟩
    intro φ hφ hφc v
    simpa only [setIntegral_univ, innerSL_apply_apply] using
      hd.2.2 φ hφ hφc (subset_univ _) v
  have hψVB : MemVB Tm ε ψ (gradient ψ) := by
    refine ⟨⟨hψweak, hψ.continuous.memLp_of_hasCompactSupport hψc,
      hψc.memLp_gradient (hψ.of_le (by simp))⟩, Eventually.of_forall ?_⟩
    intro x hx
    have hxχ : x ∉ tsupport χ := fun hxχ => hinside hxχ (interior_subset hx)
    exact (hψzero hxχ).eq_of_nhds
  have hFint : Integrable (fun x => ‖F x‖ ^ 2) (gibbs V ε) :=
    (hFc.memLp_of_hasCompactSupport hFcompact (p := 2)).norm.integrable_sq
  have hχint : Integrable (fun x => ‖gradient χ x‖ ^ 2) (gibbs V ε) :=
    (hc.memLp_gradient (hχ.of_le (by simp)) (p := 2) (μ := gibbs V ε)).norm.integrable_sq
  have hpair : Integrable (fun x => ⟪g x, gradient ψ x⟫) (gibbs V ε) :=
    hT.memVB.1.2.2.integrable_inner hψVB.1.2.2
  have hg : ∀ᵐ x ∂volume, x ∈ Tm.Bᶜ → g x = gradient T x := by
    have he := ((hT.memVB.1.1.hasWeakFDerivOn ⟨Tm.Bᶜ, hBo⟩).ae_eq
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hTs.of_le (by simp)))).mono
        fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx
    exact (ae_restrict_iff' hBo.measurableSet).mp he
  have hpoint : ∀ᵐ x ∂gibbs V ε,
      ⟪g x, gradient ψ x⟫ + 1 / 2 * ‖F x‖ ^ 2 ≤ 2 * ‖gradient χ x‖ ^ 2 := by
    filter_upwards [(ae_gibbs_iff V ε).mpr hg] with x hxg
    by_cases hx : x ∈ tsupport χ
    · have hTd : DifferentiableAt ℝ T x :=
        (hTs.contDiffAt (hBo.mem_nhds (hinside hx))).differentiableAt (by simp)
      have hχd : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
      have hgradlog : gradient (poissonLog T δ) x =
          (T x + δ)⁻¹ • gradient T x := by
        change gradient (fun y : 𝓔 => Real.log (T y + δ)) x = _
        have hh := (Real.hasDerivAt_log (x := T x + δ) (hden x).ne').comp_hasGradientAt
          (g := fun y : 𝓔 => T y + δ) (x := x) ((hTd.add_const δ).hasGradientAt)
        simpa only [Function.comp_def, TauCeti.gradient_add_const] using hh.gradient
      have hgradψ : gradient ψ x =
          (2 * χ x / (T x + δ)) • gradient χ x -
            (χ x ^ 2 / (T x + δ) ^ 2) • gradient T x := by
        have hinv : gradient (fun y : 𝓔 => (T y + δ)⁻¹) x =
            (-(T x + δ) ^ 2)⁻¹ • gradient T x := by
          have hh := (hasDerivAt_inv (hden x).ne').comp_hasGradientAt
            (g := fun y : 𝓔 => T y + δ) (x := x) ((hTd.add_const δ).hasGradientAt)
          simpa only [Function.comp_def, TauCeti.gradient_add_const, inv_neg, inv_pow]
            using hh.gradient
        change gradient (fun y : 𝓔 => χ y ^ 2 * (T y + δ)⁻¹) x = _
        simp only [pow_two]
        rw [TauCeti.gradient_fun_mul (f := fun y : 𝓔 => χ y * χ y)
          (g := fun y : 𝓔 => (T y + δ)⁻¹) (hχd.mul hχd)
          ((hTd.add_const δ).inv (hden x).ne'),
          TauCeti.gradient_fun_mul hχd hχd, hinv]
        simp only [conj_trivial, div_eq_mul_inv, inv_neg, pow_two]
        module
      have henergy : ⟪g x, gradient ψ x⟫ =
          2 * ⟪F x, gradient χ x⟫ - ‖F x‖ ^ 2 := by
        rw [hxg (hinside hx), hgradψ]
        simp only [F, hgradlog, smul_smul, inner_sub_right, inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp
      have hinner := real_inner_le_norm (F x) (gradient χ x)
      have hyoung := two_abs_mul_le_weighted_sq ‖F x‖ ‖gradient χ x‖ (1 / 2) (by norm_num)
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hyoung
      norm_num at hyoung
      rw [henergy]
      linarith only [hinner, hyoung]
    · have hψgrad : gradient ψ x = 0 := (hψzero hx).gradient_eq.trans (gradient_fun_const _ _)
      have hFx : F x = 0 := (hFzero hx).eq_of_nhds
      simp only [hψgrad, hFx, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero]
      positivity
  have hint := integral_mono_ae (hpair.add (hFint.const_mul (1 / 2)))
    (hχint.const_mul 2) hpoint
  simp only [Pi.add_apply] at hint
  rw [integral_add hpair (hFint.const_mul (1 / 2)), integral_const_mul,
    integral_const_mul] at hint
  have hnorm (x : 𝓔) : ‖F x‖ ^ 2 = χ x ^ 2 * ‖gradient (poissonLog T δ) x‖ ^ 2 := by
    simp only [F, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnorm] at hint
  have hweak := hT.2 ψ (gradient ψ) hψVB
  unfold energyForm at hweak
  refine ⟨hψVB, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hint (noise_pos ε).le
  rw [mul_add, hweak] at hmul
  dsimp only [ψ] at hmul
  convert hmul using 1 <;> ring

/-- Testing the weak Poisson equation with the compact cutoff reciprocal gives the coercive
logarithmic gradient estimate and its uniform exponential bound. -/
theorem poisson_reciprocal_estimate {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) (θ : ℝ → ℝ) (hθ : IsScalarCutoff b₁ b₂ θ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (T : C(EuclideanSpace ℝ (Fin d), ℝ))
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (_hT : IsWeakPoissonSolution Tm ε T g), ∀ δ > 0,
        MemVB Tm ε (fun x => (wellCutoff V b₃ θ x) ^ 2 / (T x + δ))
          (gradient (fun x => (wellCutoff V b₃ θ x) ^ 2 / (T x + δ))) ∧
        (∫ x, (wellCutoff V b₃ θ x) ^ 2 / (T x + δ) ∂gibbs V ε) + (ε : ℝ) / 2 *
          (∫ x, (wellCutoff V b₃ θ x) ^ 2 * ‖gradient (poissonLog T δ) x‖ ^ 2
            ∂gibbs V ε) ≤
          2 * (ε : ℝ) * (∫ x, ‖gradient (wellCutoff V b₃ θ) x‖ ^ 2 ∂gibbs V ε) ∧
        2 * (ε : ℝ) * (∫ x, ‖gradient (wellCutoff V b₃ θ) x‖ ^ 2 ∂gibbs V ε) ≤
          C * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) := by
  let χ := wellCutoff V b₃ θ
  obtain ⟨hχ, hc, hsep, _, hlevel⟩ :=
    (exists_flatness_cutoff V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ).2 θ hθ
  have hgcont : Continuous (gradient χ) := hχ.continuous_gradient (by simp)
  let S := tsupport (gradient χ)
  have hS : IsCompact S := hc.gradient
  obtain ⟨D, hD⟩ := hS.bddAbove_image (hgcont.norm.pow 2).continuousOn
  let M := max D 0
  let W := (volume S).toReal
  have hM : 0 ≤ M := le_max_right _ _
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  let C := 1 + 2 * M * W
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε T g hT δ hδ
  obtain ⟨hmem, henergy⟩ := reciprocal_test_and_energy V Tm χ hχ hc hsep ε T g hT δ hδ
  refine ⟨hmem, henergy, ?_⟩
  have hbound : (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs V ε) ≤
      (M * W) * Real.exp (-b₁ / (ε : ℝ)) := by
    have hρmeas : Measurable (fun x => ENNReal.ofReal (gibbsDensity V ε x)) :=
      ENNReal.measurable_ofReal.comp (continuous_gibbsDensity V ε).measurable
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow (by decide : 2 ≠ 0)]),
      gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hρmeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hS.isClosed.measurableSet]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul]
    calc
      (∫ x in S, gibbsDensity V ε x * ‖gradient χ x‖ ^ 2) ≤
          (Real.exp (-b₁ / (ε : ℝ)) * M) * W := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x hx => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (gibbsDensity_pos V ε x).le (sq_nonneg _))]
        have hρ : gibbsDensity V ε x ≤ Real.exp (-b₁ / (ε : ℝ)) :=
          Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (neg_le_neg (hlevel hx)) (noise_pos ε).le)
        exact mul_le_mul hρ ((hD ⟨x, hx, rfl⟩).trans (le_max_left _ _))
          (sq_nonneg _) (Real.exp_nonneg _)
      _ = (M * W) * Real.exp (-b₁ / (ε : ℝ)) := by ring
  calc
    2 * (ε : ℝ) * (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs V ε) ≤
        2 * (ε : ℝ) * ((M * W) * Real.exp (-b₁ / (ε : ℝ))) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (by norm_num) (noise_pos ε).le)
    _ = (2 * M * W) * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) := by ring
    _ ≤ C * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (noise_pos ε).le
      dsimp only [C]
      linarith only

end EyringKramer.Localization

end
