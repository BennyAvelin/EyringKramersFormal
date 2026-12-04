/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Support
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Confinement polynomial of the coupled potential

For the coupled potential `U`, the confinement expression `‖∇U‖² / 4 - ΔU / 2` is a
quartic polynomial in the transverse coordinate. For small positive coupling, it has
a global quadratic lower bound.
-/

public section

open Set Filter Topology
open scoped Laplacian

namespace EyringKramer.Sharpness

private abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem fderiv_add_mul_coordinates {W A B : ℝ → ℝ} {W' A' B' : ℝ} {x : E}
    (hW : HasDerivAt W W' (x 0)) (hA : HasDerivAt A A' (x 0))
    (hB : HasDerivAt B B' (x 1)) (v : E) :
    fderiv ℝ (fun y : E => W (y 0) + A (y 0) * B (y 1)) x v =
      W' * v 0 + (A (x 0) * (B' * v 1) + B (x 1) * (A' * v 0)) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  have h := (hW.comp_hasFDerivAt x h0).add
    ((hA.comp_hasFDerivAt x h0).mul (hB.comp_hasFDerivAt x h1))
  change HasFDerivAt (fun y : E => W (y 0) + A (y 0) * B (y 1)) _ x at h
  simpa only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

/-- The confinement expression is quartic in the transverse coordinate. -/
theorem confinement_eq_polynomial (W φ : ℝ → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (potential W φ b c) x‖ ^ 2 / 4 - Δ (potential W φ b c) x / 2 =
      (deriv W (x 0)) ^ 2 / 4 - deriv (deriv W) (x 0) / 2 - (b + 2 * c * φ (x 0)) / 2 +
        confinementQuadratic W φ b c (x 0) * (x 1) ^ 2 +
          c ^ 2 * (deriv φ (x 0)) ^ 2 * (x 1) ^ 4 / 4 := by
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hWd := hW2.differentiable (by norm_num)
  have hφd := hφ2.differentiable (by norm_num)
  have hform : potential W φ b c = fun y : E => W (y 0) + (b / 2 + c * φ (y 0)) * (y 1) ^ 2 := by
    funext y
    unfold potential
    ring
  have hU : ContDiff ℝ 2 (potential W φ b c) := by
    rw [hform]
    have h0 : ContDiff ℝ 2 (fun y : E => y 0) := contDiff_piLp_apply 2
    have h1 : ContDiff ℝ 2 (fun y : E => y 1) := contDiff_piLp_apply 2
    exact (hW2.comp h0).add
      ((contDiff_const.add (contDiff_const.mul (hφ2.comp h0))).mul (h1.pow 2))
  have hD (y v : E) := fderiv_add_mul_coordinates (hWd (y 0)).hasDerivAt
    (((hφd (y 0)).hasDerivAt.const_mul c).const_add (b / 2)) (hasDerivAt_pow 2 (y 1)) v
  have h₀ : (fun y : E => fderiv ℝ (potential W φ b c) y (EuclideanSpace.single 0 1)) =
      fun y => deriv W (y 0) + c * deriv φ (y 0) * (y 1) ^ 2 := by
    funext y
    rw [hform, hD]
    norm_num [PiLp.single_apply]
    ring
  have h₁ : (fun y : E => fderiv ℝ (potential W φ b c) y (EuclideanSpace.single 1 1)) =
      fun y => (b + 2 * c * φ (y 0)) * y 1 := by
    funext y
    rw [hform, hD]
    norm_num [PiLp.single_apply]
    ring
  have h₀₀ : fderiv ℝ (fun y : E => deriv W (y 0) + c * deriv φ (y 0) * (y 1) ^ 2) x
      (EuclideanSpace.single 0 1) =
        deriv (deriv W) (x 0) + c * deriv (deriv φ) (x 0) * (x 1) ^ 2 := by
    rw [fderiv_add_mul_coordinates (hW2.differentiable_deriv_two (x 0)).hasDerivAt
      ((hφ2.differentiable_deriv_two (x 0)).hasDerivAt.const_mul c)
      (hasDerivAt_pow 2 (x 1))]
    norm_num [PiLp.single_apply]
    ring
  have h₁₁ : fderiv ℝ (fun y : E => (b + 2 * c * φ (y 0)) * y 1) x
      (EuclideanSpace.single 1 1) = b + 2 * c * φ (x 0) := by
    have h := fderiv_add_mul_coordinates (hasDerivAt_const (x 0) (0 : ℝ))
      (((hφd (x 0)).hasDerivAt.const_mul (2 * c)).const_add b) (hasDerivAt_id' (x 1))
      (EuclideanSpace.single 1 1)
    simpa only [zero_add, PiLp.single_eq_same, PiLp.single_eq_of_ne 2 Fin.zero_ne_one,
      one_mul, mul_one, mul_zero, add_zero] using h
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x), Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, h₀, h₁, h₀₀, h₁₁,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, TauCeti.gradient_apply_eq_fderiv_apply_single]
  rw [congrFun h₀ x, congrFun h₁ x, confinementQuadratic]
  ring

/-- Small positive coupling preserves the transverse coefficient and gives a global
quadratic lower bound for the confinement expression. -/
theorem confinement_for_small_c (P : Profile) (F : Coupling) (b : ℝ) (hb : 0 < b) :
    ∃ c₀ > 0, ∀ c ∈ Ioo (0 : ℝ) c₀,
      (∀ s, b ^ 2 / 8 ≤ confinementQuadratic P.W F.φ b c s) ∧
      ∃ k > 0, ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        k * ((x 0) ^ 2 + (x 1) ^ 2) - C ≤
          ‖gradient (potential P.W F.φ b c) x‖ ^ 2 / 4 -
            Δ (potential P.W F.φ b c) x / 2 := by
  have hW' := (contDiff_infty_iff_deriv.mp P.spec.smooth).2
  have hφ' := (contDiff_infty_iff_deriv.mp F.smooth).2
  have hW'' := (contDiff_infty_iff_deriv.mp hW').2.continuous
  have hφ'' := (contDiff_infty_iff_deriv.mp hφ').2.continuous
  have hφcompact : HasCompactSupport F.φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport F.φ) (F.support.trans Ioo_subset_Icc_self)
  let error (s : ℝ) := deriv (deriv F.φ) s - deriv P.W s * deriv F.φ s
  have herror : Continuous error := hφ''.sub (hW'.continuous.mul hφ'.continuous)
  have herrorcompact : HasCompactSupport error :=
    hφcompact.deriv.deriv.sub (hφcompact.deriv.mul_left (f := deriv P.W))
  obtain ⟨M, hM⟩ := herror.bddAbove_range_of_hasCompactSupport herrorcompact
  let A := max 1 M
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(b ^ 2 / 4) / A, by positivity, fun c hc => ?_⟩
  have hcA : c * A ≤ b ^ 2 / 4 := ((lt_div_iff₀ hA).mp hc.2).le
  have hquad (s : ℝ) : b ^ 2 / 8 ≤ confinementQuadratic P.W F.φ b c s := by
    have hshift : b ≤ b + 2 * c * F.φ s :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hc.1.le) (F.nonneg s))
    have hsq := (sq_le_sq₀ hb.le (hb.le.trans hshift)).2 hshift
    have hbound : error s ≤ A := (hM (mem_range_self s)).trans (le_max_right _ _)
    have hprod := (mul_le_mul_of_nonneg_left hbound hc.1.le).trans hcA
    calc
      b ^ 2 / 8 ≤ (b + 2 * c * F.φ s) ^ 2 / 4 - c * error s / 2 := by
        linarith only [hsq, hprod]
      _ = confinementQuadratic P.W F.φ b c s := by
        unfold confinementQuadratic error
        ring
  refine ⟨hquad, ?_⟩
  let k := min (P.κ ^ 2 / 4) (b ^ 2 / 8)
  have hκ := P.κ_pos
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  let g (s : ℝ) := (deriv P.W s) ^ 2 / 4 - deriv (deriv P.W) s / 2 -
    (b + 2 * c * F.φ s) / 2 - k * s ^ 2
  have hg : Continuous g :=
    ((((hW'.continuous.pow 2).div_const 4).sub (hW''.div_const 2)).sub
      ((continuous_const.add (continuous_const.mul F.smooth.continuous)).div_const 2)).sub
      (continuous_const.mul (continuous_id.pow 2))
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image (K := Icc (-2 : ℝ) 2) hg.continuousOn
  obtain ⟨q, hq⟩ := P.spec.tail
  let C := max (-m) (P.κ / 2 + b / 2)
  have hlong (s : ℝ) : -C ≤ g s := by
    by_cases hs : 2 < |s|
    · have htail : P.W =ᶠ[𝓝 s] fun t => q + 0 * t + (P.κ / 2) * t ^ 2 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
        have ht' : 2 < |t| := ht
        rw [hq t ht'.le]
        ring
      have hfirst : deriv P.W s = P.κ * s := by
        rw [htail.deriv_eq, (TauCeti.hasDerivAt_quadratic q 0 (P.κ / 2) s).deriv]
        ring
      have hsecond : deriv (deriv P.W) s = P.κ := by
        rw [htail.deriv.deriv_eq, TauCeti.deriv_deriv_quadratic]
        ring
      have hzero : F.φ s = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hsupp
        have hmem := F.support hsupp
        have habs : |s| < 1 / 2 := abs_lt.mpr hmem
        linarith only [hs, habs]
      have htail_bound := mul_le_mul_of_nonneg_right
        (min_le_left (P.κ ^ 2 / 4) (b ^ 2 / 8)) (sq_nonneg s)
      dsimp only [g]
      rw [hfirst, hsecond, hzero]
      linarith only [htail_bound, le_max_right (-m) (P.κ / 2 + b / 2)]
    · have hmem : s ∈ Icc (-2 : ℝ) 2 := abs_le.mp (le_of_not_gt hs)
      have hlocal : m ≤ g s := hm ⟨s, hmem, rfl⟩
      linarith only [hlocal, le_max_left (-m) (P.κ / 2 + b / 2)]
  refine ⟨k, hk, C, fun x => ?_⟩
  rw [confinement_eq_polynomial P.W F.φ P.spec.smooth F.smooth b c x]
  have hy := mul_le_mul_of_nonneg_right
    ((min_le_right (P.κ ^ 2 / 4) (b ^ 2 / 8)).trans (hquad (x 0))) (sq_nonneg (x 1))
  have hquartic : 0 ≤ c ^ 2 * (deriv F.φ (x 0)) ^ 2 * (x 1) ^ 4 / 4 := by positivity
  have hx := hlong (x 0)
  dsimp only [g] at hx
  linarith only [hx, hy, hquartic]

end EyringKramer.Sharpness
