/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
import EyringKramer.Examples.Sharpness.Confinement
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-! # The coupled potential

For any smooth profile and cutoff as in `Profile` and `Coupling`, and positive
transverse curvature, all sufficiently small positive couplings give an admissible
Eyring–Kramers potential with minima at `(-1, 0)` and `(1, 0)` and saddle at the origin.
-/

public section

open Filter Matrix Set
open scoped Laplacian

namespace EyringKramer.Sharpness

/-- For a profile and coupling cutoff with `b, c > 0`, the coupled potential is smooth. -/
theorem contDiff_potential (P : Profile) (F : Coupling) (b c : ℝ)
    (_hb : 0 < b) (_hc : 0 < c) :
    ContDiff ℝ (⊤ : ℕ∞) (potential P.W F.φ b c) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
    contDiff_piLp_apply 2
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
    contDiff_piLp_apply 2
  exact ((P.spec.smooth.comp hs).add ((contDiff_const.mul (hy.pow 2)).div_const 2)).add
    ((contDiff_const.mul (F.smooth.comp hs)).mul (hy.pow 2))

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

@[simp] private theorem point_apply_zero (s y : ℝ) : point s y 0 = s := rfl

@[simp] private theorem point_apply_one (s y : ℝ) : point s y 1 = y := rfl

private theorem fderiv_potential_apply (P : Profile) (F : Coupling) (b c : ℝ)
    (x v : Plane) :
    fderiv ℝ (potential P.W F.φ b c) x v =
      (deriv P.W (x 0) + c * deriv F.φ (x 0) * (x 1) ^ 2) * v 0 +
        ((b + 2 * c * F.φ (x 0)) * x 1) * v 1 := by
  have hs := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  have hW := ((P.spec.smooth.differentiable (by simp) (x 0)).hasDerivAt).comp_hasFDerivAt x hs
  have hφ := ((F.smooth.differentiable (by simp) (x 0)).hasDerivAt).comp_hasFDerivAt x hs
  have h := (hW.add (((hy.pow 2).const_mul b).mul_const (2 : ℝ)⁻¹)).add
    ((hφ.const_mul c).mul (hy.pow 2))
  change HasFDerivAt
    (fun z : Plane => P.W (z 0) + b * (z 1) ^ 2 * (2 : ℝ)⁻¹ + c * F.φ (z 0) * (z 1) ^ 2)
    _ x at h
  unfold potential
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, Function.comp_apply,
    smul_eq_mul, Nat.reduceSub, pow_one]
  ring

private theorem critical_iff (P : Profile) (F : Coupling) (b c : ℝ)
    (hb : 0 < b) (hc : 0 < c) (x : Plane) :
    fderiv ℝ (potential P.W F.φ b c) x = 0 ↔
      x = point (-1) 0 ∨ x = point 1 0 ∨ x = point 0 0 := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [zero_apply, fderiv_potential_apply]
  constructor
  · intro h
    have h₁ := h (point 0 1)
    simp only [point_apply_zero, point_apply_one, mul_zero, mul_one, zero_add] at h₁
    have hpos : 0 < b + 2 * c * F.φ (x 0) :=
      add_pos_of_pos_of_nonneg hb (mul_nonneg (by positivity) (F.nonneg _))
    have hy := (mul_eq_zero.mp h₁).resolve_left hpos.ne'
    have h₀ := h (point 1 0)
    simp only [point_apply_zero, point_apply_one, hy, zero_pow two_ne_zero, mul_zero,
      add_zero, mul_one] at h₀
    have hx : x = point (x 0) 0 := by
      ext i
      fin_cases i <;> simp [hy]
    rw [hx]
    rcases (P.spec.critical _).mp h₀ with hs | hs | hs
    · exact Or.inl (congrArg (fun s => point s 0) hs)
    · exact Or.inr (Or.inr (congrArg (fun s => point s 0) hs))
    · exact Or.inr (Or.inl (congrArg (fun s => point s 0) hs))
  · intro hx
    have hy : x 1 = 0 := by rcases hx with rfl | rfl | rfl <;> rfl
    have hs : deriv P.W (x 0) = 0 := by
      apply (P.spec.critical _).mpr
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    intro v
    simp only [hy, hs, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul]

private theorem hessian_on_axis (P : Profile) (F : Coupling) (b c s : ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) (potential P.W F.φ b c)) :
    hessianMatrix (potential P.W F.φ b c) hU (point s 0) =
      diagonal ![deriv (deriv P.W) s, b + 2 * c * F.φ s] := by
  let x := point s 0
  have hd : Differentiable ℝ (fderiv ℝ (potential P.W F.φ b c)) :=
    (hU.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hsecond (v w : Plane) :
      fderiv ℝ (fderiv ℝ (potential P.W F.φ b c)) x v w =
        deriv (deriv P.W) s * v 0 * w 0 + (b + 2 * c * F.φ s) * v 1 * w 1 := by
    have h := congrArg (fun L : Plane →L[ℝ] ℝ => L v)
      (fderiv_clm_apply (hd x) (differentiableAt_const (c := w)))
    simp only [fderiv_const_apply, add_apply,
      ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply] at h
    rw [← h]
    simp_rw [fderiv_potential_apply]
    have hs := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
    have hy := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
    have hsW := (contDiff_infty_iff_deriv.mp P.spec.smooth).2.differentiable (by simp)
    have hsφ := (contDiff_infty_iff_deriv.mp F.smooth).2.differentiable (by simp)
    have hW := (hsW (x 0)).hasDerivAt.comp_hasFDerivAt x hs
    have hφ' := (hsφ (x 0)).hasDerivAt.comp_hasFDerivAt x hs
    have hφ := (F.smooth.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x hs
    have hcalc := ((hW.add ((hφ'.const_mul c).mul (hy.pow 2))).mul_const (w 0)).add
      ((((hφ.const_mul (2 * c)).const_add b).mul hy).mul_const (w 1))
    change HasFDerivAt
      (fun z : Plane => (deriv P.W (z 0) + c * deriv F.φ (z 0) * (z 1) ^ 2) * w 0 +
        ((b + 2 * c * F.φ (z 0)) * z 1) * w 1) _ x at hcalc
    rw [hcalc.fderiv]
    simp [x, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  ext i j
  change fderiv ℝ (fderiv ℝ (potential P.W F.φ b c)) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [hsecond]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

private theorem deriv_deriv_of_eventuallyEq_quadratic {W : ℝ → ℝ} (s A H : ℝ)
    (h : W =ᶠ[nhds s] fun t => H + A * (t - s) ^ 2 / 2) :
    deriv (deriv W) s = A := by
  have heq : (fun t : ℝ => H + A * (t - s) ^ 2 / 2) =
      (fun t => (H + A * s ^ 2 / 2) + (-A * s) * t + (A / 2) * t ^ 2) := by
    funext t
    ring
  rw [h.deriv.deriv_eq, heq, TauCeti.deriv_deriv_quadratic]
  ring

private theorem isLocalMin_point (P : Profile) (F : Coupling) (b c s : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hW : ∀ᶠ t in nhds s, P.W t = P.α * (t - s) ^ 2 / 2) :
    IsLocalMin (potential P.W F.φ b c) (point s 0) := by
  have hs : P.W s = 0 := by
    simpa only [sub_self, zero_pow two_ne_zero, mul_zero, zero_div] using hW.self_of_nhds
  have hproj : Continuous (fun x : Plane => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have ht := hW.filter_mono (hproj.continuousAt (x := point s 0)).tendsto
  change ∀ᶠ x in nhds (point s 0),
    potential P.W F.φ b c (point s 0) ≤ potential P.W F.φ b c x
  filter_upwards [ht] with x hx
  change P.W (x 0) = P.α * (x 0 - s) ^ 2 / 2 at hx
  unfold potential
  simp only [point_apply_zero, point_apply_one, hs, zero_pow two_ne_zero, mul_zero,
    zero_div, add_zero, hx]
  have hφ := F.nonneg (x 0)
  have hα := P.α_pos
  positivity

private theorem quadratic_lower (P : Profile) (F : Coupling) (b c : ℝ)
    (hb : 0 < b) (hc : 0 < c) :
    ∃ k > 0, ∃ C : ℝ, ∀ x, k * ‖x‖ ^ 2 - C ≤ potential P.W F.φ b c x := by
  let k := min (P.κ / 2) (b / 2)
  have hk : 0 < k := lt_min (half_pos P.κ_pos) (half_pos hb)
  have hkκ : k ≤ P.κ / 2 := min_le_left _ _
  have hkb : k ≤ b / 2 := min_le_right _ _
  obtain ⟨q, hq⟩ := P.spec.tail
  let g (s : ℝ) := P.W s - k * s ^ 2
  have hg : Continuous g := P.spec.smooth.continuous.sub (continuous_const.mul
    (continuous_id.pow 2))
  obtain ⟨m, hm⟩ :=
    isCompact_Icc.bddBelow_image (K := Icc (-2 : ℝ) 2) hg.continuousOn
  have hW (s : ℝ) : k * s ^ 2 - max (-q) (-m) ≤ P.W s := by
    by_cases hs : 2 ≤ |s|
    · rw [hq s hs]
      have h := mul_le_mul_of_nonneg_right hkκ (sq_nonneg s)
      linarith only [h, le_max_left (-q) (-m)]
    · have hmem : s ∈ Icc (-2 : ℝ) 2 := by
        obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_not_ge hs)
        exact ⟨hl.le, hr.le⟩
      have h : m ≤ g s := hm ⟨s, hmem, rfl⟩
      dsimp [g] at h
      linarith only [h, le_max_right (-q) (-m)]
  refine ⟨k, hk, max (-q) (-m), fun x => ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  unfold potential
  have hy := mul_le_mul_of_nonneg_right hkb (sq_nonneg (x 1))
  have hφ := mul_nonneg (mul_nonneg hc.le (F.nonneg (x 0))) (sq_nonneg (x 1))
  linarith only [hW (x 0), hy, hφ]

/-- The coupled potential has the three profile critical points, with the stated Hessians,
local minima, quadratic lower bound and positive saddle height. -/
theorem potential_critical_hessians_growth (P : Profile) (F : Coupling) (b c : ℝ)
    (hb : 0 < b) (hc : 0 < c) :
    ∃ hU : ContDiff ℝ (⊤ : ℕ∞) (potential P.W F.φ b c),
      (∀ x, fderiv ℝ (potential P.W F.φ b c) x = 0 ↔
        x = point (-1) 0 ∨ x = point 1 0 ∨ x = point 0 0) ∧
      hessianMatrix (potential P.W F.φ b c) hU (point (-1) 0) = diagonal ![P.α, b] ∧
      hessianMatrix (potential P.W F.φ b c) hU (point 1 0) = diagonal ![P.α, b] ∧
      hessianMatrix (potential P.W F.φ b c) hU (point 0 0) = diagonal ![-P.a, b] ∧
      IsLocalMin (potential P.W F.φ b c) (point (-1) 0) ∧
      IsLocalMin (potential P.W F.φ b c) (point 1 0) ∧
      (∃ k > 0, ∃ C : ℝ, ∀ x, k * ‖x‖ ^ 2 - C ≤ potential P.W F.φ b c x) ∧
      0 < potential P.W F.φ b c (point 0 0) := by
  have hU := contDiff_potential P F b c hb hc
  have hneg : ∀ᶠ t in nhds (-1 : ℝ), P.W t = P.α * (t - (-1)) ^ 2 / 2 := by
    simpa only [sub_neg_eq_add] using P.spec.near_neg_one
  have hWneg := deriv_deriv_of_eventuallyEq_quadratic (W := P.W) (-1) P.α 0
    (hneg.mono fun _ ht => by simpa only [zero_add] using ht)
  have hWpos := deriv_deriv_of_eventuallyEq_quadratic (W := P.W) 1 P.α 0
    (P.spec.near_one.mono fun _ ht => by simpa only [zero_add] using ht)
  have hWzero := deriv_deriv_of_eventuallyEq_quadratic (W := P.W) 0 (-P.a) (P.W 0) (by
    filter_upwards [P.spec.near_zero] with t ht
    rw [ht]
    ring)
  have hφneg : F.φ (-1) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => by have := F.support h; norm_num at this)
  have hφpos : F.φ 1 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => by have := F.support h; norm_num at this)
  have hφzero : F.φ 0 = 0 := by simpa using F.near_zero.self_of_nhds
  refine ⟨hU, critical_iff P F b c hb hc, ?_, ?_, ?_, isLocalMin_point P F b c (-1) hb hc hneg,
    isLocalMin_point P F b c 1 hb hc P.spec.near_one, quadratic_lower P F b c hb hc, ?_⟩
  · rw [hessian_on_axis, hWneg, hφneg, mul_zero, add_zero]
  · rw [hessian_on_axis, hWpos, hφpos, mul_zero, add_zero]
  · rw [hessian_on_axis, hWzero, hφzero, mul_zero, add_zero]
  · simpa only [potential, point_apply_zero, point_apply_one, zero_pow two_ne_zero, mul_zero,
      zero_div, add_zero] using P.spec.height_pos

/-- For positive transverse curvature `b`, every sufficiently small positive coupling
gives an admissible Eyring–Kramers potential. Its minima at `(-1, 0)` and `(1, 0)`
have value zero and Hessian `diag(α, b)`. Its saddle at the origin has Hessian
`diag(-a, b)`. -/
theorem exists_admissible_coupling (P : Profile) (F : Coupling) (b : ℝ) (hb : 0 < b) :
    ∃ c₀ > 0, ∀ c ∈ Ioo (0 : ℝ) c₀,
      ∃ hU : IsEKPotential (potential P.W F.φ b c)
          (point (-1) 0) (point 1 0) (point 0 0),
        potential P.W F.φ b c (point (-1) 0) = 0 ∧
        potential P.W F.φ b c (point 1 0) = 0 ∧
        hessianMatrix (potential P.W F.φ b c) hU.smooth (point (-1) 0) =
          diagonal ![P.α, b] ∧
        hessianMatrix (potential P.W F.φ b c) hU.smooth (point 1 0) =
          diagonal ![P.α, b] ∧
        hessianMatrix (potential P.W F.φ b c) hU.smooth (point 0 0) =
          diagonal ![-P.a, b] := by
  classical
  obtain ⟨c₀, hc₀, hconf⟩ := confinement_for_small_c P F b hb
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨hsmooth, hcritical, hA, hB, hz, hminA, hminB, hlower, hheight⟩ :=
    potential_critical_hessians_growth P F b c hb hc.1
  obtain ⟨_, k, hk, C, hbound⟩ := hconf c hc
  have hzeroA : potential P.W F.φ b c (point (-1) 0) = 0 := by
    simpa only [potential, point_apply_zero, point_apply_one, zero_pow two_ne_zero,
      mul_zero, zero_div, add_zero] using P.spec.zero_neg_one
  have hzeroB : potential P.W F.φ b c (point 1 0) = 0 := by
    simpa only [potential, point_apply_zero, point_apply_one, zero_pow two_ne_zero,
      mul_zero, zero_div, add_zero] using P.spec.zero_one
  have hconfinement : ∃ K : Set Plane, IsCompact K ∧
      ∀ x ∉ K, 1 ≤ ‖gradient (potential P.W F.φ b c) x‖ ^ 2 / 4 -
        Δ (potential P.W F.φ b c) x / 2 := by
    refine ⟨Metric.closedBall 0 (Real.sqrt (max 0 ((C + 1) / k))),
      isCompact_closedBall _ _, fun x hx => ?_⟩
    have hn : Real.sqrt (max 0 ((C + 1) / k)) < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hsquare := Real.sq_sqrt (le_max_left 0 ((C + 1) / k))
    have hsqrt := Real.sqrt_nonneg (max 0 ((C + 1) / k))
    have hsq : (C + 1) / k < ‖x‖ ^ 2 := by
      nlinarith only [hn, hsquare, hsqrt, le_max_right 0 ((C + 1) / k)]
    have hlarge := (div_lt_iff₀ hk).mp hsq
    have h := hbound x
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [← hnorm] at h
    linarith only [hlarge, h]
  have hU : IsEKPotential (potential P.W F.φ b c)
      (point (-1) 0) (point 1 0) (point 0 0) := {
    two_le_dim := le_rfl
    smooth := hsmooth
    quadratic_lower := hlower
    confinement := hconfinement
    fderiv_eq_zero_iff := hcritical
    mA_ne_mB := by
      intro h
      have hcoord := congrArg (fun x : Plane => x 0) h
      norm_num only [point_apply_zero] at hcoord
    mA_ne_z := by
      intro h
      have hcoord := congrArg (fun x : Plane => x 0) h
      norm_num only [point_apply_zero] at hcoord
    mB_ne_z := by
      intro h
      have hcoord := congrArg (fun x : Plane => x 0) h
      norm_num only [point_apply_zero] at hcoord
    isLocalMin_mA := hminA
    isLocalMin_mB := hminB
    det_mA_ne_zero := by
      rw [hA, det_diagonal, Fin.prod_univ_two]
      exact mul_ne_zero P.α_pos.ne' hb.ne'
    det_mB_ne_zero := by
      rw [hB, det_diagonal, Fin.prod_univ_two]
      exact mul_ne_zero P.α_pos.ne' hb.ne'
    det_z_ne_zero := by
      rw [hz, det_diagonal, Fin.prod_univ_two]
      exact mul_ne_zero (neg_ne_zero.mpr P.a_pos.ne') hb.ne'
    index_one := by
      rw [hz, Matrix.roots_charpoly_diagonal]
      change (({-P.a, b} : Multiset ℝ).filter (fun r => r < 0)).card = 1
      simp [P.a_pos, hb.le]
    height := by simpa only [hzeroA, hzeroB, max_self] using hheight }
  exact ⟨hU, hzeroA, hzeroB, hA, hB, hz⟩

end EyringKramer.Sharpness
