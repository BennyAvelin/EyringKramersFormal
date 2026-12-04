/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
import EyringKramer.Geometry.Projection
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Lib.FunctionalAnalysis.Young
import EyringKramer.Setting.SaddleSpectrum
import EyringKramer.Setting.SaddleTaylor

/-!
# Taylor bounds for the geometric envelopes

Absorbs mixed cubic terms by completing squares to obtain longitudinal
lower and transverse upper bounds for the potential.
-/

public section

open Matrix Set
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- In the canonical frame, recovering an orthogonal vector from its transverse coordinates. -/
private theorem frameTransverse_frameTransverseCoords (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hO : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ⟪saddleAxis V, y⟫ = 0) :
    frameTransverse O (frameTransverseCoords O y) = y := by
  have hzero : (O.symm y) (saddleIdx V) = 0 := by
    have h := O.inner_map_map (EuclideanSpace.single (saddleIdx V) 1) (O.symm y)
    rw [hO, O.apply_symm_apply, hy] at h
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h.symm
  let e : Fin (d - 1 + 1) ≃ Fin d := finCongr (by have := V.isEKPotential.two_le_dim; omega)
  have he0 : e 0 = saddleIdx V := Fin.ext rfl
  have hes (i : Fin (d - 1)) : e i.succ = transverseIdx i := Fin.ext rfl
  have hsum : (∑ i, (O.symm y) i • EuclideanSpace.single i 1) = O.symm y := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (O.symm y)
  rw [← e.sum_comp (fun i => (O.symm y) i • EuclideanSpace.single i 1),
    Fin.sum_univ_succ, he0, hzero, zero_smul, zero_add] at hsum
  simp only [hes] at hsum
  change O (∑ i, (O.symm y) (transverseIdx i) •
    EuclideanSpace.single (transverseIdx i) 1) = y
  rw [hsum, O.apply_symm_apply]

/-- A positive transverse quadratic form controls the squared ambient norm on the hyperplane. -/
private theorem saddleTransQuad_coercive (V : EKPotential d)
    (hpos : ∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ, y ≠ 0 → 0 < saddleTransQuad V y) :
    ∃ c > 0, ∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ, c * ‖y‖ ^ 2 ≤ saddleTransQuad V y := by
  have hcont := continuous_saddleTransQuad V
  obtain ⟨c, hc, hbound⟩ :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).inter_right
      (ℝ ∙ saddleAxis V).isClosed_orthogonal).exists_forall_le' hcont.continuousOn
        (a := 0) (by
          rintro y ⟨hy, horth⟩
          have hn : ‖y‖ = 1 := by
            simpa only [Metric.mem_sphere, dist_zero_right] using hy
          exact hpos y horth (norm_ne_zero_iff.mp (hn ▸ one_ne_zero)))
  refine ⟨c, hc, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · simp [hy0, saddleTransQuad]
  have hunit : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := norm_smul_inv_norm hy0
  have hb := hbound (‖y‖⁻¹ • y)
    ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hunit,
      Submodule.smul_mem _ _ hy⟩
  rw [saddleTransQuad_smul] at hb
  calc
    c * ‖y‖ ^ 2 ≤ (‖y‖⁻¹ ^ 2 * saddleTransQuad V y) * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = saddleTransQuad V y := by field_simp [norm_ne_zero_iff.mpr hy0]

/-- The diagonal third derivative represents the cubic jet on ambient displacements. -/
private theorem saddleTransCubic_eq (V : EKPotential d) (y : EuclideanSpace ℝ (Fin d)) :
    saddleTransCubic V y = iteratedFDeriv ℝ 3 V.U V.z (fun _ => y) / 6 := by
  have h₃ := (smooth_taylor_jet_integral_remainder V.U V.isEKPotential.smooth V.z 3
    ∅ isCompact_empty).1 y
  have h₂ := (smooth_taylor_jet_integral_remainder V.U V.isEKPotential.smooth V.z 2
    ∅ isCompact_empty).1 y
  let T := taylorValue V.U V.z 2 y
  rw [Finset.sum_range_succ, ← h₂, taylorValue, Finset.sum_range_succ] at h₃
  change T + iteratedFDeriv ℝ 3 V.U V.z (fun _ => y) / ((3 : ℕ).factorial : ℝ) =
    T + saddleTransCubic V y at h₃
  have h := add_left_cancel h₃.symm
  norm_num [Nat.factorial] at h
  exact h

/-- Transfer the saddle expansion from the canonical frame to the ambient coordinates. -/
private theorem saddle_taylor_ambient (V : EKPotential d) :
    (∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ, y ≠ 0 → 0 < saddleTransQuad V y) ∧
    ∃ ρ > 0, ∃ A > 0, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - V.z‖ ≤ ρ →
      |saddleRemainder V x - saddleTransCubic V (x - V.z)| ≤ A * ‖x - V.z‖ ^ 4 := by
  obtain ⟨_, _, _, _, _, he, _, _, _, _, _, _, _⟩ := saddle_axis_canonical V
  obtain ⟨⟨O, hO⟩, _, ρ, hρ, A, hA, htaylor⟩ := saddle_taylor V
  obtain ⟨hQ, hTaylor⟩ := htaylor O 1 hO
  have hOe : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
    simpa only [one_smul] using hO.2
  refine ⟨?_, ρ, hρ, A, hA, ?_⟩
  · intro y hy hyne
    let w := frameTransverseCoords O y
    have hwy : O (transverseInsert w) = y :=
      frameTransverse_frameTransverseCoords V O hOe y
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy)
    have hw : WithLp.ofLp w ≠ 0 := by
      intro hw
      have hw0 : w = 0 := (WithLp.ofLp_eq_zero 2).mp hw
      apply hyne
      simpa only [hw0, transverseInsert, PiLp.zero_apply, zero_smul, Finset.sum_const_zero,
        map_zero] using hwy.symm
    have h := (hTaylor 0 w).1
    simp only [zero_smul, zero_add, hwy, saddleLongQuad, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero] at h
    have hs : saddleS V (V.z + y) = 0 := by
      simpa only [saddleS, add_sub_cancel_left] using
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy)
    have hy' : saddleY V (V.z + y) = y := by
      simp only [saddleY, hs, add_sub_cancel_left, zero_smul, sub_zero]
    rw [saddleRemainder, hs, hy'] at h
    simp only [saddleLongQuad, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    have hpos := hQ.dotProduct_mulVec_pos hw
    rw [star_trivial] at hpos
    linarith only [h, hpos]
  · intro x hx
    let s := saddleS V x
    let y := saddleY V x
    let w := frameTransverseCoords O y
    let ξ := s • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert w
    have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (saddleY_mem_orthogonal V he x)
    have hwy : O (transverseInsert w) = y := frameTransverse_frameTransverseCoords V O hOe y hy
    have hx' : O ξ = x - V.z := by
      dsimp only [ξ]
      rw [map_add, map_smul, hOe, hwy, eq_sub_iff_add_eq', ← add_assoc]
      exact (eq_add_saddleS_smul_add_saddleY V x).symm
    have hξ : ‖ξ‖ ≤ ρ := by
      rwa [← LinearIsometryEquiv.norm_map O, hx']
    have h := (hTaylor s w).2 hξ
    change |saddleRemainder V (V.z + O ξ) - saddleTransCubic V (O ξ)| ≤ A * ‖ξ‖ ^ 4 at h
    rwa [← LinearIsometryEquiv.norm_map O ξ, hx', add_sub_cancel] at h

/-- An orthogonal increment of the cubic is bounded by the squared total norm
times the norm of the increment. -/
private theorem saddleTransCubic_sub_le (V : EKPotential d) :
    ∃ B ≥ 0, ∀ a y : EuclideanSpace ℝ (Fin d), ⟪a, y⟫ = 0 →
      |saddleTransCubic V (a + y) - saddleTransCubic V a| ≤
        B * (‖a‖ ^ 2 + ‖y‖ ^ 2) * ‖y‖ := by
  let D := (6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z
  have hD (v : EuclideanSpace ℝ (Fin d)) :
      D (fun _ => v) = saddleTransCubic V v := by
    rw [saddleTransCubic_eq, div_eq_inv_mul]
    simp only [D, smul_apply, smul_eq_mul]
  refine ⟨‖D‖ * 3, by positivity, fun a y horth => ?_⟩
  have hsq : ‖a + y‖ ^ 2 = ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa only [← pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hle : ‖a‖ ≤ ‖a + y‖ :=
    le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  simpa only [Real.norm_eq_abs, hD, Pi.sub_def, add_sub_cancel_left, pi_norm_const,
    Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat, max_eq_left hle, hsq] using
    D.norm_image_sub_le (fun _ => a + y) (fun _ => a)

/-- On every sufficiently small neck, the potential is bounded below by the signed
longitudinal cubic envelope, with a quartic loss. -/
theorem potential_ge_longitudinal_envelope {d : ℕ} (V : EKPotential d) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      ∀ x ∈ neck V r, V.U V.z + longitudinalEnvelope V C (saddleS V x) ≤ V.U x := by
  obtain ⟨_, _, _, _, _, he, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  obtain ⟨hpos, ρ, hρ, A, hA, htaylor⟩ := saddle_taylor_ambient V
  obtain ⟨c, hc, hcoerc⟩ := saddleTransQuad_coercive V hpos
  obtain ⟨B, hB, hcubic⟩ := saddleTransCubic_sub_le V
  let δ := min (ρ / 2) (min 1 (c / (2 * (B + 2 * A))))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδone : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : (B + 2 * A) * δ ≤ c / 2 := by
    have h : δ ≤ c / (2 * (B + 2 * A)) := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : 0 < 2 * (B + 2 * A))).mp h
    linarith only [this]
  let C := c⁻¹ * B ^ 2 / 2 + 2 * A
  let r₀ := min (saddleLam V / 2 * δ ^ 2 / 4) (c * δ ^ 2)
  refine ⟨C, by dsimp only [C]; positivity, r₀, by dsimp only [r₀]; positivity, ?_⟩
  intro r hr x hx
  let s := saddleS V x
  let a := s • saddleAxis V
  let y := saddleY V x
  let t := ‖y‖
  have hst : ‖a‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  have hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ := saddleY_mem_orthogonal V he x
  have hy0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  have horth : ⟪a, y⟫ = 0 := by simp only [a, inner_smul_left, hy0, mul_zero]
  have hxy : x - V.z = a + y := by
    rw [sub_eq_iff_eq_add', ← add_assoc]
    exact eq_add_saddleS_smul_add_saddleY V x
  have hsq : ‖x - V.z‖ ^ 2 = s ^ 2 + t ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [hst] at h
    rw [hxy]
    simpa only [← pow_two, sq_abs] using h
  have hq : c * t ^ 2 ≤ saddleTransQuad V y := hcoerc y hy
  change saddleLongQuad V s < 4 * r ∧ saddleTransQuad V y < r at hx
  have hsδ : |s| ≤ δ := by
    apply abs_le_of_sq_le_sq _ hδ.le
    apply le_of_mul_le_mul_left _ (half_pos hlam)
    have hr₀ := hr.2.trans (min_le_left (saddleLam V / 2 * δ ^ 2 / 4) (c * δ ^ 2))
    have hg : saddleLam V / 2 * s ^ 2 < 4 * r := hx.1
    linarith only [hg, hr₀]
  have htδ : t ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    apply le_of_mul_le_mul_left _ hc
    exact hq.trans (hx.2.le.trans (hr.2.trans (min_le_right _ _)))
  have hnear : ‖x - V.z‖ ≤ ρ := by
    rw [hxy]
    exact (norm_add_le a y).trans (by rw [hst]; linarith only [hsδ, htδ, hδρ])
  have hR := htaylor x hnear
  have hR' : |saddleRemainder V x - saddleTransCubic V (x - V.z)| ≤
      2 * A * s ^ 4 + 2 * A * t ^ 4 := by
    rw [show ‖x - V.z‖ ^ 4 = (s ^ 2 + t ^ 2) ^ 2 by rw [← hsq]; ring] at hR
    refine hR.trans ?_
    nlinarith only [mul_nonneg hA.le (sq_nonneg (s ^ 2 - t ^ 2))]
  have hP := hcubic a y horth
  rw [← hxy, hst, sq_abs] at hP
  change |saddleTransCubic V (x - V.z) - saddleTransCubic V a| ≤ B * (s ^ 2 + t ^ 2) * t at hP
  -- Young’s inequality absorbs the term with one transverse factor.
  have hYoung := two_abs_mul_le_weighted_sq t (B * s ^ 2) c hc
  rw [abs_of_nonneg (by positivity : 0 ≤ t * (B * s ^ 2)), mul_pow, ← pow_mul] at hYoung
  have hsmall : B * t ^ 3 + 2 * A * t ^ 4 ≤ (c / 2) * t ^ 2 := by
    have htone := htδ.trans hδone
    have ht : 0 ≤ t := norm_nonneg y
    have htsq : t ^ 2 ≤ δ := by
      rw [pow_two]
      exact (mul_le_of_le_one_left ht htone).trans htδ
    calc
      _ = (B * t + 2 * A * t ^ 2) * t ^ 2 := by ring
      _ ≤ ((B + 2 * A) * δ) * t ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left htδ hB)
          (mul_le_mul_of_nonneg_left htsq (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right hδc (sq_nonneg t)
  have hRlower := (neg_abs_le (saddleRemainder V x - saddleTransCubic V (x - V.z))).trans'
    (neg_le_neg hR')
  have hPlower := (neg_abs_le (saddleTransCubic V (x - V.z) - saddleTransCubic V a)).trans'
    (neg_le_neg hP)
  change V.U V.z + (-saddleLongQuad V s + saddleTransCubic V a - C * s ^ 4) ≤ V.U x
  rw [saddleRemainder] at hRlower
  change -(2 * A * s ^ 4 + 2 * A * t ^ 4) ≤
    V.U x - V.U V.z + saddleLongQuad V s - saddleTransQuad V y -
      saddleTransCubic V (x - V.z) at hRlower
  dsimp only [C]
  linear_combination hRlower + hPlower + hq + hsmall + hYoung / 2

/-- On every sufficiently small neck, the potential is bounded above by the transverse
quadratic and cubic terms with a fourth-order transverse error. -/
theorem potential_le_transverse_envelope {d : ℕ} (V : EKPotential d) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ x ∈ neck V r,
      V.U x ≤ V.U V.z + transverseEnvelope V C (saddleY V x) := by
  obtain ⟨_, _, _, _, _, he, _, _, _, hLam, _, _, _⟩ := saddle_axis_canonical V
  obtain ⟨hpos, ρ, hρ, A, hA, htaylor⟩ := saddle_taylor_ambient V
  obtain ⟨c, hc, hcoerc⟩ := saddleTransQuad_coercive V hpos
  obtain ⟨K, hK, hcubic⟩ := saddleTransCubic_sub_le V
  have hKA : 0 < K + 2 * A := by positivity
  let δ := min (ρ / 2) (min 1 (saddleLam V / (8 * (K + 2 * A))))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let m := min (saddleLam V / 8) c
  have hm : 0 < m := by dsimp only [m]; positivity
  let C := 2 * A + (saddleLam V / 4)⁻¹ * K ^ 2 / 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, m * δ ^ 2, by positivity, ?_⟩
  intro r hr x hx
  let s := saddleS V x
  let y := saddleY V x
  let a := |s|
  let b := ‖y‖
  have ha : 0 ≤ a := abs_nonneg s
  have hb : 0 ≤ b := norm_nonneg y
  have ha2 : a ^ 2 = s ^ 2 := sq_abs s
  have hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ := saddleY_mem_orthogonal V he x
  have horth : ⟪saddleAxis V, y⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  have hsmall {q k : ℝ} (hq : 0 ≤ q) (hk : m ≤ k) (hle : k * q ^ 2 ≤ r) : q ≤ δ := by
    have hsq : m * q ^ 2 ≤ m * δ ^ 2 :=
      ((mul_le_mul_of_nonneg_right hk (sq_nonneg q)).trans hle).trans hr.2
    exact (pow_le_pow_iff_left₀ hq hδ.le (by decide : (2 : ℕ) ≠ 0)).mp
      ((mul_le_mul_iff_right₀ hm).mp hsq)
  have haδ : a ≤ δ := by
    apply hsmall ha (min_le_left _ _)
    rw [ha2]
    have hs : saddleLam V / 2 * s ^ 2 < 4 * r := hx.1
    linarith only [hs]
  have hbδ : b ≤ δ := hsmall hb (min_le_right _ _) ((hcoerc y hy).trans hx.2.le)
  have hxz : x - V.z = s • saddleAxis V + y := by
    rw [sub_eq_iff_eq_add', ← add_assoc]
    exact eq_add_saddleS_smul_add_saddleY V x
  have hnorm : ‖s • saddleAxis V‖ = a := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hrad : ‖x - V.z‖ ≤ ρ := by
    calc
      ‖x - V.z‖ ≤ a + b := by
        rw [hxz, ← hnorm]
        exact norm_add_le _ _
      _ ≤ δ + δ := add_le_add haδ hbδ
      _ ≤ ρ := by linarith only [show δ ≤ ρ / 2 from min_le_left _ _]
  have hPyth : ‖x - V.z‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hxz, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ),
      hnorm, pow_two a, pow_two b]
    rw [real_inner_smul_left, horth, mul_zero]
  have hrem := (le_abs_self _).trans (htaylor x hrad)
  have hcub : saddleTransCubic V (x - V.z) - saddleTransCubic V y ≤
      K * (a ^ 2 + b ^ 2) * a := by
    have horth' : ⟪y, s • saddleAxis V⟫ = 0 := by
      rw [real_inner_comm, real_inner_smul_left, horth, mul_zero]
    have h := hcubic y (s • saddleAxis V) horth'
    rw [add_comm y, ← hxz, hnorm, add_comm (‖y‖ ^ 2)] at h
    exact (le_abs_self _).trans h
  have hquart : A * ‖x - V.z‖ ^ 4 ≤ 2 * A * a ^ 4 + 2 * A * b ^ 4 := by
    calc
      A * ‖x - V.z‖ ^ 4 = A * (a ^ 2 + b ^ 2) ^ 2 := by
        rw [show ‖x - V.z‖ ^ 4 = (‖x - V.z‖ ^ 2) ^ 2 by ring, hPyth]
      _ ≤ A * (2 * a ^ 4 + 2 * b ^ 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]) hA.le
      _ = _ := by ring
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδLam : (K + 2 * A) * δ ≤ saddleLam V / 8 := by
    calc
      _ ≤ (K + 2 * A) * (saddleLam V / (8 * (K + 2 * A))) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hKA.le
      _ = _ := by field_simp [hKA.ne']
  have haSqδ : a ^ 2 ≤ δ := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ha (haδ.trans hδ1)).trans haδ
  have hlong : K * a ^ 3 + 2 * A * a ^ 4 ≤ (saddleLam V / 8) * a ^ 2 := by
    calc
      _ = (K * a + (2 * A) * a ^ 2) * a ^ 2 := by ring
      _ ≤ ((K + 2 * A) * δ) * a ^ 2 := by
        rw [add_mul K (2 * A) δ]
        exact mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left haδ hK)
            (mul_le_mul_of_nonneg_left haSqδ (by positivity : 0 ≤ 2 * A))) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hδLam (sq_nonneg _)
  have hYoung := two_abs_mul_le_weighted_sq a (K * b ^ 2) (saddleLam V / 4) (by positivity)
  rw [abs_of_nonneg (by positivity : 0 ≤ a * (K * b ^ 2))] at hYoung
  change V.U x - V.U V.z + saddleLongQuad V s - saddleTransQuad V y -
    saddleTransCubic V (x - V.z) ≤ _ at hrem
  rw [saddleLongQuad, ← ha2] at hrem
  change V.U x ≤ V.U V.z + (saddleTransQuad V y + saddleTransCubic V y + C * b ^ 4)
  dsimp only [C]
  nlinarith only [hrem, hcub, hquart, hlong, hYoung, mul_nonneg hLam.le (sq_nonneg a)]

end EyringKramer

end
