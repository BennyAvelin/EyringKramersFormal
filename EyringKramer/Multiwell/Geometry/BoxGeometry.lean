/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleBox
import EyringKramer.Lib.Calculus.FiniteTaylor
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Setting.SaddleTaylor

/-! # Taylor, face and cone estimates for saddle boxes -/

public noncomputable section

open Matrix Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Geometry

/-- The sum of the saddle quadratics controls the full displacement from the saddle. -/
theorem exists_pos_mul_norm_sq_le_saddleQuadratics {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (z : HeightSaddle L) :
    ∃ c > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      c * ‖x - z.val‖ ^ 2 ≤ (saddleQuadratics z x).1 + (saddleQuadratics z x).2 := by
  obtain ⟨hlam, hunit, _, _, _, _, hpos, _⟩ := height_saddle_axis_spec z
  have hquad (x : EuclideanSpace ℝ (Fin d)) :
      LocalSaddle.quadraticTerm U.U z.val (x - z.val) =
        -(saddleQuadratics z x).1 + (saddleQuadratics z x).2 := by
    simpa only [add_sub_cancel] using
      (LocalSaddle.scaled_profile_identification ⟨hlam, hunit, hpos⟩).1 (x - z.val)
  have hdot (v : EuclideanSpace ℝ (Fin d)) :
      WithLp.ofLp v ⬝ᵥ WithLp.ofLp z.axis = ⟪v, z.axis⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  obtain ⟨c, hc, hcoercive⟩ := exists_pos_mul_norm_sq_le_quadraticPhase z.precision hpos
  refine ⟨c, hc, fun x => ?_⟩
  let v := x - z.val
  let s : ℝ := ⟪v, z.axis⟫
  have hphase : quadraticPhase z.precision v =
      LocalSaddle.quadraticTerm U.U z.val v + z.lam * s ^ 2 := by
    rw [quadraticPhase_eq_dotProduct, LocalSaddle.quadraticTerm, iteratedFDeriv_two_apply,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth, HeightSaddle.precision]
    simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
      IsCentralScalar.op_smul_eq_smul, smul_eq_mul, dotProduct_comm (WithLp.ofLp z.axis)
        (WithLp.ofLp v), hdot]
    change _ / 2 = _ / 2 + z.lam * (⟪v, z.axis⟫ : ℝ) ^ 2
    ring
  have hg : (saddleQuadratics z x).1 = z.lam * s ^ 2 / 2 := rfl
  have h := hcoercive v
  rw [hphase, hquad x] at h
  linarith only [h, hg]

/-- One radius controls both the Taylor remainder on the closed saddle box and the signed
axial derivative on its part with `g ≥ r / 256`. The radius estimates generalize the local
Taylor arguments in `EyringKramer/Passage/NeckScaleChoice.lean` and
`EyringKramer/Passage/LocalDescent.lean`. -/
theorem exists_box_taylor_radius {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) r₀,
      (∀ x, (saddleQuadratics z x).1 ≤ 4 * r → (saddleQuadratics z x).2 ≤ r →
        |U.U x - (L.H - (saddleQuadratics z x).1 + (saddleQuadratics z x).2)| ≤
          ((saddleQuadratics z x).1 + (saddleQuadratics z x).2) / 8) ∧
      ∀ x, r / 256 ≤ (saddleQuadratics z x).1 →
        (saddleQuadratics z x).1 ≤ 4 * r → (saddleQuadratics z x).2 ≤ r →
        SignType.sign (⟪x - z.val, z.axis⟫ : ℝ) * fderiv ℝ U.U x z.axis ≤
          -(7 / 8) * z.lam * |(⟪x - z.val, z.axis⟫ : ℝ)| := by
  obtain ⟨hlam, hunit, heig, _, _, _, hpos, _⟩ := height_saddle_axis_spec z
  have hcrit : fderiv ℝ U.U z.val = 0 := z.property.1
  have hheight : U.U z.val = L.H := z.property.2
  have hquad (x : EuclideanSpace ℝ (Fin d)) :
      LocalSaddle.quadraticTerm U.U z.val (x - z.val) =
        -(saddleQuadratics z x).1 + (saddleQuadratics z x).2 := by
    simpa only [add_sub_cancel] using
      (LocalSaddle.scaled_profile_identification ⟨hlam, hunit, hpos⟩).1 (x - z.val)
  have hdot (v : EuclideanSpace ℝ (Fin d)) :
      WithLp.ofLp v ⬝ᵥ WithLp.ofLp z.axis = ⟪v, z.axis⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  obtain ⟨c, hc, hcoerciveBox⟩ := exists_pos_mul_norm_sq_le_saddleQuadratics z
  -- Taylor bounds at the saddle for the potential and the fixed axial derivative.
  obtain ⟨C, hC, hUrest⟩ := finite_taylor_bound_and_lagrange.1 U.U 2 univ isOpen_univ
    (U.smooth.of_le (by simp)).contDiffOn z.val (Metric.closedBall z.val 1)
    (mem_univ _) (isCompact_closedBall _ _) (subset_univ _)
  let axial : EuclideanSpace ℝ (Fin d) → ℝ := fun x => fderiv ℝ U.U x z.axis
  have hdiff : ContDiff ℝ 2 (fderiv ℝ U.U) := U.smooth.fderiv_right (by simp)
  have haxial : ContDiff ℝ 2 axial :=
    (ContinuousLinearMap.apply ℝ ℝ z.axis).contDiff.comp hdiff
  obtain ⟨D, hD, hDrest⟩ := finite_taylor_bound_and_lagrange.1 axial 1 univ isOpen_univ
    haxial.contDiffOn z.val (Metric.closedBall z.val 1)
    (mem_univ _) (isCompact_closedBall _ _) (subset_univ _)
  have htaylor (x : EuclideanSpace ℝ (Fin d)) :
      taylorValue U.U z.val 2 (x - z.val) =
        L.H - (saddleQuadratics z x).1 + (saddleQuadratics z x).2 := by
    have h := hquad x
    unfold LocalSaddle.quadraticTerm at h
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hheight, hcrit, zero_apply]
    norm_num [Nat.factorial]
    linarith only [h]
  have hlinear (v : EuclideanSpace ℝ (Fin d)) :
      taylorValue axial z.val 1 v = -z.lam * ⟪v, z.axis⟫ := by
    have hzero : axial z.val = 0 := by
      change fderiv ℝ U.U z.val z.axis = 0
      rw [hcrit, zero_apply]
    have hd := (ContinuousLinearMap.apply ℝ ℝ z.axis).fderiv_comp_left
      (hdiff.differentiable (by decide) z.val)
    change fderiv ℝ axial z.val = _ at hd
    have hB : fderiv ℝ (fderiv ℝ U.U) z.val v z.axis = -z.lam * ⟪v, z.axis⟫ := by
      rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth, heig,
        dotProduct_smul, smul_eq_mul, hdot]
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hzero, hd, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, zero_add]
    exact hB
  -- The box gives `c ‖x - z‖² ≤ 5r`. On the axial region, `r ≤ 128 λ |s|²`,
  -- and `|s| ≤ ‖x - z‖ ≤ ρ` absorbs one power of `|s|` in the derivative error.
  let ρ := min 1 (min (c / 8 / C) (c / 5120 / D))
  have hρ : 0 < ρ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hρC : C * ρ ≤ c / 8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hρD : D * ρ ≤ c / 5120 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_right _ _))
  let r₀ := c * ρ ^ 2 / 5
  refine ⟨r₀, by positivity, fun r hr => ?_⟩
  have hnear (x : EuclideanSpace ℝ (Fin d)) (hg : (saddleQuadratics z x).1 ≤ 4 * r)
      (hj : (saddleQuadratics z x).2 ≤ r) :
      c * ‖x - z.val‖ ^ 2 ≤ 5 * r ∧ ‖x - z.val‖ ≤ ρ ∧ x ∈ Metric.closedBall z.val 1 := by
    have hbox := (hcoerciveBox x).trans (show _ ≤ 5 * r by linarith only [hg, hj])
    have hscale : 5 * r ≤ c * ρ ^ 2 := by
      have h := hr.2
      dsimp only [r₀] at h
      linarith only [h]
    have hdist : ‖x - z.val‖ ≤ ρ :=
      (sq_le_sq₀ (norm_nonneg _) hρ.le).mp
        ((mul_le_mul_iff_right₀ hc).mp (hbox.trans hscale))
    exact ⟨hbox, hdist, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hdist.trans (min_le_left _ _)⟩
  constructor
  · intro x hg hj
    obtain ⟨_, hxρ, hx⟩ := hnear x hg hj
    calc
      _ ≤ C * ‖x - z.val‖ ^ 3 := by simpa only [htaylor x] using hUrest x hx
      _ = (C * ‖x - z.val‖) * ‖x - z.val‖ ^ 2 := by ring
      _ ≤ (c / 8) * ‖x - z.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hxρ hC.le).trans hρC)
          (sq_nonneg _)
      _ = (c * ‖x - z.val‖ ^ 2) / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hcoerciveBox x) (by norm_num)
  · intro x hgmin hg hj
    obtain ⟨hbox, hxρ, hx⟩ := hnear x hg hj
    let s : ℝ := ⟪x - z.val, z.axis⟫
    have hsρ : |s| ≤ ρ := by
      have h := abs_real_inner_le_norm (x - z.val) z.axis
      rw [hunit, mul_one] at h
      exact h.trans hxρ
    have hrbound : r ≤ 128 * z.lam * |s| ^ 2 := by
      change r / 256 ≤ z.lam * s ^ 2 / 2 at hgmin
      rw [sq_abs]
      linarith only [hgmin]
    have hDsmall : 640 * D * |s| ≤ c / 8 := by
      have h := (mul_le_mul_of_nonneg_left hsρ hD.le).trans hρD
      linarith only [h]
    have herr : D * ‖x - z.val‖ ^ 2 ≤ z.lam * |s| / 8 := by
      apply (mul_le_mul_iff_right₀ hc).mp
      calc
        c * (D * ‖x - z.val‖ ^ 2) = D * (c * ‖x - z.val‖ ^ 2) := mul_left_comm _ _ _
        _ ≤ D * (5 * r) := mul_le_mul_of_nonneg_left hbox hD.le
        _ ≤ D * (5 * (128 * z.lam * |s| ^ 2)) := by gcongr
        _ = (640 * D * |s|) * (z.lam * |s|) := by ring
        _ ≤ (c / 8) * (z.lam * |s|) :=
          mul_le_mul_of_nonneg_right hDsmall (mul_nonneg hlam.le (abs_nonneg _))
        _ = c * (z.lam * |s| / 8) := by ring
    have hbound : |axial x + z.lam * s| ≤ z.lam * |s| / 8 := by
      have h := hDrest x hx
      rw [hlinear, neg_mul, sub_neg_eq_add] at h
      exact h.trans herr
    change (SignType.sign s : ℝ) * axial x ≤ -(7 / 8) * z.lam * |s|
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have h := (abs_le.mp hbound).1
      rw [sign_neg hs, abs_of_neg hs]
      rw [abs_of_neg hs] at h
      change (-1 : ℝ) * axial x ≤ _
      linarith only [h]
    · simp only [hs, sign_zero, SignType.coe_zero, abs_zero, zero_mul, mul_zero, le_refl]
    · have h := (abs_le.mp hbound).2
      rw [sign_pos hs, abs_of_pos hs]
      rw [abs_of_pos hs] at h
      change (1 : ℝ) * axial x ≤ _
      linarith only [h]

/-- A zero transverse quadratic on the stable hyperplane would give a whole line at
height `H` by the box Taylor estimate, contrary to quadratic confinement. -/
private theorem eq_saddle_of_zero_quadratics {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (N : SaddleBox z)
    (x : EuclideanSpace ℝ (Fin d)) (hs : (⟪x - z.val, z.axis⟫ : ℝ) = 0)
    (hj : (saddleQuadratics z x).2 = 0) : x = z.val := by
  have hj' : dotProduct (WithLp.ofLp (x - z.val))
      (z.precision *ᵥ WithLp.ofLp (x - z.val)) = 0 := by
    simp only [saddleQuadratics, hs, zero_smul, sub_zero] at hj
    linarith only [hj]
  have hquad (t : ℝ) :
      saddleQuadratics z (z.val + t • (x - z.val)) = (0, 0) := by
    simp only [saddleQuadratics, add_sub_cancel_left, real_inner_smul_left, hs,
      mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_smul, sub_zero,
      WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      hj', smul_zero]
  have hlevel (t : ℝ) : U.U (z.val + t • (x - z.val)) = L.H := by
    have ht := N.taylor (z.val + t • (x - z.val))
    rw [hquad] at ht
    have hb := ht (by linarith only [N.radius_pos]) N.radius_pos.le
    simp only [sub_zero, add_zero, zero_div] at hb
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))
  by_contra hx
  have hw : 0 < ‖x - z.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
  let M := (L.H + b) / a
  let t := (|M| + ‖z.val‖ + 2) / ‖x - z.val‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hw.le
  have hnorm : ‖t • (x - z.val)‖ = |M| + ‖z.val‖ + 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ (ne_of_gt hw)
  have hlower : |M| + 2 ≤ ‖z.val + t • (x - z.val)‖ := by
    have htriangle := norm_sub_le (z.val + t • (x - z.val)) z.val
    rw [add_sub_cancel_left, hnorm] at htriangle
    linarith only [htriangle]
  have hbound : ‖z.val + t • (x - z.val)‖ ^ 2 ≤ M := by
    apply (le_div_iff₀ ha).2
    have h := hb (z.val + t • (x - z.val))
    rw [hlevel] at h
    linarith only [h]
  nlinarith only [hbound, hlower, le_abs_self M, abs_nonneg M,
    sq_nonneg (‖z.val + t • (x - z.val)‖ - 1)]

/-- The whole closed face is below the saddle height. Away from the saddle, the
closed box sublevel lies in the cone `j ≤ (9 / 7) g` with nonzero unstable coordinate.

The arithmetic bounds generalize `IsNeckScale.potential_bounds` from
`EyringKramer/Passage/NeckScale.lean` to the supplied multiwell box.
-/
theorem box_face_and_cone {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    (∀ x, (saddleQuadratics z x).1 = 4 * N.r →
      (saddleQuadratics z x).2 ≤ N.r → U.U x < L.H) ∧
    ∀ x, (saddleQuadratics z x).1 ≤ 4 * N.r →
      (saddleQuadratics z x).2 ≤ N.r → U.U x ≤ L.H → x ≠ z.val →
      (⟪x - z.val, z.axis⟫ : ℝ) ≠ 0 ∧
        (saddleQuadratics z x).2 ≤ (9 / 7) * (saddleQuadratics z x).1 := by
  constructor
  · intro x hg hj
    have hupper := (abs_le.mp (N.taylor x hg.le hj)).2
    linarith only [hupper, hg, hj, N.radius_pos]
  · intro x hg hj hU hx
    have herror := N.taylor x hg hj
    have hlower := (abs_le.mp herror).1
    have hcone : (saddleQuadratics z x).2 ≤ (9 / 7) * (saddleQuadratics z x).1 := by
      linarith only [hlower, hU]
    refine ⟨?_, hcone⟩
    intro hs
    have hgzero : (saddleQuadratics z x).1 = 0 := by
      simp only [saddleQuadratics, hs, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    have hjzero : (saddleQuadratics z x).2 = 0 := by
      have hnonneg := (abs_nonneg _).trans herror
      rw [hgzero] at hcone hnonneg
      linarith only [hcone, hnonneg]
    exact hx (eq_saddle_of_zero_quadratics N x hs hjzero)

end EyringKramer.Multiwell.Geometry

end
