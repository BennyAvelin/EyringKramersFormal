/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import EyringKramer.Setting.Assumptions

/-!
# Hessian symmetry and the second-order minimum test

For a function `f : ℝ^d → ℝ` that is `C²` at `x`, the coordinate matrix of the second Fréchet
derivative `D²f(x)` is symmetric. At a local minimum this matrix is positive semidefinite,
and it is positive definite when its determinant is nonzero. The semidefinite test uses
the second-order Taylor expansion along a ray in a ball on which `f` is differentiable.

In particular, the Hessians at the two nondegenerate minima of an `EKPotential` are
positive definite and have positive determinants.
-/

open Filter Topology Asymptotics Set

namespace EyringKramer

/-- Along a ray from `x`, small positive times stay close to `x`. -/
private lemma tendsto_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x u : E) :
    Tendsto (fun h : ℝ => x + h • u) (𝓝 0) (𝓝 x) := by
  have : Continuous fun h : ℝ => x + h • u :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [zero_smul, add_zero] using this.tendsto 0

/-- Second-order necessary condition: at a local minimum of a `C²`-at-a-point function, the
second derivative is nonnegative on the diagonal. -/
private lemma fderiv_fderiv_self_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) (w : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x w w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually (by simp))
  have hint : interior (Metric.ball x r) = Metric.ball x r := Metric.isOpen_ball.interior_eq
  have hdiff : ∀ y ∈ interior (Metric.ball x r), HasFDerivAt f (fderiv ℝ f y) y := by
    intro y hy
    rw [hint] at hy
    exact ((hball y hy).differentiableAt (by norm_num)).hasFDerivAt
  have hx2 : HasFDerivWithinAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
      (interior (Metric.ball x r)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), x + c • w ∈ Metric.ball x r :=
    nhdsWithin_le_nhds (tendsto_ray x w (Metric.ball_mem_nhds x hr))
  obtain ⟨c, hcs, hc⟩ := (hev.and self_mem_nhdsWithin).exists
  have hT := (convex_ball x r).taylor_approx_two_segment hdiff (Metric.mem_ball_self hr) hx2
    (v := 0) (w := c • w) (by simpa only [hint, add_zero] using Metric.mem_ball_self (x := x) hr)
    (by simpa only [hint, add_zero] using hcs)
  set q := fderiv ℝ (fderiv ℝ f) x (c • w) (c • w) with hq_def
  have hq : 0 ≤ q := by
    by_contra hneg
    push Not at hneg
    have hε : 0 < -q / 4 := by linarith
    have h1 := hT.def hε
    have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), f x ≤ f (x + h • (c • w)) :=
      nhdsWithin_le_nhds (tendsto_ray x (c • w) hmin)
    obtain ⟨h, hh1, hh2, hpos⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    have hpos' : 0 < h := hpos
    simp only [smul_zero, add_zero, map_zero, zero_apply,
      hmin.fderiv_eq_zero, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs] at hh1
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2)] at hh1
    have hh3 := (abs_le.1 hh1).2
    have : 0 < h ^ 2 := by positivity
    nlinarith
  have hcq : q = c ^ 2 * fderiv ℝ (fderiv ℝ f) x w w := by
    simp only [hq_def, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hc' : 0 < c := hc
  have : 0 < c ^ 2 := by positivity
  nlinarith

/-- **Hessian tests.** The coordinate Hessian of a `C²`-at-`x` function is symmetric; at a local
minimum it is positive semidefinite, and positive definite when its determinant is nonzero. -/
public theorem hessian_tests {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiffAt ℝ 2 f x) :
    let H : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
      fderiv ℝ (fun y => fderiv ℝ f y) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    H.IsHermitian ∧ (IsLocalMin f x → H.PosSemidef ∧ (H.det ≠ 0 → H.PosDef)) := by
  intro H
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hH : H.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [H, Matrix.of_apply, star_trivial]
    exact hsymm _ _
  refine ⟨hH, fun hmin => ?_⟩
  have hpsd : H.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    have key := fderiv_fderiv_self_nonneg hf hmin
      (∑ i, v i • EuclideanSpace.single i (1 : ℝ))
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at key
    rw [Finset.sum_comm] at key
    convert key using 1
    simp only [H, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm (EuclideanSpace.single i 1)]
    ring
  exact ⟨hpsd, fun hdet => hpsd.posDef_iff_det_ne_zero.2 hdet⟩

/-- The coordinate Hessian of a smooth real-valued function is symmetric. -/
public theorem isHermitian_hessianMatrix {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix U hU x).IsHermitian :=
  (hessian_tests U x (hU.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).1

/-- At each minimum of an `EKPotential`, the Hessian is positive definite and has
positive determinant. -/
public theorem minima_hessian_posDef {d : ℕ} (V : EKPotential d) :
    (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef ∧
    0 < (hessianMatrix V.U V.isEKPotential.smooth V.mA).det ∧
    (hessianMatrix V.U V.isEKPotential.smooth V.mB).PosDef ∧
    0 < (hessianMatrix V.U V.isEKPotential.smooth V.mB).det := by
  have hV := potential_assumptions V
  have hA : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef :=
    ((hessian_tests V.U V.mA (hV.smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).2
      hV.isLocalMin_mA).2 hV.det_mA_ne_zero
  have hB : (hessianMatrix V.U V.isEKPotential.smooth V.mB).PosDef :=
    ((hessian_tests V.U V.mB (hV.smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).2
      hV.isLocalMin_mB).2 hV.det_mB_ne_zero
  exact ⟨hA, hA.det_pos, hB, hB.det_pos⟩

end EyringKramer
