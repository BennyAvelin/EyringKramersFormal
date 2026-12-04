/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.Admissibility
import EyringKramer.Correctors.Algebra.GradientFields
import TauCeti.Analysis.Calculus.Gradient
import EyringKramer.Correctors.Analysis.CutoffBasic

/-! # Pointwise gradient splitting of the global corrector trial

The product rule splits the gradient of `trial` into the rescaled profile field `mainField` and the
correction `patch`.
-/

public noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

/-- For each corrector sequence, order and `0 < ε ≤ 1`, the pointwise gradient of `trial` equals
`mainField + patch`. Outside the neck the trial agrees locally with the separator, and the main
field vanishes. -/
theorem gradient_trial {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        ∀ M : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
          gradient (trial Z χs χy (saddleCorrectorData V hS) p M ε) x =
            mainField V r ς χs χy (saddleCorrectorData V hS) p M ε x +
              patch Z χs χy (saddleCorrectorData V hS) p M ε x := by
  classical
  obtain ⟨hS, hadm⟩ := trial_admissible V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hprofile⟩ := hasGradientAt_correctorProfile V
  refine ⟨hS, ?_⟩
  intro p hp M ε x
  let E := EuclideanSpace ℝ (Fin d)
  let D := saddleCorrectorData V hS
  let δ : ℝ := Real.sqrt (ε : ℝ)
  let χ := cutoff V χs χy
  let P : E → ℝ := fun y => q (ς * saddleS V y)
  let Q := profileSum D p M δ
  let R : E → ℝ := fun y => orientedProfile D p M ς δ (scaledPoint V ε y)
  let u := trial Z χs χy D p M ε
  change gradient u x = mainField V r ς χs χy D p M ε x + patch Z χs χy D p M ε x
  by_cases hx : x ∈ neck V r
  · have hneck := isOpen_neck V r
    have hu : u =ᶠ[𝓝 x] P + χ * (R - P) := by
      filter_upwards [hneck.mem_nhds hx] with y hy
      simp only [u, trial, hy, ite_true, Z.eq_profile y hy, Pi.add_apply, Pi.mul_apply,
        Pi.sub_apply]
      rfl
    have hs : HasGradientAt (fun y : E => ς * saddleS V y) (ς • saddleAxis V) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h := ((innerSL ℝ (saddleAxis V)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const V.z)).const_smul ς
      refine h.congr_fderiv ?_
      ext v
      change ς * ⟪saddleAxis V, v⟫ = ⟪ς • saddleAxis V, v⟫
      rw [real_inner_smul_left]
    have hP : HasGradientAt P (deriv q (ς * saddleS V x) • (ς • saddleAxis V)) x :=
      ((hq.1.differentiable (by simp) _).hasDerivAt).comp_hasGradientAt hs
    have hχx : DifferentiableAt ℝ χ x :=
      (contDiff_one_cutoff V hχ).differentiable one_ne_zero x
    have hQ : DifferentiableAt ℝ Q (scaledPoint V ε x) :=
      DifferentiableAt.fun_sum fun k _ =>
        (hprofile p hp k (scaledPoint V ε x)).hasFDerivAt.differentiableAt.const_mul _
    have hR : HasGradientAt R ((ς * δ⁻¹) • gradient Q (scaledPoint V ε x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hscale : HasFDerivAt (scaledPoint V ε) (δ⁻¹ • ContinuousLinearMap.id ℝ E) x :=
        ((hasFDerivAt_id x).sub_const V.z).const_smul δ⁻¹
      refine (((hQ.hasGradientAt.hasFDerivAt.comp x hscale).const_smul ς).const_add
        ((1 - ς) / 2)).congr_fderiv ?_
      ext v
      change ς * ⟪gradient Q (scaledPoint V ε x), δ⁻¹ • v⟫ =
        ⟪(ς * δ⁻¹) • gradient Q (scaledPoint V ε x), v⟫
      rw [real_inner_smul_right, real_inner_smul_left, mul_assoc]
    have hPd := hP.hasFDerivAt.differentiableAt
    have hRd := hR.hasFDerivAt.differentiableAt
    rw [hu.gradient_eq, TauCeti.gradient_add hPd (hχx.mul (hRd.sub hPd))]
    change gradient P x + gradient (fun y => χ y * (R - P) y) x = _
    rw [TauCeti.gradient_fun_mul hχx (hRd.sub hPd), TauCeti.gradient_sub hRd hPd,
      hP.gradient, hR.gradient]
    simp only [mainField, indicator_of_mem hx, patch, hx, ite_true, RCLike.conj_to_real,
      Pi.sub_apply]
    change _ = (ς * χ x / δ) • gradient Q (scaledPoint V ε x) +
      (((1 - χ x) * deriv q (ς * saddleS V x)) • (ς • saddleAxis V) +
        (R x - P x) • gradient χ x)
    simp only [smul_sub, smul_smul, sub_mul, one_mul, div_eq_mul_inv, sub_smul,
      ← mul_assoc, mul_comm (χ x) ς]
    abel
  · have hsupp : tsupport (u - Z.ζ) ⊆ neck V r := (hadm p hp M ε).2.2
    have hu : u =ᶠ[𝓝 x] Z.ζ := by
      have hx' : x ∈ (tsupport (u - Z.ζ))ᶜ := fun h => hx (hsupp h)
      filter_upwards [isClosed_tsupport (u - Z.ζ) |>.isOpen_compl.mem_nhds hx'] with y hy
      have hzero : (u - Z.ζ) y = 0 := image_eq_zero_of_notMem_tsupport hy
      exact sub_eq_zero.mp hzero
    simpa only [mainField, indicator_of_notMem hx, patch, hx, ite_false, zero_add]
      using hu.gradient_eq

end EyringKramer.CorrectorAnalysis

end
