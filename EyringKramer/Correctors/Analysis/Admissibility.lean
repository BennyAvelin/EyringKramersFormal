/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.CutoffExistence
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Frozen.Thm.CorrectorSeqExistsUnique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Compact
import EyringKramer.Correctors.Analysis.CutoffBasic

/-! # Admissibility of the global corrector trial

The compact correction preserves the separator's terminal values and gives `trial` the weak
gradient `trialGradient`.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

/-- For each corrector sequence, truncation order `M` and `0 < ε ≤ 1`, `trial` is admissible for
capacity with weak gradient `trialGradient`. Its difference from the separator `Z.ζ` has compact
support contained in `neck V r`. -/
theorem trial_admissible {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (_hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        ∀ M : ℕ, ∀ ε : Ioc (0 : ℝ) 1,
          IsCapacityAdmissible Tm ε (trial Z χs χy (saddleCorrectorData V hS) p M ε)
              (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) ∧
            HasCompactSupport (trial Z χs χy (saddleCorrectorData V hS) p M ε - Z.ζ) ∧
            tsupport (trial Z χs χy (saddleCorrectorData V hS) p M ε - Z.ζ) ⊆ neck V r := by
  classical
  obtain ⟨hS, _⟩ := correctorSeq_existsUnique V
  obtain ⟨_, hprofile⟩ := hasGradientAt_correctorProfile V
  obtain ⟨hχcompact, hχneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  refine ⟨hS, ?_⟩
  intro p hp M ε
  let 𝓔 := EuclideanSpace ℝ (Fin d)
  let D := saddleCorrectorData V hS
  let δ : ℝ := Real.sqrt (ε : ℝ)
  let χ := cutoff V χs χy
  let Q := profileSum D p M δ
  let P : 𝓔 → ℝ := fun x => q (ς * saddleS V x)
  let R : 𝓔 → ℝ := fun x => orientedProfile D p M ς δ (scaledPoint V ε x)
  let u := trial Z χs χy D p M ε
  let g := trialGradient Z χs χy D p M ε
  have hu : u = Z.ζ + χ * (R - P) := by
    funext x
    by_cases hx : x ∈ neck V r
    · simp only [u, trial, hx, ite_true]
      rfl
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχneck h))
      simp only [u, trial, hx, ite_false, Pi.add_apply, Pi.mul_apply, hzero, zero_mul, add_zero]
  have hcorr : u - Z.ζ = χ * (R - P) := by
    rw [hu, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · have hs : ContDiff ℝ 1 (saddleS V) := by
      exact (innerSL ℝ (saddleAxis V)).contDiff.comp (contDiff_id.sub contDiff_const)
    have hχdiff : ContDiff ℝ 1 χ := contDiff_one_cutoff V hχ
    have hP : ContDiff ℝ 1 P :=
      (hq.1.of_le (by simp)).comp (contDiff_const.mul hs)
    have hQ : ContDiff ℝ 1 Q := contDiff_profileSum D p M δ (hprofile p hp)
    have hscale : ContDiff ℝ 1 (scaledPoint V ε) := by
      unfold scaledPoint
      fun_prop
    have hR : ContDiff ℝ 1 R :=
      contDiff_const.add (contDiff_const.mul (hQ.comp hscale))
    have hZ : ContDiff ℝ 1 Z.ζ := Z.contDiff.of_le (by simp)
    have hudiff : ContDiff ℝ 1 u := hu ▸ hZ.add (hχdiff.mul (hR.sub hP))
    have hucompact : HasCompactSupport u := hu ▸ Z.hasCompactSupport.add hχcompact.mul_right
    have hg : gradient u = g := by
      funext x
      by_cases hx : x ∈ neck V r
      · have hneck := isOpen_neck V r
        have hZP : gradient Z.ζ x = gradient P x :=
          (Filter.eventuallyEq_of_mem (hneck.mem_nhds hx) Z.eq_profile).gradient_eq
        have hsderiv :
            HasGradientAt (fun y : 𝓔 => ς * saddleS V y) (ς • saddleAxis V) x := by
          rw [hasGradientAt_iff_hasFDerivAt]
          have hlin : HasFDerivAt (fun y : 𝓔 => y - V.z) (ContinuousLinearMap.id ℝ 𝓔) x :=
            (hasFDerivAt_id x).sub_const V.z
          have hd := ((innerSL ℝ (saddleAxis V)).hasFDerivAt.comp x hlin).const_smul ς
          refine hd.congr_fderiv ?_
          ext v
          change ς * ⟪saddleAxis V, v⟫ = ⟪ς • saddleAxis V, v⟫
          rw [real_inner_smul_left]
        have hPgrad : gradient P x = deriv q (ς * saddleS V x) • (ς • saddleAxis V) :=
          (((hq.1.differentiable (by simp) _).hasDerivAt).comp_hasGradientAt hsderiv).gradient
        have hRgrad : gradient R x = (ς * δ⁻¹) • gradient Q (scaledPoint V ε x) := by
          have hlin : HasFDerivAt (scaledPoint V ε)
              (δ⁻¹ • ContinuousLinearMap.id ℝ 𝓔) x :=
            ((hasFDerivAt_id x).sub_const V.z).const_smul δ⁻¹
          have hQx := (hQ.differentiable one_ne_zero (scaledPoint V ε x)).hasGradientAt
          have hderiv : HasGradientAt R ((ς * δ⁻¹) • gradient Q (scaledPoint V ε x)) x := by
            rw [hasGradientAt_iff_hasFDerivAt]
            refine (((hQx.hasFDerivAt.comp x hlin).const_smul ς).const_add
              ((1 - ς) / 2)).congr_fderiv ?_
            ext v
            change ς * ⟪gradient Q (scaledPoint V ε x), δ⁻¹ • v⟫ =
              ⟪(ς * δ⁻¹) • gradient Q (scaledPoint V ε x), v⟫
            rw [real_inner_smul_right, real_inner_smul_left, mul_assoc]
          exact hderiv.gradient
        rw [hu]
        change gradient (Z.ζ + fun y => χ y * (R y - P y)) x = g x
        rw [TauCeti.gradient_add (hZ.differentiable one_ne_zero x)
          ((hχdiff.mul (hR.sub hP)).differentiable one_ne_zero x)]
        change gradient Z.ζ x + gradient (fun y => χ y * (R - P) y) x = g x
        rw [TauCeti.gradient_fun_mul (g := R - P) (hχdiff.differentiable one_ne_zero x)
          ((hR.sub hP).differentiable one_ne_zero x),
          TauCeti.gradient_sub (hR.differentiable one_ne_zero x)
            (hP.differentiable one_ne_zero x), hZP, hPgrad, hRgrad]
        simp only [g, trialGradient, Pi.add_apply, mainField, indicator_of_mem hx, patch, hx,
          ite_true, RCLike.conj_to_real, Pi.sub_apply]
        change _ = (ς * χ x / δ) • gradient Q (scaledPoint V ε x) +
          (((1 - χ x) * deriv q (ς * saddleS V x)) • (ς • saddleAxis V) +
            (R x - P x) • gradient χ x)
        simp only [smul_sub, smul_smul, sub_mul, one_mul, div_eq_mul_inv, sub_smul,
          ← mul_assoc, mul_comm (χ x) ς]
        abel
      · have hz : u =ᶠ[𝓝 x] Z.ζ := by
          apply (isClosed_tsupport χ).isOpen_compl.eventually_mem
            (show x ∉ tsupport χ from fun h => hx (hχneck h)) |>.mono
          intro y hy
          rw [hu, Pi.add_apply, Pi.mul_apply, image_eq_zero_of_notMem_tsupport hy,
            zero_mul, add_zero]
        simpa only [g, trialGradient, Pi.add_apply, mainField, indicator_of_notMem hx, patch,
          hx, ite_false, zero_add] using hz.gradient_eq
    refine ⟨?_, ?_, ?_⟩
    · change MemWeightedH1 V ε u g
      rw [← hg]
      refine ⟨?_, hudiff.continuous.memLp_of_hasCompactSupport hucompact,
        hucompact.memLp_gradient hudiff⟩
      have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        (μ := (volume : Measure 𝓔)) (Ω := ⊤) hudiff.contDiffOn
      refine ⟨hudiff.continuous.locallyIntegrable,
        (hudiff.continuous_gradient one_ne_zero).locallyIntegrable, fun φ hφ hφc v => ?_⟩
      have hid := (hw.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨φ, hφ, hφc, subset_univ _⟩
      have hline (x : 𝓔) : lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
        (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
      simpa only [TestFunction.coe_mk, hline, smul_eq_mul, innerSL_apply_apply, mul_comm] using hid
    · refine ae_of_all _ fun x hx => ?_
      have hxA := interior_subset hx
      have hxN : x ∉ neck V r :=
        fun h => Set.disjoint_left.mp hN (subset_closure h) (Or.inl hxA)
      simpa only [u, trial, hxN, ite_false] using Z.eventually_eq_one.self_of_nhdsSet x hxA
    · refine ae_of_all _ fun x hx => ?_
      have hxB := interior_subset hx
      have hxN : x ∉ neck V r :=
        fun h => Set.disjoint_left.mp hN (subset_closure h) (Or.inr hxB)
      simpa only [u, trial, hxN, ite_false] using Z.eventually_eq_zero.self_of_nhdsSet x hxB
  · change HasCompactSupport (u - Z.ζ)
    rw [hcorr]
    exact hχcompact.mul_right
  · change tsupport (u - Z.ζ) ⊆ neck V r
    rw [hcorr]
    exact tsupport_mul_subset_left.trans hχneck

end EyringKramer.CorrectorAnalysis
