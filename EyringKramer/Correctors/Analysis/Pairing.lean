/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.Current
import EyringKramer.Correctors.Analysis.CompactIntegration
import EyringKramer.Poisson.Density
import TauCeti.MeasureTheory.Function.Lp.Duality
import EyringKramer.Correctors.Analysis.GradientSplitting
import EyringKramer.Correctors.Analysis.Patch
import EyringKramer.Correctors.Analysis.VectorRemainder
import EyringKramer.Correctors.Analysis.Taylor
import EyringKramer.Correctors.Algebra.GradientFields
import EyringKramer.Correctors.Analysis.CutoffExistence
import EyringKramer.Correctors.Analysis.ModelMeasure
import EyringKramer.Correctors.Analysis.PolynomialMoments
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Decomposition of the corrector energy pairing

The density factorization splits the trial pairing into the finite current, vector remainder and
patch. Integration by parts expresses the current pairing through `cutoffSource`, and approximation
extends the identity to tests in `MemVD`.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace EyringKramer.CorrectorAnalysis

private theorem continuous_gradient_correctorProfile {d : ℕ} (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
    (k : ℕ) : Continuous (gradient (correctorProfile (saddleCorrectorData V hS) p k)) := by
  let D := saddleCorrectorData V hS
  obtain ⟨_, hprofile⟩ := hasGradientAt_correctorProfile V
  change Continuous (gradient (correctorProfile D p k))
  have heq : gradient (correctorProfile D p k) = fun ξ =>
      leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ :=
    funext fun ξ => (hprofile p hp k ξ).gradient
  rw [heq]
  have hf : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      leadingProfileDeriv D.lam ⟪D.e, ξ⟫) := by
    unfold leadingProfileDeriv
    fun_prop
  have hpoly : Continuous (evalVec (correctorField D p k)) := by
    unfold evalVec
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i =>
        (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1)
          (correctorField D p k i)).continuous)
  exact hf.smul hpoly

private theorem continuous_gradient_profileSum {d : ℕ} (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
    (M : ℕ) (δ : ℝ) : Continuous (gradient (profileSum (saddleCorrectorData V hS) p M δ)) := by
  obtain ⟨_, hprofile⟩ := hasGradientAt_correctorProfile V
  exact (contDiff_profileSum _ p M δ (hprofile p hp)).continuous_gradient one_ne_zero

private theorem mainField_eq_smul {d : ℕ} (V : EKPotential d) (r ς : ℝ)
    (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχneck : tsupport (cutoff V χs χy) ⊆ neck V r)
    (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (ε : Ioc (0 : ℝ) 1) :
    mainField V r ς χs χy D p M ε = fun x =>
      (ς * cutoff V χs χy x / Real.sqrt (ε : ℝ)) •
        gradient (profileSum D p M (Real.sqrt (ε : ℝ))) (scaledPoint V ε x) := by
  funext x
  by_cases hx : x ∈ neck V r
  · exact indicator_of_mem hx _
  · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hx (hχneck h))
    simp only [mainField, indicator_of_notMem hx, hzero, mul_zero, zero_div, zero_smul]

private theorem memLp_trialGradient {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
    (M : ℕ) (ε : Ioc (0 : ℝ) 1) :
    MemLp (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) 2 (gibbs V ε) := by
  classical
  obtain ⟨_, hgradient⟩ := gradient_trial V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hprofile⟩ := hasGradientAt_correctorProfile V
  obtain ⟨hχcompact, hχneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  let E := EuclideanSpace ℝ (Fin d)
  let D := saddleCorrectorData V hS
  let δ : ℝ := Real.sqrt (ε : ℝ)
  let χ := cutoff V χs χy
  let ξ := scaledPoint V ε
  let Q := profileSum D p M δ
  have hzero (x : E) (hx : x ∉ neck V r) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχneck h))
  -- Derive integrability from the classical trial; gradient_trial identifies its field.
  let P : E → ℝ := fun x => q (ς * saddleS V x)
  let R : E → ℝ := fun x => orientedProfile D p M ς δ (ξ x)
  let u := trial Z χs χy D p M ε
  have hu : u = Z.ζ + χ * (R - P) := by
    funext x
    by_cases hx : x ∈ neck V r
    · simp only [u, trial, hx, ite_true]
      rfl
    · simp only [u, trial, hx, ite_false, Pi.add_apply, Pi.mul_apply,
        hzero x hx, zero_mul, add_zero]
  have hQdiff : ContDiff ℝ 1 Q := contDiff_profileSum D p M δ (hprofile p hp)
  have hs : ContDiff ℝ 1 (saddleS V) :=
    (innerSL ℝ (saddleAxis V)).contDiff.comp (contDiff_id.sub contDiff_const)
  have hχdiff : ContDiff ℝ 1 χ := contDiff_one_cutoff V hχ
  have hscaleDiff : ContDiff ℝ 1 ξ := by unfold ξ scaledPoint; fun_prop
  have hP : ContDiff ℝ 1 P :=
    (hq.1.of_le (by simp)).comp (contDiff_const.mul hs)
  have hRdiff : ContDiff ℝ 1 R :=
    contDiff_const.add (contDiff_const.mul (hQdiff.comp hscaleDiff))
  have hudiff : ContDiff ℝ 1 u :=
    hu ▸ (Z.contDiff.of_le (by simp)).add (hχdiff.mul (hRdiff.sub hP))
  have hucompact : HasCompactSupport u :=
    hu ▸ Z.hasCompactSupport.add hχcompact.mul_right
  have htrialgrad : gradient u = trialGradient Z χs χy D p M ε :=
    funext fun x => hgradient p hp M ε x
  have hclassical : MemLp (gradient u) 2 (gibbs V ε) :=
    hucompact.memLp_gradient hudiff
  rw [← htrialgrad]
  exact hclassical

/-- On the rescaled neck, the Gibbs density factors into the saddle-height factor,
`exp(-modelPotential V ξ)` and `weight V`. For smooth compactly supported tests away from the
terminals, the trial energy pairing is the sum of the vector remainder, the finite current and the
patch pairings. -/
theorem pairing_decomposition {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∀ ε : Ioc (0 : ℝ) 1,
        (∀ ξ : EuclideanSpace ℝ (Fin d), V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r →
          gibbsDensity V ε (V.z + Real.sqrt (ε : ℝ) • ξ) =
            Real.exp (-V.U V.z / (ε : ℝ)) * Real.exp (-modelPotential V ξ) *
              weight V (Real.sqrt (ε : ℝ)) ξ) ∧
        ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v →
          HasCompactSupport v → tsupport v ⊆ (Tm.A ∪ Tm.B)ᶜ →
          energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε)
              (gradient v) =
            remainderPairing V r ς χs χy (saddleCorrectorData V hS) p M ε (gradient v) +
              currentPairing V r ς χs χy (saddleCorrectorData V hS) p M ε (gradient v) +
                energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε)
                  (gradient v) := by
  classical
  obtain ⟨hS, _⟩ := gradient_trial V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hvector⟩ := vector_remainder V r
  obtain ⟨_, hidentity, _⟩ := taylor_continuation V r
  obtain ⟨hχcompact, hχneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  have hχcont := continuous_cutoff V hχ
  refine ⟨hS, fun p hp M ε => ⟨?_, ?_⟩⟩
  · intro ξ _
    have hid := hidentity (Real.sqrt (ε : ℝ)) ξ
    rw [Real.sq_sqrt (noise_pos ε).le] at hid
    have hU : V.U (V.z + Real.sqrt (ε : ℝ) • ξ) = V.U V.z +
        (ε : ℝ) * modelPotential V ξ +
          (ε : ℝ) * secondOrderRemainder V.U V.z (Real.sqrt (ε : ℝ)) ξ := by
      linarith only [hid]
    rw [gibbsDensity, weight, hU, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [noise_ne_zero ε]
    ring
  · intro v hv hvc _
    let E := EuclideanSpace ℝ (Fin d)
    let D := saddleCorrectorData V hS
    let δ : ℝ := Real.sqrt (ε : ℝ)
    let χ := cutoff V χs χy
    let ξ := scaledPoint V ε
    let g := gradient v
    let Q := profileSum D p M δ
    let J : E → E := fun y => ∑ l ∈ Finset.range (M + 1), δ ^ l • current D p l y
    let T := vectorRemainder V D p M δ
    let a : E → ℝ := fun x => ⟪mainField V r ς χs χy D p M ε x, g x⟫
    let b : E → ℝ := fun x => ⟪patch Z χs χy D p M ε x, g x⟫
    let j : E → ℝ := fun x => χ x / weight V δ (ξ x) * ⟪J (ξ x), g x⟫
    let t : E → ℝ := fun x => χ x / weight V δ (ξ x) * ⟪T (ξ x), g x⟫
    have hδ : δ ≠ 0 := (Real.sqrt_pos.mpr (noise_pos ε)).ne'
    have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt (noise_pos ε).le
    have hscale : Continuous ξ := by unfold ξ scaledPoint; fun_prop
    have hg : Continuous g := hv.continuous_gradient (by simp)
    have hw := continuous_weight V r δ
    have hwne (y : E) : weight V δ y ≠ 0 := Real.exp_ne_zero _
    have hQ : Continuous (gradient Q) := continuous_gradient_profileSum V hS p hp M δ
    have hJ : Continuous J := by
      apply continuous_finsetSum
      intro l _
      have hc : Continuous (current D p l) := by
        unfold current
        apply continuous_finsetSum
        intro k _
        exact (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1)
          (weightPoly D.P (l - k))).continuous.smul
            (continuous_gradient_correctorProfile V hS p hp k)
      exact hc.const_smul (δ ^ l)
    have hT : Continuous T := (hw.smul hQ).sub hJ
    have hzero (x : E) (hx : x ∉ neck V r) : χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hχneck h))
    have hmain (x : E) : mainField V r ς χs χy D p M ε x =
        (ς * χ x / δ) • gradient Q (ξ x) :=
      congrFun (mainField_eq_smul V r ς χs χy hχneck D p M ε) x
    have ha : Integrable a (gibbs V ε) := by
      have heq : a = fun x => χ x * ((ς / δ) * ⟪gradient Q (ξ x), g x⟫) := by
        funext x
        dsimp only [a]
        rw [hmain, real_inner_smul_left]
        ring
      rw [heq]
      exact (hχcont.mul (continuous_const.mul ((hQ.comp hscale).inner hg)))
        |>.integrable_of_hasCompactSupport hχcompact.mul_right
    have hpair (F : E → E) (hF : Continuous F) :
        Integrable (fun x => χ x / weight V δ (ξ x) * ⟪F (ξ x), g x⟫) (gibbs V ε) := by
      have heq : (fun x => χ x / weight V δ (ξ x) * ⟪F (ξ x), g x⟫) =
          fun x => χ x * ((weight V δ (ξ x))⁻¹ * ⟪F (ξ x), g x⟫) := by
        funext x
        rw [div_eq_mul_inv, mul_assoc]
      rw [heq]
      exact (hχcont.mul (((hw.comp hscale).inv₀ (fun x => hwne (ξ x))).mul
        ((hF.comp hscale).inner hg))).integrable_of_hasCompactSupport hχcompact.mul_right
    have hj : Integrable j (gibbs V ε) := hpair J hJ
    have ht : Integrable t (gibbs V ε) := hpair T hT
    have hgv : MemLp g 2 (gibbs V ε) := hvc.memLp_gradient (hv.of_le (by simp))
    have htrial : Integrable (fun x =>
        ⟪trialGradient Z χs χy D p M ε x, g x⟫) (gibbs V ε) := by
      have hclassical := memLp_trialGradient V Tm r hN ς hς q hq Z χs χy hχ hS p hp M ε
      exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hclassical hgv)
    have hb : Integrable b (gibbs V ε) := by
      convert htrial.sub ha using 1
      funext x
      simp only [trialGradient, Pi.add_apply, inner_add_left, a, b, Pi.sub_apply]
      ring
    have hjneck : (∫ x in neck V r, j x ∂gibbs V ε) = ∫ x, j x ∂gibbs V ε :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp only [j, hzero x hx, zero_div, zero_mul]
    have htneck : (∫ x in neck V r, t x ∂gibbs V ε) = ∫ x, t x ∂gibbs V ε :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp only [t, hzero x hx, zero_div, zero_mul]
    obtain ⟨_, _, hvec⟩ := hvector p hp M
    have hpoint (x : E) : (ε : ℝ) * a x = (ς * δ) * (t x + j x) := by
      by_cases hx : x ∈ neck V r
      · have hback : V.z + δ • ξ x = x := by
          change V.z + δ • (δ⁻¹ • (x - V.z)) = x
          rw [smul_smul, mul_inv_cancel₀ hδ, one_smul, add_sub_cancel]
        have hneck : V.z + Real.sqrt (ε : ℝ) • ξ x ∈ neck V r := by
          change V.z + δ • ξ x ∈ neck V r
          rw [hback]
          exact hx
        have hvect := (hvec ε (ξ x) hneck).1
        change weight V δ (ξ x) • gradient Q (ξ x) = J (ξ x) + T (ξ x) at hvect
        have hi := congrArg (fun y : E => ⟪y, g x⟫) hvect
        simp only [real_inner_smul_left, inner_add_left] at hi
        dsimp only [a, t, j]
        rw [hmain, real_inner_smul_left, ← hδsq, ← mul_add,
          add_comm ⟪T (ξ x), g x⟫, ← hi]
        field_simp [hwne (ξ x), hδ]
      · simp only [a, hmain, hzero x hx, mul_zero, zero_div, zero_smul,
          inner_zero_left, t, j, zero_mul, add_zero]
    change (ε : ℝ) * (∫ x, ⟪trialGradient Z χs χy D p M ε x, g x⟫ ∂gibbs V ε) =
      (ς * δ) * (∫ x in neck V r, t x ∂gibbs V ε) +
        (ς * δ) * (∫ x in neck V r, j x ∂gibbs V ε) +
          (ε : ℝ) * (∫ x, b x ∂gibbs V ε)
    rw [htneck, hjneck]
    have hsplit : (fun x => ⟪trialGradient Z χs χy D p M ε x, g x⟫) = a + b := by
      funext x
      exact inner_add_left _ _ _
    rw [hsplit, integral_add' ha hb, mul_add]
    congr 1
    rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpoint),
      integral_const_mul, integral_add ht hj, mul_add]

/-- For a test gradient `g` in `MemVD`, the absolute vector-remainder pairing is bounded by a
constant times `(√ε)^(M+1) * √(saddleK V ε) * √(energyForm V ε g g)`, uniformly in `0 < ε ≤ 1` at
each order `M`. -/
theorem remainder_pairing_bound {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε v g →
        |remainderPairing V r ς χs χy (saddleCorrectorData V hS) p M ε g| ≤
          C * (Real.sqrt (ε : ℝ)) ^ (M + 1) * Real.sqrt (saddleK V ε) *
            Real.sqrt (energyForm V ε g g) := by
  classical
  obtain ⟨hS, hdecomp⟩ := pairing_decomposition V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hvector⟩ := vector_remainder V r
  obtain ⟨_, _, hmass, hmodel, _, hK⟩ := model_measure V
  obtain ⟨_, _, htaylor⟩ := taylor_continuation V r
  obtain ⟨_, hR⟩ := htaylor 1 le_rfl
  obtain ⟨_, hχneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  let E := EuclideanSpace ℝ (Fin d)
  let χ := cutoff V χs χy
  have hχzero (x : E) (hx : x ∉ neck V r) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχneck h))
  have hχcont : Continuous χ := continuous_cutoff V hχ
  have hχsq (x : E) : χ x ^ 2 ≤ 1 := by
    have h := cutoff_mem_Icc V hχ x
    exact pow_le_one₀ h.1 h.2
  have hςabs : |ς| = 1 := by rcases hς.1 with h | h <;> norm_num [h]
  refine ⟨hS, fun p hp M => ?_⟩
  let D := saddleCorrectorData V hS
  obtain ⟨B, m, hT⟩ := hvector p hp M
  let P : MvPolynomial (Fin d) ℝ :=
    (MvPolynomial.C 2 * (1 + ∑ i : Fin d, MvPolynomial.X i ^ 2)) ^ m
  have hP (ξ : E) :
      MvPolynomial.eval (WithLp.ofLp ξ) P = (2 * (1 + ‖ξ‖ ^ 2)) ^ m := by
    rw [EuclideanSpace.real_norm_sq_eq ξ]
    simp only [P, map_pow, map_mul, MvPolynomial.eval_C, map_add, map_one, map_sum,
      MvPolynomial.eval_X]
  let c := saddleLam V / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg hS.1.le (by positivity)
  let W : E → ℝ := fun ξ => (B ^ 2 * c) *
    (|MvPolynomial.eval (WithLp.ofLp ξ) P| * Real.exp (-(5 / 8) * modelPhase V ξ))
  have hW : Integrable W :=
    ((polynomial_gaussian_integrable _ hS.2.2 P (5 / 8) (by norm_num)).1).const_mul
      (B ^ 2 * c)
  have hW₀ (ξ : E) : 0 ≤ W ξ := by unfold W; positivity
  let I : ℝ := ∫ ξ, W ξ
  have hI : 0 ≤ I := integral_nonneg hW₀
  refine ⟨Real.sqrt (I / modelMass V), fun ε v g hvg => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let H := Real.exp (-V.U V.z / (ε : ℝ))
  let a := δ ^ (M + 1)
  let X : E → E := fun ξ => V.z + δ • ξ
  let ξ := scaledPoint V ε
  let θ := weight V δ
  let T := vectorRemainder V D p M δ
  let F : E → E := fun x => (χ x / θ (ξ x)) • T (ξ x)
  let L : E → ℝ := fun x => gibbsDensity V ε x * ‖F x‖ ^ 2
  let G : E → ℝ := fun y => L (X y)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (noise_pos ε)
  have ha : 0 ≤ a := pow_nonneg hδ.le _
  have hH : 0 ≤ H := Real.exp_nonneg _
  have hθ (y : E) : 0 < θ y := Real.exp_pos _
  have hξX (y : E) : ξ (X y) = y := by
    change δ⁻¹ • (V.z + δ • y - V.z) = y
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  have hFzero (x : E) (hx : x ∉ neck V r) : F x = 0 := by
    dsimp only [F]
    rw [hχzero x hx, zero_div, zero_smul]
  have hFmeas : Measurable F := by
    have hθcont : Continuous θ := continuous_weight V r δ
    have hξmeas : Measurable ξ := by unfold ξ scaledPoint; fun_prop
    have hgrad := TauCeti.measurable_gradient (profileSum D p M δ)
    have hcurr (l : ℕ) : Measurable (current D p l) := by
      unfold current
      apply Finset.measurable_sum
      intro k _
      exact ((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)).measurable.smul
        (TauCeti.measurable_gradient (correctorProfile D p k))
    have hTmeas : Measurable T := by
      unfold T vectorRemainder
      exact (hθcont.measurable.smul hgrad).sub
        (Finset.measurable_sum _ fun l _ => (hcurr l).const_smul (δ ^ l))
    exact (hχcont.measurable.div (hθcont.measurable.comp hξmeas)).smul (hTmeas.comp hξmeas)
  have hρcont := continuous_gibbsDensity V ε
  have hLmeas : Measurable L := hρcont.measurable.mul (hFmeas.norm.pow_const 2)
  have hGmeas : Measurable G := hLmeas.comp (by unfold X; fun_prop)
  have hG₀ (y : E) : 0 ≤ G y := mul_nonneg (gibbsDensity_pos V ε _).le (sq_nonneg _)
  -- After the weight cancels once against the Gibbs density, the two squared
  -- remainder factors and the inverse weight cost three factors exp(F/8).
  have hbound (y : E) : G y ≤ (H * a ^ 2) * W y := by
    by_cases hy : X y ∈ neck V r
    · let f := leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, y⟫
      let J := Real.exp (modelPhase V y / 8)
      have hJ : 0 ≤ J := Real.exp_nonneg _
      have hf : 0 < |f| := by
        apply abs_pos.mpr
        exact neg_ne_zero.mpr (mul_ne_zero
          (Real.sqrt_pos.mpr (div_pos hS.1 (by positivity))).ne' (Real.exp_ne_zero _))
      have hTbound : ‖T y‖ ≤ |f| * |B| * a * (1 + ‖y‖) ^ m * J := by
        calc
          ‖T y‖ ≤ (B * a * (1 + ‖y‖) ^ m * J) * |f| :=
            (div_le_iff₀ hf).mp (hT ε y hy).2
          _ ≤ (|B| * a * (1 + ‖y‖) ^ m * J) * |f| := by
            gcongr
            exact le_abs_self B
          _ = _ := by ring
      have hinv : (θ y)⁻¹ ≤ J := by
        change (Real.exp (-secondOrderRemainder V.U V.z δ y))⁻¹ ≤ J
        rw [← Real.exp_neg, neg_neg]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hR ε y hy δ ⟨hδ.le, le_rfl⟩).1)
      have hpow : ((1 + ‖y‖) ^ m) ^ 2 ≤ (2 * (1 + ‖y‖ ^ 2)) ^ m := by
        rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith only [sq_nonneg (‖y‖ - 1)]) m
      have hexp : Real.exp (-modelPhase V y) * J * J ^ 2 =
          Real.exp (-(5 / 8) * modelPhase V y) := by
        dsimp only [J]
        rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        G y = H * Real.exp (-modelPotential V y) * (θ y)⁻¹ * χ (X y) ^ 2 * ‖T y‖ ^ 2 := by
          change gibbsDensity V ε (X y) * ‖F (X y)‖ ^ 2 = _
          rw [(hdecomp p hp M ε).1 y hy]
          simp only [F, hξX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
          change H * Real.exp (-modelPotential V y) * θ y *
            ((χ (X y) ^ 2 / θ y ^ 2) * ‖T y‖ ^ 2) = _
          field_simp [(hθ y).ne']
        _ ≤ H * Real.exp (-modelPotential V y) * J * 1 *
              (|f| * |B| * a * (1 + ‖y‖) ^ m * J) ^ 2 := by
          have hθinv₀ := inv_nonneg.mpr (hθ y).le
          gcongr
          exact hχsq (X y)
        _ = (H * a ^ 2) * (B ^ 2 *
              (Real.exp (-modelPotential V y) * f ^ 2) * ((1 + ‖y‖) ^ m) ^ 2 *
                (J * J ^ 2)) := by
          simp only [mul_pow, sq_abs]
          ring
        _ = (H * a ^ 2) *
              (B ^ 2 * c * (((1 + ‖y‖) ^ m) ^ 2 * Real.exp (-(5 / 8) * modelPhase V y))) := by
          rw [show Real.exp (-modelPotential V y) * f ^ 2 =
            c * Real.exp (-modelPhase V y) from hmodel y]
          rw [← hexp]
          ring
        _ ≤ (H * a ^ 2) * W y := by
          dsimp only [W]
          rw [hP, abs_of_nonneg (by positivity : 0 ≤ (2 * (1 + ‖y‖ ^ 2)) ^ m)]
          gcongr
    · change gibbsDensity V ε (X y) * ‖F (X y)‖ ^ 2 ≤ _
      rw [hFzero (X y) hy, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (mul_nonneg hH (sq_nonneg _)) (hW₀ y)
  have hmajor := hW.const_mul (H * a ^ 2)
  have hG : Integrable G := hmajor.mono' hGmeas.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_of_nonneg (hG₀ y)] using hbound y)
  have hLint : Integrable L := by
    have h := (integrable_comp_smul_iff volume (fun x : E => L (V.z + x)) hδ.ne').mp hG
    simpa only [add_sub_cancel] using h.comp_sub_right V.z
  have hρmeas := hρcont.measurable.aemeasurable (μ := volume)
  have hρ₀ := ae_of_all (volume : Measure E) fun x => (gibbsDensity_pos V ε x).le
  have hFLp : MemLp F 2 (gibbs V ε) := by
    apply (memLp_two_iff_integrable_sq_norm hFmeas.aestronglyMeasurable).mpr
    rw [gibbs_eq_withDensity,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρmeas hρ₀]
    exact hLint
  have hrescale : (∫ x, L x) = δ ^ d * ∫ y, G y :=
    integral_eq_pow_mul_integral_add_smul L V.z hδ
  have hnorm :
      (∫ x, ‖F x‖ ^ 2 ∂gibbs V ε) ≤ (I / modelMass V) * a ^ 2 * saddleK V ε := by
    rw [gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal hρmeas hρ₀]
    change (∫ x, L x) ≤ _
    rw [hrescale, hK ε]
    calc
      _ ≤ δ ^ d * ∫ y, (H * a ^ 2) * W y :=
        mul_le_mul_of_nonneg_left (integral_mono hG hmajor hbound) (pow_nonneg hδ.le _)
      _ = _ := by
        rw [integral_const_mul]
        change δ ^ d * ((H * a ^ 2) * I) = (I / modelMass V) * a ^ 2 *
          (δ ^ d * H * modelMass V)
        field_simp [hmass.ne']
  have hnorm_sqrt := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul (mul_nonneg (div_nonneg hI hmass.le) (sq_nonneg a)),
    Real.sqrt_mul (div_nonneg hI hmass.le), Real.sqrt_sq ha] at hnorm_sqrt
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1
    (gibbs V ε) F g hFLp hvg.1.2.2).2
  have hpair : remainderPairing V r ς χs χy D p M ε g =
      (ς * δ) * ∫ x, ⟪F x, g x⟫ ∂gibbs V ε := by
    change (ς * δ) * (∫ x in neck V r, χ x / θ (ξ x) * ⟪T (ξ x), g x⟫ ∂gibbs V ε) = _
    simp only [← real_inner_smul_left]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := neck V r)
      (f := fun x => ⟪F x, g x⟫) fun x hx => by rw [hFzero x hx, inner_zero_left]]
  rw [hpair, abs_mul, abs_mul, hςabs, one_mul, abs_of_nonneg hδ.le]
  have henergy : Real.sqrt (energyForm V ε g g) =
      δ * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε) := by
    simp only [energyForm, real_inner_self_eq_norm_sq, Real.sqrt_mul (noise_pos ε).le]
    rfl
  rw [henergy]
  change δ * |∫ x, ⟪F x, g x⟫ ∂gibbs V ε| ≤
    Real.sqrt (I / modelMass V) * a * Real.sqrt (saddleK V ε) *
      (δ * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε))
  calc
    _ ≤ δ * (∫ x, |⟪F x, g x⟫| ∂gibbs V ε) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := gibbs V ε) (fun x => ⟪F x, g x⟫)) hδ.le
    _ ≤ δ * (Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂gibbs V ε) *
          Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε)) := mul_le_mul_of_nonneg_left hcs hδ.le
    _ ≤ δ * ((Real.sqrt (I / modelMass V) * a * Real.sqrt (saddleK V ε)) *
          Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε)) := by gcongr
    _ = _ := by ring

/-- For tests in `MemVD`, Cauchy–Schwarz bounds the patch pairing by the product of the square
roots of the two energies. It is also bounded by an order-dependent constant times `exp(-c/ε)`, the
square root of the saddle scale and the square root of the test energy, with `c > 0` independent of
truncation order. -/
theorem patch_pairing_bound {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε v g →
          |energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε) g| ≤
            Real.sqrt (energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε)
              (patch Z χs χy (saddleCorrectorData V hS) p M ε)) *
                Real.sqrt (energyForm V ε g g) ∧
          |energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε) g| ≤
            C * Real.exp (-c / (ε : ℝ)) * Real.sqrt (saddleK V ε) *
              Real.sqrt (energyForm V ε g g) := by
  classical
  obtain ⟨hS, henergy⟩ := patch_energy V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, _, hmass, _, _, hK⟩ := model_measure V
  obtain ⟨hχcompact, hχneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  let D := saddleCorrectorData V hS
  refine ⟨hS, fun p hp => ?_⟩
  obtain ⟨σ, hσ, hbound⟩ := henergy p hp
  let a := σ / 2
  have ha : 0 < a := half_pos hσ
  refine ⟨a / 2, half_pos ha, fun M => ?_⟩
  obtain ⟨B, κ, hB⟩ := hbound M
  let n := κ + d
  let L : ℝ := (n.factorial : ℝ) / a ^ n
  let C := |B| * L / modelMass V
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (abs_nonneg _) (by dsimp [L]; positivity)) hmass.le
  refine ⟨Real.sqrt C, fun ε v g hvg => ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let e : ℝ := ε
  let δ := Real.sqrt e
  let t := e⁻¹
  let H := V.U V.z
  let b := patch Z χs χy D p M ε
  have he : 0 < e := noise_pos ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr he
  -- Half the energy gap absorbs the inverse powers, including the saddle-scale volume.
  have hpoly : t ^ n * Real.exp (-a * t) ≤ L :=
    TauCeti.pow_mul_exp_neg_mul_le ha (inv_nonneg.mpr he.le) n
  have hpow : e ^ d * t ^ n = e ^ (-(κ : ℤ)) := by
    simp only [n, t, pow_add, inv_pow, zpow_neg, zpow_natCast]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero d he.ne'), mul_one]
  have hexp : Real.exp (-(H + σ) / e) =
      Real.exp (-a * t) * (Real.exp (-H / e) * Real.exp (-a / e)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [a, t]
    ring
  have hnorm : energyForm V ε b b ≤ C * Real.exp (-a / e) * saddleK V ε := by
    calc
      _ ≤ B * e ^ (-(κ : ℤ)) * Real.exp (-(H + σ) / e) := hB ε
      _ ≤ |B| * e ^ (-(κ : ℤ)) * Real.exp (-(H + σ) / e) := by
        gcongr
        exact le_abs_self B
      _ = |B| * (t ^ n * Real.exp (-a * t)) * (e ^ d *
          (Real.exp (-H / e) * Real.exp (-a / e))) := by
        rw [← hpow, hexp]
        ring
      _ ≤ |B| * L * (δ ^ d * (Real.exp (-H / e) * Real.exp (-a / e))) := by
        have heδ : e ≤ δ := Real.le_sqrt_self_iff.mpr (noise_le_one ε)
        gcongr
      _ = C * Real.exp (-a / e) * saddleK V ε := by
        rw [hK ε]
        change _ = (|B| * L / modelMass V) * Real.exp (-a / e) *
          (δ ^ d * Real.exp (-H / e) * modelMass V)
        field_simp [hmass.ne']
  have hsqrt := Real.sqrt_le_sqrt hnorm
  have hsqrtExp : Real.sqrt (Real.exp (-a / e)) = Real.exp (-(a / 2) / e) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-(a / 2) / e)).le, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [Real.sqrt_mul (mul_nonneg hC (Real.exp_pos _).le), Real.sqrt_mul hC, hsqrtExp] at hsqrt
  let χ := cutoff V χs χy
  let F : E → E := fun x => (ς * χ x / δ) •
    gradient (profileSum D p M δ) (scaledPoint V ε x)
  have hmain : mainField V r ς χs χy D p M ε = F :=
    mainField_eq_smul V r ς χs χy hχneck D p M ε
  have hF : MemLp F 2 (gibbs V ε) := by
    have hscale : Continuous (scaledPoint V ε) := by unfold scaledPoint; fun_prop
    have hcont : Continuous F :=
      ((continuous_const.mul (continuous_cutoff V hχ)).div_const δ).smul
        ((continuous_gradient_profileSum V hS p hp M δ).comp hscale)
    have hcompact : HasCompactSupport F := hχcompact.mono fun x hx hzero => by
      change χ x = 0 at hzero
      exact hx (by simp only [F, hzero, mul_zero, zero_div, zero_smul])
    exact hcont.memLp_of_hasCompactSupport hcompact
  have hb : MemLp b 2 (gibbs V ε) := by
    have ht := memLp_trialGradient V Tm r hN ς hς q hq Z χs χy hχ hS p hp M ε
    rw [trialGradient, hmain] at ht
    exact add_sub_cancel_left F b ▸ ht.sub hF
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1
    (gibbs V ε) b g hb hvg.1.2.2).2
  have hpair : |energyForm V ε b g| ≤
      Real.sqrt (energyForm V ε b b) * Real.sqrt (energyForm V ε g g) := by
    simp only [energyForm, abs_mul, abs_of_nonneg (noise_pos ε).le, real_inner_self_eq_norm_sq,
      Real.sqrt_mul (noise_pos ε).le]
    calc
      _ ≤ e * (∫ x, |⟪b x, g x⟫| ∂gibbs V ε) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := gibbs V ε) (fun x => ⟪b x, g x⟫)) he.le
      _ ≤ e * (Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂gibbs V ε) *
          Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε)) := mul_le_mul_of_nonneg_left hcs he.le
      _ = _ := by
        rw [← mul_mul_mul_comm, Real.mul_self_sqrt (noise_pos ε).le]
  exact ⟨hpair, hpair.trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))⟩

/-- For every smooth test `v`, `currentPairing` against `gradient v` equals the Gibbs integral of
`cutoffSource * v`. -/
theorem compact_current_pairing_eq_source {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ p : ℕ → MvPolynomial (Fin d) ℝ, IsCorrectorSeq (saddleCorrectorData V hS) p →
      ∀ M : ℕ, ∀ ε : Ioc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) v →
        currentPairing V r ς χs χy (saddleCorrectorData V hS) p M ε (gradient v) =
          ∫ x, cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x * v x
            ∂gibbs V ε := by
  classical
  obtain ⟨hS, hdiv⟩ := divergence_current V
  obtain ⟨_, hprofile⟩ := hasGradientAt_correctorProfile V
  obtain ⟨hcompact, hneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  refine ⟨hS, ?_⟩
  intro p hp M ε v hv
  obtain ⟨_, hdec⟩ := pairing_decomposition V Tm r hN ς hς q hq Z χs χy hχ
  have hfac := (hdec p hp M ε).1
  let E := EuclideanSpace ℝ (Fin d)
  let D := saddleCorrectorData V hS
  let δ : ℝ := Real.sqrt (ε : ℝ)
  let ξ := scaledPoint V ε
  let χ := cutoff V χs χy
  let a := Real.exp (-V.U V.z / (ε : ℝ))
  let C : E → E := fun y => ∑ l ∈ Finset.range (M + 1), δ ^ l • current D p l y
  let W : ℕ → E → E := fun l y => Real.exp (-modelPotential V y) • current D p l y
  let J₀ : E → E := fun y => ∑ l ∈ Finset.range (M + 1), δ ^ l • W l y
  let J : E → E := fun x => J₀ (ξ x)
  have hδ : δ ≠ 0 := (Real.sqrt_pos.mpr (noise_pos ε)).ne'
  have hscale : ContDiff ℝ 1 ξ := by unfold ξ scaledPoint; fun_prop
  have hχdiff : ContDiff ℝ 1 χ := contDiff_one_cutoff V hχ
  have hgrad (k : ℕ) : ContDiff ℝ 1 (gradient (correctorProfile D p k)) := by
    have heq : gradient (correctorProfile D p k) = fun y =>
        leadingProfileDeriv D.lam ⟪D.e, y⟫ • evalVec (correctorField D p k) y :=
      funext fun y => (hprofile p hp k y).gradient
    rw [heq]
    have hf : ContDiff ℝ 1 (fun y : E => leadingProfileDeriv D.lam ⟪D.e, y⟫) := by
      unfold leadingProfileDeriv
      change ContDiff ℝ 1 (fun y =>
        -(Real.sqrt (D.lam / (2 * Real.pi)) *
          Real.exp (-(D.lam * (innerSL ℝ D.e y) ^ 2 / 2))))
      fun_prop
    have hfvec : ContDiff ℝ 1 (evalVec (correctorField D p k)) :=
      (contDiff_piLp 2).mpr fun i => MvPolynomial.contDiff_eval_euclidean_algebraMap
        (𝕜 := ℝ) (k := 1) (correctorField D p k i)
    exact hf.smul hfvec
  have hW (l : ℕ) : ContDiff ℝ 1 (W l) := by
    have hm : ContDiff ℝ 1 (modelPotential V) := by
      unfold modelPotential quadraticPhase
      fun_prop
    have hc : ContDiff ℝ 1 (current D p l) := by
      apply ContDiff.sum
      intro k _
      exact (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1)
        (weightPoly D.P (l - k))).smul (hgrad k)
    exact hm.neg.exp.smul hc
  have hJ₀ : ContDiff ℝ 1 J₀ :=
    ContDiff.sum fun l _ => (hW l).const_smul (δ ^ l)
  have hJ : ContDiff ℝ 1 J := hJ₀.comp hscale
  have hJpoint (x : E) : J x = Real.exp (-modelPotential V (ξ x)) • C (ξ x) := by
    simp only [J, J₀, W, C, Finset.smul_sum, smul_smul,
      mul_comm (Real.exp (-modelPotential V (ξ x)))]
  have hdiv₀ (y : E) : LinearMap.trace ℝ E (fderiv ℝ J₀ y).toLinearMap = 0 := by
    dsimp only [J₀]
    rw [fderiv_fun_sum (A := fun l y => δ ^ l • W l y) (fun l _ =>
      (hW l).differentiable one_ne_zero y |>.const_smul (δ ^ l)),
      ContinuousLinearMap.toLinearMap_sum, map_sum]
    have hdivW (l : ℕ) : LinearMap.trace ℝ E (fderiv ℝ (W l) y).toLinearMap = 0 :=
      hdiv p hp l y
    simp only [fderiv_fun_const_smul (hW _ |>.differentiable one_ne_zero _),
      ContinuousLinearMap.toLinearMap_smul, map_smul, hdivW, smul_zero,
      Finset.sum_const_zero]
  have hdivJ (x : E) : LinearMap.trace ℝ E (fderiv ℝ J x).toLinearMap = 0 := by
    change LinearMap.trace ℝ E
      (fderiv ℝ (fun x => J₀ (δ⁻¹ • (x - V.z))) x).toLinearMap = 0
    rw [fderiv_comp_sub (f := fun y => J₀ (δ⁻¹ • y)), fderiv_comp_smul,
      ContinuousLinearMap.toLinearMap_smul,
      map_smul, hdiv₀, smul_zero]
  have hibp := compact_current_integration_by_parts J χ v hJ hχdiff
    (hv.of_le (by simp)) hcompact
  dsimp only [E] at hdivJ
  simp only [hdivJ, mul_zero, zero_add] at hibp
  have hzero (x : E) (hx : x ∉ neck V r) : χ x = 0 ∧ gradient χ x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport (fun h => hx (hneck h))
  have hback (x : E) : V.z + δ • ξ x = x := by
    change V.z + δ • (δ⁻¹ • (x - V.z)) = x
    rw [smul_smul, mul_inv_cancel₀ hδ, one_smul, add_sub_cancel]
  have hρ (x : E) (hx : x ∈ neck V r) :
      gibbsDensity V ε x = a * Real.exp (-modelPotential V (ξ x)) * weight V δ (ξ x) := by
    have h := hfac (ξ x) (by rw [hback x]; exact hx)
    rwa [hback x] at h
  have hwne (x : E) : weight V δ (ξ x) ≠ 0 := Real.exp_ne_zero _
  have hleft : (∫ x in neck V r,
      χ x / weight V δ (ξ x) * ⟪C (ξ x), gradient v x⟫ ∂gibbs V ε) =
      a * ∫ x, χ x * ⟪J x, gradient v x⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [(hzero x hx).1, zero_div, zero_mul]), gibbs_eq_withDensity,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity V ε).measurable.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos V ε x).le), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ neck V r
      · simp only [smul_eq_mul]
        rw [hρ x hx, hJpoint, real_inner_smul_left]
        field_simp [hwne x]
      · simp only [smul_eq_mul, (hzero x hx).1, zero_div, zero_mul, mul_zero]
  have hright : (∫ x, cutoffSource V r ς χs χy D p M ε x * v x ∂gibbs V ε) =
      -((ς * δ) * a) * ∫ x, v x * ⟪J x, gradient χ x⟫ := by
    rw [gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity V ε).measurable.aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos V ε x).le), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ neck V r
      · simp only [cutoffSource, indicator_of_mem hx, smul_eq_mul]
        change gibbsDensity V ε x * (-(ς * δ) / weight V δ (ξ x) *
          ⟪C (ξ x), gradient χ x⟫ * v x) = _
        rw [hρ x hx, hJpoint, real_inner_smul_left]
        field_simp [hwne x]
      · simp only [cutoffSource, indicator_of_notMem hx, zero_mul, smul_eq_mul,
          (hzero x hx).2, inner_zero_right, mul_zero]
  change (ς * δ) * (∫ x in neck V r,
    χ x / weight V δ (ξ x) * ⟪C (ξ x), gradient v x⟫ ∂gibbs V ε) = _
  rw [hleft, hright, hibp]
  ring


/-- For every weak test `(v, g)` in `MemVD`, the current pairing against `g` equals the Gibbs
integral of `cutoffSource * v`. The trial energy pairing against `g` is the sum of this source
integral, the vector-remainder pairing and the patch pairing. -/
theorem pairing_identity_memVD {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε v g →
        currentPairing V r ς χs χy (saddleCorrectorData V hS) p M ε g =
          (∫ x, cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x * v x
            ∂gibbs V ε) ∧
        energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) g =
          remainderPairing V r ς χs χy (saddleCorrectorData V hS) p M ε g +
            (∫ x, cutoffSource V r ς χs χy (saddleCorrectorData V hS) p M ε x * v x
              ∂gibbs V ε) +
            energyForm V ε (patch Z χs χy (saddleCorrectorData V hS) p M ε) g := by
  classical
  obtain ⟨hS, hsource⟩ := compact_current_pairing_eq_source V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hdecomp⟩ := pairing_decomposition V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨hcompact, hneck⟩ := (exists_cutoff_pair V r).2 χs χy hχ
  refine ⟨hS, fun p hp M ε v g hvg => ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let D := saddleCorrectorData V hS
  let μ := gibbs V ε
  let δ : ℝ := Real.sqrt (ε : ℝ)
  let ξ := scaledPoint V ε
  let χ := cutoff V χs χy
  let θ := weight V δ
  let C : E → E := fun y => ∑ l ∈ Finset.range (M + 1), δ ^ l • current D p l y
  let T := vectorRemainder V D p M δ
  let F : E → E := fun x => (χ x / θ (ξ x)) • C (ξ x)
  let R : E → E := fun x => (χ x / θ (ξ x)) • T (ξ x)
  let S := cutoffSource V r ς χs χy D p M ε
  let b := patch Z χs χy D p M ε
  let U := trialGradient Z χs χy D p M ε
  have hscale : Continuous ξ := by unfold ξ scaledPoint; fun_prop
  have hθ : Continuous θ := continuous_weight V r δ
  have hθne (x : E) : θ (ξ x) ≠ 0 := Real.exp_ne_zero _
  have hχcont : Continuous χ := continuous_cutoff V hχ
  have hχdiff : ContDiff ℝ 1 χ := contDiff_one_cutoff V hχ
  have hgradχ : Continuous (gradient χ) := hχdiff.continuous_gradient one_ne_zero
  have hzero (x : E) (hx : x ∉ neck V r) : χ x = 0 ∧ gradient χ x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport (fun h => hx (hneck h))
  have hC : Continuous C := by
    apply continuous_finsetSum
    intro l _
    have hc : Continuous (current D p l) := by
      apply continuous_finsetSum
      intro k _
      exact (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1)
        (weightPoly D.P (l - k))).continuous.smul
          (continuous_gradient_correctorProfile V hS p hp k)
    exact hc.const_smul (δ ^ l)
  have hT : Continuous T :=
    (hθ.smul (continuous_gradient_profileSum V hS p hp M δ)).sub hC
  have hcutLp (A : E → E) (hA : Continuous A) :
      MemLp (fun x => (χ x / θ (ξ x)) • A (ξ x)) 2 μ := by
    have hc : Continuous (fun x => (χ x / θ (ξ x)) • A (ξ x)) :=
      (hχcont.div (hθ.comp hscale) hθne).smul (hA.comp hscale)
    have hs : HasCompactSupport (fun x => (χ x / θ (ξ x)) • A (ξ x)) :=
      hcompact.mono fun x hx hz => by
        change χ x = 0 at hz
        exact hx (by simp only [hz, zero_div, zero_smul])
    exact hc.memLp_of_hasCompactSupport hs
  have hF : MemLp F 2 μ := hcutLp C hC
  have hR : MemLp R 2 μ := hcutLp T hT
  have hSdef : S = fun x => -(ς * δ) / θ (ξ x) * ⟪C (ξ x), gradient χ x⟫ := by
    funext x
    by_cases hx : x ∈ neck V r
    · exact indicator_of_mem hx _
    · simp only [S, cutoffSource, indicator_of_notMem hx, (hzero x hx).2,
        inner_zero_right, mul_zero]
  have hSLp : MemLp S 2 μ := by
    rw [hSdef]
    have hc : Continuous (fun x => -(ς * δ) / θ (ξ x) *
        ⟪C (ξ x), gradient χ x⟫) :=
      (continuous_const.div (hθ.comp hscale) hθne).mul ((hC.comp hscale).inner hgradχ)
    have hs : HasCompactSupport (fun x => -(ς * δ) / θ (ξ x) *
        ⟪C (ξ x), gradient χ x⟫) :=
      hcompact.gradient.mono fun x hx hz => by
        change gradient χ x = 0 at hz
        exact hx (by simp only [hz, inner_zero_right, mul_zero])
    exact hc.memLp_of_hasCompactSupport hs
  have hU : MemLp U 2 μ := memLp_trialGradient V Tm r hN ς hς q hq Z χs χy hχ
    hS p hp M ε
  have hmain : MemLp (mainField V r ς χs χy D p M ε) 2 μ := by
    rw [mainField_eq_smul V r ς χs χy hneck D p M ε]
    have hc : Continuous (fun x => (ς * χ x / δ) •
        gradient (profileSum D p M δ) (ξ x)) :=
      ((continuous_const.mul hχcont).div_const δ).smul
        ((continuous_gradient_profileSum V hS p hp M δ).comp hscale)
    have hs : HasCompactSupport (fun x => (ς * χ x / δ) •
        gradient (profileSum D p M δ) (ξ x)) :=
      hcompact.mono fun x hx hz => by
        change χ x = 0 at hz
        exact hx (by simp only [hz, mul_zero, zero_div, zero_smul])
    exact hc.memLp_of_hasCompactSupport hs
  have hb : MemLp b 2 μ := by
    have h := hU.sub hmain
    convert h using 1
    exact (add_sub_cancel_left (mainField V r ς χs χy D p M ε) b).symm
  obtain ⟨Da, _, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, _, hB⟩ := Tm.exists_domain_B
  have hclosedA : IsClosed Tm.A := hA ▸ isClosed_closure
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  have hi : interior (Tm.A ∪ Tm.B) = interior Tm.A ∪ interior Tm.B := by
    apply interior_union_of_disjoint_closure
    simpa only [hclosedA.closure_eq, hclosedB.closure_eq] using Tm.disjoint
  have hz : ∀ᵐ x, x ∈ interior (Tm.A ∪ Tm.B) → v x = 0 := by
    filter_upwards [hvg.2.1, hvg.2.2] with x hxa hxb hx
    rw [hi] at hx
    exact hx.elim hxa hxb
  obtain ⟨φ, hφ, hlim⟩ := Poisson.zero_trace_smooth_density V Tm ε (Tm.A ∪ Tm.B)
    (Or.inl rfl) v g hvg.1 hz
  have hvlim : Tendsto (fun n => eLpNorm (v - φ n) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_sub_comm]
    exact le_self_add
  have hglim : Tendsto (fun n => eLpNorm (g - gradient (φ n)) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_sub_comm]
    exact le_add_self
  have hgrad n : MemLp (gradient (φ n)) 2 μ :=
    ((hφ n).1.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      ((hφ n).2.1.gradient (𝕜 := ℝ))
  have hvalue n : MemLp (φ n) 2 μ :=
    (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2.1
  have hinner (A : E → E) (hA : MemLp A 2 μ) :
      Tendsto (fun n => ∫ x, ⟪A x, gradient (φ n) x⟫ ∂μ) atTop
        (𝓝 (∫ x, ⟪A x, g x⟫ ∂μ)) := by
    have hcomm (a : E → E) : (∫ x, ⟪a x, A x⟫ ∂μ) = ∫ x, ⟪A x, a x⟫ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    simpa only [hcomm] using
      TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2) (μ := μ)
        hvg.1.2.2 hgrad hA hglim
  have hload : Tendsto (fun n => ∫ x, S x * φ n x ∂μ) atTop
      (𝓝 (∫ x, S x * v x ∂μ)) := by
    simpa only [RCLike.inner_apply, conj_trivial] using
      TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2) (μ := μ)
        hvg.1.2.1 hvalue hSLp hvlim
  have hcurrent (a : E → E) : currentPairing V r ς χs χy D p M ε a =
      (ς * δ) * ∫ x, ⟪F x, a x⟫ ∂μ := by
    change (ς * δ) * (∫ x in neck V r, χ x / θ (ξ x) * ⟪C (ξ x), a x⟫ ∂μ) = _
    simp only [← real_inner_smul_left]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := neck V r)
      (f := fun x => ⟪F x, a x⟫) fun x hx => by
        simp only [F, (hzero x hx).1, zero_div, zero_smul, inner_zero_left]]
  have hrem (a : E → E) : remainderPairing V r ς χs χy D p M ε a =
      (ς * δ) * ∫ x, ⟪R x, a x⟫ ∂μ := by
    change (ς * δ) * (∫ x in neck V r, χ x / θ (ξ x) * ⟪T (ξ x), a x⟫ ∂μ) = _
    simp only [← real_inner_smul_left]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := neck V r)
      (f := fun x => ⟪R x, a x⟫) fun x hx => by
        simp only [R, (hzero x hx).1, zero_div, zero_smul, inner_zero_left]]
  have hcurrlim : Tendsto (fun n => currentPairing V r ς χs χy D p M ε
      (gradient (φ n))) atTop (𝓝 (currentPairing V r ς χs χy D p M ε g)) := by
    simpa only [hcurrent] using (hinner F hF).const_mul (ς * δ)
  have hremlim : Tendsto (fun n => remainderPairing V r ς χs χy D p M ε
      (gradient (φ n))) atTop (𝓝 (remainderPairing V r ς χs χy D p M ε g)) := by
    simpa only [hrem] using (hinner R hR).const_mul (ς * δ)
  have htriallim : Tendsto (fun n => energyForm V ε U (gradient (φ n))) atTop
      (𝓝 (energyForm V ε U g)) := by
    simpa only [energyForm] using (hinner U hU).const_mul (ε : ℝ)
  have hpatchlim : Tendsto (fun n => energyForm V ε b (gradient (φ n))) atTop
      (𝓝 (energyForm V ε b g)) := by
    simpa only [energyForm] using (hinner b hb).const_mul (ε : ℝ)
  have hfirst : currentPairing V r ς χs χy D p M ε g = ∫ x, S x * v x ∂μ :=
    tendsto_nhds_unique hcurrlim (hload.congr fun n =>
      (hsource p hp M ε (φ n) (hφ n).1).symm)
  refine ⟨hfirst, ?_⟩
  exact tendsto_nhds_unique htriallim
    (((hremlim.add hload).add hpatchlim).congr fun n => by
      rw [← hsource p hp M ε (φ n) (hφ n).1]
      exact ((hdecomp p hp M ε).2 (φ n) (hφ n).1 (hφ n).2.1 (hφ n).2.2).symm)

end EyringKramer.CorrectorAnalysis

end
