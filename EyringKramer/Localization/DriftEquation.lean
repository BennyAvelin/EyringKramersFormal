/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Classical weak drift equations and normalized affine Poisson rescaling

The proofs are extracted from the Apache-2.0 implementations in
`Localization/LocalEstimates.lean` and `Localization/LocalEquation.lean`.
The multiwell flatness estimates use this function-level interface.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions Laplacian RealInnerProductSpace

namespace EyringKramer.Localization

/-- A classical drift equation yields the local weak equation with the classical gradient. -/
theorem isWeakDriftSolution_of_contDiffOn {d : ℕ} {W : Opens (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f u : EuclideanSpace ℝ (Fin d) → ℝ} (hb : ContinuousOn b W)
    (hu : ContDiffOn ℝ 2 u W)
    (heq : ∀ x ∈ W, -(Δ u x) + ⟪b x, gradient u x⟫ = f x) :
    IsWeakDriftSolution W b f u (gradient u) := by
  have hg : ContDiffOn ℝ 1 (gradient u) W := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
    let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    exact e.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen W.isOpen (by norm_num))
  refine ⟨⟨hasWeakFDerivOn_gradient_of_contDiffOn (hu.of_le one_le_two), ?_⟩, ?_⟩
  · intro K hK hKW
    exact ⟨(hu.continuousOn.mono hKW).memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2,
      (hg.continuousOn.mono hKW).memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2⟩
  · intro φ hφ hc hts
    let ψ : 𝓓(W, ℝ) := ⟨φ, hφ, hc, hts⟩
    have hdiv : HasWeakDivergenceOn volume W (gradient u) (Δ u) := by
      convert hg.hasWeakDivergenceOn (μ := volume) using 1
      funext x
      rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
        iteratedGradientChain_zero]
    have hint : LocallyIntegrableOn (fun x => ⟪b x, gradient u x⟫) W volume :=
      (hb.inner hg.continuousOn).locallyIntegrableOn W.isOpen.measurableSet
    refine (hdiv.setIntegral_inner_gradient_add_setIntegral_mul_eq hint ψ).trans ?_
    apply setIntegral_congr_fun W.isOpen.measurableSet
    intro x hx
    change (⟪b x, gradient u x⟫ - Δ u x) * φ x = f x * φ x
    rw [← neg_add_eq_sub, heq x hx]

/-- The normalized affine rescaling of a classical Poisson equation has forcing ε/k.
The potential is unbundled and the generator is given by its scalar formula. -/
theorem normalizedPoisson_rescaled_eq_of_generator {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : Ioc (0 : ℝ) 1) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) (x₀ y : EuclideanSpace ℝ (Fin d))
    (hT : ContDiffAt ℝ 2 T (x₀ + (ε : ℝ) • y))
    (hEq : (ε : ℝ) * Δ T (x₀ + (ε : ℝ) • y) -
      ⟪gradient U (x₀ + (ε : ℝ) • y), gradient T (x₀ + (ε : ℝ) • y)⟫ = -1) :
    let F := fun z => normalizedPoisson Q T a (x₀ + (ε : ℝ) • z);
    -(Δ F y) + ⟪gradient U (x₀ + (ε : ℝ) • y), gradient F y⟫ =
      (ε : ℝ) / poissonLogScale Q T a := by
  let x := x₀ + (ε : ℝ) • y
  let scale := poissonLogScale Q T a
  let G := T + fun _ => a
  let N := scale⁻¹ • G
  let F := fun z => normalizedPoisson Q T a (x₀ + (ε : ℝ) • z)
  change -(Δ F y) + ⟪gradient U x, gradient F y⟫ = (ε : ℝ) / scale
  have hF : F = fun z => N (x₀ + (ε : ℝ) • z) := funext fun _ => div_eq_inv_mul _ _
  have hG : ContDiffAt ℝ 2 G x := hT.add contDiffAt_const
  have hLapN : Δ N x = scale⁻¹ * Δ T x := by
    change Δ (scale⁻¹ • G) x = _
    rw [InnerProductSpace.laplacian_smul _ hG]
    change scale⁻¹ * Δ G x = _
    rw [show G = T + fun _ => a from rfl, hT.laplacian_add contDiffAt_const,
      InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero]
  have hLapF : Δ F y = (ε : ℝ) ^ 2 * (scale⁻¹ * Δ T x) := by
    let translated := fun w => N (w + x₀)
    have hFn : F = fun z => translated ((ε : ℝ) • z) := by
      rw [hF]
      simp only [translated, add_comm x₀]
    rw [hFn, TauCeti.laplacian_comp_smul_right _ translated]
    change (ε : ℝ) ^ 2 * Δ (fun w => N (w + x₀)) ((ε : ℝ) • y) = _
    rw [TauCeti.laplacian_comp_add_right]
    change (ε : ℝ) ^ 2 * Δ N ((ε : ℝ) • y + x₀) = _
    rw [add_comm ((ε : ℝ) • y) x₀, hLapN]
  have hGradN : gradient N x = scale⁻¹ • gradient T x := by
    change gradient (scale⁻¹ • G) x = _
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real]
    exact congrArg (scale⁻¹ • ·) (TauCeti.gradient_add_const a)
  have hGradF : gradient F y = (ε : ℝ) • (scale⁻¹ • gradient T x) := by
    rw [hF, ← hGradN]
    simp only [gradient, TauCeti.fderiv_comp_add_smul, map_smulₛₗ, RCLike.conj_to_real, x]
  rw [hLapF, hGradF, real_inner_smul_right, real_inner_smul_right]
  calc
    _ = -((ε : ℝ) * scale⁻¹) *
        ((ε : ℝ) * Δ T x - ⟪gradient U x, gradient T x⟫) := by ring
    _ = (ε : ℝ) / scale := by rw [hEq, div_eq_mul_inv, mul_neg_one, neg_neg]

end EyringKramer.Localization
