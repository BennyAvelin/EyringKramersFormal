/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Taylor
import EyringKramer.Correctors.Analysis.WeightCoefficients
import EyringKramer.Lib.Calculus.RescaledTaylor

/-! # Finite Taylor remainder for the saddle weight

Taylor's theorem and the parameter derivative bounds control the error of the finite weight
expansion on the rescaled neck.
-/

public section

open Set MvPolynomial

namespace EyringKramer.CorrectorAnalysis

/-- On the rescaled neck, the difference between `weight V (√ε) ξ` and its degree `L` Taylor
polynomial is bounded in absolute value by a constant times
`(√ε)^(L+1) * (1 + ‖ξ‖)^(3*(L+1)) * exp(modelPhase V ξ / 8)`, uniformly for `0 < ε ≤ 1` at each
order `L`. -/
theorem weight_remainder {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) :
    ∀ L : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin d),
      V.z + Real.sqrt (ε : ℝ) • ξ ∈ neck V r →
      |weight V (Real.sqrt (ε : ℝ)) ξ -
        ∑ j ∈ Finset.range (L + 1), (Real.sqrt (ε : ℝ)) ^ j *
          eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.z) j)| ≤
        C * (Real.sqrt (ε : ℝ)) ^ (L + 1) * (1 + ‖ξ‖) ^ (3 * (L + 1)) *
          Real.exp (modelPhase V ξ / 8) := by
  intro L
  obtain ⟨A, hA⟩ := weight_derivatives V r (L + 1) (by omega)
  refine ⟨A / ((L + 1).factorial : ℝ), fun ε ξ hneck => ?_⟩
  have hδ : 0 ≤ Real.sqrt (ε : ℝ) := Real.sqrt_nonneg _
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => weight V t ξ) :=
    Real.contDiff_exp.comp
      (((taylor_continuation V r).1.comp (contDiff_id.prodMk contDiff_const)).neg)
  have hTaylor :=
    (rescaled_taylor_continuation_and_remainder V.U V.isEKPotential.smooth V.z
      {V.z} (isCompact_singleton) (convex_singleton V.z) (mem_singleton V.z)).2.2.2
  have hbound := hTaylor (fun t => weight V t ξ) L 0 (Real.sqrt (ε : ℝ))
    (A * (1 + ‖ξ‖) ^ (3 * (L + 1)) * Real.exp (modelPhase V ξ / 8))
    (fun s _ => (hsmooth.of_le (by simp)).contDiffAt)
    (fun s hs => hA ε ξ hneck s (by rwa [uIcc_of_le hδ] at hs))
  have hpoly :
      taylorValue (fun t => weight V t ξ) 0 L (Real.sqrt (ε : ℝ)) =
        ∑ j ∈ Finset.range (L + 1), (Real.sqrt (ε : ℝ)) ^ j *
          eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.z) j) := by
    unfold taylorValue
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, (weight_coefficients V j).1 ξ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [sub_zero, hpoly, abs_of_nonneg hδ] at hbound
  calc
    _ ≤ (A * (1 + ‖ξ‖) ^ (3 * (L + 1)) * Real.exp (modelPhase V ξ / 8)) *
        (Real.sqrt (ε : ℝ)) ^ (L + 1) / ((L + 1).factorial : ℝ) := hbound
    _ = _ := by ring

end EyringKramer.CorrectorAnalysis

end
