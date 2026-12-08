/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Correctors.Algebra.Frame
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.MvPolynomial.Jacobian

/-! # Profile regularity and Gibbs density in saddle coordinates

These adapters supply the regularity and exact density identity used by the local
cutoff-current and energy calculations.
-/

public section

open Set MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

/-- The increasing profile gradient is smooth, including at profile order zero. -/
theorem profile_gradient_contDiff (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient (profile F.data p k)) := by
  rw [show gradient (profile F.data p k) = fun y =>
    profileDerivative z.lam ⟪y, z.axis⟫ • evalVec (correctorField F.data p k) y from
      funext fun y => ((profile_gradient F p hp).1 k y).gradient]
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin d) => profileDerivative z.lam ⟪y, z.axis⟫) := by
    have hscalar : ContDiff ℝ (⊤ : ℕ∞) (profileDerivative z.lam) := by
      unfold profileDerivative
      fun_prop
    exact hscalar.comp (contDiff_id.inner ℝ contDiff_const)
  have hvec : ContDiff ℝ (⊤ : ℕ∞) (evalVec (correctorField F.data p k)) :=
    (contDiff_piLp 2).mpr fun i => MvPolynomial.contDiff_eval_euclidean_algebraMap
      (𝕜 := ℝ) (k := (⊤ : ℕ∞)) (correctorField F.data p k i)
  exact hf.smul hvec

/-- In rescaled saddle coordinates, Gibbs density is the height factor times the
quadratic density and normalized Taylor weight. -/
theorem gibbsDensity_saddle_rescale (F : SaddleFrame z) (ε : Ioc (0 : ℝ) 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity U.U ε (z.val + Real.sqrt (ε : ℝ) • ξ) =
      Real.exp (-L.H / (ε : ℝ)) * Real.exp (-quadraticTerm U.U z.val ξ) *
        normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ := by
  have h := (weight_exponent_continuation U.U U.smooth z.val ∅
    (starConvex_empty _) Bornology.isBounded_empty z.precision F.posDef z.property.1
    (by simp)).2.1 (Real.sqrt (ε : ℝ)) ξ
  rw [Real.sq_sqrt ε.property.1.le, z.property.2] at h
  rw [gibbsDensity, normalizedWeight, ← Real.exp_add, ← Real.exp_add]
  congr 1
  apply (div_eq_iff ε.property.1.ne').2
  field_simp [ε.property.1.ne']
  linear_combination -h

end EyringKramer.Multiwell.LocalSaddle
