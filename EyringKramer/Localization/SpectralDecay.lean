/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.DirichletGap
import EyringKramer.Localization.SpectralSemigroup

/-! # Spectral decay of the killed heat semigroup

The two-terminal coercivity estimate gives a quadratic-form gap on the full
Dirichlet operator domain. The self-adjoint semigroup estimate then gives the
decay with the same constant, uniformly over the noise parameter.
-/

public noncomputable section

open MeasureTheory Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Localization

/-- The killed heat semigroup decays at the rate furnished by two-terminal coercivity. -/
theorem killed_semigroup_decay {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1),
      ∀ (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
        (_hA : IsDirichletOperator Tm ε A),
      ∀ (P : ℝ≥0 → Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
        (_hP : IsHeatSemigroup A P), ∀ t : ℝ≥0,
        ‖P t‖ ≤ Real.exp (-(t : ℝ) / (C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)))) := by
  obtain ⟨C, hC, hgap⟩ := dirichletOperator_selfAdjoint_gap V Tm η hη
  refine ⟨C, hC, ?_⟩
  intro ε A hA P hP
  obtain ⟨hself, hgap⟩ := hgap ε A hA
  let M := C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ))
  have hM : 0 < M := mul_pos (mul_pos hC (inv_pos.mpr (noise_pos ε))) (Real.exp_pos _)
  have hnonneg : ∀ x : A.domain,
      0 ≤ ⟪(x : Lp ℝ 2 (killedGibbs Tm ε)), A x⟫ := fun x =>
    (mul_nonneg (inv_nonneg.mpr hM.le) (sq_nonneg _)).trans (hgap x)
  have hdecay := ((nonnegative_selfAdjoint_heat_semigroup A hself hnonneg).2 P hP).2
    M⁻¹ (inv_nonneg.mpr hM.le) hgap
  intro t
  change ‖P t‖ ≤ Real.exp (-(t : ℝ) / M)
  have hexponent : -M⁻¹ * (t : ℝ) = -(t : ℝ) / M := by ring
  rw [← hexponent]
  exact hdecay.1 t

end EyringKramer.Localization

end
