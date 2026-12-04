/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.KilledOperator
import EyringKramer.Localization.Sublevels
import EyringKramer.Poisson.Coercivity
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-! # The quadratic-form gap of the killed Dirichlet operator

Two-terminal coercivity bounds the quadratic form on the entire operator domain.
The constant is uniform over the noise parameter and the associated operator.
-/

public noncomputable section

open MeasureTheory Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Localization

/-- The Dirichlet operator is self-adjoint. For each `η > 0`, there is a constant `C > 0`, uniform
over noise levels `ε ∈ (0, 1]` and Dirichlet operators, such that its quadratic form is bounded
below by `(C * ε⁻¹ * exp (η / ε))⁻¹` times the squared norm. -/
theorem dirichletOperator_selfAdjoint_gap {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1)
      (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε)),
      IsDirichletOperator Tm ε A → IsSelfAdjoint A ∧
        ∀ x : A.domain, (C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)))⁻¹ *
          ‖(x : Lp ℝ 2 (killedGibbs Tm ε))‖ ^ 2 ≤
            ⟪(x : Lp ℝ 2 (killedGibbs Tm ε)), A x⟫ := by
  obtain ⟨C, hC, hcoercive⟩ := Poisson.two_terminal_coercivity V Tm η hη
  obtain ⟨⟨b, c, hlevels⟩, _⟩ := exists_localization_levels V Tm
  obtain ⟨θ, hθ⟩ := (exists_localization_cutoff V Tm b c hlevels).1
  refine ⟨C, hC, ?_⟩
  intro ε A hA
  obtain ⟨B, ⟨hBself, hB⟩, _⟩ :=
    (committor_cutoff_operator_equation V Tm b c hlevels θ hθ ε).1
  have hAB : A = B := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨x, y⟩
    exact (hA x y).trans (hB x y).symm
  refine ⟨hAB ▸ hBself, ?_⟩
  let M := C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ))
  have hM : 0 < M :=
    mul_pos (mul_pos hC (inv_pos.mpr (noise_pos ε))) (Real.exp_pos _)
  intro x
  obtain ⟨u, g, hu, hxu, hform⟩ := (hA _ _).mp (A.mem_graph x)
  have henergy : energyForm V ε g g =
      ⟪(x : Lp ℝ 2 (killedGibbs Tm ε)), A x⟫ := by
    rw [hform u g hu, real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hxu] with z hz
    simp only [RCLike.inner_apply, conj_trivial, hz, mul_comm]
  have hnorm : ‖(x : Lp ℝ 2 (killedGibbs Tm ε))‖ ^ 2 ≤
      ∫ z, u z ^ 2 ∂gibbs V ε := by
    rw [L2.norm_sq_eq_integral_sq_of_ae_eq hxu]
    exact setIntegral_le_integral hu.1.2.1.integrable_sq
      (.of_forall fun z => sq_nonneg (u z))
  exact (inv_mul_le_iff₀ hM).mpr
    (hnorm.trans (by simpa only [henergy] using hcoercive ε u g hu))

end EyringKramer.Localization

end
