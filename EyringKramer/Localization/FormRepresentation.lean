/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic

/-! # The operator represented by a closed symmetric real form

The form-domain norm identity gives shifted coercivity with shift and coercivity
constant both equal to one. Tau Ceti's first representation theorem then gives
the unique self-adjoint operator, whose graph identity also proves nonnegativity.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Localization

/-- A nonnegative closed symmetric real form represents a unique nonnegative self-adjoint partial
linear operator. -/
theorem closed_symmetric_form_operator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : F →L[ℝ] H) (hj : Function.Injective j) (hdense : DenseRange j)
    (a : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : ∀ u v, a u v = a v u)
    (hnonneg : ∀ u, 0 ≤ a u u)
    (hnorm : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + a u u) :
    ∃! A : H →ₗ.[ℝ] H, IsSelfAdjoint A ∧
      (∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) ∧
      ∀ x y : H, (x, y) ∈ A.graph ↔
        ∃ u : F, j u = x ∧ ∀ v : F, a u v = ⟪y, j v⟫ := by
  have hHermitian : ∀ u v, a u v = star (a v u) := hsymm
  have hcoercive : ∀ u, 1 * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + 1 * ‖j u‖ ^ 2 := by
    intro u
    simpa only [one_mul, RCLike.re_to_real] using
      ((hnorm u).trans (add_comm _ _)).le
  obtain ⟨A, ⟨hA, hgraph⟩, hunique⟩ :=
    ContinuousLinearMap.existsUnique_selfAdjoint_of_closed_form
      j hj hdense a hHermitian 1 1 zero_lt_one hcoercive
  refine ⟨A, ⟨hA, ?_, hgraph⟩, fun B hB => hunique B ⟨hB.1, hB.2.2⟩⟩
  intro u
  obtain ⟨w, hw, hform⟩ := (hgraph (u : H) (A u)).mp
    ((LinearPMap.mem_graph_iff A).mpr ⟨u, rfl, rfl⟩)
  have hself : a w w = ⟪A u, (u : H)⟫ := by
    simpa only [hw] using hform w
  rw [real_inner_comm, ← hself]
  exact hnonneg w

end EyringKramer.Localization
