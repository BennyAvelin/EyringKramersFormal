/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Terminals
import EyringKramer.Frozen.Thm.TwoWells
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Small ball terminals

Positive balls have smooth defining functions given by their squared distance to
the center. A common small radius places their closures in the two disjoint wells.
The exterior is connected because the ambient dimension is at least two.
-/

public noncomputable section

open Filter Set Topology Metric
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem isSmoothBoundedDomain_ball {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsSmoothBoundedDomain (ball c r) := by
  refine ⟨isOpen_ball, isConnected_ball hr, isBounded_ball, ?_⟩
  intro x hx
  have hxc : x ≠ c := by
    rintro rfl
    apply hx.2
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self hr
  refine ⟨{c}ᶜ, isOpen_compl_singleton.mem_nhds hxc,
    (fun y => ‖y - c‖ ^ 2 - r ^ 2),
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · intro y hy hzero
    have hd := (((hasFDerivAt_id y).sub_const c).norm_sq).sub_const (r ^ 2)
    have heval := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L (y - c))
      (hd.fderiv.symm.trans hzero)
    have hnorm : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq,
      real_inner_self_eq_norm_sq, zero_apply] at heval
    linarith only [sq_pos_of_ne_zero hnorm, heval]
  · intro y _
    rw [mem_ball, dist_eq_norm, sub_neg, sq_lt_sq₀ (norm_nonneg _) hr.le]

/-- Small closed balls about the minima satisfy all terminal conditions. -/
theorem exists_ball_terminals {d : ℕ} (V : EKPotential d) :
    ∃ r₀ > 0, closedBall V.mA r₀ ⊆ wellA V ∧ closedBall V.mB r₀ ⊆ wellB V ∧
      Disjoint (closedBall V.mA r₀) (closedBall V.mB r₀) ∧
      ∀ ρ ∈ Ioo 0 r₀, ∃ Tm : Terminals V,
        Tm.A = closedBall V.mA ρ ∧ Tm.B = closedBall V.mB ρ := by
  have hV := V.isEKPotential
  have hA : V.U V.mA < V.U V.z := (le_max_left _ _).trans_lt hV.height
  have hB : V.U V.mB < V.U V.z := (le_max_right _ _).trans_lt hV.height
  have hopen : IsOpen {x | V.U x < V.U V.z} :=
    isOpen_lt hV.smooth.continuous continuous_const
  have hopenA : IsOpen (wellA V) := hopen.connectedComponentIn
  have hopenB : IsOpen (wellB V) := hopen.connectedComponentIn
  obtain ⟨a, ha, haA⟩ := nhds_basis_closedBall.mem_iff.mp
    (hopenA.mem_nhds (mem_connectedComponentIn hA))
  obtain ⟨b, hb, hbB⟩ := nhds_basis_closedBall.mem_iff.mp
    (hopenB.mem_nhds (mem_connectedComponentIn hB))
  let r₀ := min a b
  have hr₀ : 0 < r₀ := lt_min ha hb
  have hsubA : closedBall V.mA r₀ ⊆ wellA V :=
    (closedBall_subset_closedBall (min_le_left a b)).trans haA
  have hsubB : closedBall V.mB r₀ ⊆ wellB V :=
    (closedBall_subset_closedBall (min_le_right a b)).trans hbB
  have hdisjoint := (two_wells V).2.1
  have hd := hV.two_le_dim
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d by omega)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  refine ⟨r₀, hr₀, hsubA, hsubB, hdisjoint.mono hsubA hsubB, ?_⟩
  intro ρ hρ
  have hρA : closedBall V.mA ρ ⊆ wellA V :=
    (closedBall_subset_closedBall hρ.2.le).trans hsubA
  have hρB : closedBall V.mB ρ ⊆ wellB V :=
    (closedBall_subset_closedBall hρ.2.le).trans hsubB
  refine ⟨{
    A := closedBall V.mA ρ
    B := closedBall V.mB ρ
    exists_domain_A := ⟨ball V.mA ρ, isSmoothBoundedDomain_ball V.mA hρ.1,
      (closure_ball V.mA hρ.1.ne').symm⟩
    exists_domain_B := ⟨ball V.mB ρ, isSmoothBoundedDomain_ball V.mB hρ.1,
      (closure_ball V.mB hρ.1.ne').symm⟩
    disjoint := hdisjoint.mono hρA hρB
    mA_mem_interior := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds V.mA hρ.1)
    subset_wellA := hρA
    mB_mem_interior := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds V.mB hρ.1)
    subset_wellB := hρB
    isConnected_compl_B :=
      (TauCeti.isPathConnected_compl_closedBall hrank V.mB ρ).isConnected
  }, rfl, rfl⟩

end EyringKramer

end
