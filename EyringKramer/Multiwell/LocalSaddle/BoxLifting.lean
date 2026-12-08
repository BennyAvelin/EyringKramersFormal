/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import TauCeti.Analysis.Calculus.Gradient

/-! # Sublevel and lifting facts for saddle boxes

The proofs are extracted from `Collar.lean` and `BoxMinimization.lean` for the local patch
estimate. Those consumers can use the same API without importing the trial construction.
-/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

/-- The box is contained in a fixed potential sublevel. -/
theorem box_subset_potential_sublevel (N : SaddleBox z) :
    N.domain ⊆ {x | U.U x ≤ L.H + 2 * N.r} := by
  intro x hx
  have ht := N.taylor x hx.1.le hx.2.le
  change U.U x ≤ L.H + 2 * N.r
  linarith only [hx.2, (abs_nonneg _).trans ht, (le_abs_self _).trans ht]

/-- The prescribed lifting is continuously differentiable in physical coordinates. -/
theorem lifting_contDiff_one (N : SaddleBox z) : ContDiff ℝ 1 (lifting N) :=
  (N.smooth.of_le (by simp)).comp
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)

/-- The lifting is locally a constant step beyond the axial threshold. -/
theorem lifting_gradient_eq_zero (N : SaddleBox z) {x : EuclideanSpace ℝ (Fin d)}
    (hx : N.r / 256 < (saddleQuadratics z x).1) : gradient (lifting N) x = 0 := by
  let s (y : EuclideanSpace ℝ (Fin d)) := ⟪y - z.val, z.axis⟫
  have hscont : Continuous s := by dsimp [s]; fun_prop
  have hc : Continuous (fun y => (saddleQuadratics z y).1) :=
    (continuous_const.mul (hscont.pow 2)).div_const _
  have hsne : s x ≠ 0 := by
    intro he
    change N.r / 256 < z.lam * s x ^ 2 / 2 at hx
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at hx
    exact (not_lt_of_ge (div_nonneg N.radius_pos.le (by norm_num))) hx
  have hn := (isOpen_lt continuous_const hc).mem_nhds hx
  rcases lt_or_gt_of_ne hsne with hs | hs
  · have he : lifting N =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hn, (isOpen_lt hscont continuous_const).mem_nhds hs] with y hy hsy
      exact (N.step (s y) hy.le).trans (ite_eq_right (not_lt_of_gt hsy))
    exact he.gradient_eq.trans (gradient_const x _)
  · have he : lifting N =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hn, (isOpen_lt continuous_const hscont).mem_nhds hs] with y hy hsy
      exact (N.step (s y) hy.le).trans (ite_eq_left hsy)
    exact he.gradient_eq.trans (gradient_const x _)

end EyringKramer.Multiwell.LocalSaddle

end
