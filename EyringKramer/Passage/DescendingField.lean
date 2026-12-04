/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.ODE.ForwardSemiflow.Basic
public import EyringKramer.Foundations.SaddleCoordinates

/-!
# Descending fields and their flow

* `EyringKramer.IsDescendingField V r X` prescribes a smooth field that strictly decreases
  `V.U` away from its critical points. Write `s = saddleS V x`, `y = saddleY V x`,
  `e = saddleAxis V`, `L = neckL V r`, and `G = saddleTransQuad V`.
  Near the closed central disk `{s = 0, G(y) ≤ r}` the field is `s e - y`.
  Near the closed corridors `{L ≤ s ≤ 2L, G(y) ≤ r}` and
  `{-2L ≤ s ≤ -L, G(y) ≤ r}` it is `e` and `-e`, respectively.
  Outside a compact set it is `-∇U`. These prescriptions are invariant under
  reversing the axis, so they require no orientation.
* The flow is Tau Ceti's maximal forward semiflow `TauCeti.forwardSemiflow X univ`
  on `TauCeti.forwardSemiflowInterval X univ x`. For a descending field this interval
  is `[0, ∞)` (`EyringKramer.IsDescendingField.forwardSemiflow_global`).
* `EyringKramer.flowBasin X m` is the attraction basin of `m`.
* `EyringKramer.IsFlowOrientation V X ς` chooses `ς = ±1` so that, for all sufficiently
  small `t > 0`, `V.z - (t * ς) • saddleAxis V` flows to `V.mA` and
  `V.z + (t * ς) • saddleAxis V` flows to `V.mB`. It is the flow counterpart of
  `EyringKramer.IsWellAOrientation`.
* `EyringKramer.saddleDisk V r h` is `{s = 0, G(y) < r, U ≤ h}`.
* `EyringKramer.neckFace V r σ` is `{s = σL, G(y) ≤ r}`; the two end faces
  correspond to `σ = ±1`.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- A smooth field strictly decreasing `V.U` away from its critical points, equal to
`saddleS V x • saddleAxis V - saddleY V x` near the closed central disk,
`±saddleAxis V` near the corresponding closed corridors, and `-gradient V.U`
outside a compact set. The disk and corridors have transverse bound
`saddleTransQuad V (saddleY V x) ≤ r`; the corridors have longitudinal bounds
`neckL V r ≤ saddleS V x ≤ 2 * neckL V r` and their negatives. -/
structure IsDescendingField (V : EKPotential d) (r : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The descending field is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) X
  /-- The potential strictly decreases away from critical points. -/
  descent : ∀ x, fderiv ℝ V.U x ≠ 0 → fderiv ℝ V.U x (X x) < 0
  /-- The field is linear near the central disk. -/
  eq_linear : ∀ᶠ x in 𝓝ˢ {x | saddleS V x = 0 ∧ saddleTransQuad V (saddleY V x) ≤ r},
    X x = saddleS V x • saddleAxis V - saddleY V x
  /-- The field equals the axis direction near the right corridor. -/
  eq_axis_right : ∀ᶠ x in 𝓝ˢ {x | neckL V r ≤ saddleS V x ∧ saddleS V x ≤ 2 * neckL V r ∧
      saddleTransQuad V (saddleY V x) ≤ r}, X x = saddleAxis V
  /-- The field equals the opposite axis near the left corridor. -/
  eq_axis_left : ∀ᶠ x in 𝓝ˢ {x | -(2 * neckL V r) ≤ saddleS V x ∧ saddleS V x ≤ -neckL V r ∧
      saddleTransQuad V (saddleY V x) ≤ r}, X x = -saddleAxis V
  /-- Outside a compact set the field is the negative gradient. -/
  eq_neg_gradient : ∃ K, IsCompact K ∧ ∀ x ∉ K, X x = -gradient V.U x

/-- The attraction basin of `m` under the forward flow of `X`: the points whose forward trajectory
`t ↦ TauCeti.forwardSemiflow X univ t x` tends to `m`. -/
def flowBasin (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Tendsto (fun t => TauCeti.forwardSemiflow X univ t x) atTop (𝓝 m)}

/-- An orientation `ς = ±1` for the flow of `X`: for all sufficiently small `t > 0`,
`V.z - (t * ς) • saddleAxis V` flows to `V.mA` and
`V.z + (t * ς) • saddleAxis V` flows to `V.mB`. -/
def IsFlowOrientation (V : EKPotential d)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ς : ℝ) : Prop :=
  (ς = 1 ∨ ς = -1) ∧ ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
    V.z - (t * ς) • saddleAxis V ∈ flowBasin X V.mA ∧
      V.z + (t * ς) • saddleAxis V ∈ flowBasin X V.mB

/-- The transverse disk cut out by `saddleS V x = 0`,
`saddleTransQuad V (saddleY V x) < r`, and `V.U x ≤ h`. -/
def saddleDisk (V : EKPotential d) (r h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | saddleS V x = 0 ∧ saddleTransQuad V (saddleY V x) < r ∧ V.U x ≤ h}

/-- The closed transverse slice `saddleS V x = σ * neckL V r`,
`saddleTransQuad V (saddleY V x) ≤ r`. For `σ = ±1` these are the two neck faces. -/
def neckFace (V : EKPotential d) (r σ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | saddleS V x = σ * neckL V r ∧ saddleTransQuad V (saddleY V x) ≤ r}

end EyringKramer

end
