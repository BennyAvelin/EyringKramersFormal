/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Foundations.SaddleCoordinates
import EyringKramer.Frozen.Thm.SaddleAxisSpec

/-!
# Neck scales with Taylor bounds and transverse convexity

Write `s = saddleS V x`, `y = saddleY V x`, `g = saddleLongQuad V s`,
`G = saddleTransQuad V y`, `R = saddleRemainder V x`, and `H = V.U V.z`.
The box `E = neckBox V r` is `{g < 5r, G < 2r}`.

`EyringKramer.IsNeckScale V r` requires `r > 0` and a larger scale `r' > r`
on whose box `|R| ≤ (g + G)/8` and the potential is strictly convex in each
transverse slice. The larger box is a neighborhood of the closure of `E`.
Transverse slices consist of `y ∈ (ℝ ∙ saddleAxis V)ᗮ` with `G(y) < 2r'`,
and the sliced potential is `y ↦ V.U (V.z + s • saddleAxis V + y)`.
These conditions use the canonical coordinates without choosing an orientation.

`EyringKramer.IsNeckScale.potential_bounds` gives
`(7/8)G - (9/8)g ≤ U - H ≤ (9/8)G - (7/8)g` on a larger box.
`EyringKramer.exists_isNeckScale` proves existence for every sufficiently small
positive scale.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- A positive scale `r` admitting a larger box `neckBox V r'`, with `r' > r`,
on which the Taylor remainder satisfies `|R| ≤ (g + G)/8` and the potential is
strictly convex on every transverse slice. Here `R`, `g`, and `G` are
`saddleRemainder`, `saddleLongQuad`, and `saddleTransQuad` in saddle coordinates. -/
structure IsNeckScale (V : EKPotential d) (r : ℝ) : Prop where
  /-- The neck scale is positive. -/
  pos : 0 < r
  /-- A larger box satisfies the remainder bound and transverse convexity. -/
  exists_box : ∃ r' > r,
    (∀ x ∈ neckBox V r', |saddleRemainder V x| ≤
      (saddleLongQuad V (saddleS V x) + saddleTransQuad V (saddleY V x)) / 8) ∧
    ∀ s : ℝ, saddleLongQuad V s < 5 * r' →
      StrictConvexOn ℝ
        {y : EuclideanSpace ℝ (Fin d) | y ∈ (ℝ ∙ saddleAxis V)ᗮ ∧ saddleTransQuad V y < 2 * r'}
        (fun y => V.U (V.z + s • saddleAxis V + y))

/-- The bound `(7/8)G - (9/8)g ≤ U - H ≤ (9/8)G - (7/8)g` on some larger box
`neckBox V r'`, where `r' > r`, at a neck scale `r`. -/
theorem IsNeckScale.potential_bounds {V : EKPotential d} {r : ℝ} (h : IsNeckScale V r) :
    ∃ r' > r, ∀ x ∈ neckBox V r',
      7 / 8 * saddleTransQuad V (saddleY V x) - 9 / 8 * saddleLongQuad V (saddleS V x) ≤
          V.U x - V.U V.z ∧
        V.U x - V.U V.z ≤
          9 / 8 * saddleTransQuad V (saddleY V x) - 7 / 8 * saddleLongQuad V (saddleS V x) := by
  obtain ⟨r', hr', hR, -⟩ := h.exists_box
  refine ⟨r', hr', fun x hx => ?_⟩
  have hb := abs_le.mp (hR x hx)
  have hrem : saddleRemainder V x = V.U x - V.U V.z + saddleLongQuad V (saddleS V x) -
      saddleTransQuad V (saddleY V x) := rfl
  constructor <;> linarith [hb.1, hb.2]

/-- The neck `neck V r` has compact closure at a neck scale `r`. -/
theorem IsNeckScale.isCompact_closure_neck {d : ℕ} {V : EKPotential d} {r : ℝ}
    (hr : IsNeckScale V r) : IsCompact (closure (neck V r)) := by
  obtain ⟨R, hR, hbounds⟩ := hr.potential_bounds
  obtain ⟨c, hc, C, hC⟩ := V.isEKPotential.quadratic_lower
  let M := (V.U V.z + 9 / 8 * r + C) / c
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt (max 0 M))).closure_of_subset
  intro x hx
  obtain ⟨hg, hG⟩ := hx
  have hxR : x ∈ neckBox V R :=
    ⟨hg.trans (by linarith only [hr.pos, hR]), hG.trans (by linarith only [hr.pos, hR])⟩
  have hg₀ : 0 ≤ saddleLongQuad V (saddleS V x) :=
    mul_nonneg (div_nonneg (saddleAxis_spec V).1.le (by norm_num)) (sq_nonneg _)
  have hU := (hbounds x hxR).2
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
  apply le_max_of_le_right
  apply (le_div_iff₀ hc).2
  linarith only [hC x, hU, hG, hg₀]

end EyringKramer

end
