/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Passage.DescendingField

/-!
# The access tube map

`EyringKramer.accessTubeMap V X r ς (t, y)` extends the straight saddle chart
`EyringKramer.saddleChart V ς (t, y) = V.z + (t * ς) • saddleAxis V + y`
beyond its end faces. Write `L = neckL V r` and assume `L ≥ 0`. For `t < -L` it follows the forward
`X`-flow from `saddleChart V ς (-L, y)` for time `-L - t`; for `t > L` it follows
the flow from `saddleChart V ς (L, y)` for time `t - L`. On `[-L, L]` it is the
straight chart. For positive `L`, these flow times are nonnegative.

The flow is Tau Ceti's `TauCeti.forwardSemiflow X univ`. The theorem
`EyringKramer.exists_accessTube_eq_accessTubeMap` realizes this map as an
`EyringKramer.AccessTube` at sufficiently small neck scales for a descending field
with a compatible flow orientation.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- Extend the straight saddle chart by forward flow from its end faces. For
`L = neckL V r ≥ 0`, use the chart on `[-L, L] × (ℝ ∙ saddleAxis V)ᗮ`, the
right end point flowed for time `t - L` when `t > L`, and the left end point
flowed for time `-L - t` when `t < -L`. -/
def accessTubeMap (V : EKPotential d)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r ς : ℝ)
    (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) : EuclideanSpace ℝ (Fin d) :=
  if q.1 < -neckL V r then
    TauCeti.forwardSemiflow X univ (-neckL V r - q.1) (saddleChart V ς (-neckL V r, q.2))
  else if neckL V r < q.1 then
    TauCeti.forwardSemiflow X univ (q.1 - neckL V r) (saddleChart V ς (neckL V r, q.2))
  else saddleChart V ς q

end EyringKramer

end
