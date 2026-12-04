/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Terminals
public import EyringKramer.Foundations.SaddleCoordinates

/-!
# A smooth separator with the prescribed neck profile

`EyringKramer.GluedSeparator V Tm r ς p` records a smooth, compactly supported
function with values in `[0, 1]`, equal to one near `Tm.A` and zero near `Tm.B`.
It agrees with `p (ς * saddleS V x)` on a neighborhood of `closure (neck V r)`.
Outside the neck its derivative support lies above the saddle height by a positive
gap `δs`, and the function takes only the values zero and one below that threshold.

These are the properties of `EyringKramer.Separator` before requiring a compact,
regular half level, with the stronger profile agreement near the closed neck.
`EyringKramer.GluedSeparator.exists_separator` obtains a separator by smooth
perturbations away from the closed neck. For a neck profile and `ς = ±1`, the
half level is already regular near the closed neck because it is `saddleS V x = 0`
there and the profile derivative at zero is negative.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- A smooth compactly supported function `ζ : ℝ^d → [0, 1]`, equal to one near `Tm.A`,
zero near `Tm.B`, and `p (ς * saddleS V x)` near `closure (neck V r)`.
Outside `neck V r`, the closed support of its derivative lies in
`{x | V.U V.z + δs ≤ V.U x}` and `ζ` takes only zero and one where
`V.U x ≤ V.U V.z + δs`, for some `δs > 0`. -/
structure GluedSeparator (V : EKPotential d) (Tm : Terminals V) (r ς : ℝ) (p : ℝ → ℝ) where
  /-- The smooth function separating the two terminals. -/
  ζ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- The energy gap `δs` above the saddle height, required to be positive below. -/
  δs : ℝ
  /-- The separator is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) ζ
  /-- The separator has compact support. -/
  hasCompactSupport : HasCompactSupport ζ
  /-- The separator takes values in the unit interval. -/
  mem_Icc : ∀ x, ζ x ∈ Icc (0 : ℝ) 1
  /-- The separator equals one near the first terminal. -/
  eventually_eq_one : ∀ᶠ x in 𝓝ˢ Tm.A, ζ x = 1
  /-- The separator equals zero near the second terminal. -/
  eventually_eq_zero : ∀ᶠ x in 𝓝ˢ Tm.B, ζ x = 0
  /-- The separator agrees with the profile near the closed neck. -/
  eventually_eq_profile : ∀ᶠ x in 𝓝ˢ (closure (neck V r)), ζ x = p (ς * saddleS V x)
  /-- The energy gap is positive. -/
  δs_pos : 0 < δs
  /-- Outside the neck the derivative has an energy gap. -/
  tsupport_fderiv_diff_subset : tsupport (fderiv ℝ ζ) \ neck V r ⊆ {x | V.U V.z + δs ≤ V.U x}
  /-- Outside the neck the separator is binary below the gap. -/
  eq_zero_or_eq_one : ∀ x, V.U x ≤ V.U V.z + δs → x ∉ neck V r → ζ x = 0 ∨ ζ x = 1

end EyringKramer

end
