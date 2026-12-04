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
# Access tubes and separators

Define the access tube and separator at neck scale `r` and orientation `ς`.
The tube agrees with `saddleChart` on the closed neck and stays below the saddle energy
by a positive gap on the access portions. The separator agrees with the prescribed neck
profile and its derivative is supported above the saddle energy by a positive gap outside
the neck.

In the chart `z + sςe + y`, the transverse parameter `y` lies in `e^⊥`.
The tube is smooth and injective with invertible derivative on an open neighborhood of its
closed domain. The inverse function theorem gives a diffeomorphism onto an open set.
The uniform bounds use one constant for the derivative and its inverse.
Compactness and regularity of the separator's half level give the compact hypersurface.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- An access tube at neck scale `r` and orientation `ς` is a smooth map `Ψ` that is injective
with invertible derivative on a neighborhood of `[t₋, t₊] × Ȳ`. Its ends satisfy `t₋ < -L`
and `L < t₊`, and the end disks lie in the interiors of `A` and `B`, respectively. The map
agrees with `saddleChart` on `Ī × Ȳ`. On the tube, `U(Ψ(t, y)) ≤ H - δ_a` for `t ∉ (-L, L)`
with `δ_a > 0`, and the derivative and its inverse are uniformly bounded. -/
structure AccessTube (V : EKPotential d) (Tm : Terminals V) (r ς : ℝ) where
  /-- The left end `t₋`. -/
  tMinus : ℝ
  /-- The right end `t₊`. -/
  tPlus : ℝ
  /-- The tube map. -/
  Ψ : ℝ × (ℝ ∙ saddleAxis V)ᗮ → EuclideanSpace ℝ (Fin d)
  /-- The energy gap `δ_a` below the saddle on the access portions of the tube. -/
  δa : ℝ
  /-- The left end of the tube lies beyond the left face of the neck. -/
  tMinus_lt : tMinus < -neckL V r
  /-- The right end of the tube lies beyond the right face of the neck. -/
  lt_tPlus : neckL V r < tPlus
  /-- The tube extends to a diffeomorphism on an open neighborhood. -/
  exists_open_diffeo : ∃ W : Set (ℝ × (ℝ ∙ saddleAxis V)ᗮ), IsOpen W ∧
    Icc tMinus tPlus ×ˢ closure (neckY V r) ⊆ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ W ∧ InjOn Ψ W ∧
    ∀ q ∈ W, ∃ L : (ℝ × (ℝ ∙ saddleAxis V)ᗮ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt Ψ (L : ℝ × (ℝ ∙ saddleAxis V)ᗮ →L[ℝ] EuclideanSpace ℝ (Fin d)) q
  /-- The tube agrees with the straight saddle chart on the closed neck. -/
  eq_saddleChart : ∀ q ∈ closure (neckI V r) ×ˢ closure (neckY V r), Ψ q = saddleChart V ς q
  /-- The left end disk lies in the interior of `A`. -/
  left_end_mem : ∀ y ∈ closure (neckY V r), Ψ (tMinus, y) ∈ interior Tm.A
  /-- The right end disk lies in the interior of `B`. -/
  right_end_mem : ∀ y ∈ closure (neckY V r), Ψ (tPlus, y) ∈ interior Tm.B
  /-- The access energy gap is positive. -/
  δa_pos : 0 < δa
  /-- Outside the neck interval the tube stays below the saddle by the gap `δa`. -/
  access : ∀ t ∈ Icc tMinus tPlus, t ∉ Ioo (-neckL V r) (neckL V r) →
    ∀ y ∈ closure (neckY V r), V.U (Ψ (t, y)) ≤ V.U V.z - δa
  /-- The derivative and its inverse are uniformly bounded on the tube. -/
  jacobian_bound : ∃ C : ℝ, ∀ q ∈ Icc tMinus tPlus ×ˢ closure (neckY V r),
    ‖fderiv ℝ Ψ q‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ Ψ q v‖

/-- A separator at scale `r` and orientation `ς` is a smooth compactly supported function `ζ`
with values in `[0, 1]`, equal to one near `A`, zero near `B`, and `p (ς * saddleS V x)` on
the neck `N`. Outside `N`, the support of its derivative lies in `{U ≥ H + δ_s}` and `ζ`
takes only endpoint values on `{U ≤ H + δ_s}`, for a gap `δ_s > 0`. Its half level is compact
and regular. -/
structure Separator (V : EKPotential d) (Tm : Terminals V) (r ς : ℝ) (p : ℝ → ℝ) where
  /-- The separator function. -/
  ζ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- The energy gap `δ_s` above the saddle for the transition outside the neck. -/
  δs : ℝ
  /-- The separator is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) ζ
  /-- The separator has compact support. -/
  hasCompactSupport : HasCompactSupport ζ
  /-- The separator takes values in the unit interval. -/
  mem_Icc : ∀ x, ζ x ∈ Icc (0 : ℝ) 1
  /-- The separator is one on a neighborhood of `A`. -/
  eventually_eq_one : ∀ᶠ x in 𝓝ˢ Tm.A, ζ x = 1
  /-- The separator is zero on a neighborhood of `B`. -/
  eventually_eq_zero : ∀ᶠ x in 𝓝ˢ Tm.B, ζ x = 0
  /-- On the neck the separator equals the oriented longitudinal profile. -/
  eq_profile : ∀ x ∈ neck V r, ζ x = p (ς * saddleS V x)
  /-- The separator energy gap is positive. -/
  δs_pos : 0 < δs
  /-- Outside the neck the derivative support lies at least `δs` above the saddle energy. -/
  tsupport_fderiv_diff_subset : tsupport (fderiv ℝ ζ) \ neck V r ⊆ {x | V.U V.z + δs ≤ V.U x}
  /-- Outside the neck at low energy the separator takes only endpoint values. -/
  eq_zero_or_eq_one : ∀ x, V.U x ≤ V.U V.z + δs → x ∉ neck V r → ζ x = 0 ∨ ζ x = 1
  /-- The half level of the separator is compact. -/
  isCompact_halfLevel : IsCompact {x | ζ x = 1 / 2}
  /-- One half is a regular value of the separator. -/
  fderiv_ne_zero_of_halfLevel : ∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0

end EyringKramer

end
