/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
import TauCeti.Analysis.Calculus.Taylor.Integral

/-! # Finite Taylor formulas

`taylorValue` sums the diagonal derivatives through a prescribed order.
`secondOrderRemainder` defines the rescaled quadratic Taylor remainder by an integral.
The integral Taylor formula along a segment gives a bound in terms of the next derivative.
-/

@[expose] public noncomputable section

namespace EyringKramer

/-- The value of the degree-`N` Taylor polynomial for `f` at displacement `x` from `a`. -/
def taylorValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a : E) (N : ℕ) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    iteratedFDeriv ℝ j f a (fun _ => x) / (j.factorial : ℝ)

/-- The integral of the change in the second derivative along `a + (u * t) • ξ`,
evaluated twice on `ξ` and weighted by `1 - u` for `0 ≤ u ≤ 1`. It gives the
degree-two Taylor remainder divided by `t ^ 2` for sufficiently smooth `f` when
`t ≠ 0`, and is zero at `t = 0`. -/
def secondOrderRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a : E) (t : ℝ) (ξ : E) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) *
    (iteratedFDeriv ℝ 2 f (a + (u * t) • ξ) (fun _ => ξ) -
      iteratedFDeriv ℝ 2 f a (fun _ => ξ))

/-- On `ℝ`, `taylorValue f a N h` is the sum of scalar iterated derivatives at `a`
times the corresponding powers of `h`, divided termwise by factorials. -/
theorem taylorValue_real_eq (f : ℝ → ℝ) (N : ℕ) (a h : ℝ) :
    taylorValue f a N h =
      ∑ k ∈ Finset.range (N + 1), iteratedDeriv k f a * h ^ k / (k.factorial : ℝ) := by
  unfold taylorValue
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Taylor's integral remainder formula along the segment from `a` to `a + x`
for a function that is `C^{N+1}` at each point of the segment. -/
theorem map_add_eq_taylorValue_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {a x : E} {N : ℕ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (N + 1) f (a + t • x)) :
    f (a + x) = taylorValue f a N x + (N.factorial : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ N *
        iteratedFDeriv ℝ (N + 1) f (a + t • x) (fun _ => x) := by
  unfold taylorValue
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    map_add_eq_sum_add_integral_iteratedFDeriv hf

/-- For `f` of class `C^{N+1}` along the closed segment from `a` to `a + x`, a bound `M`
for the norm of the next derivative on its interior gives a Taylor remainder
bound of `M * ‖x‖ ^ (N + 1) / (N + 1)!`. -/
theorem abs_sub_taylorValue_le_of_norm_iteratedFDeriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {a x : E} {N : ℕ} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (N + 1) f (a + t • x))
    (hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ (N + 1) f (a + t • x)‖ ≤ M) :
    |f (a + x) - taylorValue f a N x| ≤ M * ‖x‖ ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  unfold taylorValue
  simpa only [Real.norm_eq_abs, div_eq_inv_mul, smul_eq_mul] using
    TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le hf hM

end EyringKramer

end
