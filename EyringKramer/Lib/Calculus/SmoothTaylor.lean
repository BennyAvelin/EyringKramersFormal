/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Calculus.Taylor
public import EyringKramer.Frozen.Defs.Jet

/-! # Smooth Taylor jets and their integral remainder

The coordinate polynomial defining each jet evaluates to the diagonal iterated
derivative divided by its factorial. Taylor's integral formula then gives a remainder
whose bound is uniform on every compact set of displacements.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

/-- The order-`j` jet of a smooth function at `a` evaluates at `x` to the `j`th derivative
at `a` applied to `j` copies of `x`, divided by `j!`. -/
theorem eval_jet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    eval (WithLp.ofLp x) (jet f hf a j) =
      iteratedFDeriv ℝ j f a (fun _ => x) / (j.factorial : ℝ) := by
  classical
  have hx : (∑ i, x i • EuclideanSpace.single i 1) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  have hexpand : iteratedFDeriv ℝ j f a (fun _ => x) =
      ∑ r : Fin j → Fin d, (∏ k, x (r k)) *
        iteratedFDeriv ℝ j f a (fun k => EuclideanSpace.single (r k) 1) := by
    calc
      _ = iteratedFDeriv ℝ j f a
          (fun _ => ∑ i, x i • EuclideanSpace.single i 1) := by rw [hx]
      _ = ∑ r : Fin j → Fin d, iteratedFDeriv ℝ j f a
          (fun k => x (r k) • EuclideanSpace.single (r k) 1) :=
        (iteratedFDeriv ℝ j f a).map_sum
          (fun (_ : Fin j) i => x i • EuclideanSpace.single i 1)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        simpa only [smul_eq_mul] using
          (iteratedFDeriv ℝ j f a).map_smul_univ (fun k => x (r k))
            (fun k => EuclideanSpace.single (r k) 1)
  rw [hexpand, Finset.sum_div]
  simp only [jet, map_sum, map_mul, eval_C, map_prod, eval_X]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- For a smooth Euclidean function, `taylorValue f a N` is the sum of the jets through
degree `N` at every displacement. On a compact set of displacements the difference
from `f (a + x)` equals the Taylor integral remainder and has absolute value bounded
by `C * ‖x‖ ^ (N + 1)`. -/
theorem smooth_taylor_jet_integral_remainder {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : EuclideanSpace ℝ (Fin d)) (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsCompact K) :
    (∀ x : EuclideanSpace ℝ (Fin d), taylorValue f a N x =
      ∑ j ∈ Finset.range (N + 1), eval (WithLp.ofLp x) (jet f hf a j)) ∧
    ∃ C > 0, ∀ x ∈ K,
      (f (a + x) = taylorValue f a N x + (N.factorial : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ N *
          iteratedFDeriv ℝ (N + 1) f (a + t • x) (fun _ => x)) ∧
      |f (a + x) - taylorValue f a N x| ≤ C * ‖x‖ ^ (N + 1) := by
  classical
  constructor
  · intro x
    simp only [taylorValue, eval_jet]
  · let S := (fun p : ℝ × EuclideanSpace ℝ (Fin d) => a + p.1 • p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ K)
    have hS : IsCompact S := (isCompact_Icc.prod hK).image (by fun_prop)
    have hD : Continuous (iteratedFDeriv ℝ (N + 1) f) :=
      hf.continuous_iteratedFDeriv (by simp only [Nat.cast_add, Nat.cast_one, WithTop.le_coe_top,
        ne_eq, WithTop.add_eq_top, WithTop.natCast_ne_top, WithTop.one_ne_top, or_self,
        not_false_eq_true])
    obtain ⟨B, hBpos, hB⟩ := (hS.image hD).isBounded.exists_pos_norm_le
    refine ⟨B, hBpos, ?_⟩
    intro x hx
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (N + 1) f (a + t • x) :=
      fun _ _ => hf.contDiffAt.of_le (WithTop.le_coe_top.mpr
        (WithTop.add_ne_top.mpr ⟨WithTop.natCast_ne_top _, WithTop.one_ne_top⟩))
    have hbound (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
        ‖iteratedFDeriv ℝ (N + 1) f (a + t • x)‖ ≤ B :=
      hB _ ⟨a + t • x, ⟨(t, x), ⟨Set.Ioo_subset_Icc_self ht, hx⟩, rfl⟩, rfl⟩
    refine ⟨map_add_eq_taylorValue_add_integral hdiff,
      (abs_sub_taylorValue_le_of_norm_iteratedFDeriv_le hdiff hbound).trans ?_⟩
    exact div_le_self (mul_nonneg hBpos.le (by positivity))
      (by exact_mod_cast (Nat.factorial_pos (N + 1)))

end EyringKramer

end
