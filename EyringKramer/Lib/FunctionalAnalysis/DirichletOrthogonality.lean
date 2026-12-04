/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Bilinear energy minimizers

A minimizer of a positive semidefinite bilinear energy on an affine subspace is orthogonal
to every direction of that subspace. The energy excess over the minimizer is the energy of
the difference and equals the square of the residual supremum on the energy unit ball.
-/

public section

namespace EyringKramer

/-- A minimizer `h` of a positive semidefinite bilinear energy on `p + S` satisfies
`a h v = 0` for every direction `v ∈ S`. -/
theorem bilin_minimizer_stationary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : LinearMap.BilinForm ℝ E) (ha : a.IsPosSemidef) (S : Submodule ℝ E)
    (p h : E) (hh : h - p ∈ S)
    (hmin : ∀ w : E, w - p ∈ S → a h h ≤ a w w) : ∀ v ∈ S, a h v = 0 := by
  intro v hv
  have hquad : ∀ t : ℝ, 0 ≤ a v v * (t * t) + (2 * a h v) * t + 0 := by
    intro t
    have hmem : h + t • v - p ∈ S := by
      rw [add_sub_right_comm]
      exact S.add_mem hh (S.smul_mem t hv)
    have henergy := hmin (h + t • v) hmem
    simp only [a.add_left, a.add_right, a.smul_left, a.smul_right,
      ha.isSymm.eq v h] at henergy
    nlinarith only [henergy]
  have hd := discrim_le_zero hquad
  simp only [discrim, mul_zero, sub_zero, sq_nonpos_iff] at hd
  exact (mul_eq_zero.mp hd).resolve_left two_ne_zero

/-- For `u` in the same affine subspace as a minimizer `h`, the excess of the positive
semidefinite bilinear energy equals `a (u - h) (u - h)`. -/
theorem bilin_energy_excess {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : LinearMap.BilinForm ℝ E) (ha : a.IsPosSemidef) (S : Submodule ℝ E)
    (p h : E) (hh : h - p ∈ S) (hmin : ∀ w : E, w - p ∈ S → a h h ≤ a w w)
    (u : E) (hu : u - p ∈ S) : a u u - a h h = a (u - h) (u - h) := by
  have hmem : u - h ∈ S := by
    simpa only [sub_sub_sub_cancel_right] using S.sub_mem hu hh
  have horth : a h (u - h) = 0 := bilin_minimizer_stationary a ha S p h hh hmin _ hmem
  have horth' : a (u - h) h = 0 := (ha.isSymm.eq (u - h) h).trans horth
  calc
    a u u - a h h = a ((u - h) + h) ((u - h) + h) - a h h := by rw [sub_add_cancel]
    _ = a (u - h) (u - h) := by
      simp only [a.add_left, a.add_right, horth, horth', add_zero, zero_add, add_sub_cancel_right]

/-- For `u` and a minimizer `h` in the same affine subspace, the supremum of `|a u v|`
over directions `v` of energy at most one is the square root of the difference energy.
If that energy is positive, the normalized difference attains the supremum. If it is
zero, the residual vanishes in every direction. -/
theorem bilin_residual_dual_norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : LinearMap.BilinForm ℝ E) (ha : a.IsPosSemidef) (S : Submodule ℝ E)
    (p h : E) (hh : h - p ∈ S) (hmin : ∀ w : E, w - p ∈ S → a h h ≤ a w w)
    (u : E) (hu : u - p ∈ S) :
    (sSup ((fun v : E => |a u v|) '' {v : E | v ∈ S ∧ a v v ≤ 1})) ^ 2 =
      a (u - h) (u - h) ∧
    (0 < a (u - h) (u - h) → ∃ v : E, v = (Real.sqrt (a (u - h) (u - h)))⁻¹ • (u - h) ∧
      v ∈ S ∧ a v v = 1 ∧ |a u v| = Real.sqrt (a (u - h) (u - h))) ∧
    (a (u - h) (u - h) = 0 → ∀ v ∈ S, a u v = 0) := by
  let r := u - h
  let t := Real.sqrt (a r r)
  let values := (fun v : E => |a u v|) '' {v : E | v ∈ S ∧ a v v ≤ 1}
  have hr : r ∈ S := by
    simpa only [r, sub_sub_sub_cancel_right] using S.sub_mem hu hh
  have henergy : 0 ≤ a r r := ha.isNonneg.nonneg r
  have horth := bilin_minimizer_stationary a ha S p h hh hmin
  have hres (v : E) (hv : v ∈ S) : a u v = a r v := by
    change a u v = a (u - h) v
    rw [a.sub_left, horth v hv, sub_zero]
  have hcs (v : E) (hv : v ∈ S) : a u v ^ 2 ≤ a r r * a v v := by
    rw [hres v hv]
    -- The first two universes belong to the integral inequality.
    simpa only [sq_abs] using integral_and_form_cauchy_schwarz.{0, 0, _}.2 a ha r v
  have hzero (hz : a r r = 0) : ∀ v ∈ S, a u v = 0 := by
    intro v hv
    have hsq := hcs v hv
    rw [hz, zero_mul] at hsq
    exact (sq_nonpos_iff (a u v)).mp hsq
  have hattain (hpos : 0 < a r r) :
      ∃ v : E, v = t⁻¹ • r ∧ v ∈ S ∧ a v v = 1 ∧ |a u v| = t := by
    have ht : 0 < t := Real.sqrt_pos.2 hpos
    have hcancel : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
    have hscaled : t⁻¹ * a r r = t := by
      have htsq : t * t = a r r := Real.mul_self_sqrt henergy
      rw [← htsq, ← mul_assoc, hcancel, one_mul]
    have hv : t⁻¹ • r ∈ S := S.smul_mem _ hr
    refine ⟨t⁻¹ • r, rfl, hv, ?_, ?_⟩
    · rw [a.smul_left, a.smul_right, hscaled, hcancel]
    · rw [hres _ hv, a.smul_right, hscaled, abs_of_nonneg ht.le]
  have hupper : ∀ x ∈ values, x ≤ t := by
    rintro _ ⟨v, ⟨hv, hvenergy⟩, rfl⟩
    apply Real.abs_le_sqrt
    calc
      a u v ^ 2 ≤ a r r * a v v := hcs v hv
      _ ≤ a r r * 1 := mul_le_mul_of_nonneg_left hvenergy henergy
      _ = a r r := mul_one _
  have htop : t ∈ values := by
    rcases henergy.lt_or_eq with hpos | hz
    · obtain ⟨v, _, hv, hvenergy, hvalue⟩ := hattain hpos
      exact ⟨v, ⟨hv, hvenergy.le⟩, hvalue⟩
    · refine ⟨0, ⟨S.zero_mem, ?_⟩, ?_⟩
      · rw [a.zero_right]
        exact zero_le_one
      · change |a u 0| = Real.sqrt (a r r)
        rw [a.zero_right, ← hz, Real.sqrt_zero, abs_zero]
  have hsup : sSup values = t :=
    le_antisymm (csSup_le ⟨t, htop⟩ hupper) (le_csSup ⟨t, hupper⟩ htop)
  change (sSup values) ^ 2 = a r r ∧ _ ∧ _
  refine ⟨?_, hattain, hzero⟩
  rw [hsup]
  exact Real.sq_sqrt henergy

/-- For `u` in the same affine subspace as a minimizer `h`, the energy excess equals both
the energy of `u - h` and the squared supremum of `|a u v|` over directions `v` of
energy at most one. -/
theorem bilin_energy_excess_eq_dual_norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : LinearMap.BilinForm ℝ E) (ha : a.IsPosSemidef) (S : Submodule ℝ E)
    (p h : E) (hh : h - p ∈ S) (hmin : ∀ w : E, w - p ∈ S → a h h ≤ a w w)
    (u : E) (hu : u - p ∈ S) :
    a u u - a h h = a (u - h) (u - h) ∧
    a (u - h) (u - h) =
      (sSup ((fun v : E => |a u v|) '' {v : E | v ∈ S ∧ a v v ≤ 1})) ^ 2 := by
  exact ⟨bilin_energy_excess a ha S p h hh hmin u hu,
    (bilin_residual_dual_norm a ha S p h hh hmin u hu).1.symm⟩

end EyringKramer

end
