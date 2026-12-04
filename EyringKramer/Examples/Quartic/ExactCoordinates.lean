/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Competitors
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Examples.Quartic.Admissibility
import EyringKramer.Capacity.Normalization
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Exact quartic separation in the canonical saddle coordinates

The canonical saddle chart separates the quartic potential into longitudinal and
transverse terms: `well` and `saddleTransQuad`.
-/

public noncomputable section

open Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The unit unstable axis is horizontal and its eigenvalue is minus one. -/
theorem exact_saddle_data (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    saddleLam V = 1 ∧ saddleAxis V 1 = 0 ∧ saddleAxis V 0 ^ 2 = 1 := by
  obtain ⟨_, _, _, _, hH, _⟩ := small_terminals.2 V hU hA
  obtain ⟨hL, he, heig, _⟩ := saddleAxis_spec V
  rw [hH] at heig
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h0 h1
  norm_num at h0 h1
  have he1 : saddleAxis V 1 = 0 := by
    have hprod : (1 + saddleLam V) * saddleAxis V 1 = 0 := by linarith only [h1]
    exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
  have hsq : saddleAxis V 0 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (saddleAxis V)
    rw [he, Fin.sum_univ_two, he1] at h
    simpa only [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero] using h.symm
  have he0 : saddleAxis V 0 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact zero_ne_one hsq
  have hprod : (saddleLam V - 1) * saddleAxis V 0 = 0 := by linarith only [h0]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right he0), he1, hsq⟩

/-- Every transverse vector is vertical. -/
theorem exact_transverse_zero (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (y : (ℝ ∙ saddleAxis V)ᗮ) :
    (y : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
  obtain ⟨_, he1, hsq⟩ := exact_saddle_data V hU hA
  have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', conj_trivial,
    he1, zero_mul, add_zero] at horth
  have he0 : saddleAxis V 0 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact zero_ne_one hsq
  exact (mul_eq_zero.mp horth).resolve_left he0

/-- The transverse quadratic form is exactly the vertical quadratic potential. -/
theorem exact_transverse_quad (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (y : (ℝ ∙ saddleAxis V)ᗮ) :
    saddleTransQuad V y = (y : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 / 2 := by
  obtain ⟨_, _, _, _, hH, _⟩ := small_terminals.2 V hU hA
  rw [saddleTransQuad, hH, dotProduct, Fin.sum_univ_two]
  simp only [mulVec_diagonal, cons_val_zero,
    cons_val_one, cons_val_fin_one, exact_transverse_zero V hU hA y, mul_zero,
    zero_add]
  ring

/-- With the exact longitudinal phase, the quartic potential has no local remainder. -/
theorem exact_chart_potential (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    V.U (saddleChart V ς q) = well q.1 + saddleTransQuad V q.2 := by
  obtain ⟨_, hz, _⟩ := small_terminals.2 V hU hA
  obtain ⟨_, he1, hsq⟩ := exact_saddle_data V hU hA
  rw [hU, quarticPotential, exact_transverse_quad V hU hA]
  have hsign : ς ^ 2 = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hx0 : saddleChart V ς q 0 = q.1 * ς * saddleAxis V 0 := by
    simp only [saddleChart, hz, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, exact_transverse_zero V hU hA q.2, zero_add, add_zero]
  have hx1 : saddleChart V ς q 1 = (q.2 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp only [saddleChart, hz, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, he1, mul_zero, zero_add]
  rw [hx0, hx1, mul_pow, mul_pow, hsign, hsq, mul_one, mul_one, well]

/-- Recover the longitudinal and transverse coordinates and orthogonal projection
of the oriented saddle chart. -/
theorem saddleChart_coordinates {d : ℕ} (V : EKPotential d) (ς : ℝ)
    (hς : ς = 1 ∨ ς = -1) (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    saddleS V (saddleChart V ς q) = q.1 * ς ∧
      ς * saddleS V (saddleChart V ς q) = q.1 ∧
      saddleLongQuad V (saddleS V (saddleChart V ς q)) = saddleLongQuad V q.1 ∧
      saddleY V (saddleChart V ς q) = (q.2 : EuclideanSpace ℝ (Fin d)) ∧
      (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (saddleChart V ς q - V.z) = q.2 := by
  have he := (saddleAxis_spec V).2.1
  have hsub : saddleChart V ς q - V.z =
      (q.1 * ς) • saddleAxis V + (q.2 : EuclideanSpace ℝ (Fin d)) := by
    rw [saddleChart, add_assoc, add_sub_cancel_left]
  have hs : saddleS V (saddleChart V ς q) = q.1 * ς := by
    rw [saddleS, hsub, add_comm]
    exact TauCeti.inner_add_smul _ he q.2 (q.1 * ς)
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    rcases hς with rfl | rfl <;> ring
  · rw [hs, saddleLongQuad, saddleLongQuad]
    rcases hς with rfl | rfl <;> ring
  · rw [saddleY, hs, hsub, add_sub_cancel_left]
  · rw [hsub, map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
      zero_add]

/-- In the quadratic coordinates the complete Taylor remainder is the quartic monomial. -/
theorem exact_chart_remainder (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    saddleRemainder V (saddleChart V ς q) = q.1 ^ 4 / 4 := by
  obtain ⟨hs, _, _, hy, _⟩ := saddleChart_coordinates V ς hς q
  have hsign : ς ^ 2 = 1 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨_, _, _, _, _, _, _, hval, _⟩ := small_terminals.2 V hU hA
  rw [saddleRemainder, exact_chart_potential V hU hA ς hς, hval, hs, hy,
    saddleLongQuad, (exact_saddle_data V hU hA).1, mul_pow, hsign, mul_one, well]
  ring

/-- For the quartic potential, `saddleI` and `saddleZ` equal `sqrt(2π ε)`,
and `saddleK` equals `ε exp(-1/(4ε))`. -/
theorem exact_saddle_normalizations (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    saddleI V ε = Real.sqrt (2 * Real.pi * ε) ∧
      saddleZ V ε = Real.sqrt (2 * Real.pi * ε) ∧
      saddleK V ε = (ε : ℝ) * Real.exp (-1 / (4 * ε)) := by
  obtain ⟨_, _, _, _, hH, _, _, hval, _⟩ := small_terminals.2 V hU hA
  have hL := (exact_saddle_data V hU hA).1
  have hI : saddleI V ε = Real.sqrt (2 * Real.pi * ε) := by
    rw [saddleI, hL]
    have hphase (s : ℝ) : -(1 / 2 * s ^ 2) / (ε : ℝ) =
        -(1 / (2 * (ε : ℝ))) * s ^ 2 := by ring
    simp only [hphase]
    rw [integral_gaussian]
    congr 1
    field_simp
  have hK : saddleK V ε = (ε : ℝ) * Real.exp (-1 / (4 * ε)) := by
    rw [saddle_capacity_normalization Tm ε, hL, hH, hval]
    norm_num [det_diagonal, Fin.prod_univ_two]
    field_simp
    simp
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ε.property.1)
  have hfactor : 0 < (ε : ℝ) * Real.exp (-1 / (4 * ε)) :=
    mul_pos ε.property.1 (Real.exp_pos _)
  have hZ : saddleZ V ε = Real.sqrt (2 * Real.pi * ε) := by
    have hdef : saddleK V ε =
        (ε : ℝ) * Real.exp (-1 / (4 * ε)) * saddleZ V ε /
          Real.sqrt (2 * Real.pi * ε) := by
      rw [saddleK, hval, hI]
      rw [show -(1 / 4 : ℝ) / (ε : ℝ) = -1 / (4 * ε) by ring]
    rw [hK] at hdef
    have hmul := (eq_div_iff hroot.ne').mp hdef
    exact (mul_left_cancel₀ hfactor.ne' hmul).symm
  exact ⟨hI, hZ, hK⟩

end EyringKramer.Quartic

end
