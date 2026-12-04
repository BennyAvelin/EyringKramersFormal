/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Passage
public import EyringKramer.Passage.NeckScale
import EyringKramer.Passage.NeckScaleChoice
import EyringKramer.Passage.DescendingFieldConstruction
import EyringKramer.Passage.SaddleBasin
import EyringKramer.Passage.Wells
import EyringKramer.Passage.AccessTube
import EyringKramer.Passage.SeparatorGlue
import EyringKramer.Passage.SeparatorRegular
import EyringKramer.Frozen.Thm.SaddleAxisSpec

/-! # Access tubes, separators, and the two wells at a saddle -/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer

/-- Every sufficiently small positive scale is a neck scale whose closed neck misses
the terminals. One well orientation gives an access tube and a separator for every
neck profile. The strict saddle sublevel is the disjoint union of the two wells, and
the saddle height is the infimum of the maximum potential over paths between the minima. -/
theorem exists_saddle_passage {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, IsNeckScale V r ∧
      Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B) ∧
      (∃ ς, IsWellAOrientation V ς ∧ Nonempty (AccessTube V Tm r ς) ∧
        ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p → Nonempty (Separator V Tm r ς p)) ∧
      {x | V.U x < V.U V.z} = wellA V ∪ wellB V ∧ Disjoint (wellA V) (wellB V) ∧
      V.U V.z = ⨅ γ : Path V.mA V.mB, ⨆ t, V.U (γ t) := by
  obtain ⟨r₁, hr₁, hscale⟩ := exists_isNeckScale V
  obtain ⟨r₂, hr₂, hdisjoint⟩ := exists_closure_neck_disjoint_terminals Tm
  obtain ⟨r₃, hr₃, hfield⟩ := exists_isDescendingField V
  obtain ⟨r₄, hr₄, htube⟩ := exists_accessTube_eq_accessTubeMap Tm
  refine ⟨min (min r₁ r₂) (min r₃ r₄),
    lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄), ?_⟩
  intro r hr
  have hr₁' : r ∈ Ioc 0 r₁ :=
    ⟨hr.1, hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hr₂' : r ∈ Ioc 0 r₂ :=
    ⟨hr.1, hr.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hr₃' : r ∈ Ioc 0 r₃ :=
    ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hr₄' : r ∈ Ioc 0 r₄ :=
    ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hnr := hscale r hr₁'
  have hNAB := hdisjoint r hr₂'
  obtain ⟨X, hX⟩ := hfield r hr₃'
  obtain ⟨h₀, hh₀, horient⟩ := hX.exists_isFlowOrientation hnr
  obtain ⟨_, ς, hς, _⟩ := horient h₀ ⟨hh₀, le_rfl⟩
  obtain ⟨_, _, hwellA, _, hcover, hsep⟩ := hX.wells_eq_flowBasins
  have hwell : IsWellAOrientation V ς := by
    obtain ⟨hsign, t₀, ht₀, hbasins⟩ := hς
    obtain ⟨r', hrr', hbounds⟩ := hnr.potential_bounds
    have hr' : 0 < r' := hnr.pos.trans hrr'
    have hcont : Continuous (fun t : ℝ => saddleLongQuad V (-(t * ς))) := by
      unfold saddleLongQuad
      fun_prop
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, saddleLongQuad V (-(t * ς)) < 5 * r' :=
      (isOpen_lt hcont continuous_const).mem_nhds (by
        change saddleLongQuad V (-(0 * ς)) < 5 * r'
        simpa only [zero_mul, neg_zero, saddleLongQuad, zero_pow (by decide : 2 ≠ 0),
          mul_zero] using mul_pos (by norm_num : (0 : ℝ) < 5) hr')
    obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hnear
    refine ⟨hsign, min t₀ δ, lt_min ht₀ hδ, fun t ht => ?_⟩
    rw [hwellA]
    refine ⟨?_, (hbasins t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).1⟩
    let s := -(t * ς)
    have hee : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (saddleAxis_spec V).2.1, one_pow]
    have hS : saddleS V (V.z + s • saddleAxis V) = s := by
      rw [saddleS, add_sub_cancel_left, inner_smul_right, hee, mul_one]
    have hY : saddleY V (V.z + s • saddleAxis V) = 0 := by
      rw [saddleY, hS, add_sub_cancel_left, sub_self]
    have hG : saddleTransQuad V (saddleY V (V.z + s • saddleAxis V)) = 0 := by
      rw [hY, saddleTransQuad, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero,
        mul_zero]
    have hlong : saddleLongQuad V s < 5 * r' := hδbound (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_right _ _))
    have hbox : V.z + s • saddleAxis V ∈ neckBox V r' := by
      change saddleLongQuad V (saddleS V _) < 5 * r' ∧
        saddleTransQuad V (saddleY V _) < 2 * r'
      rw [hS, hG]
      exact ⟨hlong, mul_pos (by norm_num) hr'⟩
    have hU := (hbounds _ hbox).2
    rw [hS, hG, mul_zero, zero_sub] at hU
    have hςne : ς ≠ 0 := by
      rcases hsign with h | h <;> norm_num [h]
    have hs : s ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hςne)
    have hg : 0 < saddleLongQuad V s :=
      mul_pos (div_pos (saddleAxis_spec V).1 (by norm_num)) (sq_pos_of_ne_zero hs)
    have hlt : V.U (V.z + s • saddleAxis V) < V.U V.z := by
      linarith only [hU, hg]
    change V.U (V.z - (t * ς) • saddleAxis V) < V.U V.z
    simpa only [s, neg_smul, ← sub_eq_add_neg] using hlt
  obtain ⟨T, _, _⟩ := htube r hr₄' hnr X hX ς hς
  refine ⟨hnr, hNAB, ⟨ς, hwell, ⟨T⟩, ?_⟩, hcover, hsep,
    (saddle_communication_height V).2⟩
  intro p hp
  obtain ⟨_, ⟨Z⟩⟩ := exists_gluedSeparator Tm hnr hNAB hX hς hp
  obtain ⟨k, ψ, _, hregular⟩ := Z.exists_separator hnr hς.1 hp
  obtain ⟨_, _, S, _⟩ := hregular 1 zero_lt_one
  exact ⟨S⟩

end EyringKramer

end
