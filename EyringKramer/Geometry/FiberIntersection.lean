/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.SeparatingSurfaces
public import EyringKramer.Geometry.Projection
public import EyringKramer.Passage.NeckScale

/-!
# Intersection of a separating surface with a tube fiber

Every transverse fiber of an access tube meets every surface separating the terminals.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer

/-- Every transverse tube fiber meets the separating surface in the open tube,
so its projection fiber on that surface has multiplicity at least one. -/
theorem separating_surface_meets_tube_fiber {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (_hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) :
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), S ∈ separatingSurfaces Tm.A Tm.B →
      ∀ y ∈ neckY V r, (∃ t ∈ Ioo T.tMinus T.tPlus, T.Ψ (t, y) ∈ S) ∧
        ∀ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
            IsTubeProjection T O π →
              1 ≤ ({x ∈ S ∩ openTube T | π x = frameTransverseCoords O y}).encard := by
  intro S hS y hy
  obtain ⟨_, hdisjoint, hmeets⟩ := hS
  have hyClosure : y ∈ closure (neckY V r) := subset_closure hy
  have hL : 0 ≤ neckL V r := Real.sqrt_nonneg _
  have hEnds : T.tMinus ≤ T.tPlus :=
    (T.tMinus_lt.le.trans (neg_nonpos.mpr hL)).trans (hL.trans T.lt_tPlus.le)
  let t := AffineMap.lineMap (k := ℝ) T.tMinus T.tPlus
  let γ := fun u : ℝ => T.Ψ (t u, y)
  have ht : MapsTo t (Icc 0 1) (Icc T.tMinus T.tPlus) :=
    (convex_Icc T.tMinus T.tPlus).mapsTo_lineMap (left_mem_Icc.mpr hEnds)
      (right_mem_Icc.mpr hEnds)
  obtain ⟨W, _, hbox, hΨ, _, _⟩ := T.exists_open_diffeo
  have hline : ContDiff ℝ 1 (fun u : ℝ => (t u, y)) :=
    (AffineMap.contDiff_lineMap T.tMinus T.tPlus).prodMk contDiff_const
  have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) :=
    (hΨ.of_le (WithTop.coe_le_coe.mpr le_top)).comp hline.contDiffOn
      (fun u hu => hbox ⟨ht hu, hyClosure⟩)
  have hγPiecewise : IsPiecewiseC1 γ := IsPiecewiseC1.of_contDiffOn hγ
  have hleft : T.Ψ (T.tMinus, y) ∈ Tm.A := interior_subset (T.left_end_mem y hyClosure)
  have hright : T.Ψ (T.tPlus, y) ∈ Tm.B := interior_subset (T.right_end_mem y hyClosure)
  have hγ0 : γ 0 ∈ Tm.A := by
    simpa only [γ, t, AffineMap.lineMap_apply_zero] using hleft
  have hγ1 : γ 1 ∈ Tm.B := by
    simpa only [γ, t, AffineMap.lineMap_apply_one] using hright
  obtain ⟨u, hu, huS⟩ := hmeets γ hγPiecewise hγ0 hγ1
  change T.Ψ (t u, y) ∈ S at huS
  have htMem : t u ∈ Ioo T.tMinus T.tPlus := by
    obtain ⟨hlo, hhi⟩ := ht hu
    refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
    · intro heq
      exact disjoint_left.mp hdisjoint huS (Or.inl (heq.symm ▸ hleft))
    · intro heq
      exact disjoint_left.mp hdisjoint huS (Or.inr (heq ▸ hright))
  refine ⟨⟨t u, htMem, huS⟩, ?_⟩
  intro O π hπ
  have hq : (t u, y) ∈ openTubeParameters T := ⟨htMem, hy⟩
  exact one_le_encard_iff_nonempty.mpr
    ⟨T.Ψ (t u, y), ⟨huS, mem_image_of_mem T.Ψ hq⟩, hπ _ hq⟩

end EyringKramer

end
