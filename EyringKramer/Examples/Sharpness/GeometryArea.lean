/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Projection
public import EyringKramer.Passage.NeckScale
import EyringKramer.Geometry.FiberIntersection
import EyringKramer.Setting.ModelIntegrals

/-! # A compact surface piece covering a compact family of tube fibers

For any separating surface and compact subset of the transverse neck, a compact piece
of the surface inside the open tube projects onto a set that contains the chosen subset.
This provides the family of fibers needed for a lower bound on weighted area.
-/

public noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- The coordinate map `frameTransverseCoords O` is a left inverse of `frameTransverse O`. -/
theorem frame_transverse_coords_apply {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    frameTransverseCoords O (frameTransverse O y) = y := by
  ext j
  change (O.symm (O (transverseInsert y))) (transverseIdx j) = y j
  rw [O.symm_apply_apply]
  have hidx : Function.Injective (transverseIdx : Fin (d - 1) → Fin d) :=
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  have hbasis := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).comp _ hidx
  simpa only [Function.comp_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    transverseInsert] using hbasis.inner_right_fintype (fun i => y i) j

/-- Restricting the transverse family to a compact subset of the open neck gives a
compact surface piece, contained in the open tube, that still meets every chosen fiber. -/
theorem compact_tube_projection_piece {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hO : IsSaddleFrame V O ς)
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)))
    (hπ : IsTubeProjection T O π)
    (D : Set (EuclideanSpace ℝ (Fin (d - 1)))) (hD : IsCompact D)
    (hDY : D ⊆ frameNeckY V O r)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S ∈ separatingSurfaces Tm.A Tm.B) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ S ∩ openTube T ∧
      D ⊆ π '' K := by
  have hrange := (saddle_model_integrals V O ς hO).2.1
  let f : EuclideanSpace ℝ (Fin (d - 1)) → (ℝ ∙ saddleAxis V)ᗮ :=
    fun y => ⟨frameTransverse O y, by
      change frameTransverse O y ∈ ((ℝ ∙ saddleAxis V)ᗮ : Set _)
      rw [← hrange]
      exact mem_range_self y⟩
  have hf : Continuous f :=
    (saddle_model_integrals V O ς hO).1.continuous.subtype_mk _
  have hY : f '' D ⊆ neckY V r := by
    rintro _ ⟨y, hy, rfl⟩
    exact hDY hy
  let P := Icc T.tMinus T.tPlus ×ˢ (f '' D)
  have hP : IsCompact P := isCompact_Icc.prod (hD.image hf)
  obtain ⟨W, _, hbox, hΨ, _, _⟩ := T.exists_open_diffeo
  have hPW : P ⊆ W := fun q hq => hbox ⟨hq.1, subset_closure (hY hq.2)⟩
  let K := S ∩ T.Ψ '' P
  have hK : IsCompact K := (hP.image_of_continuousOn (hΨ.continuousOn.mono hPW)
    ).inter_left hS.1.1
  have hKopen : K ⊆ S ∩ openTube T := by
    rintro x ⟨hxS, q, hq, rfl⟩
    have hqY := hY hq.2
    have hleft : q.1 ≠ T.tMinus := by
      intro heq
      have hA := interior_subset (T.left_end_mem q.2 (subset_closure hqY))
      apply Set.disjoint_left.mp hS.2.1 hxS
      exact Or.inl (by simpa only [← heq] using hA)
    have hright : q.1 ≠ T.tPlus := by
      intro heq
      have hB := interior_subset (T.right_end_mem q.2 (subset_closure hqY))
      apply Set.disjoint_left.mp hS.2.1 hxS
      exact Or.inr (by simpa only [← heq] using hB)
    exact ⟨hxS, q, ⟨⟨lt_of_le_of_ne hq.1.1 hleft.symm,
      lt_of_le_of_ne hq.1.2 hright⟩, hqY⟩, rfl⟩
  refine ⟨K, hK, hKopen, fun y hy => ?_⟩
  obtain ⟨t, ht, hSt⟩ :=
    (separating_surface_meets_tube_fiber Tm r ς hς T S hS (f y) (hDY hy)).1
  refine ⟨T.Ψ (t, f y), ⟨hSt, (t, f y), ⟨⟨ht.1.le, ht.2.le⟩, y, hy, rfl⟩, rfl⟩, ?_⟩
  exact (hπ (t, f y) ⟨ht, hDY hy⟩).trans (frame_transverse_coords_apply O y)

end EyringKramer.Sharpness

end
