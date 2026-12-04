/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Passage
public import EyringKramer.Passage.NeckScale
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# The transverse rim barrier and the path case threshold

The potential on `closure (neckJ V r) × frontier (neckY V r)` lies at least
`103r/128` above the saddle. A positive energy threshold can be chosen below both
this barrier and the separator gap `Z.δs`.
-/

public section

open Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

/-- The transverse rim lies at least `103r/128` above the saddle; the high and low
path cases can therefore be separated by a positive threshold below both gaps. -/
theorem transverse_rim_barrier_and_threshold {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ)
    (hς : IsWellAOrientation V ς) (p : ℝ → ℝ) (_hp : IsNeckProfile (neckj V r) p)
    (Z : Separator V Tm r ς p) :
    (∀ s ∈ closure (neckJ V r), ∀ y ∈ frontier (neckY V r),
      103 * (r : ℝ) / 128 ≤ V.U (saddleChart V ς (s, y)) - V.U V.z) ∧
      ∃ δ > 0, δ < min Z.δs (103 * (r : ℝ) / 128) := by
  have hr := r.property.pos
  constructor
  · have hgcont := continuous_saddleLongQuad V
    have hGcont : Continuous (fun y : (ℝ ∙ saddleAxis V)ᗮ => saddleTransQuad V y) :=
      (continuous_saddleTransQuad V).comp continuous_subtypeVal
    obtain ⟨R, hR, hbounds⟩ := r.property.potential_bounds
    intro s hs y hy
    have hg : saddleLongQuad V s ≤ (r : ℝ) / 16 :=
      closure_lt_subset_le hgcont continuous_const hs
    have hG : saddleTransQuad V y = (r : ℝ) :=
      frontier_lt_subset_eq hGcont continuous_const hy
    have hAxis : ‖saddleAxis V‖ = 1 := by
      obtain ⟨O, hO⟩ := (saddle_taylor V).1
      have hnorm := O.norm_map (EuclideanSpace.single (saddleIdx V) (1 : ℝ))
      rw [hO.2, one_smul] at hnorm
      simpa [EuclideanSpace.single, PiLp.norm_single] using hnorm
    let E := TauCeti.orthogonalLineEquiv (saddleAxis V) hAxis
    have hchart : saddleChart V ς (s, y) - V.z = E (y, s * ς) := by
      change _ = TauCeti.orthogonalLineEquiv (saddleAxis V) hAxis (y, s * ς)
      rw [saddleChart, add_assoc, add_sub_cancel_left,
        TauCeti.orthogonalLineEquiv_apply, add_comm]
    have hcoords := E.symm_apply_eq.mpr hchart
    have hscoord : saddleS V (saddleChart V ς (s, y)) = s * ς := by
      simpa only [E, TauCeti.orthogonalLineEquiv_symm_snd, saddleS] using
        congrArg Prod.snd hcoords
    have hycoord : saddleY V (saddleChart V ς (s, y)) = y := by
      simpa only [E, TauCeti.orthogonalLineEquiv_symm_fst, saddleY, saddleS] using
        congrArg (fun a => (a.1 : EuclideanSpace ℝ (Fin d))) hcoords
    have hgcoord : saddleLongQuad V (saddleS V (saddleChart V ς (s, y))) =
        saddleLongQuad V s := by
      rw [hscoord]
      rcases hς.1 with h | h <;>
        simp only [h, mul_one, mul_neg_one, saddleLongQuad, neg_sq]
    have hbox : saddleChart V ς (s, y) ∈ neckBox V R := by
      change saddleLongQuad V (saddleS V (saddleChart V ς (s, y))) < 5 * R ∧
        saddleTransQuad V (saddleY V (saddleChart V ς (s, y))) < 2 * R
      rw [hgcoord, hycoord, hG]
      constructor <;> linarith only [hg, hr, hR]
    have hU := (hbounds _ hbox).1
    rw [hgcoord, hycoord, hG] at hU
    linarith only [hU, hg]
  · exact exists_between (lt_min Z.δs_pos (by positivity))

end EyringKramer

end
