/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsPiecewiseC1

/-! # Three smooth pieces of a communication path
-/

public noncomputable section

open Set

namespace EyringKramer

/-- Glue three smooth curves, keeping their common range constraint and recording
the three closed smooth pieces of the partition in `IsPiecewiseC1`. -/
theorem exists_piecewiseC1_path_three {d : ℕ}
    (a b c : ℝ → EuclideanSpace ℝ (Fin d))
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
    (hab : a 1 = b 0) (hbc : b 1 = c 0)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSa : MapsTo a (Icc 0 1) S) (hSb : MapsTo b (Icc 0 1) S)
    (hSc : MapsTo c (Icc 0 1) S) :
    ∃ γ : Path (a 0) (c 1), IsPiecewiseC1 (fun t => γ.extend t) ∧ ∀ t, γ t ∈ S := by
  let α : Path (a 0) (b 0) := Path.ofLine ha.continuous.continuousOn rfl hab
  let β : Path (b 0) (c 0) := Path.ofLine hb.continuous.continuousOn rfl hbc
  let κ : Path (c 0) (c 1) := Path.ofLine hc.continuous.continuousOn rfl rfl
  let γ := (α.trans β).trans κ
  have hfirst : EqOn (fun t => γ.extend t) (fun t => a (4 * t)) (Icc 0 (1 / 4)) := by
    intro t ht
    change ((α.trans β).trans κ).extend t = a (4 * t)
    rw [Path.extend_trans_of_le_half _ _ (by linarith only [ht.2]),
      Path.extend_trans_of_le_half _ _ (by linarith only [ht.2]),
      Path.extend_apply _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩]
    change a (2 * (2 * t)) = a (4 * t)
    congr 1
    ring
  have hsecond : EqOn (fun t => γ.extend t) (fun t => b (4 * t - 1))
      (Icc (1 / 4) (1 / 2)) := by
    intro t ht
    change ((α.trans β).trans κ).extend t = b (4 * t - 1)
    rw [Path.extend_trans_of_le_half _ _ ht.2,
      Path.extend_trans_of_half_le _ _ (by linarith only [ht.1]),
      Path.extend_apply _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩]
    change b (2 * (2 * t) - 1) = b (4 * t - 1)
    congr 1
    ring
  have hthird : EqOn (fun t => γ.extend t) (fun t => c (2 * t - 1))
      (Icc (1 / 2) 1) := by
    intro t ht
    change ((α.trans β).trans κ).extend t = c (2 * t - 1)
    rw [Path.extend_trans_of_half_le _ _ ht.1,
      Path.extend_apply _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩]
    rfl
  refine ⟨γ, ⟨3, ![0, 1 / 4, 1 / 2, 1], by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
  · norm_num [StrictMono, Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · exact (ha.comp (contDiff_const.mul contDiff_id)).contDiffOn.congr hfirst
    · exact (hb.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffOn.congr
        hsecond
    · exact (hc.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffOn.congr
        hthird
  · have hα : range α ⊆ S := by
      rintro x ⟨t, rfl⟩
      exact hSa t.property
    have hβ : range β ⊆ S := by
      rintro x ⟨t, rfl⟩
      exact hSb t.property
    have hκ : range κ ⊆ S := by
      rintro x ⟨t, rfl⟩
      exact hSc t.property
    have hγ : range γ ⊆ S := by
      rw [show γ = (α.trans β).trans κ from rfl, Path.trans_range, Path.trans_range]
      exact union_subset (union_subset hα hβ) hκ
    exact fun t => hγ (mem_range_self t)

end EyringKramer

end
