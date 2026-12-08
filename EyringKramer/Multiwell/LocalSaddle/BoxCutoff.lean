/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth product cutoff inside a saddle box -/

public noncomputable section

open Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

private theorem transverse_quadratic_dim_one {U : MorsePotential 1} {L : CommonHeight U}
    (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin 1)) :
    (saddleQuadratics z x).2 = 0 := by
  classical
  let H := hessianMatrix U.U U.smooth z.val
  have hchar : H.charpoly = Polynomial.X - Polynomial.C (H 0 0) := by
    simp [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
  have hneg : H 0 0 < 0 := by
    have hi := L.index_one z.val z.property.1 z.property.2
    change (H.charpoly.roots.filter (fun r => r < 0)).card = 1 at hi
    rw [hchar, Polynomial.roots_X_sub_C] at hi
    by_contra hn
    rw [Multiset.filter_singleton, ite_eq_right hn] at hi
    norm_num at hi
  have hscalar : H = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (H 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.algebraMap_eq_diagonal]
  have hproj : z.proj = 1 := by
    change cfc (fun t : ℝ => if t < 0 then (1 : ℝ) else 0) H = 1
    rw [hscalar, cfc_algebraMap]
    simp only [hneg, ite_true, map_one]
  have haxis : z.axis = WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) := by
    have hcol : (1 : Matrix (Fin 1) (Fin 1) ℝ).col 0 = fun _ => 1 := by
      funext i
      fin_cases i
      rfl
    unfold HeightSaddle.axis
    simp [hproj, hcol]
  have hy : x - z.val - ⟪x - z.val, z.axis⟫ • z.axis = 0 := by
    rw [haxis]
    ext i
    fin_cases i
    simp [PiLp.inner_apply, RCLike.inner_apply]
  simp only [saddleQuadratics, hy, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, zero_div]

/-- A fixed smooth product cutoff with the prescribed quadratic thresholds.

The transition construction and support argument adapt `exists_cutoff_pair`. Compactness
uses the Taylor bound and quadratic confinement, as in `passage_sublevel_compact`.
-/
theorem box_cutoff_exists {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    ∃ χ : (EuclideanSpace ℝ (Fin d)) → ℝ, IsBoxCutoff N χ := by
  classical
  have hr := N.radius_pos
  have hjzero (hd : d = 1) (x : EuclideanSpace ℝ (Fin d)) :
      (saddleQuadratics z x).2 = 0 := by
    subst d
    exact transverse_quadratic_dim_one z x
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (saddleQuadratics z) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) => ⟪x - z.val, z.axis⟫) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  let a : ℝ → ℝ := fun t => Real.smoothTransition ((3 * N.r - t) / N.r)
  let b : ℝ → ℝ := if d = 1 then 1 else
    fun t => Real.smoothTransition ((3 * N.r / 4 - t) / (N.r / 4))
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const N.r)
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := by
    dsimp only [b]
    split_ifs
    · exact contDiff_const
    · exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const (N.r / 4))
  have harange (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hbrange (t : ℝ) : b t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [b]
    split_ifs
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have haone (t : ℝ) (ht : t ≤ 2 * N.r) : a t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hr).2 (by linarith only [ht])
  have hbone (t : ℝ) (ht : t ≤ N.r / 2) : b t = 1 := by
    dsimp only [b]
    split_ifs
    · rfl
    · apply Real.smoothTransition.one_of_one_le
      exact (le_div_iff₀ (by positivity : 0 < N.r / 4)).2 (by linarith only [ht])
  have hazero (t : ℝ) (ht : 3 * N.r ≤ t) : a t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr.le
  have hbzero (x : EuclideanSpace ℝ (Fin d))
      (hx : 3 * N.r / 4 ≤ (saddleQuadratics z x).2) :
      b (saddleQuadratics z x).2 = 0 := by
    dsimp only [b]
    split_ifs with hd
    · rw [hjzero hd x] at hx
      linarith only [hr, hx]
    · apply Real.smoothTransition.zero_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    a (saddleQuadratics z x).1 * b (saddleQuadratics z x).2
  have hzero (x : EuclideanSpace ℝ (Fin d))
      (hx : 3 * N.r ≤ (saddleQuadratics z x).1 ∨
        3 * N.r / 4 ≤ (saddleQuadratics z x).2) : χ x = 0 := by
    rcases hx with hx | hx
    · exact mul_eq_zero_of_left (hazero _ hx) _
    · exact mul_eq_zero_of_right _ (hbzero _ hx)
  have hsupp : tsupport χ ⊆ {x | (saddleQuadratics z x).1 ≤ 3 * N.r ∧
      (saddleQuadratics z x).2 ≤ 3 * N.r / 4} := by
    apply closure_minimal ?_
      ((isClosed_le hQ.fst.continuous continuous_const).inter
        (isClosed_le hQ.snd.continuous continuous_const))
    intro x hx
    constructor
    · by_contra hn
      exact hx (hzero x (Or.inl (le_of_not_ge hn)))
    · by_contra hn
      exact hx (hzero x (Or.inr (le_of_not_ge hn)))
  have hdomain : tsupport χ ⊆ N.domain := by
    intro x hx
    obtain ⟨hg, hj⟩ := hsupp hx
    exact ⟨by linarith only [hg, hr], by linarith only [hj, hr]⟩
  have hcompact : HasCompactSupport χ := by
    obtain ⟨c, hc, C, hC⟩ := U.quadratic_lower
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt (max 0 ((L.H + 2 * N.r + C) / c)))).of_isClosed_subset
        (isClosed_tsupport χ)
    intro x hx
    obtain ⟨hg, hj⟩ := hsupp hx
    have ht := N.taylor x (by linarith only [hg, hr]) (by linarith only [hj, hr])
    have hF := (abs_nonneg _).trans ht
    have hU : U.U x ≤ L.H + 2 * N.r := by
      have hu := (le_abs_self _).trans ht
      linarith only [hu, hF, hg, hj]
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
    apply le_max_of_le_right
    apply (le_div_iff₀ hc).2
    linarith only [hC x, hU]
  refine ⟨χ, (ha.comp hQ.fst).mul (hb.comp hQ.snd), ?_, hdomain, hcompact, ?_,
    hzero, a, b, ha, hb, ?_, fun _ => rfl⟩
  · intro x
    exact ⟨mul_nonneg (harange _).1 (hbrange _).1,
      (mul_le_mul_of_nonneg_right (harange _).2 (hbrange _).1).trans
        (by simpa only [one_mul] using (hbrange _).2)⟩
  · intro x hg hj
    dsimp only [χ]
    rw [haone _ hg, hbone _ hj, mul_one]
  · intro hd
    simp only [b, hd, ite_true]

end EyringKramer.Multiwell.LocalSaddle

end
