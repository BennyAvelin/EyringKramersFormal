/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.CommonHeight
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
import EyringKramer.Lib.Calculus.SmoothCutoff
import EyringKramer.Multiwell.Geometry.Sublevels
import TauCeti.Analysis.Calculus.Gradient

/-! # Compact saddle boxes for the modified potential construction -/

public section

open Set Filter
open scoped Topology

namespace EyringKramer.Multiwell.Hierarchy

/-- At a fixed saddle height the closed boxes form a compact set avoiding bad critical points. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.compact_saddle_boxes_at_height
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    let Bad := fun x : Spectral.Point d => fderiv ℝ U.U x = 0 ∧ U.U x = H.val ∧
      ¬ ∃ z : IndexOnePoint U, z.val = x
    (∀ z : {z : SeparatingSaddle U // U.U z.val = H.val},
      IsCompact (closure (B.boxes z.val).domain)) ∧
      IsCompact (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
        closure (B.boxes s.val).domain) ∧
      Disjoint {x | Bad x} (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
        closure (B.boxes s.val).domain) := by
  intro Bad
  have hfinite : {z : SeparatingSaddle U | U.U z.val = H.val}.Finite :=
    Set.Finite.of_injOn (f := Subtype.val)
      (t := {x | fderiv ℝ U.U x = 0 ∧ U.U x ≤ H.val})
      (fun z hz => ⟨(separatingSaddlePoint z).property.1, hz.le⟩)
      (fun _ _ _ _ h => Subtype.ext h) (Geometry.finite_critical_sublevel U H.val)
  let := hfinite.to_subtype
  have hcompact (z : {z : SeparatingSaddle U // U.U z.val = H.val}) :
      IsCompact (closure (B.boxes z.val).domain) := by
    let N := B.boxes z.val
    refine (Geometry.isCompact_sublevel U (U.U z.val.val + 2 * N.r)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ (isClosed_le U.smooth.continuous continuous_const))
    intro x hx
    change (localSaddleQuadratics (separatingSaddlePoint z.val) x).1 < 4 * N.r ∧
      (localSaddleQuadratics (separatingSaddlePoint z.val) x).2 < N.r at hx
    have ht := N.taylor x hx.1.le hx.2.le
    change U.U x ≤ U.U z.val.val + 2 * N.r
    change |U.U x - (U.U z.val.val -
      (localSaddleQuadratics (separatingSaddlePoint z.val) x).1 +
      (localSaddleQuadratics (separatingSaddlePoint z.val) x).2)| ≤ _ at ht
    linarith only [hx.2, N.radius_pos, (abs_nonneg _).trans ht, (le_abs_self _).trans ht]
  refine ⟨hcompact, isCompact_iUnion hcompact, Set.disjoint_left.mpr ?_⟩
  intro x hx hboxes
  obtain ⟨z, hz⟩ := mem_iUnion.mp hboxes
  exact hx.2.2 ⟨separatingSaddlePoint z.val, (B.avoids_critical z.val x hz hx.1).symm⟩

/-- The unwanted critical points at a saddle height admit disjoint isolating closed balls
avoiding every closed box at that height. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_isolating_bad_level_balls
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    let Bad := fun x : Spectral.Point d => fderiv ℝ U.U x = 0 ∧ U.U x = H.val ∧
      ¬ ∃ z : IndexOnePoint U, z.val = x
    {x | Bad x}.Finite ∧ ∃ r : Spectral.Point d → ℝ,
      (∀ x, Bad x → 0 < r x) ∧
      (Pairwise fun x y : {x // Bad x} =>
        Disjoint (Metric.closedBall x.val (r x.val)) (Metric.closedBall y.val (r y.val))) ∧
      (∀ x, Bad x → Disjoint (Metric.closedBall x (r x))
        (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
          closure (B.boxes s.val).domain)) ∧
      ∀ x, Bad x → ∀ y ∈ Metric.closedBall x (r x), fderiv ℝ U.U y = 0 → y = x := by
  classical
  intro Bad
  have hfinite : {x | Bad x}.Finite :=
    (Geometry.finite_critical_sublevel U H.val).subset
      (fun _ hx => ⟨hx.1, hx.2.1.le⟩)
  let C := {y : Spectral.Point d | fderiv ℝ U.U y = 0 ∧ U.U y ≤ H.val + 1}
  have hC : C.Finite := Geometry.finite_critical_sublevel U (H.val + 1)
  let K := ⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
    closure (B.boxes s.val).domain
  obtain ⟨_, hK, havoid⟩ := compact_saddle_boxes_at_height B H
  let W := fun x : Spectral.Point d =>
    {y | U.U y < H.val + 1} ∩ (C \ {x})ᶜ ∩ Kᶜ
  have hW (x : Spectral.Point d) (hx : Bad x) : W x ∈ nhds x := by
    apply ((isOpen_lt U.smooth.continuous continuous_const).inter
      ((hC.sdiff (t := {x})).isClosed.isOpen_compl)).inter
        hK.isClosed.isOpen_compl |>.mem_nhds
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change U.U x < H.val + 1
      rw [hx.2.1]
      exact lt_add_one H.val
    · exact fun hxC => hxC.2 (mem_singleton x)
    · exact Set.disjoint_left.mp havoid hx
  obtain ⟨V, hV, hdisj⟩ := hfinite.t2_separation
  have hballs (x : Spectral.Point d) :
      ∃ r > 0, Bad x → Metric.closedBall x r ⊆ W x ∩ V x := by
    by_cases hx : Bad x
    · obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (Filter.inter_mem (hW x hx) ((hV x).2.mem_nhds (hV x).1))
      exact ⟨r, hr, fun _ => hsub⟩
    · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩
  choose r hr hsub using hballs
  refine ⟨hfinite, r, fun x _ => hr x, ?_, ?_, ?_⟩
  · intro x y hxy
    exact (hdisj x.property y.property (fun h => hxy (Subtype.ext h))).mono
      (fun _ hz => (hsub x.val x.property hz).2)
      (fun _ hz => (hsub y.val y.property hz).2)
  · intro x hx
    exact Set.disjoint_left.mpr fun y hy =>
      (hsub x hx hy).1.2
  · intro x hx y hy hycrit
    have hyW := (hsub x hx hy).1
    by_contra hyx
    exact hyW.1.2 ⟨⟨hycrit, hyW.1.1.le⟩, fun h => hyx (mem_singleton_iff.mp h)⟩

private theorem exists_small_gradient_level_bump {d : ℕ} (U : MorsePotential d)
    {x : Spectral.Point d} {r : ℝ} (hr : 0 < r)
    (hisol : ∀ y ∈ Metric.closedBall x r, fderiv ℝ U.U y = 0 → y = x) :
    ∃ (a : ℝ) (b : Spectral.Point d → ℝ),
      0 < a ∧ EqOn b (fun _ => a) (Metric.ball x (r / 2)) ∧
      tsupport b ⊆ Metric.closedBall x r ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
      ∃ c > (0 : ℝ), ∀ y ∈ Metric.closedBall x r \ Metric.ball x (r / 2),
        c ≤ ‖gradient U.U y‖ ∧ ‖gradient b y‖ < c / 2 := by
  have hrhalf : r / 2 < r := half_lt_self hr
  obtain ⟨χ, hχ, _, hχsupp, _, hχone⟩ :=
    (exists_smooth_partition_cutoff_bump.{0, 0} (E := Spectral.Point d)).2.1
      (Metric.closedBall x (r / 2)) (Metric.ball x r)
      (isCompact_closedBall _ _) Metric.isOpen_ball (Metric.closedBall_subset_ball hrhalf)
  let S := Metric.closedBall x r \ Metric.ball x (r / 2)
  have hS : IsCompact S := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hgrad (y : Spectral.Point d) (hy : y ∈ S) : 0 < ‖gradient U.U y‖ := by
    refine norm_pos_iff.mpr fun hz => hy.2 ?_
    rw [hisol y hy.1 (TauCeti.gradient_eq_zero_iff.mp hz)]
    exact Metric.mem_ball_self (half_pos hr)
  obtain ⟨c, hc, hmin⟩ := hS.exists_forall_le'
    (U.smooth.continuous_gradient (by simp)).norm.continuousOn hgrad
  obtain ⟨M, hM, hmax⟩ :=
    (hS.image (hχ.continuous_gradient (by simp))).isBounded.exists_pos_norm_le
  let a := c / 4 / M
  have ha : 0 < a := div_pos (div_pos hc (by norm_num)) hM
  refine ⟨a, a • χ, ha, ?_, ?_, contDiff_const.smul hχ, c, hc, ?_⟩
  · intro y hy
    have hχnear : χ =ᶠ[𝓝 y] fun _ => 1 :=
      hχone.filter_mono (nhds_le_nhdsSet (Metric.ball_subset_closedBall hy))
    simp only [Pi.smul_apply, smul_eq_mul, hχnear.eq_of_nhds, mul_one]
  · exact (tsupport_smul_subset_right (fun _ => a) χ).trans
      (hχsupp.trans Metric.ball_subset_closedBall)
  · intro y hy
    refine ⟨hmin y hy, ?_⟩
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha]
    calc
      a * ‖gradient χ y‖ ≤ a * M :=
        mul_le_mul_of_nonneg_left (hmax _ (mem_image_of_mem _ hy)) ha.le
      _ = c / 4 := div_mul_cancel₀ _ hM.ne'
      _ < c / 2 := by linarith only [hc]

open Classical in
set_option linter.unusedVariables false in
/-- Raise the unwanted critical values at a saddle height by smooth bumps in their isolating
balls, preserving the potential near the closed boxes and controlling the gradient change. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_compact_bad_level_perturbation
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    let Bad := fun x : Spectral.Point d => fderiv ℝ U.U x = 0 ∧ U.U x = H.val ∧
      ¬ ∃ z : IndexOnePoint U, z.val = x
    ∀ (I : Finset (Spectral.Point d)), (∀ x, x ∈ I ↔ Bad x) →
      ∀ (r : Spectral.Point d → ℝ),
      ((∀ x, Bad x → 0 < r x) ∧
        (Pairwise fun x y : {x // Bad x} =>
          Disjoint (Metric.closedBall x.val (r x.val)) (Metric.closedBall y.val (r y.val))) ∧
        (∀ x, Bad x → Disjoint (Metric.closedBall x (r x))
          (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
            closure (B.boxes s.val).domain)) ∧
        ∀ x, Bad x → ∀ y ∈ Metric.closedBall x (r x), fderiv ℝ U.U y = 0 → y = x) →
      ∃ (Vf : Spectral.Point d → ℝ) (hVf : ContDiff ℝ (⊤ : ℕ∞) Vf)
        (W K : Set (Spectral.Point d)) (ρ a : Spectral.Point d → ℝ)
        (bump : Spectral.Point d → Spectral.Point d → ℝ),
        IsOpen W ∧
        (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
          closure (B.boxes s.val).domain) ⊆ W ∧
        EqOn Vf U.U W ∧ IsCompact K ∧ EqOn Vf U.U Kᶜ ∧
        (∀ x, Bad x → 0 < ρ x ∧ ρ x < r x ∧ 0 < a x ∧
          EqOn (bump x) (fun _ => a x) (Metric.ball x (ρ x)) ∧
          tsupport (bump x) ⊆ Metric.closedBall x (r x) ∧
          ContDiff ℝ (⊤ : ℕ∞) (bump x) ∧
          ∃ c > (0 : ℝ), ∀ y ∈ Metric.closedBall x (r x) \ Metric.ball x (ρ x),
            c ≤ ‖gradient U.U y‖ ∧ ‖gradient (bump x) y‖ < c / 2) ∧
        (∀ y, Vf y = U.U y + ∑ x ∈ I, bump x y) ∧
        (∀ y, fderiv ℝ U.U y = 0 →
          ∀ᶠ x in 𝓝 y, Vf x - U.U x = if Bad y then a y else 0) ∧
        ∀ x, fderiv ℝ U.U x ≠ 0 → ‖gradient Vf x - gradient U.U x‖ < ‖gradient U.U x‖ := by
  classical
  rintro Bad I hI r ⟨hr, hdisj, hboxes, hisol⟩
  let ρ := fun x => r x / 2
  have hb (x : Spectral.Point d) :
      ∃ (a : ℝ) (b : Spectral.Point d → ℝ), Bad x →
        0 < a ∧ EqOn b (fun _ => a) (Metric.ball x (ρ x)) ∧
        tsupport b ⊆ Metric.closedBall x (r x) ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
        ∃ c > (0 : ℝ), ∀ y ∈ Metric.closedBall x (r x) \ Metric.ball x (ρ x),
          c ≤ ‖gradient U.U y‖ ∧ ‖gradient b y‖ < c / 2 := by
    by_cases hx : Bad x
    · obtain ⟨a, b, hab⟩ := exists_small_gradient_level_bump U (hr x hx) (hisol x hx)
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose a bump hbump using hb
  let K := ⋃ x ∈ I, Metric.closedBall x (r x)
  let P := fun y => ∑ x ∈ I, bump x y
  let Vf := U.U + P
  have hK : IsCompact K := I.isCompact_biUnion fun x _ => isCompact_closedBall x (r x)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    ContDiff.sum fun x hx => (hbump x ((hI x).mp hx)).2.2.2.1
  have hVf : ContDiff ℝ (⊤ : ℕ∞) Vf := U.smooth.add hP
  have hsupp {x y : Spectral.Point d} (hx : x ∈ I) (hy : y ∉ Metric.closedBall x (r x)) :
      y ∉ tsupport (bump x) := fun h => hy ((hbump x ((hI x).mp hx)).2.2.1 h)
  have hoff {y : Spectral.Point d} (hy : y ∈ Kᶜ) {x : Spectral.Point d} (hx : x ∈ I) :
      y ∉ Metric.closedBall x (r x) :=
    fun h => hy (mem_iUnion₂.mpr ⟨x, hx, h⟩)
  have hother {x z y : Spectral.Point d} (hx : x ∈ I) (hz : z ∈ I) (hzx : z ≠ x)
      (hy : y ∈ Metric.closedBall x (r x)) : y ∉ Metric.closedBall z (r z) := by
    have hne : (⟨x, (hI x).mp hx⟩ : {x // Bad x}) ≠ ⟨z, (hI z).mp hz⟩ :=
      fun h => hzx (congrArg Subtype.val h).symm
    exact Set.disjoint_left.mp (hdisj hne) hy
  have hagree : EqOn Vf U.U Kᶜ := by
    intro y hy
    have hzero : P y = 0 :=
      Finset.sum_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport (hsupp hx (hoff hy hx))
    change U.U y + P y = U.U y
    rw [hzero, add_zero]
  refine ⟨Vf, hVf, Kᶜ, K, ρ, a, bump, hK.isClosed.isOpen_compl, ?_, hagree, hK, hagree,
    ?_, fun _ => rfl, ?_, ?_⟩
  · intro y hy hyK
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hyK
    exact Set.disjoint_left.mp (hboxes x ((hI x).mp hx)) hyx hy
  · intro x hx
    exact ⟨half_pos (hr x hx), half_lt_self (hr x hx), hbump x hx⟩
  · intro y hy
    by_cases hyBad : Bad y
    · have hyI := (hI y).mpr hyBad
      rw [ite_eq_left hyBad]
      filter_upwards [Metric.ball_mem_nhds y (half_pos (hr y hyBad))] with x hx
      have hxball := Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_lt_self (hr y hyBad)).le) hx
      have hsum : P x = bump y x :=
        Finset.sum_eq_single_of_mem y hyI fun z hz hzy =>
          image_eq_zero_of_notMem_tsupport (hsupp hz (hother hyI hz hzy hxball))
      change U.U x + P x - U.U x = a y
      rw [add_sub_cancel_left, hsum]
      exact (hbump y hyBad).2.1 hx
    · rw [ite_eq_right hyBad]
      have hyK : y ∈ Kᶜ := fun h => by
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp h
        exact hyBad (hisol x ((hI x).mp hx) y hyx hy ▸ (hI x).mp hx)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with x hx
      rw [hagree hx, sub_self]
  · intro y hy
    have hgrad : gradient Vf y - gradient U.U y = ∑ x ∈ I, gradient (bump x) y := by
      change gradient (U.U + P) y - gradient U.U y = _
      rw [TauCeti.gradient_add (U.smooth.differentiable (by simp) y)
        (hP.differentiable (by simp) y), add_sub_cancel_left]
      change gradient (fun z => ∑ x ∈ I, bump x z) y = _
      simp only [gradient, fderiv_fun_sum (fun x hx =>
        ((hbump x ((hI x).mp hx)).2.2.2.1.differentiable (by simp)) y), map_sum]
    have hypos : 0 < ‖gradient U.U y‖ :=
      norm_pos_iff.mpr (fun h => hy (TauCeti.gradient_eq_zero_iff.mp h))
    rw [hgrad]
    by_cases hyK : y ∈ K
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hyK
      have hxBad := (hI x).mp hx
      rw [Finset.sum_eq_single_of_mem x hx fun z hz hzx =>
        TauCeti.gradient_of_notMem_tsupport (hsupp hz (hother hx hz hzx hyx))]
      by_cases hycore : y ∈ Metric.ball x (ρ x)
      · have heq := (hbump x hxBad).2.1.eventuallyEq_of_mem
          (Metric.isOpen_ball.mem_nhds hycore)
        rw [heq.gradient_eq, gradient_fun_const, norm_zero]
        exact hypos
      · obtain ⟨c, hc, hbound⟩ := (hbump x hxBad).2.2.2.2
        obtain ⟨hmin, hbnd⟩ := hbound y ⟨hyx, hycore⟩
        exact hbnd.trans_le ((half_lt_self hc).le.trans hmin)
    · rw [Finset.sum_eq_zero fun x hx => TauCeti.gradient_of_notMem_tsupport (hsupp hx
        (hoff hyK hx)), norm_zero]
      exact hypos

open Classical in
/-- A locally constant perturbation at the old critical points, dominated in gradient
elsewhere, preserves critical points, Hessians and minima and removes bad points from the level. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.critical_classification_of_level_perturbation
    {d : ℕ} {U : MorsePotential d} (Vf : Spectral.Point d → ℝ)
    (hVf : ContDiff ℝ (⊤ : ℕ∞) Vf)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    let Bad := fun x : Spectral.Point d => fderiv ℝ U.U x = 0 ∧ U.U x = H.val ∧
      ¬ ∃ z : IndexOnePoint U, z.val = x
    (∀ x, fderiv ℝ U.U x = 0 →
      (∀ᶠ y in 𝓝 x, Vf y - U.U y = Vf x - U.U x) ∧
      (if Bad x then U.U x < Vf x else Vf x = U.U x)) →
    (∀ x, fderiv ℝ U.U x ≠ 0 →
      ‖gradient Vf x - gradient U.U x‖ < ‖gradient U.U x‖) →
    (∀ x, fderiv ℝ Vf x = 0 ↔ fderiv ℝ U.U x = 0) ∧
    (∀ x, fderiv ℝ U.U x = 0 →
      hessianMatrix Vf hVf x = hessianMatrix U.U U.smooth x) ∧
    (∀ x, IsLocalMin Vf x ↔ IsLocalMin U.U x) ∧
    (∀ x, Bad x → Vf x ≠ H.val) ∧
    ∀ x, fderiv ℝ Vf x = 0 → Vf x = H.val →
      ((hessianMatrix Vf hVf x).charpoly.roots.filter (· < 0)).card = 1 := by
  intro Bad hgerm hbound
  have hnear (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
      Vf =ᶠ[𝓝 x] fun y => U.U y + (Vf x - U.U x) := by
    filter_upwards [(hgerm x hx).1] with y hy
    exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)
  have hderiv (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
      fderiv ℝ Vf x = fderiv ℝ U.U x :=
    (hnear x hx).fderiv_eq.trans (fderiv_add_const _)
  have hcrit (x : Spectral.Point d) : fderiv ℝ Vf x = 0 ↔ fderiv ℝ U.U x = 0 := by
    constructor
    · intro hx
      by_contra hne
      have hlt := hbound x hne
      rw [TauCeti.gradient_eq_zero_iff.mpr hx, zero_sub, norm_neg] at hlt
      exact (lt_irrefl _ hlt)
    · intro hx
      exact (hderiv x hx).trans hx
  have hhess (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
      hessianMatrix Vf hVf x = hessianMatrix U.U U.smooth x := by
    have hfirst : fderiv ℝ Vf =ᶠ[𝓝 x] fderiv ℝ U.U := by
      filter_upwards [(hnear x hx).fderiv (𝕜 := ℝ)] with y hy
      exact hy.trans (fderiv_add_const _)
    simp only [hessianMatrix, hfirst.fderiv_eq]
  have hbad (x : Spectral.Point d) (hx : Bad x) : Vf x ≠ H.val := by
    have hraise := (hgerm x hx.1).2
    rw [ite_eq_left hx, hx.2.1] at hraise
    exact hraise.ne'
  refine ⟨hcrit, hhess, ?_, hbad, ?_⟩
  · intro x
    constructor
    · intro hx
      have hlocal := (hgerm x ((hcrit x).mp hx.fderiv_eq_zero)).1
      change ∀ᶠ y in 𝓝 x, U.U x ≤ U.U y
      filter_upwards [hx, hlocal] with y hy heq
      linarith only [hy, heq]
    · intro hx
      have hlocal := (hgerm x hx.fderiv_eq_zero).1
      change ∀ᶠ y in 𝓝 x, Vf x ≤ Vf y
      filter_upwards [hx, hlocal] with y hy heq
      linarith only [hy, heq]
  · intro x hx hheight
    have hxU := (hcrit x).mp hx
    have hnotbad : ¬ Bad x := fun hb => hbad x hb hheight
    have hvalue := (hgerm x hxU).2
    rw [ite_eq_right hnotbad] at hvalue
    have hheightU : U.U x = H.val := hvalue.symm.trans hheight
    have hindex : ∃ z : IndexOnePoint U, z.val = x := by
      by_contra hnone
      exact hnotbad ⟨hxU, hheightU, hnone⟩
    obtain ⟨z, hz⟩ := hindex
    rw [hhess x hxU, ← hz]
    exact z.property.2

/-- A compact perturbation away from the closed saddle boxes makes their height common,
while preserving the critical set and every critical Hessian. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_modified_common_height
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    ∃ (V : MorsePotential d) (L : CommonHeight V) (W K : Set (Spectral.Point d)),
      L.H = H.val ∧ IsOpen W ∧
      (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
        closure (B.boxes s.val).domain) ⊆ W ∧
      EqOn V.U U.U W ∧ IsCompact K ∧ EqOn V.U U.U Kᶜ ∧
      (∀ x, fderiv ℝ V.U x = 0 ↔ fderiv ℝ U.U x = 0) ∧
      (∀ x, fderiv ℝ U.U x = 0 →
        hessianMatrix V.U V.smooth x = hessianMatrix U.U U.smooth x) := by
  classical
  let Bad := fun x : Spectral.Point d => fderiv ℝ U.U x = 0 ∧ U.U x = H.val ∧
    ¬ ∃ z : IndexOnePoint U, z.val = x
  obtain ⟨hfinite, r, hr⟩ := exists_isolating_bad_level_balls B H
  obtain ⟨Vf, hVf, W, K, ρ, a, bump, hW, hboxes, hagree, hK, hoff,
      hbump, _, hgerm, hbound⟩ :=
    exists_compact_bad_level_perturbation B H hfinite.toFinset
      (fun x => hfinite.mem_toFinset) r hr
  have hcritical (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
      (∀ᶠ y in 𝓝 x, Vf y - U.U y = Vf x - U.U x) ∧
      (if Bad x then U.U x < Vf x else Vf x = U.U x) := by
    have hlocal : (fun y => Vf y - U.U y) =ᶠ[𝓝 x]
        (fun _ => if Bad x then a x else 0) := hgerm x hx
    have hvalue := hlocal.eq_of_nhds
    refine ⟨?_, ?_⟩
    · exact hlocal.trans (Filter.Eventually.of_forall fun _ => hvalue.symm)
    · by_cases hb : Bad x
      · rw [ite_eq_left hb] at hvalue ⊢
        have ha := (hbump x hb).2.2.1
        linarith only [hvalue, ha]
      · rw [ite_eq_right hb] at hvalue ⊢
        exact sub_eq_zero.mp hvalue
  obtain ⟨hcrit, hhess, _, _, hindex⟩ :=
    critical_classification_of_level_perturbation Vf hVf H hcritical hbound
  have hlower : ∃ c > (0 : ℝ), ∃ b : ℝ, ∀ x, c * ‖x‖ ^ 2 - b ≤ Vf x := by
    obtain ⟨c, hc, b, hb⟩ := U.quadratic_lower
    obtain ⟨M, hM, hmax⟩ :=
      (hK.image (U.smooth.continuous.sub hVf.continuous)).isBounded.exists_pos_norm_le
    refine ⟨c, hc, b + M, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have hdiff : U.U x - Vf x ≤ M :=
        (le_abs_self _).trans (hmax _ (mem_image_of_mem _ hx))
      linarith only [hb x, hdiff]
    · rw [hoff hx]
      linarith only [hb x, hM]
  have hconfinement : ∃ C : Set (Spectral.Point d), IsCompact C ∧
      ∀ x ∉ C, 1 ≤ ‖gradient Vf x‖ ^ 2 / 4 -
        Laplacian.laplacian Vf x / 2 := by
    obtain ⟨C, hC, hconf⟩ := U.confinement
    refine ⟨C ∪ K, hC.union hK, fun x hx => ?_⟩
    have hnear : Vf =ᶠ[𝓝 x] U.U :=
      hoff.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds
        (fun hxK => hx (Or.inr hxK)))
    rw [hnear.gradient_eq, (InnerProductSpace.laplacian_congr_nhds hnear).eq_of_nhds]
    exact hconf x (fun hxC => hx (Or.inl hxC))
  let V : MorsePotential d := {
    U := Vf
    dim_pos := U.dim_pos
    smooth := hVf
    quadratic_lower := hlower
    confinement := hconfinement
    morse := fun x hx => by
      rw [hhess x ((hcrit x).mp hx)]
      exact U.morse x ((hcrit x).mp hx) }
  let L : CommonHeight V := { H := H.val, index_one := hindex }
  exact ⟨V, L, W, K, rfl, hW, hboxes, hagree, hK, hoff, hcrit, hhess⟩

end EyringKramer.Multiwell.Hierarchy
