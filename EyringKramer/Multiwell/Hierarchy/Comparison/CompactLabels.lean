/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Geometry.CriticalPassage
public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData

import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import Mathlib.Analysis.Normed.Module.Connected
import EyringKramer.Lib.Calculus.SmoothCutoff
import TauCeti.Analysis.Calculus.Gradient

/-! # Compact labels for merger children

Removing the inner saddle boxes at the merger height from the closures of strict-sublevel
components leaves compact residuals. Smooth plateau functions give a minimum ball its
child's coefficient when its center is below the merger height and belongs to a child.
The label is zero on all other minimum balls. -/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Hierarchy

-- Keep the point carrier available to clients stating the label theorem in this namespace.
export Spectral (Point)

set_option linter.unusedFintypeInType false in
/-- Compact labels admit smooth plateaus and a common bound for their gradients. -/
theorem compact_label_bumps {d : ℕ} {I : Type} [Fintype I]
    (K O : I → Set (Point d)) (hK : ∀ i, IsCompact (K i))
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, K i ⊆ O i) :
    ∃ (W : I → Set (Point d)) (b : I → Point d → ℝ) (C : ℝ), 0 < C ∧
      (∀ i, IsOpen (W i) ∧ K i ⊆ W i ∧ IsCompact (closure (W i)) ∧
        closure (W i) ⊆ O i ∧ ContDiff ℝ (⊤ : ℕ∞) (b i) ∧
        HasCompactSupport (b i) ∧ tsupport (b i) ⊆ O i ∧ EqOn (b i) 1 (W i) ∧
        (∀ x, b i x ∈ Icc 0 1 ∧ ‖gradient (b i) x‖ ≤ C)) ∧
      ∀ i j, Disjoint (O i) (O j) → Disjoint (closure (W i)) (closure (W j)) := by
  classical
  have hb (i : I) :=
    (EyringKramer.exists_smooth_partition_cutoff_bump.{0, 0} (E := Point d)).2.1
      (K i) (O i) (hK i) (hO i) (hsub i)
  choose b hsmooth hcompact hsupport hrange hone using hb
  have hw (i : I) : ∃ W, IsOpen W ∧ K i ⊆ W ∧ IsCompact (closure W) ∧
      closure W ⊆ O i ∧ EqOn (b i) 1 W := by
    obtain ⟨V, hV, hKV, hVone⟩ := mem_nhdsSet_iff_exists.mp (hone i)
    obtain ⟨W, hW, hKW, hWV, hWcompact⟩ :=
      exists_open_between_and_isCompact_closure (hK i) (hV.inter (hO i))
        (subset_inter hKV (hsub i))
    exact ⟨W, hW, hKW, hWcompact, hWV.trans inter_subset_right,
      fun x hx => hVone ((hWV (subset_closure hx)).1)⟩
  choose W hopen hKW hWcompact hWO hWone using hw
  have hbound (i : I) := (hcompact i).gradient.exists_bound_of_continuous
    ((hsmooth i).continuous_gradient (by simp))
  choose M hM using hbound
  obtain ⟨C, hC⟩ := (Set.finite_range M).bddAbove
  refine ⟨W, b, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_, ?_⟩
  · intro i
    exact ⟨hopen i, hKW i, hWcompact i, hWO i, hsmooth i, hcompact i,
      hsupport i, hWone i, fun x => ⟨hrange i x,
        (hM i x).trans ((hC (mem_range_self i)).trans (le_max_left C 1))⟩⟩
  · intro i j hij
    exact hij.mono (hWO i) (hWO j)

/-- The inner open box removed in the construction of the compact labels. -/
def innerLabelBox {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) : Set (Point d) :=
  {x | (localSaddleQuadratics z x).1 < N.r ∧ (localSaddleQuadratics z x).2 < N.r / 4}

/-- The union of the inner open boxes at the given height. -/
def removedLabelBoxes {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (H : ℝ) : Set (Point d) :=
  ⋃ z : {z : Point d // IsSeparatingSaddle U z}, ⋃ _ : U.U z.val = H,
    innerLabelBox (B.boxes z)

/-- The closure of a strict sublevel component with the inner boxes at its height removed. -/
def clusterResidual {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (H : ℝ) (v : Set (Point d)) : Set (Point d) :=
  closure v \ removedLabelBoxes B H

/-- Excision leaves compact, disjoint cluster labels and the isolated level minima. -/
theorem cluster_residuals_compact {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    let H := H.val
    let Ω := {x : Point d | U.U x < H}
    let clusters := {v : Set (Point d) | IsStrictClusterAt U H v}
    let R := clusterResidual B H
    let F := pinnedBalls A ((minima U).attach.filter fun m => H ≤ U.U m.val)
    clusters.Finite ∧
      (∀ v ∈ clusters, IsCompact (R v) ∧ Disjoint (R v) F) ∧
      (∀ v ∈ clusters, ∀ w ∈ clusters, v ≠ w → Disjoint (R v) (R w)) ∧
      IsCompact F ∧
      (∀ m : Minimum U, U.U m.val < H →
        Metric.closedBall m.val (A.radius m) ⊆ R (connectedComponentIn Ω m.val)) ∧
      {x | U.U x ≤ H} \ removedLabelBoxes B H =
        (⋃ v ∈ clusters, R v) ∪ {x | ∃ m : Minimum U, m.val = x ∧ U.U x = H} := by
  classical
  dsimp only
  let Ω := {x : Point d | U.U x < H.val}
  let C := {v : Set (Point d) | IsStrictClusterAt U H.val v}
  obtain ⟨z, hz, hzH⟩ := H.property
  obtain ⟨_, hcompact, hcover, hisolated⟩ := closedSublevel_eq_sUnion_pieces U H.val
  have hreal (v : Set (Point d)) (hv : v ∈ C) :
      ∃ x ∈ Ω, v = connectedComponentIn Ω x := by
    simpa only [C, IsStrictClusterAt, mem_ofPred_eq, WithTop.coe_lt_coe, Ω] using hv
  have hfinite : C.Finite := by
    have heq : C = Set.range (fun x : Ω => connectedComponentIn Ω x.val) := by
      ext v
      simp only [C, IsStrictClusterAt, mem_ofPred_eq, WithTop.coe_lt_coe, mem_range,
        Subtype.exists, exists_prop, Ω]
      exact exists_congr fun x => and_congr_right fun _ => eq_comm
    rw [heq]
    exact (strict_sublevel_components U H.val).2.1
  have hpiece (v : Set (Point d)) (hv : v ∈ C) :
      closure v ∈ closedSublevelPieces U H.val := Or.inl ⟨v, hv, rfl⟩
  have hsub (v : Set (Point d)) (hv : v ∈ C) :
      closure v ⊆ {x | U.U x ≤ H.val} := by
    rw [hcover]
    exact subset_sUnion_of_mem (hpiece v hv)
  have hinner (a : {x : Point d // IsSeparatingSaddle U x}) :
      innerLabelBox (B.boxes a) ⊆ (B.boxes a).domain := by
    intro x hx
    have hr := (B.boxes a).radius_pos
    exact ⟨lt_of_lt_of_le hx.1 (by linarith only [hr]),
      lt_of_lt_of_le hx.2 (by linarith only [hr])⟩
  have havoid (m : Minimum U) {x : Point d}
      (hx : x ∈ Metric.closedBall m.val (A.radius m)) :
      x ∉ removedLabelBoxes B H.val := by
    intro hxremoved
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hxremoved
    exact Set.disjoint_left.mp (B.avoids_balls a m) (subset_closure (hinner a hxa)) hx
  have hremovedOpen : IsOpen (removedLabelBoxes B H.val) := by
    apply isOpen_iUnion
    intro a
    apply isOpen_iUnion
    intro _
    have hQ : Continuous (localSaddleQuadratics (separatingSaddlePoint a)) := by
      unfold localSaddleQuadratics Matrix.mulVec dotProduct
      fun_prop
    exact (isOpen_lt hQ.fst continuous_const).inter (isOpen_lt hQ.snd continuous_const)
  have hcenter (a : {x : Point d // IsSeparatingSaddle U x}) (ha : U.U a.val = H.val) :
      a.val ∈ removedLabelBoxes B H.val := by
    apply mem_iUnion₂.mpr
    refine ⟨a, ha, ?_⟩
    have hzero : localSaddleQuadratics (separatingSaddlePoint a) a.val = (0, 0) := by
      change localSaddleQuadratics (separatingSaddlePoint a)
        (separatingSaddlePoint a).val = (0, 0)
      simp only [localSaddleQuadratics, sub_self, inner_zero_left, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_div, zero_smul, WithLp.ofLp_zero, zero_dotProduct]
    change (localSaddleQuadratics (separatingSaddlePoint a) a.val).1 < _ ∧
      (localSaddleQuadratics (separatingSaddlePoint a) a.val).2 < _
    rw [hzero]
    exact ⟨(B.boxes a).radius_pos, div_pos (B.boxes a).radius_pos zero_lt_four⟩
  have hnotmin (v : Set (Point d)) (hv : v ∈ C) (m : Minimum U)
      (hm : U.U m.val = H.val) : m.val ∉ closure v := by
    intro hmv
    obtain ⟨O, hO, hmO, hOlevel⟩ := hisolated m hm
    obtain ⟨x, hxO, hxv⟩ := mem_closure_iff_nhds.mp hmv O (hO.mem_nhds hmO)
    have hxeq : x = m.val := mem_singleton_iff.mp
      (hOlevel ▸ (show x ∈ O ∩ {y | U.U y ≤ H.val} from
        ⟨hxO, hsub v hv (subset_closure hxv)⟩))
    obtain ⟨y, _, rfl⟩ := hreal v hv
    have hxlt : U.U x < H.val := connectedComponentIn_subset Ω y hxv
    exact (ne_of_lt hxlt) (hxeq ▸ hm)
  refine ⟨hfinite, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨(hcompact (closure v) (hpiece v hv)).diff hremovedOpen, ?_⟩
    apply Set.disjoint_left.mpr
    intro x hxv hxF
    obtain ⟨m, hm, hxm⟩ := mem_pinnedBalls.mp hxF
    have hmH : H.val ≤ U.U m.val := (Finset.mem_filter.mp hm).2
    rcases hmH.eq_or_lt with heq | hlt
    · have hxeq : x = m.val := mem_singleton_iff.mp
        (A.at_height z hz m (heq.symm.trans hzH.symm) ▸
          (show x ∈ Metric.closedBall m.val (A.radius m) ∩ {y | U.U y ≤ U.U z} from
            ⟨hxm, (hsub v hv hxv.1).trans_eq hzH.symm⟩))
      exact hnotmin v hv m heq.symm (hxeq ▸ hxv.1)
    · have habove : U.U z < U.U m.val := hzH ▸ hlt
      have hxabove : U.U z < U.U x := A.above z hz m habove hxm
      exact (not_lt_of_ge (hsub v hv hxv.1)) (hzH ▸ hxabove)
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hxv hxw
    obtain ⟨hxH, hedge⟩ :=
      (mem_closure_inter_iff_separatingEdge U H.val v w hv hw hne x).mp ⟨hxv.1, hxw.1⟩
    have hxs : IsSeparatingSaddle U x := by
      rcases hedge with hedge | hedge
      · exact ⟨v, w, hedge⟩
      · exact ⟨w, v, hedge⟩
    exact hxv.2 (hcenter ⟨x, hxs⟩ hxH)
  · exact EyringKramer.Multiwell.isCompact_closedBallUnion Subtype.val A.radius _
  · intro m hm x hx
    have hball : Metric.closedBall m.val (A.radius m) ⊆ Ω := by
      intro y hy
      exact lt_trans (B.above_balls H m hm hy) (B.below_height H)
    have hcomponent :=
      (convex_closedBall m.val (A.radius m)).isPreconnected.subset_connectedComponentIn
        (Metric.mem_closedBall_self (A.radius_pos m).le) hball
    exact ⟨subset_closure (hcomponent hx), havoid m hx⟩
  · ext x
    constructor
    · rintro ⟨hx, hxremoved⟩
      rw [hcover] at hx
      obtain ⟨K, hK, hxK⟩ := hx
      rcases hK with ⟨v, hv, rfl⟩ | ⟨m, hm, rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨v, hv, hxK, hxremoved⟩)
      · exact Or.inr ⟨m, (mem_singleton_iff.mp hxK).symm,
          (mem_singleton_iff.mp hxK) ▸ hm⟩
    · rintro (hx | ⟨m, rfl, hm⟩)
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
        exact ⟨hsub v hv hxv.1, hxv.2⟩
      · exact ⟨hm.le, havoid m (Metric.mem_closedBall_self (A.radius_pos m).le)⟩

set_option linter.unusedFintypeInType false in
/-- Disjoint compact labels admit relatively compact neighbourhoods avoiding a compact set. -/
theorem separate_compact_label_neighbourhoods {d : ℕ} {I : Type} [Fintype I]
    (K : I → Set (Point d)) (F : Set (Point d)) (hK : ∀ i, IsCompact (K i))
    (hF : IsCompact F) (hsep : Pairwise fun i j => Disjoint (K i) (K j))
    (havoid : ∀ i, Disjoint (K i) F) :
    ∃ O : I → Set (Point d),
      (∀ i, IsOpen (O i) ∧ K i ⊆ O i ∧ IsCompact (closure (O i)) ∧
        Disjoint (closure (O i)) F) ∧
      Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)) := by
  classical
  have hnhds : Pairwise fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed (hsep hij)
  obtain ⟨V, hV, hVdisjoint⟩ := hnhds.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (K i))
  have hshrink (i : I) : ∃ O, IsOpen O ∧ K i ⊆ O ∧
      closure O ⊆ V i \ F ∧ IsCompact (closure O) := by
    apply exists_open_between_and_isCompact_closure (hK i)
      ((hV i).1.sdiff hF.isClosed)
    intro x hx
    exact ⟨(hV i).2 hx, fun hxF => Set.disjoint_left.mp (havoid i) hx hxF⟩
  choose O hopen hKO hclosure hcompact using hshrink
  refine ⟨O, fun i => ⟨hopen i, hKO i, hcompact i, ?_⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hxF => (hclosure i hx).2 hxF
  · intro i j hij
    exact (hVdisjoint hij).mono (fun x hx => (hclosure i hx).1)
      (fun x hx => (hclosure j hx).1)

/-- A linear combination of the fixed child-label bumps. -/
def compactMergerLabel {d : ℕ} {U : MorsePotential d} {P : Merger U}
    (b : Child P → Point d → ℝ) (c : Child P → ℝ) (x : Point d) : ℝ :=
  ∑ v, c v * b v x

/-- A common closed support contains the support of every compact merger label. -/
theorem tsupport_compactMergerLabel_subset {d : ℕ} {U : MorsePotential d} {P : Merger U}
    (b : Child P → Point d → ℝ) (c : Child P → ℝ) {K : Set (Point d)} (hK : IsClosed K)
    (hb : ∀ v, tsupport (b v) ⊆ K) : tsupport (compactMergerLabel b c) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ <|
    image_eq_zero_of_notMem_tsupport (fun hv => hxK (hb v hv)))

open Classical in
/-- If every bump at `x` indicates equality with the designated set `v`, the label is the
coefficient of the child equal to `v`, or zero if no child equals `v`. -/
theorem compactMergerLabel_eq_of_plateau {d : ℕ} {U : MorsePotential d} {P : Merger U}
    (b : Child P → Point d → ℝ) (c : Child P → ℝ) {x : Point d} {v : Set (Point d)}
    (hb : ∀ w : Child P, b w x = if w.val = v then 1 else 0) :
    compactMergerLabel b c x = if hv : v ∈ P.children then c ⟨v, hv⟩ else 0 := by
  unfold compactMergerLabel
  by_cases hv : v ∈ P.children
  · let w : Child P := ⟨v, hv⟩
    rw [dite_eq_left hv, Fintype.sum_eq_single w]
    · rw [hb w, ite_eq_left rfl, mul_one]
    · intro a ha
      rw [hb a, ite_eq_right (fun h => ha (Subtype.ext h)), mul_zero]
  · rw [dite_eq_right hv]
    exact Finset.sum_eq_zero fun w _ => by
      have hw : w.val ≠ v := fun h => hv (h ▸ w.property)
      rw [hb w, ite_eq_right hw, mul_zero]

open Classical in
/-- Child-label bumps with their original residual plateaus and common support. -/
def IsMergerLabelFamily {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (P : Merger U) (b : Child P → Point d → ℝ) : Prop :=
  let H := P.val.1
  let F := pinnedBalls A ((minima U).attach.filter fun m => H ≤ U.U m.val)
  ∃ K : Set (Point d), IsCompact K ∧ Disjoint K F ∧
    (∀ v, ContDiff ℝ (⊤ : ℕ∞) (b v) ∧ tsupport (b v) ⊆ K) ∧
    Pairwise (fun v w => Disjoint (tsupport (b v)) (tsupport (b w))) ∧
    ∀ v, IsStrictClusterAt U H v → ∃ O, IsOpen O ∧ clusterResidual B H v ⊆ O ∧
      ∀ w : Child P, EqOn (b w) (fun _ => if w.val = v then 1 else 0) O

open Classical in
/-- Smooth child bumps have disjoint topological supports in a common compact set. Their
linear combination takes the child coefficient on a neighborhood of each child residual
and is zero near the other residuals. On a minimum ball it takes the child coefficient
when the center lies strictly below the merger height and its component is a child, and
is zero otherwise.
The gradient norm is bounded by a fixed constant times the Euclidean norm of the
coefficients. -/
theorem exists_compact_merger_labels {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (P : Merger U) :
    let H := P.val.1
    let Ω := {x : Point d | U.U x < H}
    let clusters := {v : Set (Point d) | IsStrictClusterAt U H v}
    let F := pinnedBalls A ((minima U).attach.filter fun m => H ≤ U.U m.val)
    ∃ (b : Child P → Point d → ℝ) (K : Set (Point d)) (C : ℝ),
      IsMergerLabelFamily B P b ∧ IsCompact K ∧ Disjoint K F ∧ 0 < C ∧
      (∀ v, ContDiff ℝ (⊤ : ℕ∞) (b v) ∧ tsupport (b v) ⊆ K) ∧
      Pairwise (fun v w => Disjoint (tsupport (b v)) (tsupport (b w))) ∧
      ∀ c : Child P → ℝ, let f : Point d → ℝ := compactMergerLabel b c
        (∀ v ∈ clusters, ∃ O, IsOpen O ∧ clusterResidual B H v ⊆ O ∧
          EqOn f (fun _ => if hv : v ∈ P.children then c ⟨v, hv⟩ else 0) O) ∧
        (∀ m : Minimum U, U.U m.val < H → let v := connectedComponentIn Ω m.val
          EqOn f (fun _ => if hv : v ∈ P.children then c ⟨v, hv⟩ else 0)
            (Metric.closedBall m.val (A.radius m))) ∧
        (∃ O, IsOpen O ∧ F ⊆ O ∧ EqOn f 0 O) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
        tsupport f ⊆ K ∧ ∀ x, ‖gradient f x‖ ≤ C * Real.sqrt (∑ v, (c v) ^ 2) := by
  intro H Ω clusters F
  let adjacent (v w : Set (Point d)) :=
    ∃ z, U.U z = H ∧ (SeparatingEdge U z v w ∨ SeparatingEdge U z w v)
  obtain ⟨root, ⟨next, hnext⟩, hcomponent⟩ := P.property
  change adjacent root next at hnext
  change P.val.2 = {v | Relation.ReflTransGen adjacent root v} at hcomponent
  have hheight : ∃ z, IsSeparatingSaddle U z ∧ U.U z = H := by
    obtain ⟨z, hz, he | he⟩ := hnext
    · exact ⟨z, ⟨root, next, he⟩, hz⟩
    · exact ⟨z, ⟨next, root, he⟩, hz⟩
  obtain ⟨hfinite, hres, hdisj, hF, hball, _⟩ :=
    cluster_residuals_compact B ⟨H, hheight⟩
  let _ : Fintype clusters := hfinite.fintype
  have hends {v w} (h : adjacent v w) : v ∈ clusters ∧ w ∈ clusters := by
    have ends {v w a} (ha : U.U a = H) (e : SeparatingEdge U a v w) :
        v ∈ clusters ∧ w ∈ clusters := by
      obtain ⟨_, _, _, hv, hw, _⟩ := e
      simpa only [clusters, IsStrictClusterAt, mem_ofPred_eq, WithTop.coe_lt_coe, ← ha]
        using And.intro hv hw
    obtain ⟨a, ha, e | e⟩ := h
    · exact ends ha e
    · exact (ends ha e).symm
  have hchild (v : Child P) : v.val ∈ clusters := by
    have hpath : Relation.ReflTransGen adjacent root v.val := by
      simpa only [Merger.children, Set.Finite.mem_toFinset, hcomponent, mem_ofPred_eq]
        using v.property
    cases hpath with
    | refl => exact (hends hnext).1
    | tail _ h => exact (hends h).2
  let R (v : clusters) := clusterResidual B H v.val
  obtain ⟨O, hO, hOO⟩ := separate_compact_label_neighbourhoods R F
    (fun v => (hres v.val v.property).1) hF
    (fun v w hvw => hdisj v.val v.property w.val w.property (Subtype.val_injective.ne hvw))
    (fun v => (hres v.val v.property).2)
  obtain ⟨W, β, C, hC, hβ, _⟩ := compact_label_bumps R O
    (fun v => (hres v.val v.property).1) (fun v => (hO v).1) (fun v => (hO v).2.1)
  choose hW hRW _ hWO hsmooth _ hsupp hOne hbound using hβ
  let i (v : Child P) : clusters := ⟨v.val, hchild v⟩
  let b (v : Child P) := β (i v)
  let K := ⋃ v : Child P, closure (O (i v))
  have hK : IsCompact K := isCompact_iUnion fun v => (hO (i v)).2.2.1
  have hKF : Disjoint K F := disjoint_iUnion_left.mpr fun v => (hO (i v)).2.2.2
  have hb (v : Child P) : ContDiff ℝ (⊤ : ℕ∞) (b v) ∧ tsupport (b v) ⊆ K :=
    ⟨hsmooth (i v), (hsupp (i v)).trans
      (subset_closure.trans (subset_iUnion (fun w : Child P => closure (O (i w))) v))⟩
  have hbSep : Pairwise fun v w : Child P => Disjoint (tsupport (b v)) (tsupport (b w)) :=
    fun v w hvw => (hOO (fun h => hvw (Subtype.ext (congrArg (fun u : clusters => u.val) h)))).mono
      ((hsupp (i v)).trans subset_closure) ((hsupp (i w)).trans subset_closure)
  have hplateau (v : clusters) (w : Child P) :
      EqOn (b w) (fun _ => if w.val = v.val then 1 else 0) (W v) := by
    intro x hx
    by_cases hwv : w.val = v.val
    · rw [ite_eq_left hwv]
      change β (i w) x = 1
      rw [show i w = v from Subtype.ext hwv]
      exact hOne v hx
    · rw [ite_eq_right hwv]
      apply image_eq_zero_of_notMem_tsupport
      intro hxs
      exact Set.disjoint_left.mp (hOO (i := i w) (j := v) (fun h => hwv (congrArg Subtype.val h)))
        (subset_closure (hsupp (i w) hxs)) (subset_closure (hWO v (subset_closure hx)))
  refine ⟨b, K, C, ⟨K, hK, hKF, hb, hbSep, ?_⟩, hK, hKF, hC, hb, hbSep, ?_⟩
  · exact fun v hv => ⟨W ⟨v, hv⟩, hW _, hRW ⟨v, hv⟩, hplateau ⟨v, hv⟩⟩
  intro c f
  have hlabels (v : clusters) :
      EqOn f (fun _ => if hv : v.val ∈ P.children then c ⟨v.val, hv⟩ else 0) (W v) := by
    intro x hx
    exact compactMergerLabel_eq_of_plateau b c (fun w => hplateau v w hx)
  have hfK : tsupport f ⊆ K :=
    tsupport_compactMergerLabel_subset b c hK.isClosed (fun v => (hb v).2)
  refine ⟨fun v hv => ⟨W ⟨v, hv⟩, hW _, hRW ⟨v, hv⟩, hlabels ⟨v, hv⟩⟩, ?_,
    ⟨Kᶜ, hK.isClosed.isOpen_compl, fun _ hx h => Set.disjoint_left.mp hKF h hx,
      fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))⟩,
    ContDiff.sum (fun v _ => contDiff_const.mul (hb v).1), hfK, ?_⟩
  · intro m hm
    have hv : connectedComponentIn Ω m.val ∈ clusters := by
      simp only [clusters, mem_ofPred_eq, IsStrictClusterAt, WithTop.coe_lt_coe, Ω]
      exact ⟨m.val, hm, rfl⟩
    exact (hlabels ⟨_, hv⟩).mono ((hball m hm).trans (hRW ⟨_, hv⟩))
  intro x
  have hdiff (v : Child P) := (hb v).1.differentiable (by simp) x
  have hderiv : fderiv ℝ f x = ∑ v, c v • fderiv ℝ (b v) x := by
    change fderiv ℝ (fun y => ∑ v, c v * b v y) x = _
    rw [fderiv_fun_sum (fun v _ => (hdiff v).const_mul (c v))]
    exact Finset.sum_congr rfl fun v _ => fderiv_const_mul (hdiff v) (c v)
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hderiv]
  by_cases hx : ∃ v, x ∈ tsupport (b v)
  · obtain ⟨v, hv⟩ := hx
    rw [Fintype.sum_eq_single v]
    · rw [norm_smul, ← TauCeti.norm_gradient_eq_norm_fderiv]
      have hc : ‖c v‖ ≤ Real.sqrt (∑ w, (c w) ^ 2) := by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun w _ => sq_nonneg (c w))
          (Finset.mem_univ v))
      rw [mul_comm C]
      exact mul_le_mul hc (hbound (i v) x).2 (norm_nonneg _) (Real.sqrt_nonneg _)
    · intro w hw
      rw [fderiv_of_notMem_tsupport ℝ
        (fun h => Set.disjoint_left.mp (hbSep hw) h hv), smul_zero]
  · rw [Finset.sum_eq_zero (fun w _ => by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx ⟨w, h⟩), smul_zero]), norm_zero]
    exact mul_nonneg hC.le (Real.sqrt_nonneg _)

end EyringKramer.Multiwell.Hierarchy

end
