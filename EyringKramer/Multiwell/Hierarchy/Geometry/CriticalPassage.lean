/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import EyringKramer.Multiwell.Hierarchy.Geometry.CommunicationHeight
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.SaddleSideIncidence
import EyringKramer.Multiwell.Hierarchy.Geometry.CriticalCharts
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Geometry.RegularLevels
import EyringKramer.Multiwell.Geometry.Sublevels
import Mathlib.Order.Filter.Bases.Finite
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents

/-! # Closed sublevel pieces and their intersection groups -/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ}

/-- A component of the strict sublevel, with the whole space at the top level. -/
def IsStrictClusterAt (U : MorsePotential d) (t : WithTop ℝ)
    (v : Set (Spectral.Point d)) : Prop :=
  ∃ x, (U.U x : WithTop ℝ) < t ∧
    v = connectedComponentIn {y | (U.U y : WithTop ℝ) < t} x

/-- All designated levels, including the initial all-space stage. -/
def separatingLevels (U : MorsePotential d) : Set (WithTop ℝ) :=
  {t | t = ⊤ ∨ ∃ z, IsSeparatingSaddle U z ∧ t = ↑(U.U z)}

/-- The component closures and singleton level minima in a closed sublevel. -/
def closedSublevelPieces (U : MorsePotential d) (t : ℝ) : Set (Set (Spectral.Point d)) :=
  {A | (∃ v, IsStrictClusterAt U t v ∧ A = closure v) ∨
    ∃ m : Minimum U, U.U m.val = t ∧ A = {m.val}}

/-- A finite closed sublevel is covered by compact component closures and isolated minima. -/
theorem closedSublevel_eq_sUnion_pieces (U : MorsePotential d) (t : ℝ) :
    (closedSublevelPieces U t).Finite ∧
      (∀ A ∈ closedSublevelPieces U t, IsCompact A) ∧
      {x | U.U x ≤ t} = ⋃₀ closedSublevelPieces U t ∧
      ∀ m : Minimum U, U.U m.val = t →
        ∃ O : Set (Spectral.Point d), IsOpen O ∧ m.val ∈ O ∧
          O ∩ {x | U.U x ≤ t} = {m.val} := by
  classical
  let V : Set (Spectral.Point d) := {x | U.U x < t}
  let C : Set (Set (Spectral.Point d)) := {v | IsStrictClusterAt U t v}
  have hC : C = Set.range (fun x : V => connectedComponentIn V x.val) := by
    ext v
    simp only [C, IsStrictClusterAt, mem_ofPred_eq, WithTop.coe_lt_coe, mem_range,
      Subtype.exists, exists_prop, V]
    exact exists_congr fun x => and_congr_right fun _ => eq_comm
  have hfinite : C.Finite := hC ▸ (strict_sublevel_components U t).2.1
  have hcover : ⋃₀ C = V := by
    rw [hC]
    ext x
    constructor
    · rintro ⟨v, ⟨y, rfl⟩, hx⟩
      exact connectedComponentIn_subset _ _ hx
    · intro hx
      exact ⟨connectedComponentIn V x, ⟨⟨x, hx⟩, rfl⟩, mem_connectedComponentIn hx⟩
  have hpieces : closedSublevelPieces U t =
      closure '' C ∪ (fun m : Minimum U => ({m.val} : Set (Spectral.Point d))) ''
        {m | U.U m.val = t} := by
    ext A
    simp only [closedSublevelPieces, mem_ofPred_eq, mem_union, mem_image, C]
    exact or_congr (exists_congr fun v => and_congr_right fun _ => eq_comm)
      (exists_congr fun m => and_congr_right fun _ => eq_comm)
  have hclosure : closure V = ⋃ v ∈ C, closure v := by
    rw [← hcover, hfinite.closure_sUnion]
  have hsub (v : Set (Spectral.Point d)) (hv : v ∈ C) :
      closure v ⊆ {x | U.U x ≤ t} := by
    apply closure_minimal _ (isClosed_le U.smooth.continuous continuous_const)
    obtain ⟨y, _, rfl⟩ := hv
    intro x hx
    exact (WithTop.coe_lt_coe.mp (connectedComponentIn_subset _ _ hx)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpieces]
    exact (hfinite.image closure).union ((Set.toFinite _).image _)
  · intro A hA
    rcases hA with ⟨v, hv, rfl⟩ | ⟨m, _, rfl⟩
    · exact (Geometry.isCompact_sublevel U t).of_isClosed_subset isClosed_closure (hsub v hv)
    · exact isCompact_singleton
  · apply Set.Subset.antisymm
    · intro x hx
      by_cases hxc : x ∈ closure V
      · rw [hclosure] at hxc
        obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxc
        exact mem_sUnion.mpr ⟨closure v, Or.inl ⟨v, hv, rfl⟩, hxv⟩
      · have ht : U.U x = t :=
          le_antisymm hx (le_of_not_gt fun h => hxc (subset_closure h))
        have hmin : IsLocalMin U.U x := by
          have hnot : ¬ ∃ᶠ y in 𝓝 x, y ∈ V :=
            fun h => hxc (mem_closure_iff_frequently.mpr h)
          exact (not_frequently.mp hnot).mono fun y hy => hx.trans (le_of_not_gt hy)
        have hm : x ∈ minima U := by
          simpa only [minima, Set.Finite.mem_toFinset, mem_ofPred_eq] using hmin
        exact mem_sUnion.mpr ⟨{x}, Or.inr ⟨⟨x, hm⟩, ht, rfl⟩, mem_singleton x⟩
    · rintro x ⟨A, hA, hx⟩
      rcases hA with ⟨v, hv, rfl⟩ | ⟨m, hm, rfl⟩
      · exact hsub v hv hx
      · exact (mem_singleton_iff.mp hx) ▸ hm.le
  · intro m hm
    have hmin : IsLocalMin U.U m.val := by
      simpa only [minima, Set.Finite.mem_toFinset, mem_ofPred_eq] using m.property
    obtain ⟨W, hWsub, hWopen, hmW⟩ := mem_nhds_iff.mp hmin
    let F : Set (Spectral.Point d) := {x | fderiv ℝ U.U x = 0 ∧ U.U x ≤ t}
    let O := W ∩ (F \ {m.val})ᶜ
    have hopen : IsOpen O :=
      hWopen.inter
        ((Geometry.finite_critical_sublevel U t).sdiff (t := {m.val})).isClosed.isOpen_compl
    have hmO : m.val ∈ O := ⟨hmW, fun h => h.2 (mem_singleton m.val)⟩
    refine ⟨O, hopen, hmO, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyO, hyt⟩
      have heq : U.U y = U.U m.val := le_antisymm (hyt.trans hm.ge) (hWsub hyO.1)
      have hymin : IsLocalMin U.U y := by
        apply IsMinOn.isLocalMin (s := W) _ (hWopen.mem_nhds hyO.1)
        intro z hz
        exact heq ▸ hWsub hz
      by_contra hy
      exact hyO.2 ⟨⟨hymin.fderiv_eq_zero, hyt⟩, hy⟩
    · intro y hy
      obtain rfl := mem_singleton_iff.mp hy
      exact ⟨hmO, hm.le⟩

/-- A point common to two distinct cluster closures is a separating saddle at their height. -/
theorem mem_closure_inter_iff_separatingEdge {d : ℕ} (U : MorsePotential d) (t : ℝ)
    (v w : Set (Spectral.Point d)) (hv : IsStrictClusterAt U t v) (hw : IsStrictClusterAt U t w)
    (hvw : v ≠ w) (z : Spectral.Point d) :
    z ∈ closure v ∩ closure w ↔
      U.U z = t ∧ (SeparatingEdge U z v w ∨ SeparatingEdge U z w v) := by
  classical
  let V : Set (Spectral.Point d) := {y | U.U y < t}
  have realCluster (s : Set (Spectral.Point d)) (hs : IsStrictClusterAt U t s) :
      ∃ x ∈ V, s = connectedComponentIn V x := by
    change ∃ x, U.U x < t ∧ s = connectedComponentIn {y | U.U y < t} x
    simpa only [IsStrictClusterAt, WithTop.coe_lt_coe] using hs
  have hvV := realCluster v hv
  have hwV := realCluster w hw
  have saddleIncidence (a : IndexOnePoint U) (ha : a.val = z) (ht : U.U z = t) :
      z ∈ closure v ∩ closure w ↔ SeparatingEdge U z v w ∨ SeparatingEdge U z w v := by
    obtain ⟨_, _, _, vneg, vpos, _, _, _, _, _, _, _, _, _, _, _, _, _, hclosure, hedge, _⟩ :=
      saddleSideIncidence U a
    have hv' : ∃ x ∈ {y | U.U y < U.U a.val},
        v = connectedComponentIn {y | U.U y < U.U a.val} x := by
      simpa only [ha, ht] using hvV
    have hw' : ∃ x ∈ {y | U.U y < U.U a.val},
        w = connectedComponentIn {y | U.U y < U.U a.val} x := by
      simpa only [ha, ht] using hwV
    rw [← ha, mem_inter_iff, hclosure v hv', hclosure w hw', hedge v w, hedge w v]
    constructor
    · rintro ⟨hv' | hv', hw' | hw'⟩
      · exact (hvw (hv'.trans hw'.symm)).elim
      · exact Or.inl ⟨hv', hw', fun h => hvw (hv'.trans (h.trans hw'.symm))⟩
      · exact Or.inr ⟨hw', hv', fun h => hvw (hv'.trans (h.symm.trans hw'.symm))⟩
      · exact (hvw (hv'.trans hw'.symm)).elim
    · rintro (⟨hv', hw', _⟩ | ⟨hw', hv', _⟩)
      · exact ⟨Or.inl hv', Or.inr hw'⟩
      · exact ⟨Or.inr hv', Or.inl hw'⟩
  constructor
  · intro hz
    obtain ⟨x, _, hvEq⟩ := hvV
    obtain ⟨y, _, hwEq⟩ := hwV
    have hvSub : v ⊆ V := hvEq ▸ connectedComponentIn_subset V x
    have hwSub : w ⊆ V := hwEq ▸ connectedComponentIn_subset V y
    have hshared {p : Spectral.Point d} (hpv : p ∈ v) (hpw : p ∈ w) : False := by
      rw [hvEq] at hpv
      rw [hwEq] at hpw
      exact hvw (hvEq.trans ((connectedComponentIn_eq hpv).trans
        ((connectedComponentIn_eq hpw).symm.trans hwEq.symm)))
    have hle : U.U z ≤ t :=
      closure_minimal (fun p hp => (show U.U p < t from hvSub hp).le)
        (isClosed_le U.smooth.continuous continuous_const) hz.1
    have ht : U.U z = t := by
      refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
      have hzv : z ∈ v := by
        rw [hvEq, ← closure_connectedComponentIn_inter_self]
        exact ⟨hvEq ▸ hz.1, hlt⟩
      have hzw : z ∈ w := by
        rw [hwEq, ← closure_connectedComponentIn_inter_self]
        exact ⟨hwEq ▸ hz.2, hlt⟩
      exact hshared hzv hzw
    -- Any neighborhood meets both clusters, so its lower set cannot be preconnected.
    have hnotPreconnected (W : Set (Spectral.Point d)) (hW : W ∈ 𝓝 z) :
        ¬ IsPreconnected (W ∩ V) := by
      intro hpre
      obtain ⟨p, hpW, hpv⟩ := mem_closure_iff_nhds.mp hz.1 W hW
      obtain ⟨q, hqW, hqw⟩ := mem_closure_iff_nhds.mp hz.2 W hW
      have hsub := hpre.subset_connectedComponentIn ⟨hpW, hvSub hpv⟩ inter_subset_right
      have hp : connectedComponentIn V p = v :=
        (connectedComponentIn_eq (hvEq ▸ hpv)).symm.trans hvEq.symm
      exact hshared (hp ▸ hsub ⟨hqW, hwSub hqw⟩) hqw
    have hcrit : fderiv ℝ U.U z = 0 := by
      by_contra hreg
      obtain ⟨_, _, _, _, _, W, hW, _, _, hconn, _⟩ :=
        (Geometry.regular_point_and_component_geometry U.U U.smooth).1 t z ht hreg
      exact hnotPreconnected W hW hconn.isPreconnected
    let index := ((hessianMatrix U.U U.smooth z).charpoly.roots.filter (· < 0)).card
    have hindex : index = 1 := by
      by_contra hne
      obtain ⟨W, hW, hzW, hempty, _, hconn, _⟩ := critical_local_lower_components U z hcrit
      apply hnotPreconnected W (hW.mem_nhds hzW)
      by_cases hzero : index = 0
      · have hEmpty : W ∩ V = ∅ := by simpa only [ht] using hempty hzero
        rw [hEmpty]
        exact isPreconnected_empty
      · have hgt : 1 < index := by omega
        simpa only [ht] using (hconn hgt).isPreconnected
    exact ⟨ht, (saddleIncidence ⟨z, hcrit, hindex⟩ rfl ht).mp hz⟩
  · rintro ⟨ht, hedge⟩
    have hindexOne : ∃ a : IndexOnePoint U, a.val = z := by
      rcases hedge with ⟨a, ha, _⟩ | ⟨a, ha, _⟩ <;> exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hindexOne
    exact (saddleIncidence a ha ht).mpr hedge

/-- At a given height, adjacency forgets orientation and retains a saddle witness. -/
def separatingAdjacent (U : MorsePotential d) (t : ℝ)
    (v w : Set (Spectral.Point d)) : Prop :=
  ∃ z, U.U z = t ∧ (SeparatingEdge U z v w ∨ SeparatingEdge U z w v)

/-- A group is the union of the pieces reachable by a chain of intersections. -/
def closedSublevelGroups (U : MorsePotential d) (t : ℝ) : Set (Set (Spectral.Point d)) :=
  let pieces := closedSublevelPieces U t
  let meets := fun A B : pieces => (A.val ∩ B.val).Nonempty
  Set.range fun A : pieces =>
    ⋃ B : pieces, ⋃ _ : Relation.ReflTransGen meets A B, B.val

/-- The compact intersection groups have disjoint open neighborhoods covering a higher sublevel. -/
theorem exists_closedSublevel_group_neighbourhoods (U : MorsePotential d) (T : ℝ) :
    (closedSublevelGroups U T).Finite ∧
      (∀ A ∈ closedSublevelGroups U T, IsCompact A) ∧
      (closedSublevelGroups U T).Pairwise Disjoint ∧
      ∃ O : closedSublevelGroups U T → Set (Spectral.Point d),
        (∀ A, IsOpen (O A) ∧ A.val ⊆ O A) ∧
        (∀ A B, A ≠ B → Disjoint (O A) (O B)) ∧
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ {x | U.U x ≤ T + η} ⊆ ⋃ A, O A := by
  classical
  obtain ⟨hfinite, hcompact, hcover, _⟩ := closedSublevel_eq_sUnion_pieces U T
  let P := closedSublevelPieces U T
  let meets := fun A B : P => (A.val ∩ B.val).Nonempty
  let group := fun A : P => ⋃ B : P, ⋃ _ : Relation.ReflTransGen meets A B, B.val
  let : Fintype P := hfinite.fintype
  have : Std.Symm meets := ⟨fun _ _ ⟨x, hx, hy⟩ => ⟨x, hy, hx⟩⟩
  have hgroup_eq {A B : P} (h : Relation.ReflTransGen meets A B) :
      group A = group B := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨C, (symm h).trans hC, hxC⟩
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨C, h.trans hC, hxC⟩
  have hgroups : closedSublevelGroups U T = Set.range group := rfl
  have hGfinite : (closedSublevelGroups U T).Finite := by
    rw [hgroups]
    exact Set.finite_range group
  have hGcompact : ∀ A ∈ closedSublevelGroups U T, IsCompact A := by
    rintro A ⟨B, rfl⟩
    exact isCompact_iUnion fun C => isCompact_iUnion fun _ => hcompact C.val C.property
  have hGdisjoint : (closedSublevelGroups U T).Pairwise Disjoint := by
    rintro A ⟨B, rfl⟩ C ⟨D, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x hxB hxD
    obtain ⟨E, hBE, hxE⟩ := mem_iUnion₂.mp hxB
    obtain ⟨F, hDF, hxF⟩ := mem_iUnion₂.mp hxD
    exact hne (hgroup_eq (hBE.trans
      ((Relation.ReflTransGen.single ⟨x, hxE, hxF⟩).trans (symm hDF))))
  let : Fintype (closedSublevelGroups U T) := hGfinite.fintype
  have hsep : Pairwise fun A B : closedSublevelGroups U T =>
      Disjoint (𝓝ˢ A.val) (𝓝ˢ B.val) := by
    intro A B hne
    exact disjoint_nhdsSet_nhdsSet (hGcompact A.val A.property).isClosed
      (hGcompact B.val B.property).isClosed
      (hGdisjoint A.property B.property (fun h => hne (Subtype.ext h)))
  obtain ⟨O, hO, hOdisjoint⟩ := hsep.exists_mem_filter_basis_of_disjoint
    (fun A => hasBasis_nhdsSet A.val)
  refine ⟨hGfinite, hGcompact, hGdisjoint, O, hO, fun A B h => hOdisjoint h, ?_⟩
  have hcovered : {x | U.U x ≤ T} ⊆ ⋃ A, O A := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨A, hA, hxA⟩ := hx
    let B : P := ⟨A, hA⟩
    let G : closedSublevelGroups U T := ⟨group B, ⟨B, rfl⟩⟩
    exact mem_iUnion.mpr ⟨G, (hO G).2 (mem_iUnion₂.mpr ⟨B, .refl, hxA⟩)⟩
  let K := {x | U.U x ≤ T + 1} ∩ (⋃ A, O A)ᶜ
  have hK : IsCompact K := (Geometry.isCompact_sublevel U (T + 1)).inter_right
    (isOpen_iUnion (fun A => (hO A).1)).isClosed_compl
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' U.smooth.continuous.continuousOn
    (a := T) (fun x hx => lt_of_not_ge (fun h => hx.2 (hcovered h)))
  let η := min 1 ((b - T) / 2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos (sub_pos.mpr hb))
  have hη_le : η ≤ 1 := min_le_left _ _
  refine ⟨η, hη, hη_le, ?_⟩
  intro x hx
  change U.U x ≤ T + η at hx
  by_contra houtside
  have hxK : x ∈ K := ⟨hx.trans (add_le_add_right hη_le T), houtside⟩
  have hb' := hbound x hxK
  have hη' : η ≤ (b - T) / 2 := min_le_right _ _
  linarith only [hb, hb', hη', hx]

private theorem strictCluster_eq_component_of_mem_closure {U : MorsePotential d} {t : ℝ}
    {v : Set (Spectral.Point d)} (hv : IsStrictClusterAt U t v)
    {x : Spectral.Point d} (hx : x ∈ closure v) (hxt : U.U x < t) :
    v = connectedComponentIn {y | U.U y < t} x := by
  obtain ⟨y, _, hv⟩ := hv
  simp only [WithTop.coe_lt_coe] at hv
  have hxv : x ∈ v := by
    rw [hv, ← closure_connectedComponentIn_inter_self]
    exact ⟨hv ▸ hx, hxt⟩
  exact hv.trans (connectedComponentIn_eq (hv ▸ hxv))

private theorem closedPiece_chain_to_separating {U : MorsePotential d} {t : ℝ}
    {v : Set (Spectral.Point d)} (hv : IsStrictClusterAt U t v)
    (B : closedSublevelPieces U t)
    (hB : Relation.ReflTransGen (fun A B : closedSublevelPieces U t =>
      (A.val ∩ B.val).Nonempty) ⟨closure v, Or.inl ⟨v, hv, rfl⟩⟩ B) :
    ∃ w, IsStrictClusterAt U t w ∧ B.val = closure w ∧
      Relation.ReflTransGen (separatingAdjacent U t) v w := by
  induction hB with
  | refl => exact ⟨v, hv, rfl, .refl⟩
  | @tail B C _ hBC ih =>
    obtain ⟨w, hw, hB, hchain⟩ := ih
    rcases C.property with ⟨s, hs, hC⟩ | ⟨m, hm, hC⟩
    · refine ⟨s, hs, hC, ?_⟩
      by_cases hws : w = s
      · exact hws ▸ hchain
      · obtain ⟨z, hzB, hzC⟩ := hBC
        have hz : z ∈ closure w ∩ closure s := ⟨hB ▸ hzB, hC ▸ hzC⟩
        exact hchain.tail ⟨z, (mem_closure_inter_iff_separatingEdge U t w s hw hs hws z).mp
          hz⟩
    · obtain ⟨z, hzB, hzC⟩ := hBC
      have hzm : z = m.val := mem_singleton_iff.mp (hC ▸ hzC)
      have hmcl : m.val ∈ closure w := hzm ▸ (hB ▸ hzB)
      have hmin : IsLocalMin U.U m.val := by
        simpa only [minima, Set.Finite.mem_toFinset, mem_ofPred_eq] using m.property
      obtain ⟨y, _, hw⟩ := hw
      have hsub : w ⊆ {x | U.U x < t} := by
        intro x hx
        exact WithTop.coe_lt_coe.mp (connectedComponentIn_subset _ _ (hw ▸ hx))
      obtain ⟨x, hxmin, hxw⟩ := mem_closure_iff_nhds.mp hmcl
        {x | U.U m.val ≤ U.U x} hmin
      have hxmin' : U.U m.val ≤ U.U x := hxmin
      rw [hm] at hxmin'
      exact ((hsub hxw).not_ge hxmin').elim

/-- At the communication height the endpoint clusters join through separating saddles. -/
theorem communicationHeight_joins_at_closedLevel {d : ℕ} {U : MorsePotential d}
    (m n : Minimum U) (hmn : m ≠ n) :
    let T := communicationHeight m n hmn;
    ∃ v w : Set (Spectral.Point d), IsStrictClusterAt U T v ∧ IsStrictClusterAt U T w ∧
      m.val ∈ v ∧ n.val ∈ w ∧ v ≠ w ∧ closure v ∈ closedSublevelPieces U T ∧
      closure w ∈ closedSublevelPieces U T ∧
      (∃ G ∈ closedSublevelGroups U T, closure v ⊆ G ∧ closure w ⊆ G) ∧
      Relation.ReflTransGen (separatingAdjacent U T) v w ∧
      (T : WithTop ℝ) ∈ separatingLevels U := by
  classical
  dsimp only
  let T := communicationHeight m n hmn
  let V := {x | U.U x < T}
  let v := connectedComponentIn V m.val
  let w := connectedComponentIn V n.val
  obtain ⟨_, _, hmT, hnT, hthreshold⟩ := communication_height_strict_threshold m n hmn
  have hv : IsStrictClusterAt U T v := by
    exact ⟨m.val, WithTop.coe_lt_coe.mpr hmT, by simp only [WithTop.coe_lt_coe]; rfl⟩
  have hw : IsStrictClusterAt U T w := by
    exact ⟨n.val, WithTop.coe_lt_coe.mpr hnT, by simp only [WithTop.coe_lt_coe]; rfl⟩
  have hmv : m.val ∈ v := mem_connectedComponentIn hmT
  have hnw : n.val ∈ w := mem_connectedComponentIn hnT
  have hvw : v ≠ w := by
    intro heq
    have hnV : n.val ∈ v := by rw [heq]; exact hnw
    exact (lt_irrefl T) ((hthreshold T).mp ⟨hmT, hnV⟩)
  have hcv : closure v ∈ closedSublevelPieces U T := Or.inl ⟨v, hv, rfl⟩
  have hcw : closure w ∈ closedSublevelPieces U T := Or.inl ⟨w, hw, rfl⟩
  let P := closedSublevelPieces U T
  let meets := fun A B : P => (A.val ∩ B.val).Nonempty
  let group := fun A : P => ⋃ B : P, ⋃ _ : Relation.ReflTransGen meets A B, B.val
  let A : P := ⟨closure v, hcv⟩
  let B : P := ⟨closure w, hcw⟩
  let G : closedSublevelGroups U T := ⟨group A, ⟨A, rfl⟩⟩
  let H : closedSublevelGroups U T := ⟨group B, ⟨B, rfl⟩⟩
  have hA : closure v ⊆ G.val := fun _ hx => mem_iUnion₂.mpr ⟨A, .refl, hx⟩
  have hB : closure w ⊆ H.val := fun _ hx => mem_iUnion₂.mpr ⟨B, .refl, hx⟩
  obtain ⟨_, _, _, O, hO, hdisj, η, hη, _, hcover⟩ :=
    exists_closedSublevel_group_neighbourhoods U T
  let C := connectedComponentIn {x | U.U x < T + η} m.val
  have hnC : n.val ∈ C := (hthreshold (T + η)).mpr (lt_add_of_pos_right T hη) |>.2
  have hmC : m.val ∈ C := mem_connectedComponentIn (hmT.trans
    (lt_add_of_pos_right T hη))
  have hCsub : C ⊆ ⋃ K, O K := by
    intro x hx
    have hxt : U.U x < T + η := connectedComponentIn_subset _ _ hx
    exact hcover hxt.le
  have hCG : C ⊆ O G := isPreconnected_connectedComponentIn.subset_of_subset_iUnion
    (fun K => (hO K).1) (fun _ _ h => hdisj _ _ h) hCsub
    ⟨m.val, hmC, (hO G).2 (hA (subset_closure hmv))⟩
  have hGH : G = H := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj G H hne) (hCG hnC)
      ((hO H).2 (hB (subset_closure hnw)))
  have hnG : n.val ∈ G.val := hGH ▸ hB (subset_closure hnw)
  obtain ⟨D, hAD, hnD⟩ := mem_iUnion₂.mp hnG
  obtain ⟨s, hs, hD, hchain⟩ := closedPiece_chain_to_separating hv D hAD
  have hsw : s = w := strictCluster_eq_component_of_mem_closure hs (hD ▸ hnD) hnT
  have hchain' : Relation.ReflTransGen (separatingAdjacent U T) v w := hsw ▸ hchain
  have hlevel : (T : WithTop ℝ) ∈ separatingLevels U := by
    obtain heq | ⟨s, ⟨z, hz, he⟩, _⟩ := hchain'.cases_head
    · exact (hvw heq).elim
    · refine Or.inr ⟨z, ?_, congrArg (fun r : ℝ => (r : WithTop ℝ)) hz.symm⟩
      rcases he with he | he
      · exact ⟨v, s, he⟩
      · exact ⟨s, v, he⟩
  refine ⟨v, w, hv, hw, hmv, hnw, hvw, hcv, hcw, ?_, hchain', hlevel⟩
  exact ⟨G.val, G.property, hA, fun x hx => hGH ▸ hB hx⟩

end EyringKramer.Multiwell.Hierarchy

end
