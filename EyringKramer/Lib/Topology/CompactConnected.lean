/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff

/-! # Directed intersections of compact connected sets

A downward directed intersection of compact connected sets in a Hausdorff space is
compact and connected.
-/

public section

open Set

namespace EyringKramer

/-- The intersection of a nonempty index family of compact connected sets in a Hausdorff
space is compact and connected if the family is directed downward by inclusion. -/
theorem isConnected_iInter_of_directed_isCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] {ι : Type*} [Nonempty ι] {K : ι → Set X}
    (hdir : Directed (fun s t => t ⊆ s) K) (hK : ∀ i, IsCompact (K i))
    (hconn : ∀ i, IsConnected (K i)) :
    IsCompact (⋂ i, K i) ∧ IsConnected (⋂ i, K i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hclosed : IsClosed (⋂ i, K i) := isClosed_iInter fun i => (hK i).isClosed
  have hcompact : IsCompact (⋂ i, K i) :=
    (hK i₀).of_isClosed_subset hclosed (iInter_subset K i₀)
  refine ⟨hcompact, ?_, ?_⟩
  · exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir
      (fun i => (hconn i).nonempty) hK (fun i => (hK i).isClosed)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hclosed]
  intro a b ha hb hcover hab
  -- The two closed pieces of the intersection have disjoint open neighbourhoods.
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hcompact.inter_right ha)
      (hcompact.inter_right hb) (hab.mono inter_subset_right inter_subset_right)
  have hcover' : (⋂ i, K i) ⊆ u ∪ v := by
    intro x hx
    rcases hcover hx with hxa | hxb
    · exact Or.inl (hau ⟨hx, hxa⟩)
    · exact Or.inr (hbv ⟨hx, hxb⟩)
  -- Compactness and directedness put one entire member inside these neighbourhoods.
  have hdisj : Disjoint (K i₀ \ (u ∪ v)) (⋂ i, K i) := by
    exact disjoint_left.2 fun x hx hxK => hx.2 (hcover' hxK)
  obtain ⟨j, hj⟩ := ((hK i₀).diff (hu.union hv)).elim_directed_family_closed K
    (fun i => (hK i).isClosed) hdisj hdir
  obtain ⟨k, hki₀, hkj⟩ := hdir i₀ j
  have hkcover : K k ⊆ u ∪ v := by
    intro x hx
    by_contra hxuv
    exact disjoint_left.1 hj ⟨hki₀ hx, hxuv⟩ (hkj hx)
  have hksep : K k ∩ (u ∩ v) = ∅ := by
    rw [huv.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.1 (hconn k).isPreconnected
    u v hu hv hkcover hksep with hku | hkv
  · left
    intro x hx
    rcases hcover hx with hxa | hxb
    · exact hxa
    · exact False.elim (disjoint_left.1 huv (hku (mem_iInter.1 hx k)) (hbv ⟨hx, hxb⟩))
  · right
    intro x hx
    rcases hcover hx with hxa | hxb
    · exact False.elim (disjoint_left.1 huv (hau ⟨hx, hxa⟩) (hkv (mem_iInter.1 hx k)))
    · exact hxb

end EyringKramer
