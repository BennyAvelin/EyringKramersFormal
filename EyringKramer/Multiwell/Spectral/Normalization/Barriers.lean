/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
import EyringKramer.Multiwell.Spectral.Normalization.Geometry
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Foundations.Indexing
import Mathlib.Topology.Algebra.Module.LocallyConvex
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels

/-! # Transport of communication barriers under a constant potential shift -/

public section

open Set

namespace EyringKramer.Multiwell.Spectral.Normalization

private theorem shifted_path_sup {d : ℕ} {U : MorsePotential d} (c : ℝ)
    {x y : Point d} (γ : Path x y) :
    sSup ((fun z => U.U z - c) '' range γ) = sSup (U.U '' range γ) - c := by
  have h := (OrderIso.addRight (-c)).map_csSup'
    (⟨_, mem_image_of_mem U.U γ.source_mem_range⟩ : (U.U '' range γ).Nonempty)
    ((isCompact_range γ.continuous).image U.smooth.continuous).bddAbove
  simpa only [OrderIso.addRight_apply, ← image_comp, Function.comp_def, sub_eq_add_neg]
    using h.symm

private theorem path_heights_bddBelow {d : ℕ} (U : MorsePotential d)
    {x y : Point d} (S : Set (Path x y)) :
    BddBelow ((fun γ : Path x y => sSup (U.U '' range γ)) '' S) := by
  refine ⟨U.U x, ?_⟩
  rintro _ ⟨γ, _, rfl⟩
  exact le_csSup ((isCompact_range γ.continuous).image U.smooth.continuous).bddAbove
    (mem_image_of_mem U.U γ.source_mem_range)

private theorem shifted_path_inf {d : ℕ} {U : MorsePotential d} (c : ℝ)
    {x y : Point d} (S : Set (Path x y)) (hne : S.Nonempty) :
    sInf ((fun γ : Path x y => sSup ((fun z => U.U z - c) '' range γ)) '' S) =
      sInf ((fun γ : Path x y => sSup (U.U '' range γ)) '' S) - c := by
  simp_rw [shifted_path_sup c]
  have h := (OrderIso.addRight (-c)).map_csInf' (hne.image _)
    (path_heights_bddBelow U S)
  simpa only [OrderIso.addRight_apply, ← image_comp, Function.comp_def, sub_eq_add_neg]
    using h.symm

private theorem cluster_paths_nonempty {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {v : Set (Point d)} (hv : IsCluster L v)
    {x y : Point d} (hx : x ∈ v) (hy : y ∈ v) :
    {γ : Path x y | MapsTo γ univ v}.Nonempty := by
  obtain ⟨γ, hγ⟩ := Interfaces.cluster_joinedIn hv hx hy
  exact ⟨γ, fun t _ => hγ t⟩

private theorem shifted_target_inf {d : ℕ} {U : MorsePotential d} (c : ℝ)
    (B : Set (Point d)) (hB : B.Nonempty) (x : Point d) :
    sInf {r : ℝ | ∃ y ∈ B, ∃ γ : Path x y,
      r = sSup ((fun z => U.U z - c) '' range γ)} =
    sInf {r : ℝ | ∃ y ∈ B, ∃ γ : Path x y, r = sSup (U.U '' range γ)} - c := by
  let S := {r : ℝ | ∃ y ∈ B, ∃ γ : Path x y, r = sSup (U.U '' range γ)}
  have hn : S.Nonempty := by
    obtain ⟨y, hy⟩ := hB
    let γ : Path x y := PathConnectedSpace.somePath x y
    exact ⟨_, y, hy, γ, rfl⟩
  have hb : BddBelow S := by
    refine ⟨U.U x, ?_⟩
    rintro _ ⟨y, _, γ, rfl⟩
    exact le_csSup ((isCompact_range γ.continuous).image U.smooth.continuous).bddAbove
      (mem_image_of_mem U.U γ.source_mem_range)
  have heq : {r : ℝ | ∃ y ∈ B, ∃ γ : Path x y,
      r = sSup ((fun z => U.U z - c) '' range γ)} = (fun r => r - c) '' S := by
    ext r
    constructor
    · rintro ⟨y, hy, γ, rfl⟩
      exact ⟨_, ⟨y, hy, γ, rfl⟩, (shifted_path_sup c γ).symm⟩
    · rintro ⟨r, ⟨y, hy, γ, rfl⟩, rfl⟩
      exact ⟨y, hy, γ, (shifted_path_sup (U := U) c γ).symm⟩
  rw [heq]
  exact ((OrderIso.subRight c).map_csInf' hn hb).symm

private theorem shifted_slow_mem {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (A : MinimumBalls L) (Ahat : MinimumBalls Lhat)
    (em : ↥A.minima ≃ ↥Ahat.minima) (hm : ∀ m, (em m).val = m.val)
    (G : ClusterGraph L) (Ghat : ClusterGraph Lhat) (D : Finset (Set (Point d)))
    (ev : FreeVertex G D ≃ FreeVertex Ghat D) (hv : ∀ v, (ev v).val.val = v.val.val)
    (v : FreeVertex G D) :
    ev v ∈ slowVertices Ghat Ahat D 0 ↔ v ∈ slowVertices G A D c := by
  classical
  simp only [slowVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hmv, hmU⟩
    obtain ⟨m, rfl⟩ := em.surjective m
    rw [hm m, hv v] at hmv
    rw [hU, hm m, sub_eq_zero] at hmU
    exact ⟨m, hmv, hmU⟩
  · rintro ⟨m, hmv, hmU⟩
    refine ⟨em m, ?_, ?_⟩
    · rw [hm m, hv v]
      exact hmv
    · simp only [hU, hm m, hmU, sub_self]

private theorem shifted_fast_mem {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (A : MinimumBalls L) (Ahat : MinimumBalls Lhat)
    (em : ↥A.minima ≃ ↥Ahat.minima) (hm : ∀ m, (em m).val = m.val)
    (G : ClusterGraph L) (Ghat : ClusterGraph Lhat) (hV : Ghat.V = G.V)
    (D : Finset (Set (Point d))) (htarget : targetSet Ahat D = targetSet A D)
    (m : ↥A.minima) :
    em m ∈ fastMinima Ghat Ahat D 0 ↔ m ∈ fastMinima G A D c := by
  classical
  simp only [fastMinima, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((em m).val ∉ targetSet Ahat D ∧
    ¬ (Uhat.U (em m).val = 0 ∧ ∃ v ∈ Ghat.V, v ∉ D ∧ (em m).val ∈ v)) ↔ _
  rw [htarget, hm m, hU, sub_eq_zero, hV]
  rfl

/-- Constant shifts translate absolute barriers and preserve relative climbs. -/
theorem shifted_barriers {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (G : ClusterGraph L) (Ghat : ClusterGraph Lhat) (hV : Ghat.V = G.V)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty) (hDhat : D ⊆ Ghat.V)
    (ev : ↥G.V ≃ ↥Ghat.V) (hv : ∀ v, (ev v).val = v.val)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (refhat : ∀ v : ↥Ghat.V, EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat v.val)
    (hrefpoint : ∀ v, (refhat (ev v)).val.val = (ref v).val.val) :
    ∃ hrefhat : ∀ v m, Uhat.U (refhat v).val.val ≤
      Uhat.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat v.val).val.val,
      (∀ m, targetBarrier Ghat Ahat D hDhat hne (em m) =
        targetBarrier G A D hD hne m - c) ∧
      (∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
        (mhat : EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat (ev v).val),
        mhat.val.val = m.val.val →
        EyringKramer.Multiwell.Comparison.referencePathHeight (ev v) mhat (refhat (ev v)) =
          EyringKramer.Multiwell.Comparison.referencePathHeight v m (ref v) - c) ∧
      (∀ v, EyringKramer.Multiwell.Comparison.referenceClimb (ev v) (refhat (ev v)) =
        EyringKramer.Multiwell.Comparison.referenceClimb v (ref v)) ∧
      fastBarrier Ghat Ahat D hDhat hne 0 refhat hrefhat =
        fastBarrier G A D hD hne c ref href := by
  classical
  have htarget : targetSet Ahat D = targetSet A D :=
    ((shifted_clusters_targets c Uhat hU Lhat hL).2.2 A Ahat em hm hr D).1
  let ec (v : ↥G.V) :
      EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val ≃
        EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat (ev v).val :=
    em.subtypeEquiv fun m => by rw [hm m, hv v]
  have hec (v : ↥G.V) (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val) :
      (ec v m).val.val = m.val.val := hm m.val
  have hlowest : ∀ v m, Uhat.U (refhat v).val.val ≤
      Uhat.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat v.val).val.val := by
    intro v m
    obtain ⟨v, rfl⟩ := ev.surjective v
    obtain ⟨m, rfl⟩ := (ec v).surjective m
    rw [hU, hrefpoint v, hec v m]
    exact sub_le_sub_right (href v m) c
  have hbarrier : ∀ m, targetBarrier Ghat Ahat D hDhat hne (em m) =
      targetBarrier G A D hD hne m - c := by
    intro m
    have hneTarget : (targetSet A D).Nonempty := by
      obtain ⟨v, hvD⟩ := hne
      let w : ↥G.V := ⟨v, hD hvD⟩
      refine ⟨(ref w).val.val, ?_⟩
      rw [mem_targetSet]
      exact ⟨(ref w).val, ⟨v, hvD, (ref w).property⟩,
        Metric.mem_closedBall_self (A.radius_pos _).le⟩
    change sInf {r : ℝ | ∃ y ∈ targetSet Ahat D, ∃ γ : Path (em m).val y,
      r = sSup (Uhat.U '' range γ)} = _
    rw [htarget, hm m, hU]
    exact shifted_target_inf c (targetSet A D) hneTarget m.val
  have hpath : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
      (mhat : EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat (ev v).val),
      mhat.val.val = m.val.val →
      EyringKramer.Multiwell.Comparison.referencePathHeight (ev v) mhat (refhat (ev v)) =
        EyringKramer.Multiwell.Comparison.referencePathHeight v m (ref v) - c := by
    intro v m mhat hpoint
    unfold EyringKramer.Multiwell.Comparison.referencePathHeight
    rw [hpoint, hrefpoint v, hv v, hU]
    exact shifted_path_inf c _
      (cluster_paths_nonempty (G.vertex_cluster v.val v.property) m.property (ref v).property)
  have hclimb : ∀ v, EyringKramer.Multiwell.Comparison.referenceClimb
      (ev v) (refhat (ev v)) =
      EyringKramer.Multiwell.Comparison.referenceClimb v (ref v) := by
    intro v
    unfold EyringKramer.Multiwell.Comparison.referenceClimb
    congr 1
    rw [← (ec v).surjective.range_comp]
    apply congrArg range
    funext m
    change EyringKramer.Multiwell.Comparison.referencePathHeight
      (ev v) (ec v m) (refhat (ev v)) - Uhat.U (ec v m).val.val = _
    rw [hpath v m (ec v m) (hec v m), hU, hec v m]
    exact sub_sub_sub_cancel_right _ _ _
  let ef : FreeVertex G D ≃ FreeVertex Ghat D :=
    ev.subtypeEquiv fun v => by rw [hv v]
  have hslow := shifted_slow_mem c Uhat hU Lhat A Ahat em hm G Ghat D ef
    (fun w => hv w.val)
  let es : ↥(slowVertices G A D c) ≃ ↥(slowVertices Ghat Ahat D 0) :=
    ef.subtypeEquiv fun v => (hslow v).symm
  have hes (v : ↥(slowVertices G A D c)) :
      (es v).val.val.val = v.val.val.val := hv v.val.val
  have hfast := shifted_fast_mem c Uhat hU Lhat A Ahat em hm G Ghat hV D htarget
  have hslowRange :
      range (fun v : ↥(slowVertices Ghat Ahat D 0) =>
        EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (refhat v.val.val)) =
      range (fun v : ↥(slowVertices G A D c) =>
        EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val)) := by
    rw [← es.surjective.range_comp]
    apply congrArg range
    funext v
    exact hclimb v.val.val
  have houtside (m : ↥A.minima) :
      (∀ v : ↥(slowVertices Ghat Ahat D 0), (em m).val ∉ v.val.val.val) ↔
        (∀ v : ↥(slowVertices G A D c), m.val ∉ v.val.val.val) := by
    constructor
    · intro h v
      simpa only [hm m, hes v] using h (es v)
    · intro h v
      obtain ⟨v, rfl⟩ := es.surjective v
      simpa only [hm m, hes v] using h v
  have hfastSet :
      {r : ℝ | ∃ m ∈ fastMinima Ghat Ahat D 0,
        (∀ v : ↥(slowVertices Ghat Ahat D 0), m.val ∉ v.val.val.val) ∧
          r = targetBarrier Ghat Ahat D hDhat hne m - Uhat.U m.val} =
      {r : ℝ | ∃ m ∈ fastMinima G A D c,
        (∀ v : ↥(slowVertices G A D c), m.val ∉ v.val.val.val) ∧
          r = targetBarrier G A D hD hne m - U.U m.val} := by
    ext r
    constructor
    · rintro ⟨m, hmfast, hmout, hr⟩
      obtain ⟨m, rfl⟩ := em.surjective m
      refine ⟨m, (hfast m).mp hmfast, (houtside m).mp hmout, ?_⟩
      rw [hbarrier m, hU, hm m, sub_sub_sub_cancel_right] at hr
      exact hr
    · rintro ⟨m, hmfast, hmout, hr⟩
      refine ⟨em m, (hfast m).mpr hmfast, (houtside m).mpr hmout, ?_⟩
      rw [hbarrier m, hU, hm m, sub_sub_sub_cancel_right]
      exact hr
  refine ⟨hlowest, hbarrier, hpath, hclimb, ?_⟩
  change max (sSup ({0} ∪ range (fun v : ↥(slowVertices Ghat Ahat D 0) =>
      EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (refhat v.val.val))))
    (sSup ({0} ∪ _)) =
    max (sSup ({0} ∪ range (fun v : ↥(slowVertices G A D c) =>
      EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val))))
    (sSup ({0} ∪ _))
  rw [hslowRange, hfastSet]

/-- Transport the supplied reference minima through point-preserving equivalences. -/
theorem exists_transported_references {d : ℕ} {U Uhat : MorsePotential d}
    {L : CommonHeight U} {Lhat : CommonHeight Uhat}
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat)
    (G : ClusterGraph L) (Ghat : ClusterGraph Lhat)
    (em : ↥A.minima ≃ ↥Ahat.minima) (hm : ∀ m, (em m).val = m.val)
    (ev : ↥G.V ≃ ↥Ghat.V) (hv : ∀ v, (ev v).val = v.val)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val) :
    ∃ refhat : ∀ v : ↥Ghat.V,
        EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat v.val,
      ∀ v, (refhat (ev v)).val.val = (ref v).val.val := by
  let refhat (v : ↥Ghat.V) :
      EyringKramer.Multiwell.Comparison.ClusterMinimum Ahat v.val :=
    ⟨em (ref (ev.symm v)).val, by
      have hv' : (ev.symm v).val = v.val :=
        (hv (ev.symm v)).symm.trans (congrArg Subtype.val (ev.apply_symm_apply v))
      rw [hm, ← hv']
      exact (ref (ev.symm v)).property⟩
  refine ⟨refhat, fun v => ?_⟩
  change (em (ref (ev.symm (ev v))).val).val = _
  rw [ev.symm_apply_apply, hm]

/-- A constant potential shift preserves both hypotheses and the slow/fast partition. -/
theorem shifted_conditions {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (G : ClusterGraph L) (Ghat : ClusterGraph Lhat) (hV : Ghat.V = G.V)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty) (hDhat : D ⊆ Ghat.V)
    (ev : FreeVertex G D ≃ FreeVertex Ghat D) (hv : ∀ v, (ev v).val.val = v.val.val) :
    (DepthCondition Ghat Ahat D 0 ↔ DepthCondition G A D c) ∧
    (PathCondition Ghat Ahat D hDhat hne 0 ↔ PathCondition G A D hD hne c) ∧
    (∀ v, ev v ∈ slowVertices Ghat Ahat D 0 ↔ v ∈ slowVertices G A D c) ∧
    (∀ v, ev v ∈ relayVertices Ghat Ahat D 0 ↔ v ∈ relayVertices G A D c) ∧
    (∀ m, em m ∈ fastMinima Ghat Ahat D 0 ↔ m ∈ fastMinima G A D c) ∧
    Lhat.H - 0 = L.H - c := by
  classical
  have htarget : targetSet Ahat D = targetSet A D :=
    ((shifted_clusters_targets c Uhat hU Lhat hL).2.2 A Ahat em hm hr D).1
  have hslow := shifted_slow_mem c Uhat hU Lhat A Ahat em hm G Ghat D ev hv
  have hfast := shifted_fast_mem c Uhat hU Lhat A Ahat em hm G Ghat hV D htarget
  have hdepth : DepthCondition Ghat Ahat D 0 ↔ DepthCondition G A D c := by
    constructor
    · intro h m hout
      have hout' : ∀ v ∈ D, (em m).val ∉ v := by simpa only [hm m] using hout
      simpa only [hU, hm m, sub_nonneg, sub_eq_zero, hV] using h (em m) hout'
    · intro h m hout
      obtain ⟨m, rfl⟩ := em.surjective m
      have hout' : ∀ v ∈ D, m.val ∉ v := by simpa only [hm m] using hout
      simpa only [hU, hm m, sub_nonneg, sub_eq_zero, hV] using h m hout'
  obtain ⟨ref, href⟩ := Interfaces.exists_lowest_references G A
  let eV : ↥G.V ≃ ↥Ghat.V := Equiv.subtypeEquivRight fun v => by rw [hV]
  have heV (v : ↥G.V) : (eV v).val = v.val := rfl
  obtain ⟨refhat, hrefpoint⟩ :=
    exists_transported_references A Ahat G Ghat em hm eV heV ref
  obtain ⟨_, hbarrier, _⟩ :=
    shifted_barriers c Uhat hU Lhat hL A Ahat em hm hr G Ghat hV D hD hne hDhat
      eV heV ref href refhat hrefpoint
  have hpath : PathCondition Ghat Ahat D hDhat hne 0 ↔
      PathCondition G A D hD hne c := by
    constructor
    · intro h m hmfast
      have hbound := h (em m) ((hfast m).mpr hmfast)
      simpa only [hbarrier m, hU, hm m, sub_sub_sub_cancel_right, hL, sub_zero]
        using hbound
    · intro h m hmfast
      obtain ⟨m, rfl⟩ := em.surjective m
      have hbound := h m ((hfast m).mp hmfast)
      simpa only [hbarrier m, hU, hm m, sub_sub_sub_cancel_right, hL, sub_zero]
        using hbound
  refine ⟨hdepth, hpath, hslow, ?_, hfast, ?_⟩
  · intro v
    rw [mem_relayVertices_iff, mem_relayVertices_iff, hslow v]
  · exact (sub_zero Lhat.H).trans hL

end EyringKramer.Multiwell.Spectral.Normalization
