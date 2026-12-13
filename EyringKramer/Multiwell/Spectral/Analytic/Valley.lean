/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Spectral.Analytic.GaussianBounds
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Spectral.Geometry.TargetPaths
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Topology.ConnectedComponents
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Connected.LocallyPathConnected

/-! # A minimum realizing the fast barrier and its sublevel valley -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace EyringKramer.Multiwell.Spectral.Analytic

set_option linter.unusedVariables false in
/-- A positive fast barrier is attained in one of its two branches, and the attaining
minimum lies in an open bounded valley with frontier at the prescribed lower height. -/
theorem valley_maximizer {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (η : ℝ) (hη : 0 < η) (hηJ : η < fastBarrier G A D hD hne h ref href) :
    ∃ (m : ↥A.minima) (b : ℝ),
      ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
        ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
          b = EyringKramer.Multiwell.Comparison.referencePathHeight
            v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
          (m ∈ fastMinima G A D h ∧
            (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
            b = targetBarrier G A D hD hne m))) ∧
      let t := b - η / 3
      let O := connectedComponentIn {x | U.U x < t} m.val
      m.val ∈ O ∧ IsOpen O ∧ Bornology.IsBounded O ∧
        (∀ x ∈ frontier O, U.U x = t) ∧
        (∀ x ∈ O, ∀ y ∈ O, ∃ γ : Path x y, MapsTo γ univ O) := by
  classical
  let climb (v : SlowVertex G A D h) :=
    EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val)
  let targetClimb (m : ↥A.minima) := targetBarrier G A D hD hne m - U.U m.val
  let fastClimbs : Set ℝ := {r | ∃ m ∈ fastMinima G A D h,
    (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧ r = targetClimb m}
  have hclimb := Interfaces.referenceClimb_eq_sSup_path_climbs G A D hD hne h ref href
  have hpos : 0 < fastBarrier G A D hD hne h ref href := hη.trans hηJ
  have hslowFinite : ({0} ∪ range climb).Finite :=
    (finite_singleton 0).union (finite_range climb)
  have hfastFinite : ({0} ∪ fastClimbs).Finite :=
    (finite_singleton 0).union ((finite_range targetClimb).subset (by
      rintro r ⟨m, _, _, rfl⟩
      exact mem_range_self m))
  have hslowMem := (show ({0} ∪ range climb).Nonempty from
    ⟨0, Or.inl (mem_singleton 0)⟩).csSup_mem hslowFinite
  have hfastMem := (show ({0} ∪ fastClimbs).Nonempty from
    ⟨0, Or.inl (mem_singleton 0)⟩).csSup_mem hfastFinite
  have hmem : fastBarrier G A D hD hne h ref href ∈ ({0} ∪ range climb) ∨
      fastBarrier G A D hD hne h ref href ∈ ({0} ∪ fastClimbs) := by
    have hformula : fastBarrier G A D hD hne h ref href =
        max (sSup ({0} ∪ range climb)) (sSup ({0} ∪ fastClimbs)) := hclimb.2.1
    rw [hformula]
    rcases le_total (sSup ({0} ∪ range climb)) (sSup ({0} ∪ fastClimbs)) with hle | hle
    · exact Or.inr (by simpa only [max_eq_right hle] using hfastMem)
    · exact Or.inl (by simpa only [max_eq_left hle] using hslowMem)
  have hattain : ∃ (m : ↥A.minima) (b : ℝ),
      (b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
      ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
        b = EyringKramer.Multiwell.Comparison.referencePathHeight
          v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
        (m ∈ fastMinima G A D h ∧
          (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
          b = targetBarrier G A D hD hne m)) := by
    rcases hmem with (hz | ⟨v, hv⟩) | (hz | ⟨m, hm, hout, heq⟩)
    · exact (hpos.ne' (mem_singleton_iff.mp hz)).elim
    · obtain ⟨m, hm⟩ := (hclimb.2.2 v.val.val).2
      exact ⟨m.val,
        EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val m (ref v.val.val),
        hm.trans hv, Or.inl ⟨v, m.property, rfl⟩⟩
    · exact (hpos.ne' (mem_singleton_iff.mp hz)).elim
    · exact ⟨m, targetBarrier G A D hD hne m, heq.symm, Or.inr ⟨hm, hout, rfl⟩⟩
  obtain ⟨m, b, heq, hbranch⟩ := hattain
  refine ⟨m, b, ⟨heq, hbranch⟩, ?_⟩
  dsimp only
  have hmt : U.U m.val < b - η / 3 := by
    linarith only [heq, hη, hηJ]
  obtain ⟨hopen, hbounded, _, _⟩ :=
    (Interfaces.sublevel_components U (b - η / 3)).1 m.val hmt
  obtain ⟨_, hfrontier, _, _⟩ := Geometry.sublevel_component_geometry U.U U.smooth
    (Geometry.isCompact_sublevel U) (b - η / 3) m.val hmt
  refine ⟨mem_connectedComponentIn hmt, hopen, hbounded, hfrontier, ?_⟩
  have hconnected : IsConnected
      (connectedComponentIn {x | U.U x < b - η / 3} m.val) :=
    isConnected_connectedComponentIn_iff.mpr hmt
  have hpathConnected := hopen.isConnected_iff_isPathConnected.mp hconnected
  intro x hx y hy
  obtain ⟨γ, hγ⟩ := hpathConnected.joinedIn x hx y hy
  exact ⟨γ, fun s _ => hγ s⟩

private theorem avoidance_reference_le {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (v : ↥G.V) (m r : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (p : Path m.val.val r.val.val) (hp : MapsTo p univ v.val) :
    EyringKramer.Multiwell.Comparison.referencePathHeight v m r ≤
      sSup (U.U '' range p) := by
  apply csInf_le (s := (fun q : Path m.val.val r.val.val => sSup (U.U '' range q)) ''
    {q | MapsTo q univ v.val})
  · refine ⟨U.U m.val.val, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact le_csSup ((isCompact_range q.continuous).image U.smooth.continuous).bddAbove
      (mem_image_of_mem U.U q.source_mem_range)
  · exact mem_image_of_mem _ hp

private theorem avoidance_ball_center {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) (a : ↥A.minima)
    {x : Point d} (hx : x ∈ Metric.closedBall a.val (A.radius a))
    {t : ℝ} (hxt : U.U x < t) :
    a.val ∈ connectedComponentIn {y | U.U y < t} x := by
  by_cases hxa : x = a.val
  · exact hxa ▸ mem_connectedComponentIn hxt
  let X := -gradient U.U
  let γ := fun s => TauCeti.forwardSemiflow X univ s x
  have hX : LocallyLipschitzOn univ X :=
    (U.smooth.locallyLipschitz_neg_gradient (by simp)).locallyLipschitzOn
  have hlim : Tendsto γ atTop (𝓝 a.val) := A.attracts a x hx
  have hglobal : TauCeti.forwardSemiflowInterval X univ x = Ici 0 := by
    apply TauCeti.forwardSemiflowInterval_eq_Ici_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hne : ∀ᶠ s in atTop, γ s ∉ ({x} : Set (Point d)) :=
      hlim.eventually (isOpen_compl_singleton.mem_nhds (by simpa using (Ne.symm hxa)))
    obtain ⟨s, hs, hsne⟩ := ((eventually_gt_atTop b).and hne).exists
    exact hsne (by
      rw [show γ s = x from TauCeti.forwardSemiflow_of_notMem (fun ht => hs.not_ge (hb ht))]
      exact mem_singleton x)
  have hcurve : IsIntegralCurveOn γ (fun _ y => -gradient U.U y) (Ici 0) := by
    intro s hs
    have hd := hX.hasDerivWithinAt_forwardSemiflow (x := x) (hglobal.symm ▸ hs)
    rwa [hglobal] at hd
  have hanti := hcurve.antitoneOn_comp_neg_gradient (convex_Ici 0)
    (fun s _ => (U.smooth.differentiable (by simp)).differentiableAt)
  have hzero : γ 0 = x := TauCeti.forwardSemiflow_zero X univ x
  have hlow : γ '' Ici 0 ⊆ {y | U.U y ≤ U.U x} := by
    rintro _ ⟨s, hs, rfl⟩
    change U.U (γ s) ≤ U.U x
    simpa only [Function.comp_apply, hzero] using hanti le_rfl hs hs
  have hclosure : closure (γ '' Ici 0) ⊆ {y | U.U y < t} :=
    (closure_minimal hlow (isClosed_le U.smooth.continuous continuous_const)).trans
      (fun _ hy => hy.trans_lt hxt)
  have ha : a.val ∈ closure (γ '' Ici 0) := mem_closure_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact mem_image_of_mem γ hs)
  exact ((isPreconnected_Ici.image γ hcurve.continuousOn).closure.subset_connectedComponentIn
    (subset_closure ⟨0, le_rfl, hzero⟩) hclosure) ha

set_option linter.unusedVariables false in
/-- The maximizing valley avoids target clusters, target balls and slow reference balls. -/
theorem valley_avoidance {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (η : ℝ) (hη : 0 < η) (hηJ : η < fastBarrier G A D hD hne h ref href)
    (m : ↥A.minima) (b : ℝ)
    (hmax : ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
      ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
        b = EyringKramer.Multiwell.Comparison.referencePathHeight
          v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
        (m ∈ fastMinima G A D h ∧
          (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
          b = targetBarrier G A D hD hne m)))) :
    let t := b - η / 3
    let O := connectedComponentIn {x | U.U x < t} m.val
    Disjoint O (⋃ v ∈ D, v) ∧ Disjoint O (targetSet A D) ∧
      ∀ v : SlowVertex G A D h,
        Disjoint O (Metric.closedBall (ref v.val.val).val.val (A.radius (ref v.val.val).val)) := by
  classical
  dsimp only
  let t := b - η / 3
  let O := connectedComponentIn {x | U.U x < t} m.val
  have hmt : U.U m.val < t := by
    dsimp [t]
    linarith only [hmax.1, hηJ, hη]
  have hmO : m.val ∈ O := mem_connectedComponentIn hmt
  have hbelow (x : Point d) (hx : x ∈ O) : U.U x < t :=
    connectedComponentIn_subset _ _ hx
  have hopen : IsOpen {x | U.U x < t} :=
    isOpen_lt U.smooth.continuous continuous_const
  have hjoin (x : Point d) (hx : x ∈ O) : JoinedIn O m.val x :=
    hopen.joinedIn_of_mem_connectedComponentIn hx
  have hcluster (v : ↥G.V) (x : Point d) (hx : x ∈ v.val) :
      v.val = connectedComponentIn {y | U.U y < L.H} x := by
    obtain ⟨z, _, hv⟩ := G.vertex_cluster v.val v.property
    exact hv.trans (connectedComponentIn_eq (hv ▸ hx))
  have hclusterBelow (v : ↥G.V) (x : Point d) (hx : x ∈ v.val) : U.U x < L.H := by
    rw [hcluster v x hx] at hx
    exact connectedComponentIn_subset _ _ hx
  have hball (v : ↥G.V) (a : ↥A.minima) (ha : a.val ∈ v.val) :
      Metric.closedBall a.val (A.radius a) ⊆ v.val := by
    rw [hcluster v a.val ha]
    exact A.below a (hclusterBelow v a.val ha)
  have htarget : targetSet A D ⊆ ⋃ v ∈ D, v := by
    intro x hx
    obtain ⟨a, ⟨v, hv, hav⟩, hxa⟩ := (mem_targetSet A D x).mp hx
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hball ⟨v, hD hv⟩ a hav hxa⟩⟩
  suffices havoid : Disjoint O (⋃ v ∈ D, v) ∧
      ∀ v : SlowVertex G A D h,
        Disjoint O (Metric.closedBall (ref v.val.val).val.val (A.radius (ref v.val.val).val)) by
    exact ⟨havoid.1, havoid.1.mono_right htarget, havoid.2⟩
  rcases hmax.2 with ⟨v, hmv, hb⟩ | ⟨hmfast, hout, hb⟩
  · have hbH : b < L.H := by
      have hHopen : IsOpen {x | U.U x < L.H} :=
        isOpen_lt U.smooth.continuous continuous_const
      have hv := hcluster v.val.val m.val hmv
      have hr : (ref v.val.val).val.val ∈ connectedComponentIn {x | U.U x < L.H} m.val :=
        hv ▸ (ref v.val.val).property
      obtain ⟨p, hp⟩ : JoinedIn v.val.val.val m.val (ref v.val.val).val.val :=
        (hHopen.joinedIn_of_mem_connectedComponentIn hr).mono (fun _ hx => hv.symm ▸ hx)
      rw [hb]
      refine (avoidance_reference_le v.val.val ⟨m, hmv⟩ (ref v.val.val) p
        (fun s _ => hp s)).trans_lt ?_
      exact ((isCompact_range p.continuous).sSup_lt_iff_of_continuous
        (range_nonempty p) U.smooth.continuous.continuousOn L.H).mpr
          (fun x hx => hclusterBelow v.val.val x (range_subset_iff.mpr hp hx))
    have htH : t < L.H := (sub_lt_self b (by positivity)).trans hbH
    have hOv : O ⊆ v.val.val.val := by
      rw [hcluster v.val.val m.val hmv]
      exact connectedComponentIn_mono m.val (fun x hx => lt_trans hx htH)
    constructor
    · apply disjoint_left.mpr
      intro x hxO hxD
      obtain ⟨w, hw⟩ := mem_iUnion.mp hxD
      obtain ⟨hwD, hxw⟩ := mem_iUnion.mp hw
      have hvw : v.val.val.val = w :=
        (hcluster v.val.val x (hOv hxO)).trans (hcluster ⟨w, hD hwD⟩ x hxw).symm
      exact v.val.property (hvw.symm ▸ hwD)
    · intro w
      apply disjoint_left.mpr
      intro x hxO hxball
      have hxw := hball w.val.val (ref w.val.val).val (ref w.val.val).property hxball
      have hvw : v.val.val.val = w.val.val.val :=
        (hcluster v.val.val x (hOv hxO)).trans (hcluster w.val.val x hxw).symm
      have hwv : w = v := Subtype.ext (Subtype.ext (Subtype.ext hvw.symm))
      subst w
      have hrO : (ref v.val.val).val.val ∈ O := by
        rw [show O = connectedComponentIn {y | U.U y < t} x from connectedComponentIn_eq hxO]
        exact avoidance_ball_center A (ref v.val.val).val hxball (hbelow x hxO)
      obtain ⟨p, hp⟩ := hjoin _ hrO
      have hb_le := avoidance_reference_le v.val.val ⟨m, hmv⟩ (ref v.val.val) p
        (fun s _ => hOv (hp s))
      have hp_lt : sSup (U.U '' range p) < t :=
        ((isCompact_range p.continuous).sSup_lt_iff_of_continuous
          (range_nonempty p) U.smooth.continuous.continuousOn t).mpr
          (fun x hx => hbelow x (range_subset_iff.mpr hp hx))
      rw [← hb] at hb_le
      have htb : t < b := sub_lt_self b (by positivity)
      exact (not_lt_of_ge hb_le) (hp_lt.trans htb)
  · have hnotTarget : m.val ∉ targetSet A D := by
      have hm := (Finset.mem_filter.mp hmfast).2.1
      exact hm
    have hdisjoint (v : ↥G.V) (hmv : m.val ∉ v.val) : Disjoint O v.val := by
      apply disjoint_left.mpr
      intro x hxO hxv
      have hHt : L.H < t := by
        by_contra ht
        have htH : t ≤ L.H := le_of_not_gt ht
        have hOv : O ⊆ v.val := by
          rw [hcluster v x hxv]
          exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxO
            (fun y hy => (hbelow y hy).trans_le htH)
        exact hmv (hOv hmO)
      obtain ⟨y, hy, q, hq⟩ :=
        EyringKramer.Multiwell.Spectral.Geometry.path_to_target D hD hne v x hxv
      obtain ⟨p, hp⟩ := hjoin x hxO
      let r := p.trans q
      have hrlt : sSup (U.U '' range r) < t := by
        apply ((isCompact_range r.continuous).sSup_lt_iff_of_continuous
          (range_nonempty r) U.smooth.continuous.continuousOn t).mpr
        intro z hz
        rw [show r = p.trans q from rfl, Path.trans_range] at hz
        rcases hz with hz | ⟨s, rfl⟩
        · exact hbelow z (range_subset_iff.mpr hp hz)
        · exact (hq s).trans_lt hHt
      have hb_le : targetBarrier G A D hD hne m ≤ sSup (U.U '' range r) := by
        apply csInf_le (s := {a : ℝ | ∃ y ∈ targetSet A D,
          ∃ q : Path m.val y, a = sSup (U.U '' range q)})
        · refine ⟨U.U m.val, ?_⟩
          rintro _ ⟨z, _, q, rfl⟩
          exact le_csSup ((isCompact_range q.continuous).image U.smooth.continuous).bddAbove
            (mem_image_of_mem U.U q.source_mem_range)
        · exact ⟨y, hy, r, rfl⟩
      rw [← hb] at hb_le
      have htb : t < b := sub_lt_self b (by positivity)
      exact (not_lt_of_ge hb_le) (hrlt.trans htb)
    constructor
    · apply disjoint_left.mpr
      intro x hxO hxD
      obtain ⟨v, hv⟩ := mem_iUnion.mp hxD
      obtain ⟨hvD, hxv⟩ := mem_iUnion.mp hv
      have hmv : m.val ∉ v := by
        intro hmv
        exact hnotTarget ((mem_targetSet A D m.val).mpr
          ⟨m, ⟨v, hvD, hmv⟩, Metric.mem_closedBall_self (A.radius_pos m).le⟩)
      exact disjoint_left.mp (hdisjoint ⟨v, hD hvD⟩ hmv) hxO hxv
    · intro v
      exact (hdisjoint v.val.val (hout v)).mono_right
        (hball v.val.val (ref v.val.val).val (ref v.val.val).property)

/-- At depth zero the maximizing valley has nonnegative potential and Gaussian-order mass. -/
theorem valley_mass {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (η : ℝ) (hη : 0 < η) (hηJ : η < fastBarrier G A D hD hne h ref href)
    (m : ↥A.minima) (b : ℝ)
    (hmax : ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
      ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
        b = EyringKramer.Multiwell.Comparison.referencePathHeight
          v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
        (m ∈ fastMinima G A D h ∧
          (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
          b = targetBarrier G A D hD hne m))))
    (hzero : h = 0) :
    let t := b - η / 3
    let O := connectedComponentIn {x | U.U x < t} m.val
    (∀ x ∈ O, 0 ≤ U.U x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : Noise,
        (gibbs U.U ε O).toReal ≤ C * (ε : ℝ) ^ ((d : ℝ) / 2) := by
  classical
  intro t O
  have hmt : U.U m.val < t := by
    dsimp [t]
    linarith only [hmax.1, hηJ, hη]
  obtain ⟨hO, _, _, a, haO, haMin, haLe⟩ := (Interfaces.sublevel_components U t).1 m.val hmt
  have havoid : Disjoint O (⋃ v ∈ D, v) :=
    (valley_avoidance D h hh hD hne hdepth hpath ref href η hη hηJ m b hmax).1
  let aMin : ↥A.minima := ⟨a, (A.mem_minima a).2 haMin⟩
  have haNonneg : 0 ≤ U.U a := by
    rw [← hzero]
    exact (hdepth aMin (fun v hv hav =>
      disjoint_left.mp havoid haO (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hav⟩⟩))).1
  have hnonneg : ∀ x ∈ O, 0 ≤ U.U x := fun x hx => haNonneg.trans (haLe x hx)
  refine ⟨hnonneg, ?_⟩
  obtain ⟨hcompact, hfrontier, _, _⟩ := Geometry.sublevel_component_geometry U.U U.smooth
    (Geometry.isCompact_sublevel U) t m.val hmt
  have ht : 0 < t := (hnonneg m.val (mem_connectedComponentIn hmt)).trans_lt hmt
  have hclosure : closure O ⊆ {x | 0 ≤ U.U x} :=
    closure_minimal (fun x hx => hnonneg x hx)
      (isClosed_le continuous_const U.smooth.continuous)
  let Z := {x : Point d | x ∈ closure O ∧ U.U x = 0}
  have hlocal (z : Z) : IsLocalMin U.U z.val := by
    have hzO : z.val ∈ O := by
      by_contra hz
      have hzf : z.val ∈ frontier O := by
        rw [frontier, hO.interior_eq]
        exact ⟨z.property.1, hz⟩
      exact ht.ne' ((hfrontier z.val hzf).symm.trans z.property.2)
    have hmin : IsMinOn U.U O z.val := fun x hx => by
      rw [z.property.2]
      exact hnonneg x hx
    exact hmin.isLocalMinOn.isLocalMin (hO.mem_nhds hzO)
  have hfinite : Z.Finite := (Interfaces.finite_local_minima U).subset
    (fun z hz => hlocal ⟨z, hz⟩)
  let _ : Fintype Z := hfinite.fintype
  have hquad (z : Z) : ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ∀ x ∈ Metric.closedBall z.val ρ,
      κ * ‖x - z.val‖ ^ 2 ≤ U.U x := by
    have hess (w : Point d) (hw : w ≠ 0) :
        0 < iteratedFDeriv ℝ 2 U.U z.val (fun _ => w) := by
      rw [iteratedFDeriv_two_apply, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth]
      exact (Geometry.hessian_posDef_of_isLocalMin U z.val (hlocal z)).dotProduct_mulVec_pos
        ((WithLp.ofLp_eq_zero 2).not.mpr hw)
    simpa only [z.property.2, zero_add] using
      taylor_lower_at_minimum U.dim_pos U.U (U.smooth.of_le (by simp)) z.val
        (hlocal z).fderiv_eq_zero hess
  choose ρ κ hρ hκ hquad using hquad
  let N := ⋃ z : Z, Metric.ball z.val (ρ z)
  let K := closure O \ N
  have hK : IsCompact K := hcompact.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  -- The empty family of zero minima gives an empty union and a zero Gaussian sum.
  have hgap : ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ x ∈ K, u₀ ≤ U.U x := by
    rcases K.eq_empty_or_nonempty with hKempty | hKne
    · exact ⟨1, zero_lt_one, fun x hx => (hKempty ▸ hx : x ∈ (∅ : Set _)).elim⟩
    obtain ⟨x, hx, hxmin⟩ := hK.exists_isMinOn hKne U.smooth.continuous.continuousOn
    have hxNonneg : 0 ≤ U.U x := hclosure hx.1
    refine ⟨U.U x, hxNonneg.lt_of_ne ?_, fun y hy => hxmin hy⟩
    intro hzx
    let z : Z := ⟨x, hx.1, hzx.symm⟩
    exact hx.2 (mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hρ z)⟩)
  obtain ⟨u₀, hu₀, hgap⟩ := hgap
  let p := (d : ℝ) / 2
  obtain ⟨B, hB, htail⟩ :=
    EyringKramer.Multiwell.Analytic.inv_rpow_mul_exp_le p (by dsimp [p]; positivity) u₀ hu₀
  let c (z : Z) := (Real.pi / κ z) ^ p
  let C := (volume O).toReal * B + ∑ z : Z, c z
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg ENNReal.toReal_nonneg hB.le)
      (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (div_nonneg Real.pi_pos.le (hκ z).le) p)
  refine ⟨C + 1, by linarith only [hC], fun ε => ?_⟩
  have hε := ε.property.1
  let e := Real.exp (-u₀ / ε)
  let g (z : Z) (x : Point d) := Real.exp (-κ z * ‖x - z.val‖ ^ 2 / ε)
  let S (x : Point d) := ∑ z : Z, g z x
  have hg (z : Z) : (∫ x, g z x) = c z * (ε : ℝ) ^ p := by
    rw [← integral_add_right_eq_self (g z) z.val]
    simp only [g, add_sub_cancel_right]
    rw [gaussian_full_integral U.dim_pos _ _ (hκ z) hε]
    change (Real.pi * (ε : ℝ) / κ z) ^ p = _
    rw [mul_div_right_comm, Real.mul_rpow (div_nonneg Real.pi_pos.le (hκ z).le) hε.le]
  have hgInt (z : Z) : Integrable (g z) volume := by
    apply Integrable.of_integral_ne_zero
    rw [hg]
    exact (mul_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos (hκ z)) p)
      (Real.rpow_pos_of_pos hε p)).ne'
  have hSInt : Integrable S volume := integrable_finsetSum _ (fun z _ => hgInt z)
  have hSnonneg (x : Point d) : 0 ≤ S x := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hpoint (x : Point d) (hx : x ∈ O) : gibbsDensity U.U ε x ≤ e + S x := by
    by_cases hN : x ∈ N
    · obtain ⟨z, hz⟩ := mem_iUnion.mp hN
      have hbound := hquad z x (Metric.ball_subset_closedBall hz)
      calc
        gibbsDensity U.U ε x ≤ g z x := by
          apply Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hε.le)
          simpa only [neg_mul] using neg_le_neg hbound
        _ ≤ S x := Finset.single_le_sum (f := fun z => g z x)
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ z)
        _ ≤ e + S x := le_add_of_nonneg_left (Real.exp_pos _).le
    · have hbound : gibbsDensity U.U ε x ≤ e :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg (hgap x ⟨subset_closure hx, hN⟩)) hε.le)
      exact hbound.trans (le_add_of_nonneg_right (hSnonneg x))
  have hUO : IntegrableOn (gibbsDensity U.U ε) O volume :=
    ((continuous_gibbsDensity U.smooth.continuous ε).continuousOn.integrableOn_compact
      hcompact).mono_set subset_closure
  have heInt : IntegrableOn (fun _ : Point d => e) O volume :=
    integrableOn_const ((measure_mono (subset_closure : O ⊆ closure O)).trans_lt
      hcompact.measure_lt_top).ne
  have he : e ≤ B * (ε : ℝ) ^ p := by
    have hscaled := mul_le_mul_of_nonneg_right (htail ε).1 (Real.rpow_nonneg hε.le p)
    rwa [mul_right_comm _ e, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
      at hscaled
  calc
    (gibbs U.U ε O).toReal = ∫ x in O, gibbsDensity U.U ε x := by
      rw [gibbs_eq_withDensity, withDensity_apply _ hO.measurableSet]
      exact (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le) hUO.aestronglyMeasurable).symm
    _ ≤ ∫ x in O, (e + S x) :=
      setIntegral_mono_on hUO (heInt.add hSInt.integrableOn) hO.measurableSet hpoint
    _ = (volume O).toReal * e + ∫ x in O, S x := by
      rw [integral_add heInt hSInt.integrableOn, setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ (volume O).toReal * (B * (ε : ℝ) ^ p) + ∫ x, S x :=
      add_le_add (mul_le_mul_of_nonneg_left he ENNReal.toReal_nonneg)
        (setIntegral_le_integral hSInt (ae_of_all _ hSnonneg))
    _ = C * (ε : ℝ) ^ p := by
      rw [show (∫ x, S x) = ∑ z : Z, c z * (ε : ℝ) ^ p by
        rw [integral_finsetSum _ (fun z _ => hgInt z)]
        exact Finset.sum_congr rfl fun z _ => hg z]
      rw [← Finset.sum_mul, ← mul_assoc, ← add_mul]
    _ ≤ (C + 1) * (ε : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hε.le p)

set_option linter.unusedVariables false in
/-- The level cutoff in the maximizing valley, with its Gibbs energy bound. -/
theorem valley_cutoff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (η : ℝ) (hη : 0 < η) (hηJ : η < fastBarrier G A D hD hne h ref href)
    (m : ↥A.minima) (b : ℝ)
    (hmax : ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
      ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
        b = EyringKramer.Multiwell.Comparison.referencePathHeight
          v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
        (m ∈ fastMinima G A D h ∧
          (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
          b = targetBarrier G A D hD hne m)))) :
    let t := b - η / 3
    let O := connectedComponentIn {x | U.U x < t} m.val
    ((∃ ψ : ℝ → ℝ, (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧
      (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ t - η / 3, ψ s = 1) ∧
      (∀ s, t - η / 6 ≤ s → ψ s = 0))) ∧
      ∀ ψ : ℝ → ℝ, (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧
        (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ t - η / 3, ψ s = 1) ∧
        (∀ s, t - η / 6 ≤ s → ψ s = 0)) →
        let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
        let K := O ∩ {x | U.U x ≤ t - η / 6}
        let Dψ := sSup ((fun s => |deriv ψ s|) '' Icc (t - η / 3) (t - η / 6))
        let DU := sSup ((fun x => ‖gradient U.U x‖ ^ 2) '' K)
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
          (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ ε : Noise,
          (((ε : ℝ) * ∫ x, ‖gradient χ x‖ ^ 2 ∂(gibbs U.U ε)) ≤
            (ε : ℝ) * Dψ ^ 2 * DU * (volume O).toReal * Real.exp (-(t - η / 3) / ε)) ∧
          MemWeightedH1 U.U ε χ (gradient χ)) := by
  classical
  dsimp only
  let t := b - η / 3
  let a := t - η / 3
  let c := t - η / 6
  let O := connectedComponentIn {x | U.U x < t} m.val
  have hac : a < c := by dsimp [a, c]; linarith only [hη]
  have hct : c < t := by dsimp [c]; linarith only [hη]
  have hmt : U.U m.val < t := by
    dsimp [t]
    linarith only [hmax.1, hηJ, hη]
  have hO : IsOpen O := (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  obtain ⟨hcompact, hfrontier, _, _⟩ := Geometry.sublevel_component_geometry U.U U.smooth
    (Geometry.isCompact_sublevel U) t m.val hmt
  constructor
  · obtain ⟨ψ, hs, ha, h0, hz, h1, _⟩ :=
      TauCeti.exists_contDiff_antitone_cutoff (v := 1) hac zero_le_one
    refine ⟨ψ, hs, ha, fun s => ⟨h0 s, ?_⟩, h1, hz⟩
    rw [← h1 (min s a) (min_le_right _ _)]
    exact ha (min_le_left _ _)
  intro ψ hψ
  obtain ⟨hsmooth, _, hrange, hone, hzero⟩ := hψ
  let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
  let K := O ∩ {x | U.U x ≤ c}
  have hKclosure : K = closure O ∩ {x | U.U x ≤ c} := by
    apply Subset.antisymm
    · exact fun x hx => ⟨subset_closure hx.1, hx.2⟩
    · intro x hx
      refine ⟨?_, hx.2⟩
      by_contra hxO
      have hxfront : x ∈ frontier O :=
        ⟨hx.1, by simpa only [hO.interior_eq] using hxO⟩
      have := hfrontier x hxfront
      exact (not_le_of_gt hct) (this ▸ hx.2)
  have hK : IsCompact K := by
    rw [hKclosure]
    exact hcompact.inter_right (isClosed_le U.smooth.continuous continuous_const)
  have hsupport : Function.support χ ⊆ K := by
    intro x hx
    have hxO : x ∈ O := by
      by_contra hxO
      exact hx (indicator_of_notMem hxO _)
    refine ⟨hxO, ?_⟩
    by_contra hxU
    change ¬ U.U x ≤ c at hxU
    exact hx ((indicator_of_mem hxO _).trans (hzero _ (lt_of_not_ge hxU).le))
  have hts : tsupport χ ⊆ K := closure_minimal hsupport hK.isClosed
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (hsmooth.comp U.smooth).contDiffOn.contDiff_indicator_of_isClosed hO hK.isClosed
      inter_subset_left (by
        intro x hx
        apply hsupport
        change χ x ≠ 0
        change O.indicator (fun y => ψ (U.U y)) x ≠ 0
        rw [indicator_of_mem hx.1]
        exact hx.2)
  have hcχ : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hts
  refine ⟨hχ, hcχ, hts.trans inter_subset_left, ?_, ?_⟩
  · intro x
    change χ x ∈ Icc (0 : ℝ) 1
    change O.indicator (fun y => ψ (U.U y)) x ∈ Icc (0 : ℝ) 1
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
      exact hrange (U.U x)
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  intro ε
  have hf₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hH1 : MemWeightedH1 U.U ε χ (gradient χ) := by
    let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
    exact ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf₁.contDiffOn),
      hχ.continuous.memLp_of_hasCompactSupport hcχ, hcχ.memLp_gradient hf₁⟩
  refine ⟨?_, hH1⟩
  let Dψ := sSup ((fun s => |deriv ψ s|) '' Icc a c)
  let DU := sSup ((fun x => ‖gradient U.U x‖ ^ 2) '' K)
  have hdcont : Continuous (fun s => |deriv ψ s|) :=
    (hsmooth.continuous_deriv (by simp)).abs
  have hDbdd : BddAbove ((fun s => |deriv ψ s|) '' Icc a c) :=
    isCompact_Icc.bddAbove_image hdcont.continuousOn
  have hDUcont : Continuous (fun x => ‖gradient U.U x‖ ^ 2) :=
    (U.smooth.continuous_gradient (by simp)).norm.pow 2
  have hDUbdd : BddAbove ((fun x => ‖gradient U.U x‖ ^ 2) '' K) :=
    hK.bddAbove_image hDUcont.continuousOn
  have hgrad (x : Point d) (hx : x ∈ O) :
      gradient χ x = deriv ψ (U.U x) • gradient U.U x := by
    have heq : χ =ᶠ[𝓝 x] fun y => ψ (U.U y) :=
      mem_of_superset (hO.mem_nhds hx) fun y hy => indicator_of_mem hy _
    rw [heq.gradient_eq]
    exact ((hsmooth.differentiable (by simp) _).hasDerivAt.comp_hasGradientAt
      (U.smooth.differentiable (by simp) _).hasGradientAt).gradient
  have hgradzero (x : Point d) (hx : x ∉ K) : gradient χ x = 0 :=
    TauCeti.gradient_of_notMem_tsupport (fun ht => hx (hts ht))
  have hlow (x : Point d) (hx : U.U x < a) : deriv ψ (U.U x) = 0 := by
    have heq : ψ =ᶠ[𝓝 (U.U x)] fun _ => 1 :=
      (eventually_le_nhds hx).mono hone
    rw [heq.deriv_eq, deriv_const]
  have hbound (x : Point d) :
      gibbsDensity U.U ε x * ‖gradient χ x‖ ^ 2 ≤
        O.indicator (fun _ => Dψ ^ 2 * DU * Real.exp (-a / ε)) x := by
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK.1]
      by_cases hxlow : U.U x < a
      · rw [hgrad x hxK.1, hlow x hxlow, zero_smul, norm_zero, zero_pow (by decide),
          mul_zero]
        have hDU : 0 ≤ DU := (sq_nonneg ‖gradient U.U x‖).trans
          (le_csSup hDUbdd (mem_image_of_mem _ hxK))
        exact mul_nonneg (mul_nonneg (sq_nonneg Dψ) hDU) (Real.exp_pos _).le
      have hxband : U.U x ∈ Icc a c := ⟨le_of_not_gt hxlow, hxK.2⟩
      have hD : |deriv ψ (U.U x)| ≤ Dψ := le_csSup hDbdd (mem_image_of_mem _ hxband)
      have hDU : ‖gradient U.U x‖ ^ 2 ≤ DU :=
        le_csSup hDUbdd (mem_image_of_mem _ hxK)
      have hsq : ‖gradient χ x‖ ^ 2 ≤ Dψ ^ 2 * DU := by
        rw [hgrad x hxK.1, norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD 2) hDU
          (sq_nonneg _) (sq_nonneg _)
      have hρ : gibbsDensity U.U ε x ≤ Real.exp (-a / ε) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg hxband.1) ε.property.1.le
      have hn : 0 ≤ Dψ ^ 2 * DU :=
        mul_nonneg (sq_nonneg Dψ) ((sq_nonneg _).trans hDU)
      calc
        _ ≤ gibbsDensity U.U ε x * (Dψ ^ 2 * DU) :=
          mul_le_mul_of_nonneg_left hsq (gibbsDensity_pos U.U ε x).le
        _ ≤ Real.exp (-a / ε) * (Dψ ^ 2 * DU) := mul_le_mul_of_nonneg_right hρ hn
        _ = _ := mul_comm _ _
    · rw [hgradzero x hxK, norm_zero, zero_pow (by decide), mul_zero]
      by_cases hxO : x ∈ O
      · rw [indicator_of_mem hxO]
        have hDU : 0 ≤ DU := by
          by_cases hneK : K.Nonempty
          · obtain ⟨y, hy⟩ := hneK
            exact (sq_nonneg _).trans (le_csSup hDUbdd (mem_image_of_mem _ hy))
          · dsimp only [DU]
            simp only [Set.not_nonempty_iff_eq_empty.mp hneK, image_empty, Real.sSup_empty,
              le_refl]
        exact mul_nonneg (mul_nonneg (sq_nonneg Dψ) hDU) (Real.exp_pos _).le
      · rw [indicator_of_notMem hxO]
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have hg := hf₁.continuous_gradient one_ne_zero
  have hcgrad : HasCompactSupport (fun x => ‖gradient χ x‖ ^ 2) :=
    hcχ.gradient.comp_left (g := fun v : Point d => ‖v‖ ^ 2) (by simp)
  have hint : Integrable (fun x => gibbsDensity U.U ε x * ‖gradient χ x‖ ^ 2) volume :=
    (hρ.mul (hg.norm.pow 2)).integrable_of_hasCompactSupport hcgrad.mul_left
  have hOfin : volume O ≠ ⊤ :=
    (measure_mono (subset_closure : O ⊆ closure O)).trans_lt hcompact.measure_lt_top |>.ne
  have hiconst : Integrable
      (O.indicator (fun _ : Point d => Dψ ^ 2 * DU * Real.exp (-a / ε))) volume :=
    (integrableOn_const (C := Dψ ^ 2 * DU * Real.exp (-a / ε)) hOfin).integrable_indicator
      hO.measurableSet
  have hi := integral_mono hint hiconst hbound
  rw [integral_indicator_const _ hO.measurableSet, smul_eq_mul] at hi
  have hweight : (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs U.U ε) =
      ∫ x, gibbsDensity U.U ε x * ‖gradient χ x‖ ^ 2 := by
    rw [gibbs_eq_withDensity,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable
        (Eventually.of_forall fun x => (gibbsDensity_pos U.U ε x).le)]
    rfl
  change (ε : ℝ) * (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs U.U ε) ≤
    (ε : ℝ) * Dψ ^ 2 * DU * (volume O).toReal * Real.exp (-a / ε)
  rw [hweight]
  calc
    _ ≤ (ε : ℝ) * ((volume O).toReal * (Dψ ^ 2 * DU * Real.exp (-a / ε))) :=
      mul_le_mul_of_nonneg_left hi ε.property.1.le
    _ = _ := by ring

/-- The valley cutoff has Gaussian mass near its minimum and an exponentially small
energy-to-mass ratio. -/
theorem valley_quotient {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (η : ℝ) (hη : 0 < η) (hηJ : η < fastBarrier G A D hD hne h ref href)
    (m : ↥A.minima) (b : ℝ)
    (hmax : ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
      ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
        b = EyringKramer.Multiwell.Comparison.referencePathHeight
          v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
        (m ∈ fastMinima G A D h ∧
          (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
          b = targetBarrier G A D hD hne m))))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧
      (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ b - 2 * η / 3, ψ s = 1) ∧
      (∀ s, b - η / 2 ≤ s → ψ s = 0)) :
    let t := b - η / 3
    let O := connectedComponentIn {x | U.U x < t} m.val
    let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
    ∃ ρ c Cv : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < Cv ∧ Metric.closedBall m.val ρ ⊆ O ∧
      (∀ x ∈ Metric.closedBall m.val ρ, χ x = 1) ∧ ∀ ε : Noise,
      c * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε) ≤
        (∫ x, (χ x) ^ 2 ∂(gibbs U.U ε)) ∧
      ((ε : ℝ) * ∫ x, ‖gradient χ x‖ ^ 2 ∂(gibbs U.U ε)) ≤
        Cv * Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε) *
          (∫ x, (χ x) ^ 2 ∂(gibbs U.U ε)) := by
  intro t O χ
  let a := t - η / 3
  have ha : a = b - 2 * η / 3 := by dsimp [a, t]; ring
  have hz : t - η / 6 = b - η / 2 := by dsimp [t]; ring
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ a, ψ s = 1) ∧ (∀ s, t - η / 6 ≤ s → ψ s = 0) := by
    simpa only [ha, hz] using hψ
  have hcut := (valley_cutoff D h hh hD hne hdepth hpath ref href η hη hηJ m b hmax).2 ψ hψ'
  have hma : U.U m.val < a := by
    rw [ha]
    linarith only [hη, hηJ, hmax.1]
  have hmt : U.U m.val < t := hma.trans (sub_lt_self _ (by positivity))
  have hO : IsOpen O := (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  have hnear : O ∩ {x | U.U x < a} ∈ 𝓝 m.val :=
    (hO.inter (isOpen_lt U.smooth.continuous continuous_const)).mem_nhds
      ⟨mem_connectedComponentIn hmt, hma⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let B := Metric.closedBall m.val ρ
  have hBO : B ⊆ O := fun _ hx => (hball hx).1
  have hone (x : Point d) (hx : x ∈ B) : χ x = 1 := by
    change O.indicator (fun x => ψ (U.U x)) x = 1
    rw [indicator_of_mem (hBO hx)]
    exact hψ.2.2.2.1 _ (ha ▸ (hball hx).2.le)
  let Λ := (1 / 2 : ℝ) * sSup ((fun x => ‖iteratedFDeriv ℝ 2 U.U x‖) '' B)
  let Q := max 0 Λ
  have hcrit := ((A.mem_minima m.val).mp m.property).fderiv_eq_zero
  have hquad (x : Point d) (hx : x ∈ B) : U.U x ≤ U.U m.val + Q * ‖x - m.val‖ ^ 2 :=
    (taylor_upper_at_critical U.dim_pos U.U (U.smooth.of_le (by simp))
      m.val hcrit ρ hρ.le x hx).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right 0 Λ) (sq_nonneg _)) _)
  obtain ⟨c, hc, hgauss⟩ := gaussian_ball_lower U.dim_pos ρ Q hρ (le_max_left 0 Λ)
  let Dψ := sSup ((fun s => |deriv ψ s|) '' Icc a (t - η / 6))
  let DU := sSup ((fun x => ‖gradient U.U x‖ ^ 2) '' (O ∩ {x | U.U x ≤ t - η / 6}))
  let M := max 1 (Dψ ^ 2 * DU * (volume O).toReal)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let p := (d : ℝ) / 2
  obtain ⟨C, hC, hgap⟩ :=
    EyringKramer.Multiwell.Analytic.inv_rpow_mul_exp_le p (by dsimp [p]; positivity)
      (η / 3) (by positivity)
  let J := fastBarrier G A D hD hne h ref href
  have hheight : a - (U.U m.val + (J - η)) = η / 3 := by
    dsimp [J]
    rw [ha, ← hmax.1]
    ring
  refine ⟨ρ, c, M * C / c, hρ, hc, by positivity, hBO, hone, fun ε => ?_⟩
  have hε := ε.property.1
  have hmass : c * (ε : ℝ) ^ p * Real.exp (-U.U m.val / ε) ≤
      ∫ x, (χ x) ^ 2 ∂gibbs U.U ε := by
    let g (x : Point d) := Real.exp (-Q * ‖x - m.val‖ ^ 2 / ε)
    let w (x : Point d) := gibbsDensity U.U ε x * (χ x) ^ 2
    let e := Real.exp (-U.U m.val / ε)
    have hpre : (fun x : Point d => x + m.val) ⁻¹' B = Metric.closedBall 0 ρ := by
      ext x
      simp only [B, mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
        sub_zero]
    have hshift : (∫ x : Point d in Metric.closedBall 0 ρ,
        Real.exp (-Q * ‖x‖ ^ 2 / ε)) = ∫ x in B, g x := by
      simpa only [hpre, g, add_sub_cancel_right] using
        (measurePreserving_add_right volume m.val).setIntegral_preimage_emb
          (MeasurableEquiv.addRight m.val).measurableEmbedding g B
    have hg : Continuous g := by fun_prop
    have hw : Continuous w :=
      (continuous_gibbsDensity U.smooth.continuous ε).mul (hcut.1.continuous.pow 2)
    have hwInt : Integrable w volume :=
      hw.integrable_of_hasCompactSupport
        (hcut.2.1.comp_left (g := fun s : ℝ => s ^ 2) (by simp)).mul_left
    calc
      _ ≤ (∫ x in B, g x) * e := by
        rw [← hshift]
        exact mul_le_mul_of_nonneg_right (hgauss ε) (Real.exp_pos _).le
      _ = ∫ x in B, e * g x := by rw [integral_const_mul, mul_comm]
      _ ≤ ∫ x in B, w x := by
        apply setIntegral_mono_on
          ((continuous_const.mul hg).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _)) hwInt.integrableOn measurableSet_closedBall
        intro x hx
        rw [show w x = gibbsDensity U.U ε x * (χ x) ^ 2 from rfl, hone x hx, one_pow, mul_one]
        change e * g x ≤ Real.exp (-U.U x / ε)
        rw [show e * g x = Real.exp (-(U.U m.val + Q * ‖x - m.val‖ ^ 2) / ε) by
          dsimp [e, g]
          rw [← Real.exp_add]
          congr 1
          ring]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hquad x hx)) hε.le)
      _ ≤ ∫ x, w x :=
        setIntegral_le_integral hwInt (ae_of_all _ fun x =>
          mul_nonneg (gibbsDensity_pos U.U ε x).le (sq_nonneg _))
      _ = _ := by
        rw [gibbs_eq_withDensity,
          TauCeti.MeasureTheory.integral_withDensity_ofReal
            (continuous_gibbsDensity U.smooth.continuous ε).aemeasurable
            (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
        rfl
  refine ⟨hmass, ?_⟩
  have henergy := (hcut.2.2.2.2 ε).1
  have hrate := (hgap ε).2 a (U.U m.val + (J - η)) hheight
  have hcancel : (ε : ℝ) ^ (-p) * (ε : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  have hscaled := mul_le_mul_of_nonneg_right hrate (Real.rpow_nonneg hε.le p)
  rw [mul_right_comm _ (Real.exp (-a / ε)), hcancel, one_mul] at hscaled
  have hsplit : Real.exp (-(U.U m.val + (J - η)) / ε) =
      Real.exp (-U.U m.val / ε) * Real.exp (-(J - η) / ε) := by
    rw [neg_add, add_div, Real.exp_add]
  calc
    _ ≤ (ε : ℝ) * (Dψ ^ 2 * DU * (volume O).toReal) * Real.exp (-a / ε) := by
      exact henergy.trans_eq (by ring)
    _ ≤ (ε : ℝ) * M * Real.exp (-a / ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)
        (Real.exp_pos _).le
    _ ≤ M * Real.exp (-a / ε) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hM.le ε.property.2) (Real.exp_pos _).le
    _ ≤ M * (C * Real.exp (-(U.U m.val + (J - η)) / ε) * (ε : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left hscaled hM.le
    _ = (M * C / c) * Real.exp (-(J - η) / ε) *
        (c * (ε : ℝ) ^ p * Real.exp (-U.U m.val / ε)) := by
      rw [hsplit]
      field_simp [hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- A nonzero smooth valley cutoff, with one constant for its energy and mass estimates. -/
theorem valley_function {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (hzero : h = 0) (η : ℝ) (hη : 0 < η)
    (hηJ : η < fastBarrier G A D hD hne h ref href) :
    ∃ (m : ↥A.minima) (b : ℝ) (ψ : ℝ → ℝ) (Cv : ℝ),
      ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
        ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
          b = EyringKramer.Multiwell.Comparison.referencePathHeight
            v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
          (m ∈ fastMinima G A D h ∧
            (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
            b = targetBarrier G A D hD hne m))) ∧
      (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
        (∀ s ≤ b - 2 * η / 3, ψ s = 1) ∧ (∀ s, b - η / 2 ≤ s → ψ s = 0)) ∧
      0 < Cv ∧
      let t := b - η / 3
      let O := connectedComponentIn {x | U.U x < t} m.val
      let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
      IsOpen O ∧ Bornology.IsBounded O ∧ Disjoint O (targetSet A D) ∧
        (∀ v : SlowVertex G A D h,
          Disjoint O (Metric.closedBall (ref v.val.val).val.val (A.radius (ref v.val.val).val))) ∧
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧ χ ≠ 0 ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ ε : Noise,
        ((ε : ℝ) * ∫ x, ‖gradient χ x‖ ^ 2 ∂(gibbs U.U ε)) ≤
          Cv * Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε) *
            (∫ x, (χ x) ^ 2 ∂(gibbs U.U ε)) ∧
        (gibbs U.U ε O).toReal ≤ Cv * (ε : ℝ) ^ ((d : ℝ) / 2) ∧
        MemWeightedH1 U.U ε χ (gradient χ) ∧ (∀ x ∈ targetSet A D, χ x = 0) := by
  obtain ⟨m, b, hmax, _, hopen, hbounded, _⟩ :=
    valley_maximizer D h hh hD hne hdepth hpath ref href η hη hηJ
  let t := b - η / 3
  let O := connectedComponentIn {x | U.U x < t} m.val
  have hcut := valley_cutoff D h hh hD hne hdepth hpath ref href η hη hηJ m b hmax
  obtain ⟨ψ, hψ⟩ := hcut.1
  have hχ := hcut.2 ψ hψ
  have ha : b - η / 3 - η / 3 = b - 2 * η / 3 := by ring
  have hz : b - η / 3 - η / 6 = b - η / 2 := by ring
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ b - 2 * η / 3, ψ s = 1) ∧ (∀ s, b - η / 2 ≤ s → ψ s = 0) := by
    simpa only [ha, hz] using hψ
  obtain ⟨ρ, c, Ce, hρ, _, hCe, _, hone, hquot⟩ :=
    valley_quotient D h hh hD hne hdepth hpath ref href η hη hηJ m b hmax ψ hψ'
  obtain ⟨Cm, _, hmass⟩ :=
    (valley_mass D h hh hD hne hdepth hpath ref href η hη hηJ m b hmax hzero).2
  have havoid :=
    (valley_avoidance D h hh hD hne hdepth hpath ref href η hη hηJ m b hmax).2
  let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
  have hχne : χ ≠ 0 := by
    intro heq
    have hmone := hone m.val (Metric.mem_closedBall_self hρ.le)
    exact one_ne_zero (hmone.symm.trans (congrFun heq m.val))
  refine ⟨m, b, ψ, max Ce Cm, hmax, hψ', hCe.trans_le (le_max_left _ _),
    hopen, hbounded, havoid.1, havoid.2, hχ.1, hχ.2.1, hχ.2.2.1, hχne,
    hχ.2.2.2.1, fun ε => ?_⟩
  refine ⟨(hquot ε).2.trans ?_, (hmass ε).trans ?_, (hχ.2.2.2.2 ε).2, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (integral_nonneg fun x => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg ε.property.1.le _)
  · intro x hx
    exact indicator_of_notMem (fun hxO => disjoint_left.mp havoid.1 hxO hx) _

end EyringKramer.Multiwell.Spectral.Analytic
