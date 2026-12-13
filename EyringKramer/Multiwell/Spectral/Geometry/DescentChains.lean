/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastMinima
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient
public import EyringKramer.Multiwell.Spectral.Geometry.Cores
public import EyringKramer.Poisson.Objects

import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Spectral.Geometry.FastBarrier
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Multiwell.Spectral.Local.CubeChains
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Subpath
import TauCeti.Topology.Connected.Basic

/-! # Priority descent paths -/

public section

open Set

namespace EyringKramer.Multiwell.Spectral

private theorem polygonal_descent_path {d : ℕ} {O : Set (Point d)} {x y : Point d}
    (h : Poisson.PolygonallyJoinedIn O x y) : ∃ p : Path x y, MapsTo p univ O := by
  obtain ⟨n, w, rfl, rfl, hw, hseg⟩ := h
  let piece (i : Fin n) := Path.segment (w i.castSucc) (w i.succ)
  refine ⟨Path.concat w piece, mapsTo_univ_iff_range_subset.mpr ?_⟩
  have hpiece (i : Fin n) : range (piece i) ⊆ O := by
    rintro _ ⟨t, rfl⟩
    simpa only [piece, Path.segment_apply, AffineMap.lineMap_apply_module] using
      hseg i t t.property
  clear hseg
  induction n with
  | zero =>
    simpa only [Path.concat_zero, Path.refl_range, singleton_subset_iff] using hw
  | succ n ih =>
    rw [Path.concat_succ]
    exact (Path.trans_range _ _).trans_subset
      (union_subset (ih (w ∘ Fin.castSucc) hw (fun i => hpiece i.castSucc))
        (hpiece (Fin.last n)))

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

private theorem descent_path_height_source {x y : Point d} (p : Path x y) :
    U.U x ≤ sSup (U.U '' range p) :=
  le_csSup ((isCompact_range p.continuous).image U.smooth.continuous).bddAbove
    (mem_image_of_mem U.U p.source_mem_range)

/-- Approximate the infimum over paths in the slow cluster at the requested tolerance. -/
private theorem descent_reference_path {G : ClusterGraph L} {A : MinimumBalls L}
    (v : ↥G.V) (m r : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Path m.val.val r.val.val, MapsTo q univ v.val ∧
      sSup (U.U '' range q) <
        EyringKramer.Multiwell.Comparison.referencePathHeight v m r + δ := by
  have hpath : IsPathConnected v.val := by
    obtain ⟨z, hz, hv⟩ := G.vertex_cluster v.val v.property
    have hopen : IsOpen (connectedComponentIn {x | U.U x < L.H} z) :=
      (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
    rw [hv]
    exact hopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hz)
  obtain ⟨p, hp⟩ := hpath.joinedIn m.val.val m.property r.val.val r.property
  let H := (fun q : Path m.val.val r.val.val => sSup (U.U '' range q)) ''
    {q | MapsTo q univ v.val}
  have hne : H.Nonempty := ⟨_, ⟨p, fun t _ => hp t, rfl⟩⟩
  have hb : BddBelow H := by
    refine ⟨U.U m.val.val, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact descent_path_height_source q
  have hlt : sInf H < sInf H + δ := lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨q, hq, rfl⟩, hheight⟩ := (csInf_lt_iff hb hne).mp hlt
  exact ⟨q, hq, hheight⟩

/-- Approximate the target barrier, extending the last endpoint into the target interior. -/
private theorem descent_target_interior_path (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (m : ↥A.minima) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ interior (targetSet A D), ∃ q : Path m.val y,
      sSup (U.U '' range q) < targetBarrier G A D hD hne m + δ := by
  let H := {r : ℝ | ∃ y ∈ targetSet A D, ∃ q : Path m.val y, r = sSup (U.U '' range q)}
  have hneH : H.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    let a := ref ⟨v, hD hv⟩
    refine ⟨_, a.val.val, (mem_targetSet A D _).2 ⟨a.val, ⟨v, hv, a.property⟩,
      Metric.mem_closedBall_self (A.radius_pos a.val).le⟩, Path.segment m.val a.val.val, rfl⟩
  have hb : BddBelow H := by
    refine ⟨U.U m.val, ?_⟩
    rintro _ ⟨y, _, q, rfl⟩
    exact descent_path_height_source q
  let c := targetBarrier G A D hD hne m + δ
  have hlt : sInf H < c := lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨z, hz, p, rfl⟩, hp⟩ := (csInf_lt_iff hb hneH).mp hlt
  have hu := (isCompact_range p.continuous).sSup_lt_iff_of_continuous
    (range_nonempty p) U.smooth.continuous.continuousOn c
  have hlow : U.U z < c := hu.mp hp z p.target_mem_range
  obtain ⟨a, ha, hza⟩ := (mem_targetSet A D z).mp hz
  have hclosure : z ∈ closure (Metric.ball a.val (A.radius a)) := by
    rwa [closure_ball _ (A.radius_pos a).ne']
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt U.smooth.continuous continuous_const) z hlow
  obtain ⟨y, hyρ, hya⟩ := mem_closure_iff.mp hclosure _ Metric.isOpen_ball
    (Metric.mem_ball_self hρ)
  have hy : y ∈ interior (targetSet A D) := by
    apply interior_mono (s := Metric.closedBall a.val (A.radius a)) _
      (Metric.ball_subset_interior_closedBall hya)
    exact fun w hw => (mem_targetSet A D w).mpr ⟨a, ha, hw⟩
  let q := p.trans (Path.segment z y)
  refine ⟨y, hy, q, ((isCompact_range q.continuous).sSup_lt_iff_of_continuous
    (range_nonempty q) U.smooth.continuous.continuousOn c).mpr ?_⟩
  intro w hw
  rw [show q = p.trans (Path.segment z y) from rfl, Path.trans_range, Path.range_segment] at hw
  exact hw.elim (hu.mp hp w) (fun hw => hsub
    ((convex_ball z ρ).segment_subset (Metric.mem_ball_self hρ) hyρ hw))

/-- Route through the first available target, slow-cluster or fast-minimum branch. -/
theorem exists_priority_descent_path {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa) (η : ℝ) (hη : ηa ≤ η)
    (x : Point d) :
    let O := (connectedComponentIn {y | U.U y < U.U x + η / 8} x);
    let T : Prop := (∃ m : ↥A.minima, m.val ∈ O ∧ ∃ v ∈ D, m.val ∈ v);
    let S₀ : Prop := (∃ (m : ↥A.minima) (v : SlowVertex G A D 0),
      m.val ∈ O ∧ m.val ∈ v.val.val.val);
    ∃ (e : Option (SlowVertex G A D 0)) (y : Point d) (γ : Path x y),
      e.elim (y ∈ interior (targetSet A D)) (fun v => y = (ref v.val.val).val.val) ∧
      (T → e = none ∧ MapsTo γ univ O ∧ Poisson.PolygonallyJoinedIn O x y) ∧
      (¬T ∧ S₀ → ∃ (v : SlowVertex G A D 0) (m : ↥A.minima) (p : Path x m.val)
        (q : Path m.val y) (hmv : m.val ∈ v.val.val.val),
        e = some v ∧ m.val ∈ O ∧ MapsTo p univ O ∧ Poisson.PolygonallyJoinedIn O x m.val ∧
          MapsTo q univ v.val.val.val ∧
          sSup (U.U '' Set.range q) <
            EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val ⟨m, hmv⟩
              (ref v.val.val) + η / 8 ∧ γ = p.trans q) ∧
      (¬T ∧ ¬S₀ → ∃ (m : ↥A.minima) (p : Path x m.val) (q : Path m.val y),
        e = none ∧ m.val ∈ O ∧ m ∈ fastMinima G A D 0 ∧
          (∀ v : SlowVertex G A D 0, m.val ∉ v.val.val.val) ∧ MapsTo p univ O ∧
          Poisson.PolygonallyJoinedIn O x m.val ∧
          sSup (U.U '' Set.range q) < targetBarrier G A D hD hne m + η / 8 ∧
          γ = p.trans q) := by
  classical
  intro O T S₀
  have hδ : 0 < η / 8 := div_pos (hηa.trans_le hη) (by norm_num)
  have hxlt : U.U x < U.U x + η / 8 := lt_add_of_pos_right _ hδ
  have hx : x ∈ O := mem_connectedComponentIn hxlt
  obtain ⟨_, _, hpoly, hexists⟩ := (Interfaces.sublevel_components U _).1 x hxlt
  by_cases hT : T
  · have hTw := hT
    obtain ⟨m, hm, htarget⟩ := hTw
    have hball : Metric.closedBall m.val (A.radius m) ⊆ targetSet A D :=
      fun z hz => (mem_targetSet A D z).mpr ⟨m, htarget, hz⟩
    have hint : m.val ∈ interior (targetSet A D) := interior_mono hball
      (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (A.radius_pos m)))
    have hxm := hpoly x hx m.val hm
    obtain ⟨p, hp⟩ := polygonal_descent_path hxm
    exact ⟨none, m.val, p, hint, fun _ => ⟨rfl, hp, hxm⟩,
      fun h => (h.1 hT).elim, fun h => (h.1 hT).elim⟩
  by_cases hS : S₀
  · have hSw := hS
    obtain ⟨m, v, hm, hmv⟩ := hSw
    have hxm := hpoly x hx m.val hm
    obtain ⟨p, hp⟩ := polygonal_descent_path hxm
    obtain ⟨q, hq, hheight⟩ := descent_reference_path v.val.val ⟨m, hmv⟩ (ref v.val.val) hδ
    exact ⟨some v, (ref v.val.val).val.val, p.trans q, rfl, fun h => (hT h).elim,
      fun _ => ⟨v, m, p, q, hmv, rfl, hm, hp, hxm, hq, hheight, rfl⟩,
      fun h => (h.2 hS).elim⟩
  obtain ⟨z, hz, hmin, _⟩ := hexists
  let m : ↥A.minima := ⟨z, (A.mem_minima z).mpr hmin⟩
  have hm : m.val ∈ O := hz
  have htarget : ∀ v ∈ D, m.val ∉ v := fun v hv hmv => hT ⟨m, hm, v, hv, hmv⟩
  have hslow : ∀ v : SlowVertex G A D 0, m.val ∉ v.val.val.val :=
    fun v hmv => hS ⟨m, v, hm, hmv⟩
  have houtside : m.val ∉ targetSet A D := by
    intro hmem
    obtain ⟨a, ha, hma⟩ := (mem_targetSet A D m.val).mp hmem
    have heq : m = a := by
      by_contra hne
      exact disjoint_left.mp (A.disjoint hne)
        (Metric.mem_closedBall_self (A.radius_pos m).le) hma
    obtain ⟨v, hv, hav⟩ := ha
    exact htarget v hv (heq.symm ▸ hav)
  have hnonzero : U.U m.val ≠ 0 := by
    intro hzero
    obtain ⟨v, hv, hvD, hmv⟩ := (h₁ m htarget).2 hzero
    let w : FreeVertex G D := ⟨⟨v, hv⟩, hvD⟩
    have hw : w ∈ slowVertices G A D 0 := by
      simp only [slowVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨m, hmv, hzero⟩
    exact hslow ⟨w, hw⟩ hmv
  have hfast : m ∈ fastMinima G A D 0 := by
    simp only [fastMinima, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨houtside, fun h => hnonzero h.1⟩
  have hxm := hpoly x hx m.val hm
  obtain ⟨p, hp⟩ := polygonal_descent_path hxm
  obtain ⟨y, hy, q, hq⟩ := descent_target_interior_path G A D hD hne ref m hδ
  exact ⟨none, y, p.trans q, hy, fun h => (hT h).elim, fun h => (hS h.2).elim,
    fun _ => ⟨m, p, q, rfl, hm, hfast, hslow, hp, hxm, hq, rfl⟩⟩

/-- The priority descent path stays below the starting height plus the fast climb and slack. -/
theorem exists_priority_descent_path_climb {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (_N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (_Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (x : Point d) :
    let O := (connectedComponentIn {y | U.U y < U.U x + η / 8} x);
    let T : Prop := (∃ m : ↥A.minima, m.val ∈ O ∧ ∃ v ∈ D, m.val ∈ v);
    let S₀ : Prop := (∃ (m : ↥A.minima) (v : SlowVertex G A D 0),
      m.val ∈ O ∧ m.val ∈ v.val.val.val);
    ∃ (e : Option (SlowVertex G A D 0)) (y : Point d) (γ : Path x y),
      sSup (U.U '' Set.range γ) < U.U x + fastBarrier G A D hD hne 0 ref href + 2 * (η / 8) ∧
      e.elim (y ∈ interior (targetSet A D)) (fun v => y = (ref v.val.val).val.val) ∧
      (T → e = none ∧ MapsTo γ univ O ∧ Poisson.PolygonallyJoinedIn O x y) ∧
      (¬T ∧ S₀ → ∃ (v : SlowVertex G A D 0) (m : ↥A.minima) (p : Path x m.val)
        (q : Path m.val y) (hmv : m.val ∈ v.val.val.val),
        e = some v ∧ m.val ∈ O ∧ MapsTo p univ O ∧ Poisson.PolygonallyJoinedIn O x m.val ∧
          MapsTo q univ v.val.val.val ∧
          sSup (U.U '' Set.range q) <
            EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val ⟨m, hmv⟩
              (ref v.val.val) + η / 8 ∧ γ = p.trans q) ∧
      (¬T ∧ ¬S₀ → ∃ (m : ↥A.minima) (p : Path x m.val) (q : Path m.val y),
        e = none ∧ m.val ∈ O ∧ m ∈ fastMinima G A D 0 ∧
          (∀ v : SlowVertex G A D 0, m.val ∉ v.val.val.val) ∧ MapsTo p univ O ∧
          Poisson.PolygonallyJoinedIn O x m.val ∧
          sSup (U.U '' Set.range q) < targetBarrier G A D hD hne m + η / 8 ∧
          γ = p.trans q) := by
  intro O T S₀
  obtain ⟨e, y, γ, hend, htarget, hslow, hfast⟩ :=
    exists_priority_descent_path G A D hD hne ref h₁ ηa hηa η hη x
  refine ⟨e, y, γ, ?_, hend, htarget, hslow, hfast⟩
  let J := fastBarrier G A D hD hne 0 ref href
  let Jslow (v : SlowVertex G A D 0) :=
    EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val)
  let Jfast : Set ℝ := {r | ∃ m ∈ fastMinima G A D 0,
    (∀ v : SlowVertex G A D 0, m.val ∉ v.val.val.val) ∧
      r = targetBarrier G A D hD hne m - U.U m.val}
  have hJ : J = max (sSup ({0} ∪ range Jslow)) (sSup ({0} ∪ Jfast)) := rfl
  have hbslow : BddAbove ({0} ∪ range Jslow) :=
    ((finite_singleton 0).union (finite_range Jslow)).bddAbove
  have hzero : 0 ≤ J := by
    rw [hJ]
    exact (le_csSup hbslow (Or.inl rfl)).trans (le_max_left _ _)
  have hδ : 0 < η / 8 := div_pos (hηa.trans_le hη) (by norm_num)
  let c := U.U x + J + 2 * (η / 8)
  have hfirst : U.U x + η / 8 < c := by
    dsimp only [c]
    linarith only [hδ, hzero]
  have hO {z : Point d} (hz : z ∈ O) : U.U z < U.U x + η / 8 :=
    connectedComponentIn_subset _ _ hz
  have hheight {a b : Point d} (p : Path a b) :
      sSup (U.U '' range p) < c ↔ ∀ z ∈ range p, U.U z < c :=
    (isCompact_range p.continuous).sSup_lt_iff_of_continuous
      (range_nonempty p) U.smooth.continuous.continuousOn c
  have hjoin {m : Point d} (p : Path x m) (q : Path m y) (hp : MapsTo p univ O)
      (hq : sSup (U.U '' range q) < c) : sSup (U.U '' range (p.trans q)) < c := by
    apply (hheight (p.trans q)).mpr
    rw [Path.trans_range]
    exact fun z hz => hz.elim
      (fun h => (hO (mapsTo_univ_iff_range_subset.mp hp h)).trans hfirst)
      ((hheight q).mp hq z)
  by_cases hT : T
  · exact (hheight γ).mpr fun z hz =>
      (hO (mapsTo_univ_iff_range_subset.mp (htarget hT).2.1 hz)).trans hfirst
  by_cases hS : S₀
  · obtain ⟨v, m, p, q, hmv, _, hm, hp, _, _, hq, rfl⟩ := hslow ⟨hT, hS⟩
    let a : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val.val.val := ⟨m, hmv⟩
    have hclimb :
        EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val a (ref v.val.val) -
          U.U m.val ≤ Jslow v :=
      le_csSup (finite_range _).bddAbove (mem_range_self a)
    have hv : Jslow v ≤ J := by
      rw [hJ]
      exact (le_csSup hbslow (Or.inr (mem_range_self v))).trans (le_max_left _ _)
    refine hjoin p q hp (hq.trans ?_)
    dsimp only [c]
    linarith only [hO hm, hclimb.trans hv]
  · obtain ⟨m, p, q, _, hm, hmf, hms, hp, _, hq, rfl⟩ := hfast ⟨hT, hS⟩
    have hbfast : BddAbove ({0} ∪ Jfast) := by
      refine ((finite_singleton 0).union ((finite_range
        (fun m : ↥A.minima => targetBarrier G A D hD hne m - U.U m.val)).subset ?_)).bddAbove
      rintro _ ⟨m, _, _, rfl⟩
      exact mem_range_self m
    have hclimb : targetBarrier G A D hD hne m - U.U m.val ≤ J := by
      rw [hJ]
      exact (le_csSup hbfast (Or.inr ⟨m, hmf, hms, rfl⟩)).trans (le_max_right _ _)
    refine hjoin p q hp (hq.trans ?_)
    dsimp only [c]
    linarith only [hO hm, hclimb]


open MeasureTheory Metric Topology

/-- Inscribe a centered cube using the product-space metric transported by `PiLp.homeomorph`. -/
private theorem descent_cube_in_open {d : ℕ} {O : Set (Point d)} (hO : IsOpen O)
    {x : Point d} (hx : x ∈ O) :
    ∃ C : Poisson.Cube d, C.center = x ∧ C.set ⊆ O := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (e.isOpenMap O hO) (e x) (mem_image_of_mem e hx)
  refine ⟨⟨x, r, hr⟩, rfl, fun y hy => ?_⟩
  have hey : e y ∈ ball (e x) r := by
    apply mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_)
    intro i
    rw [Real.dist_eq]
    change |y i - x i| < r
    exact hy i
  obtain ⟨z, hz, hez⟩ := hball hey
  exact e.injective hez ▸ hz

/-- Convert Tau Ceti's connected-cover reachability into a chain of overlapping cubes,
retaining the prescribed endpoint cubes. -/
private theorem descent_chain_in_open {d : ℕ} {W T : Set (Point d)} (hW : IsOpen W)
    (hT : IsPreconnected T) (hTW : T ⊆ W) {x y : Point d} (hx : x ∈ T) (hy : y ∈ T)
    (C Q : Poisson.Cube d) (hxC : x ∈ C.set) (hyQ : y ∈ Q.set)
    (hC : C.set ⊆ W) (hQ : Q.set ⊆ W) :
    ∃ S : Poisson.CubeChain d, S.cube 0 = C ∧ S.cube (Fin.last S.length) = Q ∧
      S.set ⊆ W := by
  let good : Set (Poisson.Cube d) := {D | D.set ⊆ W}
  have hcover : T ⊆ ⋃ D ∈ good, D.set := by
    intro z hz
    obtain ⟨D, rfl, hD⟩ := descent_cube_in_open hW (hTW hz)
    exact mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨hD, Poisson.ball_subset_cube _
      (mem_ball_self D.radius_pos)⟩⟩
  have hreach := hT.reflTransGen_of_subset_biUnion (U := Poisson.Cube.set)
    (T := good) (fun D _ => Poisson.cube_isOpen D) hcover
    hC ⟨x, hxC, hx⟩ hQ ⟨y, hyQ, hy⟩
  clear hy hyQ hQ
  induction hreach with
  | refl => exact ⟨⟨0, fun _ => C, fun i => i.elim0⟩, rfl, rfl, iUnion_subset fun _ => hC⟩
  | @tail D E _ hDE ih =>
    obtain ⟨S, h0, hl, hS⟩ := ih
    have hover : 0 < volume ((S.cube (Fin.last S.length)).set ∩ E.set) := by
      rw [hl]
      exact ((Poisson.cube_isOpen D).inter (Poisson.cube_isOpen E)).measure_pos volume
        (hDE.2.2.mono inter_subset_left)
    obtain ⟨S', h0', hl', hS'⟩ := Poisson.cubeChain_snoc S E hover
    refine ⟨S', h0'.trans h0, hl', iUnion_subset fun i => ?_⟩
    rcases hS' i with hi | ⟨j, hi⟩
    · exact hi ▸ hDE.2.1
    · exact hi ▸ (subset_iUnion (fun k => (S.cube k).set) j).trans hS

/-- Thicken the priority descent path, retaining the centered first cube and its oscillation,
and apply the sharp weighted chain inequality uniformly in the Dirichlet function. -/
theorem exists_descent_cube_chain {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (x : Point d) :
    let J := (fastBarrier G A D hD hne 0 ref href);
    let b := (fun (e : Option (SlowVertex G A D 0)) (f : Point d → ℝ) =>
      e.elim 0 (fun v =>
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val.val).cube.set f));
    ∃ (e : Option (SlowVertex G A D 0)) (chain : Poisson.CubeChain d) (C : ℝ),
      0 < C ∧ let Q₀ := (chain.cube 0);
      x ∈ Q₀.set ∧ Q₀.center = x ∧
      (∀ y ∈ Q₀.set, U.U x - min (η / 8) (offCoreGap G A D 0 / 2) < U.U y) ∧
      (∀ v, e = some v → ¬ ∃ m : ↥A.minima,
        m.val ∈ connectedComponentIn {y | U.U y < U.U x + η / 8} x ∧
          ∃ w ∈ D, m.val ∈ w) ∧
      sSup (U.U '' chain.set) < sInf (U.U '' Q₀.set) + J + η / 2 ∧
      e.elim ((chain.cube (Fin.last chain.length)).set ⊆ interior (targetSet A D))
        (fun v => chain.cube (Fin.last chain.length) = (Q v.val.val).cube) ∧
      (∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
        EyringKramer.Multiwell.Comparison.referenceMean
          (chain.cube (Fin.last chain.length)).set f = b e f) ∧
      (∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
        (∫ x in (Q₀.set), (f x - b e f) ^ 2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η / 2) / ε) * formEnergy U ε g) := by
  classical
  intro J b
  have hηpos : 0 < η := hηa.trans_le hη
  have hgap := offCoreGap_pos G A D hD hne (N.above_h.trans N.below_H) h₁
  let δ := min (η / 8) (offCoreGap G A D 0 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδη : δ ≤ η / 8 := min_le_left _ _
  obtain ⟨e, y, γ, hγ, hend, htarget, _, _⟩ :=
    exists_priority_descent_path_climb G A D hD hne N ref href h₁ ηa hηa Q η hη x
  let c := U.U x + J + 3 * (η / 8)
  let W : Set (Point d) := {z | U.U z < c}
  have hW : IsOpen W := isOpen_lt U.smooth.continuous continuous_const
  have hγW : range γ ⊆ W := by
    intro z hz
    have hzU := le_csSup ((isCompact_range γ.continuous).image
      U.smooth.continuous).bddAbove (mem_image_of_mem U.U hz)
    change U.U z < c
    dsimp only [c]
    linarith only [hzU, hγ, hηpos]
  obtain ⟨C₀, hC₀x, hC₀⟩ := descent_cube_in_open
    (hW.inter (isOpen_lt continuous_const U.smooth.continuous))
    (show x ∈ W ∩ {z | U.U x - δ / 2 < U.U z} from
      ⟨hγW γ.source_mem_range, by dsimp; linarith only [hδ]⟩)
  have hxC₀ : x ∈ C₀.set := by
    rw [← hC₀x]
    intro i
    simpa only [sub_self, abs_zero] using C₀.radius_pos
  have hbounded (C : Poisson.Cube d) : BddAbove (U.U '' C.set) :=
    (((isCompact_closedBall C.center (((d : ℝ) + 1) * C.radius)).image
      U.smooth.continuous).bddAbove).mono (image_mono (Poisson.cube_subset_closedBall C))
  obtain ⟨E, hyE, hEW, hE⟩ : ∃ E : Poisson.Cube d,
      y ∈ E.set ∧ E.set ⊆ W ∧
        e.elim (E.set ⊆ interior (targetSet A D)) (fun v => E = (Q v.val.val).cube) := by
    cases e with
    | none =>
      obtain ⟨E, hEy, hE⟩ := descent_cube_in_open (hW.inter isOpen_interior)
        ⟨hγW γ.target_mem_range, hend⟩
      refine ⟨E, ?_, fun z hz => (hE hz).1, fun z hz => (hE hz).2⟩
      rw [← hEy]
      intro i
      simpa only [sub_self, abs_zero] using E.radius_pos
    | some v =>
      change y = (ref v.val.val).val.val at hend
      have href0 := (slow_reference_height_and_climb G A D hD hne 0 N ref href h₁ v).1
      have hyU := le_csSup ((isCompact_range γ.continuous).image
        U.smooth.continuous).bddAbove (mem_image_of_mem U.U γ.target_mem_range)
      have hQheight := (Q v.val.val).height
      rw [href0, zero_add] at hQheight
      refine ⟨(Q v.val.val).cube, ?_, ?_, rfl⟩
      · rw [hend, ← (Q v.val.val).center]
        intro i
        simpa only [sub_self, abs_zero] using (Q v.val.val).cube.radius_pos
      · intro z hz
        have hzU := (le_csSup (hbounded (Q v.val.val).cube)
          (mem_image_of_mem U.U hz)).trans_lt hQheight
        have hrefU : U.U y = 0 := (congrArg U.U hend).trans href0
        rw [hrefU] at hyU
        change U.U z < c
        dsimp only [c]
        linarith only [hzU, hyU, hγ, hη, hηpos]
  obtain ⟨chain, h0, hl, hchain⟩ := descent_chain_in_open hW
    (isPreconnected_range γ.continuous) hγW γ.source_mem_range γ.target_mem_range
    C₀ E hxC₀ hyE (fun z hz => (hC₀ hz).1) hEW
  have hx0 : x ∈ (chain.cube 0).set := h0 ▸ hxC₀
  have hclimb : sSup (U.U '' chain.set) <
      sInf (U.U '' (chain.cube 0).set) + J + η / 2 := by
    have hsup : sSup (U.U '' chain.set) ≤ c := by
      refine csSup_le (s := U.U '' chain.set)
        ⟨U.U x, x, mem_iUnion.mpr ⟨0, hx0⟩, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hchain hz).le
    have hinf : U.U x - δ / 2 ≤ sInf (U.U '' (chain.cube 0).set) := by
      refine le_csInf (s := U.U '' (chain.cube 0).set) ⟨U.U x, x, hx0, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [h0] at hz
      exact (hC₀ hz).2.le
    dsimp only [c] at hsup
    linarith only [hsup, hinf, hδη, hηpos]
  have hlast : e.elim ((chain.cube (Fin.last chain.length)).set ⊆
      interior (targetSet A D))
      (fun v => chain.cube (Fin.last chain.length) = (Q v.val.val).cube) := hl ▸ hE
  have hmean (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε)
      (hfg : DirichletGradient U ε (targetSet A D) f g) :
      EyringKramer.Multiwell.Comparison.referenceMean
        (chain.cube (Fin.last chain.length)).set f = b e f := by
    cases e with
    | none =>
      change _ = 0
      unfold EyringKramer.Multiwell.Comparison.referenceMean
      suffices hz : (∫ z in (chain.cube (Fin.last chain.length)).set, f z) = 0 by
        rw [hz, mul_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae hfg.2,
        ae_restrict_mem (Poisson.cube_isOpen _).measurableSet] with z hz hzC
      exact hz (interior_subset (hlast hzC))
    | some v =>
      change _ = EyringKramer.Multiwell.Comparison.referenceMean (Q v.val.val).cube.set f
      rw [hlast]
  let ell : ℝ := 1 + ∑ i, 2 * (chain.cube i).radius
  have hellpos : 0 < ell := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (mul_pos two_pos (chain.cube i).radius_pos).le)
  have hell (i) : 2 * (chain.cube i).radius ≤ ell :=
    (Finset.single_le_sum (fun j _ => (mul_pos two_pos (chain.cube j).radius_pos).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let overlap (i : Fin chain.length) :=
    volume.real ((chain.cube i.castSucc).set ∩ (chain.cube i.succ).set)
  have hoverpos (i) : 0 < overlap i := ENNReal.toReal_pos (chain.overlap i).ne'
    ((measure_mono inter_subset_left).trans_lt
      ((isBounded_closedBall.subset
        (Poisson.cube_subset_closedBall (chain.cube i.castSucc))).measure_lt_top)).ne
  let weights : Option (Fin chain.length) → ℝ := fun i => i.elim 1 overlap
  obtain ⟨i₀, _, hi₀⟩ := Set.exists_min_image univ weights (Set.toFinite _)
    ⟨none, mem_univ _⟩
  let omega := weights i₀
  have homega : 0 < omega := by
    cases i₀ with
    | none => exact zero_lt_one
    | some i => exact hoverpos i
  have hover (i) : omega ≤ overlap i := hi₀ (some i) (mem_univ _)
  let K := (((chain.length : ℝ) + 1) *
    ((1 + 4 * (chain.length : ℝ) * ell ^ d / omega) * (d : ℝ) * ell ^ 2))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨e, chain, K + 1, by positivity, hx0, ?_, ?_, ?_, hclimb, hlast, hmean, ?_⟩
  · exact (congrArg (fun C : Poisson.Cube d => C.center) h0).trans hC₀x
  · intro z hz
    rw [h0] at hz
    have hzU : U.U x - δ / 2 < U.U z := (hC₀ hz).2
    change U.U x - δ < U.U z
    linarith only [hzU, hδ]
  · intro v hev hT
    have he := (htarget hT).1
    rw [hev] at he
    cases he
  · intro ε f g hfg
    have hlocal := Interfaces.weighted_H1_local U.U U.smooth ε ε.property.1 f g
      hfg.1 (Lp.memLp f) (Lp.memLp g)
    have hH1 : Poisson.MemH1LocOn ⊤ (fun z => f z) (fun z => g z) :=
      ⟨IsWeakGradient.hasWeakFDerivOn hfg.1 ⊤, fun T hT _ => hlocal.2 T hT⟩
    have hbound := weighted_cube_chain_sharp U.dim_pos chain ell omega hell homega hover
      U.U U.smooth.continuous f g hH1 ε ε.property.1
    change (∫ z in (chain.cube 0).set,
      (f z - EyringKramer.Multiwell.Comparison.referenceMean
        (chain.cube (Fin.last chain.length)).set f) ^ 2 ∂gibbs U.U ε) ≤
      K * (ε : ℝ)⁻¹ *
        Real.exp ((sSup (U.U '' chain.set) - sInf (U.U '' (chain.cube 0).set)) / ε) *
          ((ε : ℝ) * ∫ z in chain.set, ‖g z‖ ^ 2 ∂gibbs U.U ε) at hbound
    rw [hmean ε f g hfg] at hbound
    have henergy : ((ε : ℝ) * ∫ z in chain.set, ‖g z‖ ^ 2 ∂gibbs U.U ε) ≤
        formEnergy U ε g := by
      apply mul_le_mul_of_nonneg_left _ ε.property.1.le
      exact setIntegral_le_integral (Lp.memLp g |>.integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun z => sq_nonneg ‖g z‖)
    refine hbound.trans ?_
    have hexp : Real.exp ((sSup (U.U '' chain.set) -
        sInf (U.U '' (chain.cube 0).set)) / ε) ≤ Real.exp ((J + η / 2) / ε) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_div_iff_of_pos_right ε.property.1).mpr (by linarith only [hclimb])
    have hbigcoeff : 0 ≤ (K + 1) * (ε : ℝ)⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.mpr ε.property.1.le)
    have hlocenergy : 0 ≤ (ε : ℝ) * ∫ z in chain.set, ‖g z‖ ^ 2 ∂gibbs U.U ε :=
      mul_nonneg ε.property.1.le (integral_nonneg fun z => sq_nonneg ‖g z‖)
    calc
      _ ≤ ((K + 1) * (ε : ℝ)⁻¹) * Real.exp ((J + η / 2) / ε) *
          ((ε : ℝ) * ∫ z in chain.set, ‖g z‖ ^ 2 ∂gibbs U.U ε) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (inv_nonneg.mpr ε.property.1.le)) hexp (Real.exp_pos _).le hbigcoeff)
          hlocenergy
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (mul_nonneg hbigcoeff (Real.exp_pos _).le)

/-- Extract a finite cover of the compact set from the first cubes of the descent chains. -/
theorem exists_descent_cover {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (Y : Set (Point d)) (hY : IsCompact Y) :
    let J := (fastBarrier G A D hD hne 0 ref href);
    let b := (fun (e : Option (SlowVertex G A D 0)) (f : Point d → ℝ) =>
      e.elim 0 (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val.val).cube.set f));
    ∃ (n : ℕ) (Q₀ : Fin n → Poisson.Cube d) (e : Fin n → Option (SlowVertex G A D 0))
      (centers : Fin n → Point d) (C : ℝ), 0 < C ∧
      (∀ k, centers k ∈ Y ∧ (Q₀ k).center = centers k ∧
        (∀ y ∈ (Q₀ k).set,
          U.U (centers k) - min (η / 8) (offCoreGap G A D 0 / 2) < U.U y) ∧
        (∀ v, e k = some v → ¬ ∃ m : ↥A.minima,
          m.val ∈ connectedComponentIn {y | U.U y < U.U (centers k) + η / 8} (centers k) ∧
            ∃ w ∈ D, m.val ∈ w)) ∧ Y ⊆ ⋃ k, (Q₀ k).set ∧
      (∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g → ∀ k,
        (∫ x in (Q₀ k).set, (f x - b (e k) f) ^ 2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) := by
  classical
  intro J b
  choose label chain localC _hlocalC hmem hcenter hlow hpriority _hclimb _hlast _hmean hbound using
    fun x : Y => exists_descent_cube_chain G A D hD hne N ref href h₁ ηa hηa Q η hη x.val
  let firstCube (x : Y) := (chain x).cube 0
  have hcover : Y ⊆ ⋃ x : Y, (firstCube x).set := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hY.elim_finite_subcover (fun x => (firstCube x).set)
    (fun x => Poisson.cube_isOpen (firstCube x)) hcover
  let index : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  let point (k : Fin (Fintype.card t)) : Y := (index.symm k).val
  let constants := insert (1 : ℝ) (t.image localC)
  let C := constants.sup' (Finset.insert_nonempty _ _) id
  have hC : 0 < C := zero_lt_one.trans_le (Finset.le_sup' id (Finset.mem_insert_self _ _))
  refine ⟨Fintype.card t, firstCube ∘ point, label ∘ point, Subtype.val ∘ point, C, hC,
    ?_, ?_, ?_⟩
  · intro k
    exact ⟨(point k).property, hcenter (point k), hlow (point k), hpriority (point k)⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨index ⟨j, hj⟩, ?_⟩
    simpa only [Function.comp_apply, point, Equiv.symm_apply_apply] using hxj
  · intro ε f g hfg k
    have hlocal_le : localC (point k) ≤ C :=
      Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem localC
        (index.symm k).property))
    have hinv := inv_nonneg.mpr ε.property.1.le
    have hexp : Real.exp ((J + η / 2) / ε) ≤ Real.exp ((J + η) / ε) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_div_iff_of_pos_right ε.property.1).mpr
        (add_le_add le_rfl (half_le_self (hηa.trans_le hη).le))
    have henergy : 0 ≤ formEnergy U ε g := by
      rw [formEnergy_eq_gibbsEnergy]
      exact gibbsEnergy_self_nonneg U ε g
    exact (hbound (point k) ε f g hfg).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hlocal_le hinv) hexp
        (Real.exp_pos _).le (mul_nonneg hC.le hinv)) henergy)

/-- On a compact set avoiding the slow-core interiors, the slow-labelled descent cubes
stay at height at least half the off-core gap. -/
theorem exists_descent_cover_offcore {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (Y : Set (Point d)) (hY : IsCompact Y) :
    let J := (fastBarrier G A D hD hne 0 ref href);
    let b := (fun (e : Option (SlowVertex G A D 0)) (f : Point d → ℝ) =>
      e.elim 0 (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val.val).cube.set f));
    ∃ (n : ℕ) (Q₀ : Fin n → Poisson.Cube d) (e : Fin n → Option (SlowVertex G A D 0))
      (C : ℝ), 0 < C ∧ Y ⊆ ⋃ k, (Q₀ k).set ∧
      (∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g → ∀ k,
        (∫ x in (Q₀ k).set, (f x - b (e k) f) ^ 2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) ∧
      (Y ∩ interior (slowCores G A D 0) = ∅ →
        ∀ k (v : SlowVertex G A D 0), e k = some v →
          ∀ x ∈ (Q₀ k).set, offCoreGap G A D 0 / 2 ≤ U.U x) := by
  intro J b
  obtain ⟨n, Q₀, e, centers, C, hC, hcenters, hcover, henergy⟩ :=
    exists_descent_cover G A D hD hne N ref href h₁ ηa hηa Q η hη Y hY
  refine ⟨n, Q₀, e, C, hC, hcover, henergy, ?_⟩
  intro hYoff k v hv
  obtain ⟨hcY, _, hosc, hpriority⟩ := hcenters k
  have htarget : centers k ∉ targetClusters D := by
    intro hc
    obtain ⟨w, hwD, hcw⟩ := mem_iUnion₂.mp hc
    have hlt : U.U (centers k) < U.U (centers k) + η / 8 :=
      lt_add_of_pos_right _ (div_pos (hηa.trans_le hη) (by norm_num))
    obtain ⟨m, hmw, hm, hlocal⟩ :=
      (Interfaces.sublevel_components U _).2 L w (G.vertex_cluster w (hD hwD)) _ hcw hlt
    exact hpriority v hv ⟨⟨m, (A.mem_minima m).mpr hlocal⟩, hm, w, hwD, hmw⟩
  have hcOff : centers k ∈ offCoreSet G A D 0 :=
    (mem_offCoreSet G A D 0 _).mpr ⟨htarget, fun hc => by
      have hmem : centers k ∈ Y ∩ interior (slowCores G A D 0) := ⟨hcY, hc⟩
      rw [hYoff] at hmem
      exact hmem⟩
  obtain ⟨a, ha, q, hquad⟩ := U.quadratic_lower
  have hbdd : BddBelow ((fun x => U.U x - 0) '' offCoreSet G A D 0) := by
    refine ⟨-q, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    change -q ≤ U.U x - 0
    have hnonneg : 0 ≤ a * ‖x‖ ^ 2 := mul_nonneg ha.le (sq_nonneg ‖x‖)
    linarith only [hquad x, hnonneg]
  have hgap : offCoreGap G A D 0 ≤ U.U (centers k) := by
    rw [(offCoreGap_eq G A D hD hne).2.1, ite_eq_right (Nonempty.ne_empty ⟨centers k, hcOff⟩)]
    exact (min_le_right _ _).trans (csInf_le hbdd ⟨centers k, hcOff, sub_zero _⟩)
  intro x hx
  calc
    offCoreGap G A D 0 / 2 = offCoreGap G A D 0 - offCoreGap G A D 0 / 2 := by ring
    _ ≤ U.U (centers k) - min (η / 8) (offCoreGap G A D 0 / 2) :=
      sub_le_sub hgap (min_le_right _ _)
    _ ≤ U.U x := (hosc x hx).le

/-- A compact set has a finite descent cover with a uniform energy bound and a conditional
height bound on the slow-labelled cubes. -/
theorem descent_chains {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (Y : Set (Point d)) (hY : IsCompact Y) :
    let J := (fastBarrier G A D hD hne 0 ref href);
    let b := (fun (e : Option (SlowVertex G A D 0)) (f : Point d → ℝ) =>
      e.elim 0 (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val.val).cube.set f));
    ∃ (n : ℕ) (Q₀ : Fin n → Poisson.Cube d) (e : Fin n → Option (SlowVertex G A D 0))
      (C : ℝ), 0 < C ∧ Y ⊆ ⋃ k, (Q₀ k).set ∧
      (∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g → ∀ k,
        (∫ x in (Q₀ k).set, (f x - b (e k) f) ^ 2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) ∧
      (Y ∩ interior (slowCores G A D 0) = ∅ →
        ∀ k (v : SlowVertex G A D 0), e k = some v →
          ∀ x ∈ (Q₀ k).set, offCoreGap G A D 0 / 2 ≤ U.U x) :=
  exists_descent_cover_offcore G A D hD hne N ref href h₁ ηa hηa Q η hη Y hY

end EyringKramer.Multiwell.Spectral
