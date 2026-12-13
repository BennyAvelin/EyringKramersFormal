/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Poisson.Objects

import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Poisson.CubeChains
import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Topology.ConnectedComponents

/-! # Sublevel interfaces for the spectral estimates -/

public section

open scoped Laplacian
open Set Filter

namespace EyringKramer.Multiwell.Spectral.Interfaces

/-- A continuous potential with quadratic growth attains a minimum on every nonempty closed set. -/
theorem coercive_exists_min {d : ℕ} (V : Point d → ℝ) (hV : Continuous V)
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ x, a * ‖x‖ ^ 2 - b ≤ V x)
    (Z : Set (Point d)) (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ x ∈ Z, ∀ y ∈ Z, V x ≤ V y := by
  obtain ⟨x₀, hx₀⟩ := hne
  -- Adapt `Geometry.isCompact_sublevel` to a continuous potential with a supplied growth bound.
  have hcompact : IsCompact {x | V x ≤ V x₀} := by
    apply (isCompact_closedBall (0 : Point d)
      (Real.sqrt (max 0 ((V x₀ + b) / a)))).of_isClosed_subset
        (isClosed_le hV continuous_const)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
    exact le_max_of_le_right
      ((le_div_iff₀' ha).2 (sub_le_iff_le_add.mp ((hbound x).trans hx)))
  obtain ⟨x, hx, hmin⟩ := (hcompact.inter_right hZ).exists_isMinOn
    ⟨x₀, (show V x₀ ≤ V x₀ from le_rfl), hx₀⟩ hV.continuousOn
  refine ⟨x, hx.2, fun y hy => ?_⟩
  by_cases hyle : V y ≤ V x₀
  · exact hmin ⟨hyle, hy⟩
  · exact hx.1.trans (le_of_not_ge hyle)

/-- Points of a cluster are joined by a path inside that cluster. -/
theorem cluster_joinedIn {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {v : Set (Point d)} (hv : IsCluster L v)
    {x y : Point d} (hx : x ∈ v) (hy : y ∈ v) : JoinedIn v x y := by
  obtain ⟨z, _, rfl⟩ := hv
  have hopen : IsOpen {p : Point d | U.U p < L.H} :=
    isOpen_lt U.smooth.continuous continuous_const
  rw [connectedComponentIn_eq hx] at hy ⊢
  exact hopen.joinedIn_of_mem_connectedComponentIn hy

/-- Any two points of an open connected Euclidean set admit a polygonal path in that set. -/
theorem open_connected_polygonally_joined {d : ℕ} (O : Set (Point d))
    (ho : IsOpen O) (hc : IsConnected O) (x y : Point d) (hx : x ∈ O) (hy : y ∈ O) :
    EyringKramer.Poisson.PolygonallyJoinedIn O x y := by
  exact EyringKramer.Poisson.open_connected_polygonally_joined O ho hc x y hx hy

/-- Strict sublevel components have compact closure and threshold frontier. Components restricted
to a second sublevel component have frontier bounded below by the smaller threshold. -/
theorem sublevel_component_geometry {d : ℕ} (V : Point d → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hcoercive : Tendsto V (cocompact (Point d)) atTop) (t : ℝ) (x : Point d)
    (hx : V x < t) :
    (IsOpen (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x) ∧
      Bornology.IsBounded (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x) ∧
      IsCompact (closure (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x)) ∧
      (∀ y ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x),
        ∀ z ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x),
        EyringKramer.Poisson.PolygonallyJoinedIn
          (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x) y z) ∧
      ∀ y ∈ frontier (connectedComponentIn (Set.ofPred (fun y : Point d => V y < t)) x),
        V y = t) ∧
    ∀ (H : ℝ) (v : Set (Point d)) (y : Point d) (_hy : V y < H)
      (_hv : v = connectedComponentIn (Set.ofPred (fun z : Point d => V z < H)) y)
      (_hxv : x ∈ v),
      IsOpen (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x) ∧
      Bornology.IsBounded
        (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x) ∧
      IsCompact
        (closure (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x)) ∧
      (∀ y ∈ (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x),
        ∀ z ∈ (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x),
        EyringKramer.Poisson.PolygonallyJoinedIn
          (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x) y z) ∧
      ∀ y ∈ frontier (connectedComponentIn (v ∩ Set.ofPred (fun y : Point d => V y < t)) x),
        min t H ≤ V y := by
  have hproper (s : ℝ) : IsCompact {z | V z ≤ s} := by
    obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp (hcoercive.eventually_gt_atTop s)
    refine hK.of_isClosed_subset (isClosed_le hV.continuous continuous_const) ?_
    intro z hz
    by_contra hzK
    exact (hKsub hzK).not_ge hz
  let S := {z : Point d | V z < t}
  let C := connectedComponentIn S x
  have hS : IsOpen S := isOpen_lt hV.continuous continuous_const
  have hC : IsOpen C := hS.connectedComponentIn
  obtain ⟨hcompact, hfrontier, _, hpoly⟩ :=
    Geometry.sublevel_component_geometry V hV hproper t x hx
  refine ⟨⟨hC, hcompact.isBounded.subset subset_closure, hcompact, hpoly, hfrontier⟩, ?_⟩
  intro H v y _hy hv hxv
  have hvopen : IsOpen v := hv ▸ (isOpen_lt hV.continuous continuous_const).connectedComponentIn
  let D := connectedComponentIn (v ∩ S) x
  have hD : IsOpen D := (hvopen.inter hS).connectedComponentIn
  have hsub : D ⊆ C := connectedComponentIn_mono x inter_subset_right
  have hDcompact : IsCompact (closure D) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono hsub)
  refine ⟨hD, hDcompact.isBounded.subset subset_closure, hDcompact, ?_, ?_⟩
  · intro z hz w hw
    exact open_connected_polygonally_joined D hD
      (isConnected_connectedComponentIn_iff.mpr ⟨hxv, hx⟩) z w hz hw
  · intro z hz
    by_contra hle
    have hzt : V z < t := (lt_min_iff.mp (lt_of_not_ge hle)).1
    have hzH : V z < H := (lt_min_iff.mp (lt_of_not_ge hle)).2
    have hzclv : z ∈ closure v :=
      closure_mono ((connectedComponentIn_subset (v ∩ S) x).trans inter_subset_left)
        (frontier_subset_closure hz)
    have hzv : z ∈ v := by
      rw [hv] at hzclv ⊢
      rw [← closure_connectedComponentIn_inter_self {z : Point d | V z < H} y]
      exact ⟨hzclv, hzH⟩
    exact (TauCeti.frontier_connectedComponentIn_subset_compl (hvopen.inter hS) x hz) ⟨hzv, hzt⟩

/-- Every nonempty strict sublevel component contains a local minimum minimizing the component. -/
theorem sublevel_component_minimum {d : ℕ} (U : MorsePotential d) (t : ℝ) (x : Point d)
    (hx : U.U x < t) :
    ∃ m ∈ connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x,
      IsLocalMin U.U m ∧
        ∀ y ∈ connectedComponentIn (Set.ofPred (fun z : Point d => U.U z < t)) x,
          U.U m ≤ U.U y := by
  obtain ⟨m, hm, hlocal, hmin⟩ :=
    (Geometry.sublevel_component_geometry U.U U.smooth
      (Geometry.isCompact_sublevel U) t x hx).2.2.1
  exact ⟨m, hm, hlocal, fun y hy => hmin y (subset_closure hy)⟩

/-- A sublevel component through a cluster point contains a local minimum in that cluster. -/
theorem cluster_sublevel_minimum {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (v : Set (Point d)) (hv : IsCluster L v) (x : Point d) (hxv : x ∈ v) (t : ℝ)
    (hx : U.U x < t) :
    ∃ m ∈ v,
      m ∈ connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x ∧
        IsLocalMin U.U m := by
  obtain ⟨y, _hy, hv⟩ := hv
  have hxH : U.U x < L.H :=
    connectedComponentIn_subset {z : Point d | U.U z < L.H} y (hv ▸ hxv)
  have hvx : v = connectedComponentIn {z : Point d | U.U z < L.H} x :=
    hv.trans (connectedComponentIn_eq (hv ▸ hxv))
  obtain ⟨m, hm, hlocal, _hmin⟩ :=
    sublevel_component_minimum U (min t L.H) x (lt_min hx hxH)
  have hmH : m ∈ connectedComponentIn {z : Point d | U.U z < L.H} x :=
    connectedComponentIn_mono x (fun z hz => lt_of_lt_of_le hz (min_le_right t L.H)) hm
  have hmt : m ∈ connectedComponentIn {z : Point d | U.U z < t} x :=
    connectedComponentIn_mono x (fun z hz => lt_of_lt_of_le hz (min_le_left t L.H)) hm
  exact ⟨m, hvx ▸ hmH, hmt, hlocal⟩

/-- Strict sublevel components have polygonal paths and minima, including minima in a
prescribed cluster through the base point. -/
theorem sublevel_components {d : ℕ} (U : MorsePotential d) (t : ℝ) :
    (∀ x : Point d, U.U x < t →
      IsOpen (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x) ∧
      Bornology.IsBounded (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x) ∧
      (∀ y ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x),
        ∀ z ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x),
          EyringKramer.Poisson.PolygonallyJoinedIn
            (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x) y z) ∧
      ∃ m ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x),
        IsLocalMin U.U m ∧
          ∀ y ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x),
            U.U m ≤ U.U y) ∧
    ∀ (L : CommonHeight U) (v : Set (Point d)), IsCluster L v → ∀ x ∈ v, U.U x < t →
      ∃ m ∈ v, m ∈ (connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x) ∧
        IsLocalMin U.U m := by
  have hcoercive : Tendsto U.U (cocompact (Point d)) atTop := by
    refine tendsto_atTop.2 fun s => ?_
    filter_upwards [(Geometry.isCompact_sublevel U s).compl_mem_cocompact] with y hy
    exact (lt_of_not_ge hy).le
  constructor
  · intro x hx
    obtain ⟨hopen, hbounded, _, hpaths, _⟩ :=
      (sublevel_component_geometry U.U U.smooth hcoercive t x hx).1
    exact ⟨hopen, hbounded, hpaths, sublevel_component_minimum U t x hx⟩
  · intro L v hv x hxv hx
    exact cluster_sublevel_minimum v hv x hxv t hx

/-- A Morse potential with exterior confinement has only finitely many local minima. -/
theorem finite_local_minima {d : ℕ} (U : MorsePotential d) : Set.Finite {x | IsLocalMin U.U x} := by
  obtain ⟨K, hK, hconf⟩ := U.confinement
  obtain ⟨t, ht⟩ := hK.bddAbove_image U.smooth.continuous.continuousOn
  refine (Geometry.finite_critical_sublevel U t).subset ?_
  intro x hx
  have hcrit : fderiv ℝ U.U x = 0 := IsLocalMin.fderiv_eq_zero hx
  have hxK : x ∈ K := by
    by_contra hxK
    have hgrad : gradient U.U x = 0 := TauCeti.gradient_eq_zero_iff.mpr hcrit
    have htrace := (Geometry.hessian_posDef_of_isLocalMin U x hx).posSemidef.trace_nonneg
    have hlap : 0 ≤ Δ U.U x := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U.U
        (EuclideanSpace.basisFun (Fin d) ℝ)]
      simpa only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.trace, Matrix.diag, hessianMatrix, Matrix.of_apply] using htrace
    have h := hconf x hxK
    rw [hgrad, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at h
    linarith only [h, hlap]
  exact ⟨hcrit, ht ⟨x, hxK, rfl⟩⟩

end EyringKramer.Multiwell.Spectral.Interfaces

end
