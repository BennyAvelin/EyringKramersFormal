/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Geometry.ConnectingLevels
import EyringKramer.Multiwell.Geometry.Sublevels

/-! # Cube chains to a fixed reference minimum -/

public section

open MeasureTheory Metric Set Topology
open EyringKramer.Poisson

namespace EyringKramer.Multiwell.Comparison

/-- Inscribe a cube whose closure stays in a prescribed open neighborhood. -/
private theorem reference_cube_in_open {d : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ O) :
    ∃ C : Cube d, C.center = x ∧ closure C.set ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let r := ε / (2 * ((d : ℝ) + 1))
  have hr : 0 < r := by positivity
  refine ⟨⟨x, r, hr⟩, rfl, ?_⟩
  have hbound := closure_minimal (Poisson.cube_subset_closedBall (⟨x, r, hr⟩ : Cube d))
    isClosed_closedBall
  apply hbound.trans
  intro y hy
  apply hball
  rw [mem_ball]
  have hrd : ((d : ℝ) + 1) * r = ε / 2 := by
    dsimp only [r]
    field_simp
  have hy' : dist y x ≤ ε / 2 := by simpa only [mem_closedBall, hrd] using hy
  linarith only [hy', hε]

/-- A connected set in an open region can be covered along a chain with prescribed endpoints.
The closure of every cube stays in the region. The append operation and cube geometry are
reused from the coercivity construction. -/
private theorem reference_chain_in_open {d : ℕ}
    {W T : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hT : IsPreconnected T) (hTW : T ⊆ W)
    {x m : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T) (hm : m ∈ T)
    (C Q : Cube d) (hxC : x ∈ C.set) (hmQ : m ∈ Q.set)
    (hC : closure C.set ⊆ W) (hQ : closure Q.set ⊆ W) :
    ∃ S : CubeChain d, S.cube 0 = C ∧ S.cube (Fin.last S.length) = Q ∧
      ∀ i, closure (S.cube i).set ⊆ W := by
  let R : Set (EuclideanSpace ℝ (Fin d)) := {z | ∃ S : CubeChain d,
    S.cube 0 = C ∧ (∀ i, closure (S.cube i).set ⊆ W) ∧
      z ∈ (S.cube (Fin.last S.length)).set}
  have hR : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨S, h0, hS, hz⟩
    exact Filter.mem_of_superset ((Poisson.cube_isOpen _).mem_nhds hz)
      (fun y hy => ⟨S, h0, hS, hy⟩)
  have hxR : x ∈ R := ⟨⟨0, fun _ => C, fun i => i.elim0⟩, rfl, fun _ => hC, hxC⟩
  have hTR : T ⊆ R := by
    apply hT.subset_of_closure_inter_subset hR ⟨x, hx, hxR⟩
    rintro y ⟨hyR, hyT⟩
    obtain ⟨D, hDy, hD⟩ := reference_cube_in_open hW (hTW hyT)
    have hyD : y ∈ D.set := by
      rw [← hDy]
      intro i
      simpa only [sub_self, abs_zero] using D.radius_pos
    obtain ⟨z, hzD, S, h0, hS, hzS⟩ :=
      mem_closure_iff.mp hyR D.set (Poisson.cube_isOpen D) hyD
    have hpos : 0 < volume ((S.cube (Fin.last S.length)).set ∩ D.set) :=
      ((Poisson.cube_isOpen _).inter (Poisson.cube_isOpen D)).measure_pos volume ⟨z, hzS, hzD⟩
    obtain ⟨S', h0', hl', hS'⟩ := Poisson.cubeChain_snoc S D hpos
    refine ⟨S', h0'.trans h0, fun i => ?_, hl' ▸ hyD⟩
    rcases hS' i with hi | ⟨j, hi⟩
    · exact hi ▸ hD
    · exact hi ▸ hS j
  obtain ⟨S, h0, hS, hmS⟩ := hTR hm
  have hpos : 0 < volume ((S.cube (Fin.last S.length)).set ∩ Q.set) :=
    ((Poisson.cube_isOpen _).inter (Poisson.cube_isOpen Q)).measure_pos volume ⟨m, hmS, hmQ⟩
  obtain ⟨S', h0', hl', hS'⟩ := Poisson.cubeChain_snoc S Q hpos
  refine ⟨S', h0'.trans h0, hl', fun i => ?_⟩
  rcases hS' i with hi | ⟨j, hi⟩
  · exact hi ▸ hQ
  · exact hi ▸ hS j

/-- Instantiate the supplied path connected lower cut at two cluster minima. -/
private theorem reference_minimum_path {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (v : ↥G.V) (m ref : ClusterMinimum A v.val) :
    ∃ γ : Path m.val.val ref.val.val, range γ ⊆ v.val ∩ {y | U.U y < N.s} := by
  exact (Geometry.connecting_level_of_neighborhoods N v.val
    (G.vertex_cluster v.val v.property)).2 m.val m.property ref.val ref.property

private theorem reference_climb_nonneg {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (v : ↥G.V) (ref : ClusterMinimum A v.val) : 0 ≤ referenceClimb v ref := by
  obtain ⟨γ, hγ⟩ := reference_minimum_path N v ref ref
  have hn : {γ : Path ref.val.val ref.val.val | MapsTo γ univ v.val}.Nonempty :=
    ⟨γ, mapsTo_univ_iff_range_subset.mpr (hγ.trans inter_subset_left)⟩
  have hmin : U.U ref.val.val ≤ referencePathHeight v ref ref := by
    apply le_csInf (hn.image _)
    rintro _ ⟨p, _, rfl⟩
    exact le_csSup ((isCompact_range p.continuous).image U.smooth.continuous).bddAbove
      (mem_image_of_mem U.U p.source_mem_range)
  have hbound : referencePathHeight v ref ref - U.U ref.val.val ≤ referenceClimb v ref :=
    le_csSup (finite_range _).bddAbove (mem_range_self ref)
  linarith only [hmin, hbound]

/-- Choose a genuine path just above the infimal height used in the climb definition. -/
private theorem reference_path_near_climb {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} {h : ℝ}
    (N : SaddleNeighborhoods A h) (v : ↥G.V) (m ref : ClusterMinimum A v.val)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : Path m.val.val ref.val.val, range γ ⊆ v.val ∧
      sSup (U.U '' range γ) < U.U m.val.val + referenceClimb v ref + δ := by
  obtain ⟨γ, hγ⟩ := reference_minimum_path N v m ref
  have hn : {γ : Path m.val.val ref.val.val | MapsTo γ univ v.val}.Nonempty :=
    ⟨γ, mapsTo_univ_iff_range_subset.mpr (hγ.trans inter_subset_left)⟩
  have hbound : referencePathHeight v m ref - U.U m.val.val ≤ referenceClimb v ref :=
    le_csSup (finite_range _).bddAbove (mem_range_self m)
  have hlt : referencePathHeight v m ref <
      U.U m.val.val + referenceClimb v ref + δ := by linarith only [hbound, hδ]
  obtain ⟨_, ⟨p, hp, rfl⟩, hheight⟩ := exists_lt_of_csInf_lt (hn.image _) hlt
  exact ⟨p, mapsTo_univ_iff_range_subset.mp hp, hheight⟩

/-- Every point of the anchor compact has a chain to the prescribed reference cube, with
zero height loss when the compact lies above the internal connecting level. -/
theorem exists_reference_cube_chain {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (v : ↥G.V) (ref : ClusterMinimum A v.val)
    (hminRef : ∀ m : ClusterMinimum A v.val, U.U ref.val.val ≤ U.U m.val.val)
    (η : ℝ) (hη : 0 < η) (Q : ReferenceCube ref.val η)
    (K : Set (EuclideanSpace ℝ (Fin d))) (_hK : IsCompact K) (hKv : K ⊆ v.val) :
    ∀ x ∈ K, ∃ S : Poisson.CubeChain d,
      (∀ i, closure (S.cube i).set ⊆ v.val) ∧ x ∈ (S.cube 0).set ∧
        S.cube (Fin.last S.length) = Q.cube ∧
          sSup (U.U '' S.set) < sInf (U.U '' (S.cube 0).set) +
            anchorClimb N v ref K + η := by
  classical
  intro x hxK
  have hxv := hKv hxK
  obtain ⟨a, ha, hv⟩ := G.vertex_cluster v.val v.property
  have hvH : ∀ y ∈ v.val, U.U y < L.H := by
    rw [hv]
    exact fun y hy => connectedComponentIn_subset _ _ hy
  have hvOpen : IsOpen v.val := hv ▸ (isOpen_lt U.smooth.continuous
    continuous_const).connectedComponentIn
  obtain ⟨t, hxt, ht⟩ := exists_between
    (lt_min (hvH x hxv) (by linarith only [hη] : U.U x < U.U x + η / 8))
  let C := connectedComponentIn {y | U.U y < t} x
  have hxC : x ∈ C := mem_connectedComponentIn hxt
  obtain ⟨_, _, ⟨m, hmC, hmMin, hmLeast⟩, _⟩ :=
    Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U) t x hxt
  have hCv : C ⊆ v.val := by
    rw [hv, connectedComponentIn_eq (hv ▸ hxv)]
    exact connectedComponentIn_mono x (fun y hy => lt_trans hy (lt_min_iff.mp ht).1)
  let mi : ClusterMinimum A v.val := ⟨⟨m, (A.mem_minima m).mpr hmMin⟩, hCv hmC⟩
  have hmx : U.U m ≤ U.U x := hmLeast x (subset_closure hxC)
  have hrefx : U.U ref.val.val ≤ U.U x := (hminRef mi).trans hmx
  have hJ : 0 ≤ anchorClimb N v ref K := by
    unfold anchorClimb
    split_ifs
    · exact le_rfl
    · exact reference_climb_nonneg N v ref
  obtain ⟨γ, hγv, hγheight⟩ : ∃ γ : Path m ref.val.val, range γ ⊆ v.val ∧
      ∀ y ∈ range γ, U.U y < U.U x + anchorClimb N v ref K + η / 4 := by
    by_cases hhigh : K ⊆ {y | N.s ≤ U.U y}
    · obtain ⟨γ, hγ⟩ := reference_minimum_path N v mi ref
      refine ⟨γ, hγ.trans inter_subset_left, fun y hy => ?_⟩
      have hxy : N.s ≤ U.U x := hhigh hxK
      have hyU : U.U y < N.s := (hγ hy).2
      rw [anchorClimb, ite_eq_left hhigh]
      linarith only [hxy, hyU, hη]
    · obtain ⟨γ, hγ, hheight⟩ := reference_path_near_climb N v mi ref
        (η / 8) (by positivity)
      refine ⟨γ, hγ, fun y hy => ?_⟩
      have hyU := le_csSup ((isCompact_range γ.continuous).image
        U.smooth.continuous).bddAbove (mem_image_of_mem U.U hy)
      rw [anchorClimb, ite_eq_right hhigh]
      change sSup (U.U '' range γ) < U.U m + referenceClimb v ref + η / 8 at hheight
      linarith only [hyU, hheight, hmx, hη]
  let W := v.val ∩ {y | U.U y < U.U x + anchorClimb N v ref K + η / 2}
  have hW : IsOpen W := hvOpen.inter (isOpen_lt U.smooth.continuous continuous_const)
  have hCW : C ⊆ W := by
    intro y hy
    refine ⟨hCv hy, ?_⟩
    have hyU : U.U y < t := connectedComponentIn_subset _ _ hy
    have htU := (lt_min_iff.mp ht).2
    change U.U y < U.U x + anchorClimb N v ref K + η / 2
    linarith only [hyU, htU, hJ, hη]
  have hγW : range γ ⊆ W := by
    intro y hy
    refine ⟨hγv hy, ?_⟩
    change U.U y < U.U x + anchorClimb N v ref K + η / 2
    linarith only [hγheight y hy, hη]
  have hT : IsPreconnected (C ∪ range γ) :=
    (isConnected_connectedComponentIn_iff.mpr hxt).isPreconnected.union m hmC
      γ.source_mem_range (isConnected_range γ.continuous).isPreconnected
  obtain ⟨D, hDx, hD⟩ := reference_cube_in_open
    (hW.inter (isOpen_lt continuous_const U.smooth.continuous))
    (show x ∈ W ∩ {y | U.U x - η / 8 < U.U y} from
      ⟨hCW hxC, by dsimp; linarith only [hη]⟩)
  have hxD : x ∈ D.set := by
    rw [← hDx]
    intro i
    simpa only [sub_self, abs_zero] using D.radius_pos
  have hrefQ : ref.val.val ∈ Q.cube.set := by
    rw [← Q.center]
    intro i
    simpa only [sub_self, abs_zero] using Q.cube.radius_pos
  have hQv : closure Q.cube.set ⊆ v.val := by
    apply Q.inside_ball.trans
    have heq : connectedComponentIn {y | U.U y < L.H} ref.val.val = v.val :=
      (hv.trans (connectedComponentIn_eq (hv ▸ ref.property))).symm
    intro y hy
    have hy' := A.below ref.val (hvH _ ref.property) hy
    rwa [heq] at hy'
  have hQcompact : IsCompact (closure Q.cube.set) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal (Poisson.cube_subset_closedBall Q.cube) isClosed_closedBall)
  have hQbound : BddAbove (U.U '' Q.cube.set) :=
    (hQcompact.image U.smooth.continuous).bddAbove.mono (image_mono subset_closure)
  have hQle : closure Q.cube.set ⊆ {y | U.U y ≤ sSup (U.U '' Q.cube.set)} :=
    closure_minimal (fun y hy => le_csSup hQbound (mem_image_of_mem U.U hy))
      (isClosed_le U.smooth.continuous continuous_const)
  have hQW : closure Q.cube.set ⊆ W := by
    intro y hy
    refine ⟨hQv hy, ?_⟩
    have hyU : U.U y ≤ sSup (U.U '' Q.cube.set) := hQle hy
    change U.U y < U.U x + anchorClimb N v ref K + η / 2
    have hheight := Q.height
    linarith only [hyU, hheight, hrefx, hJ, hη]
  obtain ⟨S, h0, hl, hS⟩ := reference_chain_in_open hW hT (union_subset hCW hγW)
    (Or.inl hxC) (Or.inr γ.target_mem_range) D Q.cube hxD hrefQ
    (hD.trans inter_subset_left) hQW
  have hxS : x ∈ (S.cube 0).set := h0 ▸ hxD
  refine ⟨S, fun i y hy => (hS i hy).1, hxS, hl, ?_⟩
  have hsup : sSup (U.U '' S.set) ≤ U.U x + anchorClimb N v ref K + η / 2 := by
    refine csSup_le ⟨U.U x, x, mem_iUnion.mpr ⟨0, hxS⟩, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact (hS i (subset_closure hi)).2.le
  have hinf : U.U x - η / 8 ≤ sInf (U.U '' (S.cube 0).set) := by
    refine le_csInf ⟨U.U x, x, hxS, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [h0] at hy
    exact (hD (subset_closure hy)).2.le
  linarith only [hsup, hinf, hη]

end EyringKramer.Multiwell.Comparison

end
