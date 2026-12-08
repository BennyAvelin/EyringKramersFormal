/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Foundations.BallUnions

import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Lib.Calculus.SmoothCutoff
import EyringKramer.Multiwell.Geometry.RegularLevels
import EyringKramer.Multiwell.Geometry.Sublevels
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Cluster labels on the cut sublevel -/

public section

open Filter Set Topology

namespace EyringKramer.Multiwell.Comparison

/-- Every point of the cut belongs to the closure of a unique strict sublevel component.
The label is locally constant relative to the cut. -/
theorem exists_unique_cluster_label {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) :
    ∀ x ∈ cutSublevel N,
      (∃! v : Set (EuclideanSpace ℝ (Fin d)), IsCluster L v ∧ x ∈ closure v) ∧
      ∀ v, IsCluster L v → x ∈ closure v → (U.U x < L.H → x ∈ v) ∧
        ∀ᶠ y in 𝓝[cutSublevel N] x, y ∈ labeledPiece N v := by
  let S := {y | U.U y < L.H}
  have hS : IsOpen S := isOpen_lt U.smooth.continuous continuous_const
  -- The inner box of each height saddle contains its center.
  have hregular {y} (hy : y ∈ cutSublevel N) (hyH : U.U y = L.H) :
      fderiv ℝ U.U y ≠ 0 := by
    intro hcrit
    let z : HeightSaddle L := ⟨y, hcrit, hyH⟩
    have hzero : saddleQuadratics z y = (0, 0) := by
      change saddleQuadratics z z.val = (0, 0)
      simp only [saddleQuadratics, sub_self, inner_zero_left, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_div, zero_smul, WithLp.ofLp_zero, zero_dotProduct]
    apply hy.2
    refine mem_iUnion.mpr ⟨z, ?_⟩
    change (saddleQuadratics z y).1 < (N.box z).r ∧
      (saddleQuadratics z y).2 < (N.box z).r / 4
    rw [hzero]
    exact ⟨(N.box z).radius_pos, div_pos (N.box z).radius_pos zero_lt_four⟩
  -- A regular height point is approached from below by Fermat's theorem.
  have hcut : cutSublevel N ⊆ closure S := by
    intro y hy
    rcases (show U.U y ≤ L.H from hy.1).lt_or_eq with hylt | hyH
    · exact subset_closure hylt
    · by_contra hycl
      rw [mem_closure_iff_frequently, not_frequently] at hycl
      have hmin : IsLocalMin U.U y :=
        hycl.mono (fun w hw => hyH.trans_le (le_of_not_gt (show ¬ U.U w < L.H from hw)))
      exact hregular hy hyH hmin.fderiv_eq_zero
  intro x hx
  obtain ⟨W, hxW, hW, hconnected⟩ :
      ∃ W ∈ 𝓝 x, IsOpen W ∧ IsConnected (W ∩ S) := by
    rcases (show U.U x ≤ L.H from hx.1).lt_or_eq with hxlt | hxH
    · have hC : IsOpen (connectedComponentIn S x) := hS.connectedComponentIn
      refine ⟨connectedComponentIn S x, hC.mem_nhds (mem_connectedComponentIn hxlt), hC, ?_⟩
      rw [inter_eq_left.mpr (connectedComponentIn_subset S x)]
      exact isConnected_connectedComponentIn_iff.mpr hxlt
    · obtain ⟨_, _, _, _, _, W, hxW, hW, _, hconnected, _⟩ :=
        (Geometry.regular_point_and_component_geometry U.U U.smooth).1
          L.H x hxH (hregular hx hxH)
      exact ⟨W, hxW, hW, hconnected⟩
  obtain ⟨q, hq⟩ := hconnected.nonempty
  let C := connectedComponentIn S q
  have hcluster : IsCluster L C := ⟨q, hq.2, rfl⟩
  have hlower : W ∩ S ⊆ C :=
    hconnected.isPreconnected.subset_connectedComponentIn hq inter_subset_right
  have hnear : W ∩ cutSublevel N ⊆ closure C := fun _ hy =>
    closure_mono hlower (hW.inter_closure ⟨hy.1, hcut hy.2⟩)
  have huniq (v : Set (EuclideanSpace ℝ (Fin d))) (hv : IsCluster L v)
      (hxv : x ∈ closure v) : v = C := by
    obtain ⟨p, _, rfl⟩ := hv
    obtain ⟨y, hyW, hyv⟩ := mem_closure_iff_nhds.mp hxv W hxW
    exact (connectedComponentIn_eq hyv).trans
      (connectedComponentIn_eq (hlower ⟨hyW, connectedComponentIn_subset S p hyv⟩)).symm
  have hxW' : x ∈ W := mem_of_mem_nhds hxW
  refine ⟨⟨C, ⟨hcluster, hnear ⟨hxW', hx⟩⟩, fun v hv => huniq v hv.1 hv.2⟩, ?_⟩
  intro v hv hxv
  rw [huniq v hv hxv]
  refine ⟨fun hxlt => hlower ⟨hxW', hxlt⟩, eventually_nhdsWithin_iff.mpr ?_⟩
  exact Filter.Eventually.mono hxW (fun y hyW hycut => ⟨hycut, hnear ⟨hyW, hycut⟩⟩)

/-- The cut has finitely many compact label fibers, separated by a positive distance. -/
theorem isCompact_labeledPiece {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) :
    IsCompact (cutSublevel N) ∧
      {v | IsCluster L v ∧ (labeledPiece N v).Nonempty}.Finite ∧
      (∀ v, IsCluster L v → IsCompact (labeledPiece N v)) ∧
      (∀ v w, IsCluster L v → IsCluster L w → v ≠ w →
        Disjoint (labeledPiece N v) (labeledPiece N w) ∧
        ((labeledPiece N v).Nonempty → (labeledPiece N w).Nonempty →
          ∃ a : ℝ, 0 < a ∧ ∀ x ∈ labeledPiece N v, ∀ y ∈ labeledPiece N w,
            a ≤ dist x y)) := by
  classical
  have hcut : IsCompact (cutSublevel N) := by
    apply (Geometry.isCompact_sublevel U L.H).diff
    refine isOpen_iUnion fun z => ?_
    have hQ : Continuous (saddleQuadratics z) := by
      unfold saddleQuadratics Matrix.mulVec dotProduct
      fun_prop
    exact (isOpen_lt hQ.fst continuous_const).inter (isOpen_lt hQ.snd continuous_const)
  have hpiece (v : Set (EuclideanSpace ℝ (Fin d))) : IsCompact (labeledPiece N v) :=
    hcut.inter_right isClosed_closure
  let label : cutSublevel N → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x => (exists_unique_cluster_label N x x.property).1.exists.choose
  have hlabel (x : cutSublevel N) : IsCluster L (label x) ∧ x.val ∈ closure (label x) :=
    (exists_unique_cluster_label N x x.property).1.exists.choose_spec
  have hlabel_eq (x : cutSublevel N) (v) (hv : IsCluster L v)
      (hxv : x.val ∈ closure v) : v = label x :=
    (exists_unique_cluster_label N x x.property).1.unique ⟨hv, hxv⟩ (hlabel x)
  have hlocal : IsLocallyConstant label := by
    apply (IsLocallyConstant.iff_eventually_eq label).mpr
    intro x
    have hnear := (exists_unique_cluster_label N x x.property).2
      (label x) (hlabel x).1 (hlabel x).2 |>.2
    rw [← map_nhds_subtypeVal x] at hnear
    change ∀ᶠ y : cutSublevel N in 𝓝 x, y.val ∈ labeledPiece N (label x) at hnear
    exact hnear.mono fun y hy => (hlabel_eq y (label x) (hlabel x).1 hy.2).symm
  have : CompactSpace (cutSublevel N) := isCompact_iff_compactSpace.mp hcut
  have hfinite : {v | IsCluster L v ∧ (labeledPiece N v).Nonempty}.Finite := by
    apply hlocal.range_finite.subset
    rintro v ⟨hv, x, hx⟩
    exact ⟨⟨x, hx.1⟩, (hlabel_eq ⟨x, hx.1⟩ v hv hx.2).symm⟩
  refine ⟨hcut, hfinite, fun v _ => hpiece v, ?_⟩
  intro v w hv hw hvw
  have hdisjoint : Disjoint (labeledPiece N v) (labeledPiece N w) := by
    refine Set.disjoint_left.mpr fun x hxv hxw => hvw ?_
    exact (hlabel_eq ⟨x, hxv.1⟩ v hv hxv.2).trans
      (hlabel_eq ⟨x, hxv.1⟩ w hw hxw.2).symm
  refine ⟨hdisjoint, ?_⟩
  intro _ _
  obtain ⟨r, hr, hsep⟩ :=
    Metric.exists_pos_forall_lt_edist (hpiece v) (hpiece w).isClosed hdisjoint
  refine ⟨r, NNReal.coe_pos.mpr hr, fun x hx y hy => ?_⟩
  have hxy := hsep x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at hxy
  exact le_of_lt (show (r : ℝ) < dist x y from hxy)


private theorem exists_fixed_clusterBumps {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) :
    ∃ B : ClusterBumps N, ∀ v,
      ¬ (IsCluster L v ∧ (labeledPiece N v).Nonempty) → B.bump v = 0 := by
  classical
  let I := {v | IsCluster L v ∧ (labeledPiece N v).Nonempty}
  have hsep := isCompact_labeledPiece N
  let : Fintype I := hsep.2.1.fintype
  have hK (i : I) := hsep.2.2.1 i.val i.property.1
  have hdisjN : Pairwise fun i j : I =>
      Disjoint (𝓝ˢ (labeledPiece N i.val)) (𝓝ˢ (labeledPiece N j.val)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed
      (hsep.2.2.2 _ _ i.property.1 j.property.1 (fun heq => hij (Subtype.ext heq))).1
  obtain ⟨O, hO, hdisj⟩ := hdisjN.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (labeledPiece N i.val))
  have hb (i : I) := (EyringKramer.exists_smooth_partition_cutoff_bump.{0, 0}).2.1
    (labeledPiece N i.val) (O i) (hK i) (hO i).1 (hO i).2
  choose b bsmooth bcompact bsupport brange bone using hb
  let bump : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v => if hv : v ∈ I then b ⟨v, hv⟩ else 0
  have hbump (v) (hv : v ∈ I) : bump v = b ⟨v, hv⟩ := dite_eq_left hv
  have hzero (v) (hv : v ∉ I) : bump v = 0 := dite_eq_right hv
  refine ⟨{
    bump := bump
    smooth := ?_
    compact := ?_
    range := ?_
    one_near := ?_
    disjoint := ?_ }, hzero⟩
  · intro v _
    by_cases hv : v ∈ I
    · rw [hbump v hv]
      exact bsmooth ⟨v, hv⟩
    · rw [hzero v hv]
      exact contDiff_const
  · intro v _
    by_cases hv : v ∈ I
    · rw [hbump v hv]
      exact bcompact ⟨v, hv⟩
    · rw [hzero v hv]
      exact HasCompactSupport.zero
  · intro v _ x
    by_cases hv : v ∈ I
    · rw [hbump v hv]
      exact brange ⟨v, hv⟩ x
    · rw [hzero v hv]
      exact ⟨le_rfl, zero_le_one⟩
  · intro v hv x hx
    have hi : v ∈ I := ⟨hv, x, hx⟩
    rw [hbump v hi]
    exact (bone ⟨v, hi⟩).filter_mono (nhds_le_nhdsSet hx)
  · intro v _ w _ hvw
    change Disjoint (tsupport (bump v)) (tsupport (bump w))
    by_cases hv : v ∈ I
    · by_cases hw : w ∈ I
      · rw [hbump v hv, hbump w hw]
        exact (hdisj (fun heq => hvw (congrArg Subtype.val heq))).mono
          (bsupport ⟨v, hv⟩) (bsupport ⟨w, hw⟩)
      · rw [hzero w hw]
        simp only [tsupport_zero, disjoint_empty]
    · rw [hzero v hv]
      simp only [tsupport_zero, empty_disjoint]


/-- Fixed disjoint cluster cutoffs give smooth bounded lifts uniformly over all graphs
and all vertex values in the unit interval. -/
theorem exists_clusterBumps {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) :
    ∃ (B : ClusterBumps N) (C : ℝ), 0 < C ∧
      ∀ (G : ClusterGraph L) (c : ↥G.V → ℝ), (∀ v, c v ∈ Icc 0 1) →
        ContDiff ℝ (⊤ : ℕ∞) (exteriorLift B G c) ∧
        HasCompactSupport (exteriorLift B G c) ∧
        (∀ x, exteriorLift B G c x ∈ Icc 0 1 ∧
          ‖fderiv ℝ (exteriorLift B G c) x‖ ≤ C) ∧
        ∀ v, IsCluster L v → ∀ x ∈ labeledPiece N v ∪ A.clusterBalls v,
          exteriorLift B G c =ᶠ[𝓝 x] fun _ => clusterValue G c v := by
  classical
  obtain ⟨B, hzero⟩ := exists_fixed_clusterBumps N
  let S := (isCompact_labeledPiece N).2.1.toFinset
  have hS (v) : v ∈ S ↔ IsCluster L v ∧ (labeledPiece N v).Nonempty :=
    Set.Finite.mem_toFinset _
  have hbound (v : Set (EuclideanSpace ℝ (Fin d))) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ (B.bump v) x‖ ≤ M := by
    by_cases hv : IsCluster L v ∧ (labeledPiece N v).Nonempty
    · obtain ⟨M, hM⟩ := ((B.compact v hv.1).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
        ((B.smooth v hv.1).continuous_fderiv (by simp))
      exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩
    · refine ⟨0, le_rfl, ?_⟩
      rw [hzero v hv]
      intro x
      simp only [fderiv_zero, Pi.zero_apply, norm_zero, le_refl]
  choose M hM hMb using hbound
  refine ⟨B, 1 + ∑ v ∈ S, M v, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun v _ => hM v)
  intro G c hc
  have hsmooth := exteriorLift_contDiff B G c
  have hcompact := exteriorLift_hasCompactSupport B G c
  have hdiff (v : ↥G.V) : Differentiable ℝ (B.bump v.val) :=
    (B.smooth v.val (G.vertex_cluster _ v.property)).differentiable (by simp)
  refine ⟨hsmooth, hcompact, fun x => ⟨?_, ?_⟩, ?_⟩
  · exact exteriorLift_mem_Icc B G c hc x
  · have hsum : (∑ v ∈ G.V, ‖fderiv ℝ (B.bump v) x‖) ≤ ∑ v ∈ S, M v := by
      calc
        (∑ v ∈ G.V, ‖fderiv ℝ (B.bump v) x‖) =
            ∑ v ∈ G.V ∩ S, ‖fderiv ℝ (B.bump v) x‖ := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro v hv hvS
          have hnot : ¬ (IsCluster L v ∧ (labeledPiece N v).Nonempty) := by
            intro hi
            exact hvS (Finset.mem_inter.mpr ⟨hv, (hS v).mpr hi⟩)
          rw [hzero v hnot]
          simp only [fderiv_zero, Pi.zero_apply, norm_zero]
        _ ≤ ∑ v ∈ S, ‖fderiv ℝ (B.bump v) x‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun v _ _ => norm_nonneg _)
        _ ≤ ∑ v ∈ S, M v := Finset.sum_le_sum fun v _ => hMb v x
    calc
      ‖fderiv ℝ (exteriorLift B G c) x‖ =
          ‖∑ v : ↥G.V, c v • fderiv ℝ (B.bump v.val) x‖ := by
        apply congrArg norm
        change fderiv ℝ (fun y => ∑ v : ↥G.V, c v * B.bump v.val y) x = _
        rw [fderiv_fun_sum (fun v _ => (hdiff v x).const_mul (c v))]
        apply Finset.sum_congr rfl
        intro v _
        exact fderiv_const_mul (hdiff v x) (c v)
      _ ≤ ∑ v : ↥G.V, ‖c v • fderiv ℝ (B.bump v.val) x‖ := norm_sum_le _ _
      _ ≤ ∑ v : ↥G.V, ‖fderiv ℝ (B.bump v.val) x‖ := by
        apply Finset.sum_le_sum
        intro v _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc v).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc v).2
      _ = ∑ v ∈ G.V, ‖fderiv ℝ (B.bump v) x‖ :=
        Finset.sum_coe_sort G.V (fun v => ‖fderiv ℝ (B.bump v) x‖)
      _ ≤ ∑ v ∈ S, M v := hsum
      _ ≤ 1 + ∑ v ∈ S, M v := le_add_of_nonneg_left zero_le_one
  · intro v hv x hx
    exact exteriorLift_eq_near_label B G c hv
      (hx.elim id (fun hxball => clusterBalls_subset_labeledPiece N hv hxball))

end EyringKramer.Multiwell.Comparison

end
