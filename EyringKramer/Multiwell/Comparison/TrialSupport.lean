/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import EyringKramer.Multiwell.Comparison.CollarIncidence
import EyringKramer.Multiwell.Comparison.Labels
import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Multiwell.Comparison.Trial
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Support of the trial gluing fields -/

public section

open Filter Set
open scoped BigOperators RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Comparison

/-- The exterior-lift gradient multiplied by the cutoff complement has compact support
uniformly separated in potential from the critical height. -/
theorem exterior_lift_gradient_gap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (B : ClusterBumps N) (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∃ a : ℝ, 0 < a ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) →
      let F := exteriorLift B G c
      let field := fun x => (1 - ∑ᶠ z : HeightSaddle L, χ z x) • gradient F x
      IsCompact (tsupport field) ∧ tsupport field ⊆ {x | L.H + a ≤ U.U x} := by
  classical
  let mask : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - ∑ᶠ z : HeightSaddle L, χ z x
  let S := ⋃ v : ↥G.V, tsupport (fderiv ℝ (B.bump v.val))
  have hS : IsCompact S := isCompact_iUnion fun v =>
    (B.compact v.val (G.vertex_cluster _ v.property)).fderiv ℝ
  let K := S ∩ tsupport mask
  have hK : IsCompact K := hS.inter_right (isClosed_tsupport mask)
  -- The closed inner boxes lie in the open region on which the mask vanishes.
  have hinner (z : HeightSaddle L) :
      closure {x | (saddleQuadratics z x).1 < (N.box z).r ∧
        (saddleQuadratics z x).2 < (N.box z).r / 4} ⊆ (tsupport mask)ᶜ := by
    have hQ : Continuous (saddleQuadratics z) := by
      unfold saddleQuadratics Matrix.mulVec dotProduct
      fun_prop
    have hbounds : closure {x | (saddleQuadratics z x).1 < (N.box z).r ∧
        (saddleQuadratics z x).2 < (N.box z).r / 4} ⊆
        {x | (saddleQuadratics z x).1 ≤ (N.box z).r ∧
          (saddleQuadratics z x).2 ≤ (N.box z).r / 4} := closure_minimal
      (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le hQ.fst continuous_const).inter (isClosed_le hQ.snd continuous_const))
    intro x hx
    obtain ⟨hg, hj⟩ := hbounds hx
    have hr := (N.box z).radius_pos
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hQ.fst.continuousAt.eventually_lt continuousAt_const
        (show (saddleQuadratics z x).1 < 2 * (N.box z).r by linarith only [hg, hr]),
      hQ.snd.continuousAt.eventually_lt continuousAt_const
        (show (saddleQuadratics z x).2 < (N.box z).r / 2 by linarith only [hj, hr])]
      with y hgy hjy
    have hzy := (hχ z).2.2.2.2.1 y hgy.le hjy.le
    have hyz : y ∈ (N.box z).domain := (hχ z).2.2.1
      (subset_closure (show χ z y ≠ 0 from hzy ▸ one_ne_zero))
    have hother (w : HeightSaddle L) (hw : w ≠ z) : χ w y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hyw =>
        Set.disjoint_left.mp (N.disjoint hw) (subset_closure ((hχ w).2.2.1 hyw))
          (subset_closure hyz)
    change 1 - ∑ᶠ w : HeightSaddle L, χ w y = 0
    rw [finsum_eq_single (fun w => χ w y) z hother, hzy, sub_self]
  have hhigh (x) (hx : x ∈ K) : L.H < U.U x := by
    apply lt_of_not_ge
    intro hxH
    have hxcut : x ∈ cutSublevel N := by
      refine ⟨hxH, ?_⟩
      intro hxbox
      obtain ⟨z, hz⟩ := mem_iUnion.mp hxbox
      exact hinner z (subset_closure hz) hx.2
    obtain ⟨v, ⟨hv, hxv⟩⟩ := (exists_unique_cluster_label N x hxcut).1.exists
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx.1
    have hnear := B.one_near v hv x ⟨hxcut, hxv⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hw
    by_cases hwv : w.val = v
    · rw [hwv]
      exact hnear.fderiv.trans (Filter.EventuallyEq.of_eq (fderiv_const (𝕜 := ℝ) (1 : ℝ)))
    · have hzero : B.bump w.val =ᶠ[𝓝 x] 0 := by
        filter_upwards [hnear] with y hy
        exact image_eq_zero_of_notMem_tsupport fun hyw =>
          Set.disjoint_left.mp (B.disjoint (G.vertex_cluster _ w.property) hv hwv) hyw
            (subset_closure (show B.bump v y ≠ 0 from hy ▸ one_ne_zero))
      exact hzero.fderiv.trans (Filter.EventuallyEq.of_eq fderiv_zero)
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' U.smooth.continuous.continuousOn hhigh
  refine ⟨b - L.H, sub_pos.mpr hb, ?_⟩
  intro c _ F field
  have hfield : tsupport field ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    refine ⟨?_, tsupport_smul_subset_left mask (gradient F) (subset_closure hx)⟩
    by_contra hxS
    have hzero (v : ↥G.V) : fderiv ℝ (B.bump v.val) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hv => hxS (mem_iUnion.mpr ⟨v, hv⟩)
    have hdiff (v : ↥G.V) : DifferentiableAt ℝ (B.bump v.val) x :=
      (B.smooth v.val (G.vertex_cluster _ v.property)).differentiable (by simp) x
    have hF : fderiv ℝ F x = 0 := by
      change fderiv ℝ (fun y => ∑ v : ↥G.V, c v * B.bump v.val y) x = 0
      rw [fderiv_fun_sum (fun v _ => (hdiff v).const_mul (c v))]
      exact Finset.sum_eq_zero fun v _ => by rw [fderiv_const_mul (hdiff v), hzero v, smul_zero]
    exact hx (show mask x • gradient F x = 0 by rw [gradient, hF, map_zero, smul_zero])
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport field) hfield, fun x hx => ?_⟩
  change L.H + (b - L.H) ≤ U.U x
  rw [add_sub_cancel]
  exact hbound x (hfield hx)

open Classical in
/-- The local lifting agrees with the exterior lift near the low part of the cutoff
derivative support. One positive potential gap bounds the mismatch supports for all vectors. -/
theorem local_lifting_matches_exterior_lift {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (G : ClusterGraph L) (B : ClusterBumps N)
    (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∃ a : ℝ, 0 < a ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) → ∀ z,
      let S := tsupport (gradient (χ z))
      let pz := if z ∈ G.E then localInterpolation G c z (LocalSaddle.lifting (N.box z))
        else fun _ => clusterValue G c (G.tail z)
      (∀ x ∈ S, U.U x ≤ L.H → pz =ᶠ[𝓝[S] x] exteriorLift B G c) ∧
        tsupport (fun x => (pz x - exteriorLift B G c x) • gradient (χ z) x) ⊆
          {x | L.H + a ≤ U.U x} := by
  classical
  let S (z : HeightSaddle L) := tsupport (gradient (χ z))
  let pz (c : ↥G.V → ℝ) (z : HeightSaddle L) :=
    if z ∈ G.E then localInterpolation G c z (LocalSaddle.lifting (N.box z))
    else fun _ => clusterValue G c (G.tail z)
  have hS (z : HeightSaddle L) : S z ⊆ tsupport (χ z) :=
    (tsupport_comp_subset (g := InnerProductSpace.toDual ℝ _ |>.symm) (map_zero _) _).trans
      (tsupport_fderiv_subset ℝ)
  have hQ (z : HeightSaddle L) : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  -- The transverse cutoff core and the Taylor bound leave strict slack in the step threshold.
  have hstep (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S z)
      (hU : U.U x ≤ L.H) :
      (N.box z).r / 256 < (saddleQuadratics z x).1 := by
    by_contra! hg
    have hbox := (hχ z).2.2.1 (hS z hx)
    have hT := (abs_le.mp ((N.box z).taylor x hbox.1.le hbox.2.le)).1
    have hr := (N.box z).radius_pos
    have hj : (saddleQuadratics z x).2 < (N.box z).r / 2 := by
      linarith only [hT, hU, hg, hr]
    have hconst : χ z =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(hQ z).fst.continuousAt.eventually_lt continuousAt_const
          (show (saddleQuadratics z x).1 < 2 * (N.box z).r by linarith only [hg, hr]),
        (hQ z).snd.continuousAt.eventually_lt continuousAt_const hj] with y hy₁ hy₂
      exact (hχ z).2.2.2.2.1 y hy₁.le hy₂.le
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    change gradient (χ z) =ᶠ[𝓝 x] fun _ => 0
    simpa only [gradient_fun_const'] using hconst.gradient
  let ε : Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  have hmin (z : HeightSaddle L) : ∃ w gw k,
      LocalSaddle.MemVariation (N.box z) w gw ∧ IsSaddleConductance (N.box z) ε k ∧
        gibbsEnergyOn U.U ε (N.box z).domain
          (fun x => gradient (LocalSaddle.lifting (N.box z)) x + gw x)
          (fun x => gradient (LocalSaddle.lifting (N.box z)) x + gw x) = k := by
    obtain ⟨⟨k, hk, _⟩, _⟩ := LocalSaddle.conductance_exists_unique (N.box z) ε
    obtain ⟨_, _, _, hclass⟩ := LocalSaddle.affine_trace_class (N.box z)
    obtain ⟨⟨w, gw, hw, heq⟩, _⟩ := (hclass ε k).mp hk
    exact ⟨w, gw, k, hw, hk, heq.symm⟩
  choose w gw k hw using hmin
  let side (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (G.orientation z).val * ⟪x - z.val, z.axis⟫
  have hends (c : ↥G.V → ℝ) (hc : ∀ v, c v ∈ Icc 0 1) (z : HeightSaddle L)
      (x : EuclideanSpace ℝ (Fin d)) (hg : (N.box z).r / 256 ≤ (saddleQuadratics z x).1) :
      (side z x < 0 → pz c z x = clusterValue G c (G.tail z)) ∧
        (0 < side z x → pz c z x = clusterValue G c (G.head z)) := by
    by_cases hz : z ∈ G.E
    · simpa only [pz, ite_eq_left hz] using
        (oriented_interpolation_energy z (N.box z) c ε (w z) (gw z) (k z) (hw z)).2.1 x hg
    · have ht := glued_trial_memWeightedH1 N G B χ hχ c hc ε
        (fun e => w e.val) (fun e => gw e.val) (fun e => k e.val) (fun e => hw e.val)
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [pz, ite_eq_right hz]
      · simpa only [boxInterpolation, dite_eq_right hz, pz, ite_eq_right hz] using
          ht.2.2.2.1 z hz x
  -- A common neighborhood for the finitely many unit vectors works for every lift.
  let basis (w v : ↥G.V) : ℝ := if v = w then 1 else 0
  have hbump (w : ↥G.V) (y : EuclideanSpace ℝ (Fin d)) :
      exteriorLift B G (basis w) y = B.bump w.val y := by
    simp [exteriorLift, basis, ite_mul]
  have hlabel {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v)
      {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ labeledPiece N v) :
      ∀ᶠ y in 𝓝 x, ∀ c : ↥G.V → ℝ, exteriorLift B G c y = clusterValue G c v := by
    filter_upwards [eventually_all.mpr fun w => exteriorLift_eq_near_label B G (basis w) hv hx]
      with y hy c
    change (∑ w : ↥G.V, c w * B.bump w.val y) = _
    simp_rw [← hbump _ y, hy]
    by_cases hvG : v ∈ G.V
    · simp [clusterValue, hvG, basis, mul_ite, eq_comm]
    · simp [clusterValue, hvG]
  have hnear (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S z)
      (hU : U.U x ≤ L.H) :
      ∀ᶠ y in 𝓝 x, ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) →
        pz c z y = exteriorLift B G c y := by
    have hside : Continuous (side z) := by
      dsimp only [side]
      fun_prop
    have hg := continuousAt_const.eventually_lt (hQ z).fst.continuousAt (hstep z x hx hU)
    rcases (mem_incident_piece_of_mem_cutoffDerivSupport N G z (χ z) (hχ z)
      x hx hU).2.1 with ⟨hneg, htail⟩ | ⟨hpos, hhead⟩
    · filter_upwards [hg, hside.continuousAt.eventually_lt continuousAt_const hneg,
        hlabel (G.tail_cluster z) htail] with y hyg hys hy c hc
      exact ((hends c hc z y hyg.le).1 hys).trans (hy c).symm
    · filter_upwards [hg, continuousAt_const.eventually_lt hside.continuousAt hpos,
        hlabel (G.head_cluster z) hhead] with y hyg hys hy c hc
      exact ((hends c hc z y hyg.le).2 hys).trans (hy c).symm
  let mismatch (z : HeightSaddle L) := {x ∈ S z | ∃ c : ↥G.V → ℝ,
    (∀ v, c v ∈ Icc 0 1) ∧ pz c z x ≠ exteriorLift B G c x}
  let K := ⋃ z : HeightSaddle L, closure (mismatch z)
  have hsub (z : HeightSaddle L) : closure (mismatch z) ⊆ S z :=
    closure_minimal (fun _ hx => hx.1) (isClosed_tsupport _)
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Fintype (HeightSaddle L) := hfinite.fintype
  have hK : IsCompact K := isCompact_iUnion fun z =>
    ((hχ z).2.2.2.1.of_isClosed_subset (isClosed_tsupport _) (hS z)).of_isClosed_subset
      isClosed_closure (hsub z)
  have hhigh (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : L.H < U.U x := by
    apply lt_of_not_ge
    intro hxU
    obtain ⟨z, hxz⟩ := mem_iUnion.mp hx
    exact (mem_closure_iff_frequently.mp hxz) <|
      (hnear z x (hsub z hxz) hxU).mono fun _ hy ⟨_, c, hc, hne⟩ => hne (hy c hc)
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' U.smooth.continuous.continuousOn hhigh
  refine ⟨b - L.H, sub_pos.mpr hb, fun c hc z => ⟨?_, ?_⟩⟩
  · intro x hx hxU
    exact ((hnear z x hx hxU).mono fun _ hy => hy c hc).filter_mono nhdsWithin_le_nhds
  · have hsupp : tsupport (fun x => (pz c z x - exteriorLift B G c x) • gradient (χ z) x) ⊆
        closure (mismatch z) := by
      apply closure_mono
      intro y hy
      change (pz c z y - exteriorLift B G c y) • gradient (χ z) y ≠ 0 at hy
      refine ⟨?_, c, hc, fun heq => hy (by rw [heq, sub_self, zero_smul ℝ _])⟩
      by_contra hny
      exact hy (by rw [image_eq_zero_of_notMem_tsupport hny, smul_zero])
    intro x hx
    change L.H + (b - L.H) ≤ U.U x
    rw [add_sub_cancel]
    exact hbound x (mem_iUnion.mpr ⟨z, hsupp hx⟩)

end EyringKramer.Multiwell.Comparison
