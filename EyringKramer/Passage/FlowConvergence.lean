/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.DescendingField
import EyringKramer.Passage.SublevelConnected
import EyringKramer.Setting.Assumptions
import EyringKramer.Lib.ODE.SmoothFlow
import EyringKramer.Lib.Topology.CompactConnected
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.OmegaLimit

/-!
# Global forward flow and convergence of a descending field

The descent inequality traps the maximal trajectory in its initial compact sublevel.
Compact continuation then gives existence for every nonnegative time. Its cluster points
are critical, and the connected cluster set lies in the finite critical locus,
so the trajectory converges.
-/

public noncomputable section

open Filter Set Topology

namespace EyringKramer

/-- A descending field has global forward trajectories trapped in compact sublevels. -/
theorem IsDescendingField.forwardSemiflow_global {d : ℕ} {V : EKPotential d} {r : ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact {y | V.U y ≤ V.U x} ∧
      TauCeti.forwardSemiflowInterval X univ x = Ici 0 ∧
        ∀ t, 0 ≤ t → V.U (TauCeti.forwardSemiflow X univ t x) ≤ V.U x := by
  have hcompact := passage_sublevel_compact V (V.U x)
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hderiv (t : ℝ) (ht : t ∈ TauCeti.forwardSemiflowInterval X univ x) :
      HasDerivWithinAt (fun s => V.U (TauCeti.forwardSemiflow X univ s x))
        (fderiv ℝ V.U (TauCeti.forwardSemiflow X univ t x)
          (X (TauCeti.forwardSemiflow X univ t x)))
        (TauCeti.forwardSemiflowInterval X univ x) t :=
    ((potential_assumptions V).smooth.differentiable (by simp)).differentiableAt
      |>.hasFDerivAt.comp_hasDerivWithinAt t (hlip.hasDerivWithinAt_forwardSemiflow ht)
  have hanti : AntitoneOn (fun t => V.U (TauCeti.forwardSemiflow X univ t x))
      (TauCeti.forwardSemiflowInterval X univ x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_iff_ordConnected.2 (TauCeti.ordConnected_forwardSemiflowInterval _ _ _))
    · exact fun t ht => (hderiv t ht).continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).mono interior_subset
    · intro t _
      by_cases hcrit : fderiv ℝ V.U (TauCeti.forwardSemiflow X univ t x) = 0
      · simp only [hcrit, zero_apply, le_refl]
      · exact (hX.descent _ hcrit).le
  have htrap (t : ℝ) (ht : t ∈ TauCeti.forwardSemiflowInterval X univ x) :
      V.U (TauCeti.forwardSemiflow X univ t x) ≤ V.U x := by
    have hzero := TauCeti.zero_mem_forwardSemiflowInterval_iff.mpr ⟨t, ht⟩
    simpa only [TauCeti.forwardSemiflow_zero] using
      hanti hzero ht (TauCeti.nonneg_of_mem_forwardSemiflowInterval ht)
  have hglobal : TauCeti.forwardSemiflowInterval X univ x = Ici 0 :=
    (forwardSemiflow_smooth_flow isOpen_univ hX.contDiff.contDiffOn).2.2.1
      x (mem_univ x) _ (subset_univ _) hcompact htrap
  refine ⟨hcompact, hglobal, fun t ht => htrap t ?_⟩
  rwa [hglobal]

/-- Every cluster point of a forward trajectory of a descending field is critical. -/
theorem IsDescendingField.fderiv_eq_zero_of_mapClusterPt {d : ℕ} {V : EKPotential d}
    {r : ℝ} {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) {x q : EuclideanSpace ℝ (Fin d)}
    (hq : MapClusterPt q atTop (fun t => TauCeti.forwardSemiflow X univ t x)) :
    fderiv ℝ V.U q = 0 := by
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hmem (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
      t ∈ TauCeti.forwardSemiflowInterval X univ y := by
    rw [(hX.forwardSemiflow_global y).2.1]
    exact ht
  have hcocycle {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      TauCeti.forwardSemiflow X univ (t + s) x =
        TauCeti.forwardSemiflow X univ t (TauCeti.forwardSemiflow X univ s x) :=
    hlip.forwardSemiflow_add (hmem x hs) (hmem _ ht)
  have hanti : AntitoneOn (fun t => V.U (TauCeti.forwardSemiflow X univ t x))
      (Ici 0) := by
    intro s hs t _ hst
    dsimp only
    have heq := hcocycle hs (sub_nonneg.mpr hst)
    rw [sub_add_cancel] at heq
    rw [heq]
    exact (hX.forwardSemiflow_global _).2.2 (t - s) (sub_nonneg.mpr hst)
  have hU : Continuous V.U := (potential_assumptions V).smooth.continuous
  -- The potential at a cluster point is a lower bound for every orbit value.
  have hmin (s : ℝ) (hs : 0 ≤ s) :
      V.U q ≤ V.U (TauCeti.forwardSemiflow X univ s x) := by
    apply isClosed_Iic.mem_of_mapClusterPt (hq.continuousAt_comp hU.continuousAt)
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hanti hs (hs.trans ht) ht
  -- Continuity of each time map passes this lower bound to the orbit from q.
  have hconst (t : ℝ) (ht : 0 ≤ t) :
      V.U (TauCeti.forwardSemiflow X univ t q) = V.U q := by
    apply le_antisymm ((hX.forwardSemiflow_global q).2.2 t ht)
    obtain ⟨W, hW, δ, hδ, _, hcd⟩ :=
      (forwardSemiflow_smooth_flow isOpen_univ hX.contDiff.contDiffOn).2.2.2.1
        q t (hmem q ht)
    have hcont : ContinuousAt (TauCeti.forwardSemiflow X univ t) q := by
      apply ContinuousOn.continuousAt (s := W) _ hW
      exact hcd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨⟨ht, by linarith only [hδ]⟩, hy⟩)
    apply isClosed_Ici.mem_of_mapClusterPt
      (hq.continuousAt_comp (hU.continuousAt.comp hcont))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    change V.U q ≤ V.U (TauCeti.forwardSemiflow X univ t
      (TauCeti.forwardSemiflow X univ s x))
    rw [← hcocycle hs ht]
    exact hmin (t + s) (add_nonneg ht hs)
  have hd : HasDerivWithinAt (fun t => V.U (TauCeti.forwardSemiflow X univ t q))
      (fderiv ℝ V.U q (X q)) (Ici 0) 0 := by
    have hflow := hlip.hasDerivWithinAt_forwardSemiflow_Ici (hmem q le_rfl)
    simpa only [Function.comp_def, TauCeti.forwardSemiflow_zero] using
      ((potential_assumptions V).smooth.differentiable (by simp)).differentiableAt
        |>.hasFDerivAt.comp_hasDerivWithinAt 0 hflow
  have hd0 : HasDerivWithinAt (fun t => V.U (TauCeti.forwardSemiflow X univ t q))
      0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (V.U q)).congr
      (fun t ht => hconst t ht) (hconst 0 le_rfl)
  have hzero : fderiv ℝ V.U q (X q) = 0 :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) hd hd0
  by_contra hcrit
  exact (ne_of_lt (hX.descent q hcrit)) hzero

/-- Every forward trajectory converges to one of the three critical points. -/
theorem IsDescendingField.tendsto_criticalPoint {d : ℕ} {V : EKPotential d} {r : ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.forwardSemiflowInterval X univ x = Ici 0 ∧
      (∀ t, 0 ≤ t → V.U (TauCeti.forwardSemiflow X univ t x) ≤ V.U x) ∧
      ∃ m, (m = V.mA ∨ m = V.mB ∨ m = V.z) ∧
        Tendsto (fun t => TauCeti.forwardSemiflow X univ t x) atTop (𝓝 m) := by
  obtain ⟨hcompact, hglobal, htrap⟩ := hX.forwardSemiflow_global x
  refine ⟨hglobal, htrap, ?_⟩
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hcont : ContinuousOn (fun t => TauCeti.forwardSemiflow X univ t x) (Ici 0) := by
    rw [← hglobal]
    intro t ht
    exact (hlip.hasDerivWithinAt_forwardSemiflow ht).continuousWithinAt
  let u := fun t => TauCeti.forwardSemiflow X univ t x
  let K := fun T : Ici (0 : ℝ) => closure (u '' Ici (T : ℝ))
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  have hanti : Antitone K := fun _ _ h =>
    closure_mono (image_mono (Ici_subset_Ici.mpr h))
  have htailCompact (T : Ici (0 : ℝ)) : IsCompact (K T) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_minimal
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact htrap t (T.property.trans ht))
      hcompact.isClosed)
  have htailConnected (T : Ici (0 : ℝ)) : IsConnected (K T) :=
    ((isConnected_Ici (a := (T : ℝ))).image u
      (hcont.mono (Ici_subset_Ici.mpr T.property))).closure
  have hω : IsConnected {q | MapClusterPt q atTop u} := by
    rw [TauCeti.setOf_mapClusterPt_atTop_eq_iInter u 0]
    exact (isConnected_iInter_of_directed_isCompact hanti.directed_ge
      htailCompact htailConnected).2
  let C : Set (EuclideanSpace ℝ (Fin d)) := {V.mA, V.mB, V.z}
  have hC : C.Finite := by simp only [C, finite_insert, finite_singleton]
  have hsub : {q | MapClusterPt q atTop u} ⊆ C := by
    intro q hq
    simpa only [C, mem_insert_iff, mem_singleton_iff] using
      ((potential_assumptions V).fderiv_eq_zero_iff q).1
        (hX.fderiv_eq_zero_of_mapClusterPt hq)
  obtain ⟨m, hm⟩ := hω.nonempty
  refine ⟨m, ?_, hcompact.tendsto_nhds_of_unique_mapClusterPt ?_ ?_⟩
  · simpa only [C, mem_insert_iff, mem_singleton_iff] using hsub hm
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => htrap t ht
  · exact fun q _ hq => hC.isDiscrete.isTotallyDisconnected _ hsub hω.isPreconnected hq hm

private theorem minimum_sublevel_component {d : ℕ} (V : EKPotential d)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m = V.mA ∨ m = V.mB)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c, V.U m < c ∧
      closure (connectedComponentIn {x | V.U x < c} m) ⊆ Metric.ball m ρ ∧
      ∀ q ∈ closure (connectedComponentIn {x | V.U x < c} m),
        fderiv ℝ V.U q = 0 → q = m := by
  have hV := potential_assumptions V
  have hlocal : IsLocalMin V.U m := hm.elim
    (fun h => h ▸ hV.isLocalMin_mA) (fun h => h ▸ hV.isLocalMin_mB)
  have hisolated : ∀ᶠ q in 𝓝 m, fderiv ℝ V.U q = 0 → q = m := by
    rcases hm with rfl | rfl
    · filter_upwards [eventually_ne_nhds hV.mA_ne_mB,
        eventually_ne_nhds hV.mA_ne_z] with q hqB hqz hq
      exact ((hV.fderiv_eq_zero_iff q).1 hq).resolve_right
        (fun h => h.elim hqB hqz)
    · filter_upwards [eventually_ne_nhds hV.mA_ne_mB.symm,
        eventually_ne_nhds hV.mB_ne_z] with q hqA hqz hq
      rcases (hV.fderiv_eq_zero_iff q).1 hq with h | h | h
      · exact (hqA h).elim
      · exact h
      · exact (hqz h).elim
  obtain ⟨W, hWsub, hWopen, hmW⟩ := mem_nhds_iff.mp hlocal
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hWopen.mem_nhds hmW)
      (inter_mem (Metric.ball_mem_nhds m hρ) hisolated))
  have hsmall : Metric.closedBall m (ε / 2) ⊆ Metric.ball m ε :=
    Metric.closedBall_subset_ball (half_lt_self hε)
  have hsphere : ∀ q ∈ Metric.sphere m (ε / 2), V.U m < V.U q := by
    intro q hq
    have hqsmall := hεsub (hsmall (Metric.sphere_subset_closedBall hq))
    apply lt_of_le_of_ne (hWsub hqsmall.1)
    intro heq
    have hqmin : IsLocalMin V.U q := by
      filter_upwards [hWopen.mem_nhds hqsmall.1] with y hy
      exact heq ▸ hWsub hy
    have hqm := hqsmall.2.2 hqmin.fderiv_eq_zero
    have hz : (0 : ℝ) = ε / 2 := by
      simpa only [hqm, Metric.mem_sphere, dist_self] using hq
    exact (ne_of_gt (half_pos hε)) hz.symm
  obtain ⟨c, hmc, hc⟩ := (isCompact_sphere m (ε / 2)).exists_forall_le'
    hV.smooth.continuous.continuousOn hsphere
  have hcomponent : connectedComponentIn {x | V.U x < c} m ⊆
      Metric.ball m (ε / 2) := by
    intro q hq
    apply isPreconnected_connectedComponentIn.gt_of_ne
      (continuous_id.dist continuous_const).continuousOn
      (fun y hy heq => by
        have hyc : V.U y < c := connectedComponentIn_subset _ _ hy
        exact hyc.not_ge (hc y heq))
      ⟨m, mem_connectedComponentIn hmc, by
        simpa only [id_eq, dist_self] using half_pos hε⟩ hq
  have hclosure : closure (connectedComponentIn {x | V.U x < c} m) ⊆
      Metric.closedBall m (ε / 2) :=
    closure_minimal (hcomponent.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  refine ⟨c, hmc, fun q hq => (hεsub (hsmall (hclosure hq))).2.1, ?_⟩
  exact fun q hq => (hεsub (hsmall (hclosure hq))).2.2

private theorem IsDescendingField.sublevel_component_invariant {d : ℕ} {V : EKPotential d}
    {r : ℝ} {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) {m x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hx : x ∈ connectedComponentIn {y | V.U y < c} m) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.forwardSemiflow X univ t x ∈ connectedComponentIn {y | V.U y < c} m := by
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hcont : ContinuousOn (fun s => TauCeti.forwardSemiflow X univ s x) (Ici 0) := by
    intro s hs
    have hd := hlip.hasDerivWithinAt_forwardSemiflow
      (show s ∈ TauCeti.forwardSemiflowInterval X univ x by
        rw [(hX.forwardSemiflow_global x).2.1]; exact hs)
    rw [(hX.forwardSemiflow_global x).2.1] at hd
    exact hd.continuousWithinAt
  have himage := isPreconnected_Ici.image
    (fun s => TauCeti.forwardSemiflow X univ s x) hcont
  have hsub : (fun s => TauCeti.forwardSemiflow X univ s x) '' Ici 0 ⊆
      {y | V.U y < c} := by
    rintro y ⟨s, hs, rfl⟩
    exact ((hX.forwardSemiflow_global x).2.2 s hs).trans_lt
      (connectedComponentIn_subset _ _ hx)
  rw [connectedComponentIn_eq hx]
  apply himage.subset_connectedComponentIn _ hsub
  · exact ⟨t, ht, rfl⟩
  · exact ⟨0, le_rfl, TauCeti.forwardSemiflow_zero X univ x⟩

/-- Small invariant sublevel neighborhoods attract to a minimum, whose full basin is open. -/
theorem IsDescendingField.minimum_invariant_nhds_isOpen_flowBasin {d : ℕ} {V : EKPotential d}
    {r : ℝ} {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m = V.mA ∨ m = V.mB) :
    (∀ ρ > 0, ∃ c, V.U m < c ∧
      closure (connectedComponentIn {x | V.U x < c} m) ⊆ Metric.ball m ρ ∧
      (∀ x ∈ connectedComponentIn {x | V.U x < c} m, ∀ t, 0 ≤ t →
        TauCeti.forwardSemiflow X univ t x ∈ connectedComponentIn {x | V.U x < c} m) ∧
      ∀ x ∈ connectedComponentIn {x | V.U x < c} m,
        Tendsto (fun t => TauCeti.forwardSemiflow X univ t x) atTop (𝓝 m)) ∧
      IsOpen (flowBasin X m) := by
  have hnhds : ∀ ρ > 0, ∃ c, V.U m < c ∧
      closure (connectedComponentIn {x | V.U x < c} m) ⊆ Metric.ball m ρ ∧
      (∀ x ∈ connectedComponentIn {x | V.U x < c} m, ∀ t, 0 ≤ t →
        TauCeti.forwardSemiflow X univ t x ∈ connectedComponentIn {x | V.U x < c} m) ∧
      ∀ x ∈ connectedComponentIn {x | V.U x < c} m,
        Tendsto (fun t => TauCeti.forwardSemiflow X univ t x) atTop (𝓝 m) := by
    intro ρ hρ
    obtain ⟨c, hmc, hc, hcrit⟩ := minimum_sublevel_component V hm hρ
    refine ⟨c, hmc, hc, fun x hx t ht => hX.sublevel_component_invariant hx ht, ?_⟩
    intro x hx
    obtain ⟨_, _, q, hq, htend⟩ := hX.tendsto_criticalPoint x
    have hqclosure : q ∈ closure (connectedComponentIn {x | V.U x < c} m) := by
      apply isClosed_closure.mem_of_tendsto htend
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact subset_closure (hX.sublevel_component_invariant hx ht)
    have heq := hcrit q hqclosure (((potential_assumptions V).fderiv_eq_zero_iff q).2 hq)
    rwa [heq] at htend
  refine ⟨hnhds, ?_⟩
  obtain ⟨c, hmc, _, _, hconv⟩ := hnhds 1 zero_lt_one
  let C := connectedComponentIn {x | V.U x < c} m
  have hCopen : IsOpen C :=
    (isOpen_lt (potential_assumptions V).smooth.continuous continuous_const).connectedComponentIn
  have hmC : C ∈ 𝓝 m := hCopen.mem_nhds (mem_connectedComponentIn hmc)
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨t, ht, htC⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hx.eventually hmC)).exists
  have hmem : t ∈ TauCeti.forwardSemiflowInterval X univ x := by
    rw [(hX.forwardSemiflow_global x).2.1]
    exact ht
  obtain ⟨W, hW, δ, hδ, _, hcd⟩ :=
    (forwardSemiflow_smooth_flow isOpen_univ hX.contDiff.contDiffOn).2.2.2.1 x t hmem
  have htime : ContinuousAt (TauCeti.forwardSemiflow X univ t) x := by
    apply ContinuousOn.continuousAt (s := W) _ hW
    exact hcd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨⟨ht, by linarith only [hδ]⟩, hy⟩)
  apply Filter.mem_of_superset (htime.eventually (hCopen.mem_nhds htC))
  intro y hy
  have hlimit := hconv _ hy
  apply (hlimit.comp ((Filter.map_sub_atTop_eq t).le)).congr'
  filter_upwards [eventually_ge_atTop t] with s hs
  change TauCeti.forwardSemiflow X univ (s - t)
    (TauCeti.forwardSemiflow X univ t y) = TauCeti.forwardSemiflow X univ s y
  have htmem : t ∈ TauCeti.forwardSemiflowInterval X univ y := by
    rw [(hX.forwardSemiflow_global y).2.1]
    exact ht
  have hsmem : s - t ∈ TauCeti.forwardSemiflowInterval X univ
      (TauCeti.forwardSemiflow X univ t y) := by
    rw [(hX.forwardSemiflow_global _).2.1]
    exact sub_nonneg.2 hs
  simpa only [sub_add_cancel] using (hlip.forwardSemiflow_add htmem hsmem).symm

end EyringKramer

end
