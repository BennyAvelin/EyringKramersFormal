/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.RegularSublevels
import EyringKramer.Setting.Assumptions
import EyringKramer.Passage.DescendingFieldConstruction
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.Wells
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.ODE.ForwardSemiflow.Regularity
import TauCeti.Topology.ConnectedComponents

/-! # The two components of localization sublevels

Below the saddle, trajectories stay in their initial sublevel and connect every point
with its limiting minimum. Regularity identifies the closure of the starting component
with the corresponding component of the closed sublevel.
-/

public noncomputable section

open Filter Set Topology

namespace EyringKramer.Localization

private theorem flow_limit_mem_sublevel_component {d : ℕ} {V : EKPotential d} {r : ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) {t : ℝ}
    {x m : EuclideanSpace ℝ (Fin d)} (hx : V.U x < t) (hm : V.U m < t)
    (hlim : x ∈ flowBasin X m) :
    x ∈ connectedComponentIn {y | V.U y < t} m := by
  obtain ⟨hglobal, htrap, _⟩ := hX.tendsto_criticalPoint x
  let u := fun s : ℝ => TauCeti.forwardSemiflow X univ s x
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hcont : ContinuousOn u (Ici 0) := by
    rw [← hglobal]
    exact (hlip.contDiffOn_forwardSemiflow_time hX.contDiff.contDiffOn x).continuousOn
  have hsub : u '' Ici 0 ⊆ {y | V.U y < t} := by
    rintro y ⟨s, hs, rfl⟩
    exact (htrap s hs).trans_lt hx
  have horbit : u '' Ici 0 ⊆ connectedComponentIn {y | V.U y < t} x := by
    have himage := hcont.image_connectedComponentIn_subset (a := 0)
      (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    rw [isPreconnected_Ici.connectedComponentIn le_rfl,
      show u 0 = x from TauCeti.forwardSemiflow_zero X univ x] at himage
    exact himage.trans (connectedComponentIn_mono x hsub)
  have hmcl : m ∈ closure (u '' Ici 0) :=
    mem_closure_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono
      fun s hs => mem_image_of_mem u hs)
  have hmcomp : m ∈ connectedComponentIn {y | V.U y < t} x := by
    rw [← closure_connectedComponentIn_inter_self {y | V.U y < t} x]
    exact ⟨closure_mono horbit hmcl, hm⟩
  rw [← connectedComponentIn_eq hmcomp]
  exact mem_connectedComponentIn hx

private theorem regular_between_minima_and_saddle {d : ℕ} (V : EKPotential d) {t : ℝ}
    (hmin : max (V.U V.mA) (V.U V.mB) < t) (htH : t < V.U V.z) :
    ∀ x, V.U x = t → fderiv ℝ V.U x ≠ 0 := by
  intro x hxt hzero
  rcases ((potential_assumptions V).fderiv_eq_zero_iff x).1 hzero with rfl | rfl | rfl
  · exact (ne_of_lt ((le_max_left _ _).trans_lt hmin)) hxt
  · exact (ne_of_lt ((le_max_right _ _).trans_lt hmin)) hxt
  · exact (ne_of_gt htH) hxt

/-- The levels in the localization construction have exactly the two smooth well components, and the
terminals lie in their respective components. -/
theorem exists_localization_levels {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    (∃ b c : ℝ, max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧
      b < c ∧ c < V.U V.z) ∧
    ∀ b c : ℝ,
      (max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧
        b < c ∧ c < V.U V.z) →
      (IsSmoothBoundedDomain (wellSublevel V b) ∧
        IsSmoothBoundedDomain (connectedComponentIn {x | V.U x < b} V.mB) ∧
        Disjoint (wellSublevel V b) (connectedComponentIn {x | V.U x < b} V.mB) ∧
        {x | V.U x < b} = wellSublevel V b ∪
          connectedComponentIn {x | V.U x < b} V.mB) ∧
      (IsSmoothBoundedDomain (wellSublevel V c) ∧
        IsSmoothBoundedDomain (connectedComponentIn {x | V.U x < c} V.mB) ∧
        Disjoint (wellSublevel V c) (connectedComponentIn {x | V.U x < c} V.mB) ∧
        {x | V.U x < c} = wellSublevel V c ∪
          connectedComponentIn {x | V.U x < c} V.mB) ∧
      closedWellSublevel V b = connectedComponentIn {x | V.U x ≤ b} V.mA ∧
      Tm.A ⊆ wellSublevel V b ∧
      Tm.B ⊆ connectedComponentIn {x | V.U x < b} V.mB := by
  have hV := potential_assumptions V
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, hDb, hB⟩, _, hmA, hAw, hmB, hBw, _⟩ :=
    terminals_assumptions Tm
  have hAc : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
  have hBc : IsCompact Tm.B := hB ▸ hDb.2.2.1.isCompact_closure
  have hmA' : V.mA ∈ Tm.A := interior_subset hmA
  have hmB' : V.mB ∈ Tm.B := interior_subset hmB
  have hsupA : sSup (V.U '' Tm.A) < V.U V.z :=
    (hAc.sSup_lt_iff_of_continuous ⟨V.mA, hmA'⟩ hV.smooth.continuous.continuousOn _).2
      (fun x hx => connectedComponentIn_subset _ _ (hAw hx))
  have hsupB : sSup (V.U '' Tm.B) < V.U V.z :=
    (hBc.sSup_lt_iff_of_continuous ⟨V.mB, hmB'⟩ hV.smooth.continuous.continuousOn _).2
      (fun x hx => connectedComponentIn_subset _ _ (hBw hx))
  have hgap := max_lt hsupA hsupB
  constructor
  · obtain ⟨b, hb, hbH⟩ := exists_between hgap
    obtain ⟨c, hbc, hcH⟩ := exists_between hbH
    exact ⟨b, c, hb, hbc, hcH⟩
  intro b c hlevels
  obtain ⟨hMb, hbc, hcH⟩ := hlevels
  have hbH := hbc.trans hcH
  have hAb : ∀ x ∈ Tm.A, V.U x < b :=
    (hAc.sSup_lt_iff_of_continuous ⟨V.mA, hmA'⟩ hV.smooth.continuous.continuousOn b).1
      ((le_max_left _ _).trans_lt hMb)
  have hBb : ∀ x ∈ Tm.B, V.U x < b :=
    (hBc.sSup_lt_iff_of_continuous ⟨V.mB, hmB'⟩ hV.smooth.continuous.continuousOn b).1
      ((le_max_right _ _).trans_lt hMb)
  have hmin : max (V.U V.mA) (V.U V.mB) < b := max_lt (hAb _ hmA') (hBb _ hmB')
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  obtain ⟨_, _, heqA, heqB, hcover, hsep⟩ := hX.wells_eq_flowBasins
  have hcomponents (t : ℝ) (hmt : max (V.U V.mA) (V.U V.mB) < t)
      (htH : t < V.U V.z) :
      wellSublevel V t = {x | V.U x < t} ∩ wellA V ∧
      connectedComponentIn {x | V.U x < t} V.mB = {x | V.U x < t} ∩ wellB V := by
    have hsub : {x | V.U x < t} ⊆ {x | V.U x < V.U V.z} :=
      fun x hx => hx.trans htH
    have htoA : wellSublevel V t ⊆ wellA V := connectedComponentIn_mono _ hsub
    have htoB : connectedComponentIn {x | V.U x < t} V.mB ⊆ wellB V :=
      connectedComponentIn_mono _ hsub
    constructor
    · apply Subset.antisymm
      · exact fun x hx => ⟨connectedComponentIn_subset _ _ hx, htoA hx⟩
      · intro x hx
        exact flow_limit_mem_sublevel_component hX hx.1
          ((le_max_left _ _).trans_lt hmt) ((heqA ▸ hx.2).2)
    · apply Subset.antisymm
      · exact fun x hx => ⟨connectedComponentIn_subset _ _ hx, htoB hx⟩
      · intro x hx
        exact flow_limit_mem_sublevel_component hX hx.1
          ((le_max_right _ _).trans_lt hmt) ((heqB ▸ hx.2).2)
  have hbounded (t : ℝ) (htH : t < V.U V.z) :
      Bornology.IsBounded {x | V.U x < t} :=
    (hX.forwardSemiflow_global V.z).1.isBounded.subset
      (fun x hx => (hx.trans htH).le)
  have hgeometry (t : ℝ) (hmt : max (V.U V.mA) (V.U V.mB) < t)
      (htH : t < V.U V.z) :
      IsSmoothBoundedDomain (wellSublevel V t) ∧
      IsSmoothBoundedDomain (connectedComponentIn {x | V.U x < t} V.mB) ∧
      Disjoint (wellSublevel V t) (connectedComponentIn {x | V.U x < t} V.mB) ∧
      {x | V.U x < t} = wellSublevel V t ∪
        connectedComponentIn {x | V.U x < t} V.mB := by
    have hdomains := (regular_sublevel_component_domain V.U hV.smooth t
      (regular_between_minima_and_saddle V hmt htH)).2.2
    obtain ⟨htA, htB⟩ := hcomponents t hmt htH
    refine ⟨(hdomains V.mA ((le_max_left _ _).trans_lt hmt)
      ((hbounded t htH).subset (connectedComponentIn_subset _ _))).1,
      (hdomains V.mB ((le_max_right _ _).trans_lt hmt)
        ((hbounded t htH).subset (connectedComponentIn_subset _ _))).1, ?_, ?_⟩
    · rw [htA, htB]
      exact hsep.mono inter_subset_right inter_subset_right
    · rw [htA, htB, ← inter_union_distrib_left, ← hcover]
      have hsub : {x | V.U x < t} ⊆ {x | V.U x < V.U V.z} :=
        fun x hx => hx.trans htH
      exact (inter_eq_left.mpr hsub).symm
  obtain ⟨hbA, hbB⟩ := hcomponents b hmin hbH
  refine ⟨hgeometry b hmin hbH, hgeometry c (hmin.trans hbc) hcH, ?_,
    (fun x hx => hbA ▸ ⟨hAb x hx, hAw hx⟩),
    (fun x hx => hbB ▸ ⟨hBb x hx, hBw hx⟩)⟩
  have hopenA : IsOpen (wellA V) :=
    isOpen_wellSublevel V (V.U V.z)
  have hneg : ∀ x, (-V.U) x = -b → fderiv ℝ (-V.U) x ≠ 0 := by
    intro x hx
    rw [fderiv_neg, neg_ne_zero]
    exact regular_between_minima_and_saddle V hmin hbH x (neg_inj.mp hx)
  have hclosure : closure {x | V.U x < b} = {x | V.U x ≤ b} := by
    simpa only [Pi.neg_apply, neg_lt_neg_iff, neg_le_neg_iff] using
      hV.smooth.continuous.neg.closure_setOf_lt_eq_of_fderiv_ne_zero hneg
  have hclsub : closure (wellSublevel V b) ⊆ {x | V.U x ≤ b} :=
    hclosure ▸ closure_mono (connectedComponentIn_subset _ _)
  have hclA : closure (wellSublevel V b) ⊆ wellA V := by
    intro x hx
    have hxcl : x ∈ closure (wellA V) := closure_mono (fun y hy => (hbA ▸ hy).2) hx
    change x ∈ connectedComponentIn {y | V.U y < V.U V.z} V.mA
    rw [← closure_connectedComponentIn_inter_self {y | V.U y < V.U V.z} V.mA]
    exact ⟨hxcl, (hclsub hx).trans_lt hbH⟩
  have hclosed : wellA V ∩ {x | V.U x ≤ b} = closure (wellSublevel V b) := by
    apply Subset.antisymm
    · rw [hbA, inter_comm {x | V.U x < b}, ← hclosure]
      exact hopenA.inter_closure
    · exact fun x hx => ⟨hclA hx, hclsub hx⟩
  exact (isPreconnected_connectedComponentIn.closure
    |>.connectedComponentIn_eq_of_closure_inter_subset
      (subset_closure (mem_connectedComponentIn ((le_max_left _ _).trans_lt hmin)))
      hopenA hclosed (by rw [closure_closure]; exact inter_subset_left)).symm

/-- A compact subset of the starting well, the starting terminal, and the starting minimum fit
inside a smooth sublevel component whose closure stays in the well. -/
theorem exists_flatness_domain {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hK₀ : IsCompact K₀) (hK₀W : K₀ ⊆ wellA V) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ K ⊆ wellA V ∧ K₀ ∪ Tm.A ∪ {V.mA} ⊆ K ∧
      ∃ h₀ b₁ b₂ b₃ : ℝ, h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z ∧
        (∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
          ∀ x : EuclideanSpace ℝ (Fin d), V.U x = t → fderiv ℝ V.U x ≠ 0) ∧
        K ⊆ wellSublevel V h₀ ∧ IsSmoothBoundedDomain (wellSublevel V h₀) ∧
        closure (wellSublevel V h₀) ⊆ wellA V := by
  have hV := potential_assumptions V
  obtain ⟨⟨Da, hDa, hA⟩, _, _, hmA, hAw, _⟩ := terminals_assumptions Tm
  let K := K₀ ∪ Tm.A ∪ {V.mA}
  have hAc : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
  have hK : IsCompact K := (hK₀.union hAc).union isCompact_singleton
  have hmAK : V.mA ∈ K := Or.inr (mem_singleton _)
  have hKW : K ⊆ wellA V :=
    union_subset (union_subset hK₀W hAw) (singleton_subset_iff.mpr (hAw (interior_subset hmA)))
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨V.mA, hmAK⟩ hV.smooth.continuous.continuousOn
  have hpH : V.U p < V.U V.z := connectedComponentIn_subset _ _ (hKW hpK)
  obtain ⟨h₀, hlow, hh₀H⟩ := exists_between (max_lt hpH hV.height)
  obtain ⟨b₁, h₀b₁, hb₁H⟩ := exists_between hh₀H
  obtain ⟨b₂, hb₁b₂, hb₂H⟩ := exists_between hb₁H
  obtain ⟨b₃, hb₂b₃, hb₃H⟩ := exists_between hb₂H
  have hmin : max (V.U V.mA) (V.U V.mB) < h₀ := (le_max_right _ _).trans_lt hlow
  have hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ), ∀ x, V.U x = t → fderiv ℝ V.U x ≠ 0 := by
    intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact regular_between_minima_and_saddle V hmin hh₀H
    · exact regular_between_minima_and_saddle V (hmin.trans h₀b₁) hb₁H
    · exact regular_between_minima_and_saddle V (hmin.trans (h₀b₁.trans hb₁b₂)) hb₂H
    · exact regular_between_minima_and_saddle V
        (hmin.trans (h₀b₁.trans (hb₁b₂.trans hb₂b₃))) hb₃H
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  obtain ⟨_, _, heqA, _⟩ := hX.wells_eq_flowBasins
  have hmAh₀ : V.U V.mA < h₀ := (le_max_left _ _).trans_lt hmin
  have hKsub : K ⊆ wellSublevel V h₀ := by
    intro x hx
    have hxp : V.U x ≤ V.U p := hpmax hx
    exact flow_limit_mem_sublevel_component hX (hxp.trans_lt ((le_max_left _ _).trans_lt hlow))
      hmAh₀ ((heqA ▸ hKW hx).2)
  have hsub : wellSublevel V h₀ ⊆ {x | V.U x < h₀} := connectedComponentIn_subset _ _
  have hbounded : Bornology.IsBounded (wellSublevel V h₀) :=
    (hX.forwardSemiflow_global V.z).1.isBounded.subset
      (fun x hx => ((hsub hx).trans hh₀H).le)
  have hreg₀ := regular_between_minima_and_saddle V hmin hh₀H
  have hdomain : IsSmoothBoundedDomain (wellSublevel V h₀) :=
    ((regular_sublevel_component_domain V.U hV.smooth h₀ hreg₀).2.2 V.mA hmAh₀ hbounded).1
  refine ⟨K, hK, hKW, Subset.rfl, h₀, b₁, b₂, b₃, h₀b₁, hb₁b₂, hb₂b₃, hb₃H, hreg, hKsub,
    hdomain, ?_⟩
  have hcl := (closure_mono hsub).trans (closure_lt_subset_le
    hV.smooth.continuous (continuous_const (y := h₀)))
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hmAh₀)) (fun x hx => (hcl hx).trans_lt hh₀H)

end EyringKramer.Localization

end
