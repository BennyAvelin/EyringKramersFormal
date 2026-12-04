/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.SaddleCoordinates
import EyringKramer.Setting.Assumptions
import EyringKramer.Lib.ODE.SmoothFlow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.ODE.ForwardSemiflow.Basic

/-! # Compactness and path connectivity above the saddle value

The negative gradient flow traps each trajectory in a compact sublevel. On a compact band
above the saddle value its energy decreases at a uniform positive rate. A common flow time
therefore pushes an ambient segment into the requested sublevel; the endpoint trajectories
complete the path.
-/

public noncomputable section

open Filter Function Metric Set Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace EyringKramer

/-- Every closed sublevel of `V.U` is compact by quadratic confinement. -/
theorem passage_sublevel_compact {d : ℕ} (V : EKPotential d) (a : ℝ) :
    IsCompact {x | V.U x ≤ a} := by
  obtain ⟨c, hc, C, hC⟩ := (potential_assumptions V).quadratic_lower
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt (max 0 ((a + C) / c)))).of_isClosed_subset
      (isClosed_le (potential_assumptions V).smooth.continuous continuous_const)
  intro x hx
  change V.U x ≤ a at hx
  rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
  apply le_max_of_le_right
  apply (le_div_iff₀ hc).2
  nlinarith only [hC x, hx]

private theorem passage_gradient_smooth {d : ℕ} (V : EKPotential d) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient V.U) :=
  (potential_assumptions V).smooth.gradient_right (by simp)

private theorem passage_gradient_lip {d : ℕ} (V : EKPotential d) :
    LocallyLipschitzOn univ (-gradient V.U) := by
  exact ((potential_assumptions V).smooth.locallyLipschitz_neg_gradient
    (by simp)).locallyLipschitzOn

private theorem passage_flow_integral_curve {d : ℕ} (V : EKPotential d)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsIntegralCurveOn (fun t => TauCeti.forwardSemiflow (-gradient V.U) univ t x)
      (fun _ y => -gradient V.U y)
      (TauCeti.forwardSemiflowInterval (-gradient V.U) univ x) := by
  intro t ht
  exact (passage_gradient_lip V).hasDerivWithinAt_forwardSemiflow ht

private theorem passage_energy_deriv {d : ℕ} (V : EKPotential d)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ TauCeti.forwardSemiflowInterval (-gradient V.U) univ x) :
    HasDerivWithinAt
      (fun s => V.U (TauCeti.forwardSemiflow (-gradient V.U) univ s x))
      (-‖gradient V.U (TauCeti.forwardSemiflow (-gradient V.U) univ t x)‖ ^ 2)
      (TauCeti.forwardSemiflowInterval (-gradient V.U) univ x) t := by
  exact (passage_flow_integral_curve V x).hasDerivWithinAt_comp_neg_gradient ht
    (((potential_assumptions V).smooth.differentiable (by simp)).differentiableAt)

private theorem passage_energy_antitone {d : ℕ} (V : EKPotential d)
    (x : EuclideanSpace ℝ (Fin d)) :
    AntitoneOn (fun s => V.U (TauCeti.forwardSemiflow (-gradient V.U) univ s x))
      (TauCeti.forwardSemiflowInterval (-gradient V.U) univ x) := by
  exact (passage_flow_integral_curve V x).antitoneOn_comp_neg_gradient
    (convex_iff_ordConnected.2 (TauCeti.ordConnected_forwardSemiflowInterval _ _ _))
    (fun _ _ => ((potential_assumptions V).smooth.differentiable (by simp)).differentiableAt)

private theorem passage_flow_global {d : ℕ} (V : EKPotential d)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.forwardSemiflowInterval (-gradient V.U) univ x = Ici 0 := by
  apply (forwardSemiflow_smooth_flow isOpen_univ
    (passage_gradient_smooth V).neg.contDiffOn).2.2.1
    x (mem_univ x) _ (subset_univ _) (passage_sublevel_compact V (V.U x))
  intro t ht
  have hzero := TauCeti.zero_mem_forwardSemiflowInterval_iff.mpr ⟨t, ht⟩
  have h := passage_energy_antitone V x hzero ht
    (TauCeti.nonneg_of_mem_forwardSemiflowInterval ht)
  change V.U (TauCeti.forwardSemiflow (-gradient V.U) univ t x) ≤ V.U x
  simpa only [TauCeti.forwardSemiflow_zero] using h

private theorem passage_flow_sublevel {d : ℕ} (V : EKPotential d) {a t : ℝ}
    (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin d)} (hx : V.U x ≤ a) :
    V.U (TauCeti.forwardSemiflow (-gradient V.U) univ t x) ≤ a := by
  have hmem : t ∈ TauCeti.forwardSemiflowInterval (-gradient V.U) univ x := by
    rw [passage_flow_global V x]
    exact ht
  have hzero := TauCeti.zero_mem_forwardSemiflowInterval_iff.mpr ⟨t, hmem⟩
  have hm := passage_energy_antitone V x hzero hmem ht
  simp only [TauCeti.forwardSemiflow_zero] at hm
  exact hm.trans hx

private theorem passage_flow_continuous {d : ℕ} (V : EKPotential d) (a T : ℝ)
    (hT : 0 ≤ T) :
    ContinuousOn (uncurry (TauCeti.forwardSemiflow (-gradient V.U) univ))
      (Icc 0 T ×ˢ {x | V.U x ≤ a}) := by
  obtain ⟨R, hR⟩ := (passage_sublevel_compact V a).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := ((passage_gradient_smooth V).of_le (by simp)).neg.contDiffOn
    |>.exists_lipschitzOnWith (by simp : (1 : WithTop ℕ∞) ≠ 0)
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (isCompact_closedBall _ _)
  exact (LocallyLipschitzOn.lipschitzOnWith_forwardSemiflow_space_and_continuousOn_Icc_prod
    (passage_gradient_lip V) hK
    (fun x _ => by rw [passage_flow_global V x]; exact hT)
    (fun x hx t ht => hR (passage_flow_sublevel V ht.1 hx))).2

private theorem passage_regular_above {d : ℕ} (V : EKPotential d) {h : ℝ}
    (hh : V.U V.z < h) {x : EuclideanSpace ℝ (Fin d)} (hx : h ≤ V.U x) :
    gradient V.U x ≠ 0 := by
  intro hz
  have hd : fderiv ℝ V.U x = 0 := TauCeti.gradient_eq_zero_iff.mp hz
  rcases ((potential_assumptions V).fderiv_eq_zero_iff x).1 hd with hA | hB | hz
  · subst x
    exact (not_le_of_gt ((lt_of_le_of_lt (le_max_left _ _)
      (potential_assumptions V).height).trans hh)) hx
  · subst x
    exact (not_le_of_gt ((lt_of_le_of_lt (le_max_right _ _)
      (potential_assumptions V).height).trans hh)) hx
  · subst x
    exact (not_le_of_gt hh) hx

private theorem passage_uniform_entry {d : ℕ} (V : EKPotential d) {h : ℝ}
    (hh : V.U V.z < h) (M : ℝ) :
    ∃ T > 0, ∀ x : EuclideanSpace ℝ (Fin d), V.U x ≤ M →
      V.U (TauCeti.forwardSemiflow (-gradient V.U) univ T x) ≤ h := by
  let B := {x | V.U x ≤ M} ∩ {x | h ≤ V.U x}
  have hB : IsCompact B := (passage_sublevel_compact V M).inter_right
    (isClosed_le continuous_const (potential_assumptions V).smooth.continuous)
  obtain ⟨δ, hδ, hδB⟩ := hB.exists_forall_le'
    (((passage_gradient_smooth V).continuous.norm.pow 2).continuousOn)
    (fun x hx => sq_pos_of_pos (norm_pos_iff.mpr (passage_regular_above V hh hx.2)))
  let T := (max 0 (M - h) + 1) / δ
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro x hx
  by_contra hn
  have hfT : h < V.U (TauCeti.forwardSemiflow (-gradient V.U) univ T x) := lt_of_not_ge hn
  have hmem {t : ℝ} (ht : 0 ≤ t) :
      t ∈ TauCeti.forwardSemiflowInterval (-gradient V.U) univ x := by
    rw [passage_flow_global V x]
    exact ht
  have hmono := passage_energy_antitone V x
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => V.U (TauCeti.forwardSemiflow (-gradient V.U) univ s x))
        (-‖gradient V.U (TauCeti.forwardSemiflow (-gradient V.U) univ t x)‖ ^ 2) t := by
    exact (passage_energy_deriv V x (hmem ht.1.le)).hasDerivAt
      (by rw [passage_flow_global V x]; exact Ici_mem_nhds ht.1)
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 T) :
      δ ≤ ‖gradient V.U (TauCeti.forwardSemiflow (-gradient V.U) univ t x)‖ ^ 2 := by
    apply hδB
    exact ⟨passage_flow_sublevel V ht.1.le hx,
      hfT.le.trans (hmono (hmem ht.1.le) (hmem hT.le) ht.2.le)⟩
  have hcont : ContinuousOn
      (fun s => V.U (TauCeti.forwardSemiflow (-gradient V.U) univ s x)) (Icc 0 T) := by
    intro t ht
    exact (passage_energy_deriv V x (hmem ht.1)).continuousWithinAt.mono
      (fun s hs => hmem hs.1)
  have hdrop := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le hcont
    (by rw [interior_Icc]; exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (C := -δ) (by
      rw [interior_Icc]
      intro t ht
      rw [(hder t ht).deriv]
      exact neg_le_neg (hbound t ht))
    0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩ hT.le
  have hδT : δ * T = max 0 (M - h) + 1 := by
    dsimp only [T]
    exact mul_div_cancel₀ _ hδ.ne'
  simp only [TauCeti.forwardSemiflow_zero, sub_zero] at hdrop
  have hmax := le_max_right 0 (M - h)
  nlinarith only [hdrop, hδT, hmax, hx, hfT]

private theorem passage_join_flow {d : ℕ} (V : EKPotential d) {h T : ℝ} (hT : 0 ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) (hx : V.U x ≤ h) :
    JoinedIn {q | V.U q ≤ h} x
      (TauCeti.forwardSemiflow (-gradient V.U) univ T x) := by
  have hc : ContinuousOn (fun t => TauCeti.forwardSemiflow (-gradient V.U) univ t x)
      (Icc 0 T) :=
    (passage_flow_continuous V h T hT).comp
      (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hx⟩)
  have hp := ((convex_Icc (0 : ℝ) T).isPathConnected ⟨0, le_rfl, hT⟩).image' hc
  have hj := hp.joinedIn x
    ⟨0, ⟨le_rfl, hT⟩, TauCeti.forwardSemiflow_zero _ _ _⟩
    (TauCeti.forwardSemiflow (-gradient V.U) univ T x) ⟨T, ⟨hT, le_rfl⟩, rfl⟩
  apply hj.mono
  rintro q ⟨t, ht, rfl⟩
  exact passage_flow_sublevel V ht.1 hx

/-- Every closed sublevel at a height strictly above the saddle is compact and path connected.
The path construction uses only that the level is above the saddle height. -/
theorem isCompact_isPathConnected_sublevel {d : ℕ} (V : EKPotential d) {r h : ℝ}
    (hh : V.U V.z < h)
    (_hrim : ∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ,
      saddleTransQuad V y = r → h < V.U (V.z + y)) :
    IsCompact {x | V.U x ≤ h} ∧ IsPathConnected {x | V.U x ≤ h} := by
  refine ⟨passage_sublevel_compact V h, V.z, hh.le, ?_⟩
  intro y hy
  have hsc := TauCeti.isCompact_segment ℝ V.z y
  obtain ⟨w, _, hw⟩ := hsc.exists_isMaxOn
    ⟨V.z, left_mem_segment ℝ V.z y⟩ (potential_assumptions V).smooth.continuous.continuousOn
  obtain ⟨T, hT, hentry⟩ := passage_uniform_entry V hh (V.U w)
  have hseg : segment ℝ V.z y ⊆ {x | V.U x ≤ V.U w} := hw
  have hc : ContinuousOn (TauCeti.forwardSemiflow (-gradient V.U) univ T)
      (segment ℝ V.z y) :=
    ((passage_flow_continuous V (V.U w) T hT.le).comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩)).mono hseg
  have hp := ((convex_segment V.z y).isPathConnected
    ⟨V.z, left_mem_segment ℝ V.z y⟩).image' hc
  have hj := hp.joinedIn _ ⟨V.z, left_mem_segment ℝ V.z y, rfl⟩
    _ ⟨y, right_mem_segment ℝ V.z y, rfl⟩
  have hj' : JoinedIn {x | V.U x ≤ h}
      (TauCeti.forwardSemiflow (-gradient V.U) univ T V.z)
      (TauCeti.forwardSemiflow (-gradient V.U) univ T y) := by
    apply hj.mono
    rintro q ⟨x, hx, rfl⟩
    exact hentry x (hseg hx)
  exact ((passage_join_flow V hT.le V.z hh.le).trans hj').trans
    (passage_join_flow V hT.le y hy).symm

end EyringKramer

end
