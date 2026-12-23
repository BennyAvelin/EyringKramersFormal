module

public import EyringKramer.Multiwell.Hierarchy.Comparison.CompactLabels
public import EyringKramer.Multiwell.Hierarchy.Comparison.Cutoffs
public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient
public import EyringKramer.Multiwell.Spectral.Foundations.Forms

import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Analytic.PinnedEnergySpace
import EyringKramer.Multiwell.Hierarchy.Comparison.Collar
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Minimization
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleBoxes
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerTree
import EyringKramer.Multiwell.Hierarchy.Network.EdgeDifferences
import EyringKramer.Multiwell.Hierarchy.Mass.BallMass
import EyringKramer.Multiwell.Hierarchy.Comparison.CutoffSupport
import EyringKramer.Multiwell.Hierarchy.Comparison.LocalTrialSobolev
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # The mixed-height glued trial formulas

The compact side-mismatch argument adapts
`Comparison.local_lifting_matches_exterior_lift` to the original mixed-height clusters.
The weak product expansion follows `Spectral.trial_remainder_eq`, and the signed energy
bounds use the finite-dimensional norm estimates in `Spectral.signed_trial_remainder_bound`.
These results are in this Apache-2.0 library.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set
open scoped RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point)

open Classical in
/-- The assigned label of a cluster, with zero labels outside this merger. -/
def mergerClusterLabel {d : ℕ} {U : MorsePotential d} (P : Merger U)
    (c : Child P → ℝ) (v : Set (Point d)) : ℝ :=
  if hv : v ∈ P.children then c ⟨v, hv⟩ else 0

/-- The local interpolant between the assigned labels at the oriented endpoints. -/
def mergerBoxInterpolant {d : ℕ} {U : MorsePotential d} {ps : Finset (Merger U)}
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U) (c : Child P → ℝ)
    (q : SeparatingSaddle U → Point d → ℝ) (z : LeafEdge ps) (x : Point d) : ℝ :=
  let l := mergerClusterLabel P c ((ends z.1.val).tail z.2).val
  let r := mergerClusterLabel P c ((ends z.1.val).head z.2).val
  l + (r - l) * q z.2.val x

open Classical in
/-- The compact label plus a sum over edges of mergers in `ps` at the height of `P`.
Each summand is the cutoff times the difference between the local interpolant and the compact
label, restricted to the edge's box. -/
def mergerTrial {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U)
    (b : Child P → Point d → ℝ) (χ q : SeparatingSaddle U → Point d → ℝ)
    (c : Child P → ℝ) (x : Point d) : ℝ :=
  let F := compactMergerLabel b c
  F x + ∑ z : LeafEdge ps, if z.1.val.val.1 = P.val.1 then
    (B.boxes z.2.val).domain.indicator
      (fun y => χ z.2.val y * (mergerBoxInterpolant ends P c q z y - F y)) x
    else 0

open Classical in
/-- The sum over the edges of `P` of the local gradient fields multiplied by their cutoffs
and extended by zero off their boxes, each weighted by the head label minus the tail label. -/
def mergerTrialLeadingField {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (P : Merger U) (ends : MergerEndpoints P)
    (χ : SeparatingSaddle U → Point d → ℝ) (qg : SeparatingSaddle U → Point d → Point d)
    (c : Child P → ℝ) (x : Point d) : Point d :=
  ∑ z : MergerEdge P, (c (ends.head z) - c (ends.tail z)) •
    (B.boxes z.val).domain.indicator (fun y => χ z.val y • qg z.val y) x

open Classical in
/-- The compact label gradient multiplied by one minus the sum of the box-restricted cutoffs
from the given merger family at the height of `P`. -/
def mergerTrialBulkField {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (P : Merger U)
    (b : Child P → Point d → ℝ) (χ : SeparatingSaddle U → Point d → ℝ)
    (c : Child P → ℝ) (x : Point d) : Point d :=
  (1 - ∑ z : LeafEdge ps, if z.1.val.val.1 = P.val.1 then
    (B.boxes z.2.val).domain.indicator (χ z.2.val) x else 0) •
      gradient (compactMergerLabel b c) x

private theorem bulk_leafEdge_saddle_injective {d : ℕ} {U : MorsePotential d}
    {ps : Finset (Merger U)} :
    Function.Injective (fun z : LeafEdge ps => z.2.val) := by
  rintro ⟨⟨P, hP⟩, ⟨z, hzP⟩⟩ ⟨⟨Q, hQ⟩, ⟨w, hwQ⟩⟩ h
  change z = w at h
  subst w
  have hPQ := merger_eq_of_shared_edge P Q z hzP hwQ
  subst Q
  rfl

-- The bulk field uses the child labels and the height-matched, box-restricted cutoffs.
-- The oriented endpoint family `ends` is an unused hypothesis of the statement.
set_option linter.unusedVariables false in
/-- For the fixed boxes, complete merger family, merger, label family and cutoffs, the bulk
field has topological support in one compact set above the merger height by a positive gap.
It vanishes on a common open neighborhood of the closed sublevel, and its norm is bounded
by one constant times the Euclidean norm of the child coefficients, for all coefficients. -/
theorem merger_trial_bulk_gradient_gap {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ends : ∀ P : Merger U, MergerEndpoints P)
    (P : Merger U) (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z)) :
    ∃ (K : Set (Point d)) (β C : ℝ) (O : Set (Point d)),
      IsCompact K ∧ 0 < β ∧ 0 < C ∧ IsOpen O ∧ {x | U.U x ≤ P.val.1} ⊆ O ∧
      (∀ x ∈ K, P.val.1 + β ≤ U.U x) ∧
      ∀ c : Child P → ℝ, let g := mergerTrialBulkField B ps P b χ c
        EqOn g 0 O ∧ tsupport g ⊆ K ∧
          ∀ x, ‖g x‖ ≤ C * Real.sqrt (∑ v, (c v) ^ 2) := by
  classical
  obtain ⟨T, hT, hTF, hb, _, hlabels⟩ := hb
  let term (z : LeafEdge ps) (x : Point d) :=
    if z.1.val.val.1 = P.val.1 then
      (B.boxes z.2.val).domain.indicator (χ z.2.val) x else 0
  let mask (x : Point d) := 1 - ∑ z, term z x
  have hsingle (z : LeafEdge ps) (x : Point d) (hx : x ∈ (B.boxes z.2.val).domain) :
      (∑ w, term w x) = term z x := by
    apply Fintype.sum_eq_single z
    intro w hw
    have hwz := (bulk_leafEdge_saddle_injective).ne hw
    have hxw : x ∉ (B.boxes w.2.val).domain := fun h =>
      Set.disjoint_left.mp (B.disjoint hwz) (subset_closure h) (subset_closure hx)
    simp only [term, indicator_of_notMem hxw, ite_self]
  choose α τ _ _ hrange hαone _ hτone _ hχprod using hχ
  have hχrange (z : SeparatingSaddle U) (x : Point d) : χ z x ∈ Icc (0 : ℝ) 1 := by
    rw [hχprod z x]
    split_ifs
    · simpa only [mul_one] using (hrange z _).1
    · exact ⟨mul_nonneg (hrange z _).1.1 (hrange z _).2.1,
        (mul_le_mul_of_nonneg_right (hrange z _).1.2 (hrange z _).2.1).trans
          ((one_mul _).trans_le (hrange z _).2.2)⟩
  have hmask (x : Point d) : ‖mask x‖ ≤ 1 := by
    by_cases hx : ∃ z : LeafEdge ps, x ∈ (B.boxes z.2.val).domain
    · obtain ⟨z, hxz⟩ := hx
      change ‖1 - ∑ w, term w x‖ ≤ 1
      rw [hsingle z x hxz, Real.norm_eq_abs]
      have hterm : term z x ∈ Icc (0 : ℝ) 1 := by
        simp only [term, indicator_of_mem hxz]
        split_ifs
        · exact hχrange _ _
        · exact ⟨le_rfl, zero_le_one⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hterm.2)]
      exact sub_le_self _ hterm.1
    · have hzero (z : LeafEdge ps) : term z x = 0 := by
        simp only [term, indicator_of_notMem (fun hz => hx ⟨z, hz⟩), ite_self]
      simp only [mask, hzero, Finset.sum_const_zero, sub_zero, norm_one, le_rfl]
  let S := ⋃ v : Child P, tsupport (fderiv ℝ (b v))
  let K := S ∩ tsupport mask
  have hST : S ⊆ T := iUnion_subset fun v => (tsupport_fderiv_subset ℝ).trans (hb v).2
  have hK : IsCompact K := hT.of_isClosed_subset
    ((isClosed_iUnion_of_finite fun _ => isClosed_tsupport _).inter (isClosed_tsupport _))
    (inter_subset_left.trans hST)
  obtain ⟨a, ha⟩ := (mergerEdge_endpoints_and_walks P).1
  have hcover := (cluster_residuals_compact B
    ⟨P.val.1, a.val, a.property, height_eq_of_mem_merger_edges ha⟩).2.2.2.2.2
  have hlow : {x | U.U x ≤ P.val.1} ⊆ Kᶜ := by
    intro x hx hxK
    by_cases hbox : x ∈ removedLabelBoxes B P.val.1
    · obtain ⟨z, hzH, hxz⟩ := mem_iUnion₂.mp hbox
      obtain ⟨v, w, hz⟩ := z.property
      obtain ⟨Q, ⟨hzQ, hQH, _⟩, _⟩ := existsUnique_merger_of_edge z v w hz
      let e : LeafEdge ps := ⟨⟨Q, complete Q⟩, ⟨z, hzQ⟩⟩
      have hQ : Continuous (localSaddleQuadratics (separatingSaddlePoint z)) := by
        unfold localSaddleQuadratics Matrix.mulVec dotProduct
        fun_prop
      have hopen : IsOpen (innerLabelBox (B.boxes z)) :=
        (isOpen_lt hQ.fst continuous_const).inter (isOpen_lt hQ.snd continuous_const)
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hxK.2
      filter_upwards [hopen.mem_nhds hxz] with y hy
      have hr := (B.boxes z).radius_pos
      obtain ⟨hg, hj⟩ := hy
      have hyd : y ∈ (B.boxes z).domain :=
        ⟨by linarith only [hg, hr], by linarith only [hj, hr]⟩
      have hone : χ z y = 1 := by
        rw [hχprod z y, hαone z _ (by linarith only [hg, hr])]
        split_ifs
        · exact one_mul 1
        · rw [hτone z _ (by linarith only [hj, hr]), mul_one]
      change 1 - ∑ w, term w y = 0
      rw [hsingle e y hyd]
      simp only [term, e, hQH.trans hzH, ite_true, indicator_of_mem hyd, hone, sub_self]
    · have hxparts : x ∈ {y | U.U y ≤ P.val.1} \ removedLabelBoxes B P.val.1 := ⟨hx, hbox⟩
      rw [hcover] at hxparts
      rcases hxparts with hxres | ⟨m, rfl, hm⟩
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxres
        obtain ⟨W, hW, hvW, hWb⟩ := hlabels v hv
        obtain ⟨w, hw⟩ := mem_iUnion.mp hxK.1
        have hconst := (hWb w).eventuallyEq_of_mem (hW.mem_nhds (hvW hxv))
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (hconst.fderiv.trans (Filter.EventuallyEq.of_eq (fderiv_const (𝕜 := ℝ) _)))) hw
      · exact Set.disjoint_left.mp hTF (hST hxK.1)
          (mem_pinnedBalls.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm.ge⟩,
            Metric.mem_closedBall_self (A.radius_pos m).le⟩)
  obtain ⟨H, hH, hgap⟩ := hK.exists_forall_le' U.smooth.continuous.continuousOn
    (fun x hx => lt_of_not_ge fun h => hlow h hx)
  have hbounded (v : Child P) : ∃ M : ℝ, ∀ x, ‖fderiv ℝ (b v) x‖ ≤ M := by
    have hs : HasCompactSupport (fderiv ℝ (b v)) := hT.of_isClosed_subset
      (isClosed_tsupport _) ((tsupport_fderiv_subset ℝ).trans (hb v).2)
    exact hs.exists_bound_of_continuous ((hb v).1.continuous_fderiv (by simp))
  choose M hM using hbounded
  have hM₀ (v : Child P) : 0 ≤ M v := (norm_nonneg _).trans (hM v 0)
  let C := 1 + ∑ v, M v
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun v _ => hM₀ v)
  refine ⟨K, H - P.val.1, C, Kᶜ, hK, sub_pos.mpr hH, hC, hK.isClosed.isOpen_compl,
    hlow, fun x hx => ?_, ?_⟩
  · rw [add_sub_cancel]
    exact hgap x hx
  intro c g
  have hderiv (x : Point d) :
      fderiv ℝ (compactMergerLabel b c) x = ∑ v, c v • fderiv ℝ (b v) x := by
    have hdiff (v : Child P) := (hb v).1.differentiable (by simp) x
    change fderiv ℝ (fun y => ∑ v, c v * b v y) x = _
    rw [fderiv_fun_sum (fun v _ => (hdiff v).const_mul (c v))]
    exact Finset.sum_congr rfl fun v _ => fderiv_const_mul (hdiff v) (c v)
  have hzero : EqOn g 0 Kᶜ := by
    intro x hx
    change mask x • gradient (compactMergerLabel b c) x = 0
    by_cases hxS : x ∈ S
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ⟨hxS, h⟩), zero_smul]
    · have hvanish (v : Child P) : fderiv ℝ (b v) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hxS (mem_iUnion.mpr ⟨v, h⟩)
      simp only [gradient, hderiv, hvanish, smul_zero, Finset.sum_const_zero, map_zero]
  refine ⟨hzero, closure_minimal (fun x hx => ?_) hK.isClosed, ?_⟩
  · by_contra hxK
    exact hx (hzero hxK)
  intro x
  change ‖mask x • gradient (compactMergerLabel b c) x‖ ≤ _
  rw [norm_smul, TauCeti.norm_gradient_eq_norm_fderiv, hderiv]
  calc
    _ ≤ ‖∑ v, c v • fderiv ℝ (b v) x‖ := mul_le_of_le_one_left (norm_nonneg _) (hmask x)
    _ ≤ ∑ v, ‖c v • fderiv ℝ (b v) x‖ := norm_sum_le _ _
    _ ≤ ∑ v, M v * Real.sqrt (∑ w, (c w) ^ 2) := by
      apply Finset.sum_le_sum
      intro v _
      have hc : ‖c v‖ ≤ Real.sqrt (∑ w, (c w) ^ 2) := by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun w _ => sq_nonneg (c w))
          (Finset.mem_univ v))
      rw [norm_smul, mul_comm (M v)]
      exact mul_le_mul hc (hM v x) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ C * Real.sqrt (∑ w, (c w) ^ 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

open MeasureTheory
open Spectral (Noise)

private theorem cutoff_label_near_residual {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} {B : SaddleBoxFamily A} {P : Merger U}
    {b : Child P → Point d → ℝ} (hb : IsMergerLabelFamily B P b)
    {v : Set (Point d)} (hv : IsStrictClusterAt U P.val.1 v) {x : Point d}
    (hx : x ∈ clusterResidual B P.val.1 v) :
    ∀ᶠ y in 𝓝 x, ∀ c : Child P → ℝ,
      compactMergerLabel b c y = mergerClusterLabel P c v := by
  classical
  obtain ⟨_, _, _, _, _, hlabels⟩ := hb
  obtain ⟨O, hO, hsub, hplateau⟩ := hlabels v hv
  filter_upwards [hO.mem_nhds (hsub hx)] with y hy c
  exact compactMergerLabel_eq_of_plateau b c (fun w => hplateau w hy)

/-- The canonical side interpolation matches every signed compact label near the
closed low part of a cutoff strip, uniformly in the coefficient vector. -/
private theorem cutoff_side_near_low {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) {ps : Finset (Merger U)}
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (z : LeafEdge ps) (hz : z.1.val.val.1 = P.val.1) (x : Point d)
    (hx : x ∈ cutoffStrip (χ z.2.val)) (hU : U.U x ≤ P.val.1) :
    ∀ᶠ y in 𝓝 x, ∀ c : Child P → ℝ,
      mergerBoxInterpolant ends P c
        (fun s y => if 0 < boxAxisCoordinate (separatingSaddlePoint s) y then 1 else 0)
        z y = compactMergerLabel b c y := by
  classical
  let s := z.2.val
  let a := separatingSaddlePoint s
  let u := boxAxisCoordinate a
  let tail := ((ends z.1.val).tail z.2).val
  let head := ((ends z.1.val).head z.2).val
  have hH : U.U s.val = P.val.1 := (height_eq_of_mem_merger_edges z.2.property).trans hz
  obtain ⟨_, hinner, hremoved, hstrip⟩ := hierarchy_cutoff_transition_strips B s (χ s) (hχ s)
  obtain ⟨hu, _, _, _, hclosure⟩ := local_box_outward_segments B s tail head
    ((ends z.1.val).edge z.2) x (subset_closure (hinner hx).1) (hstrip x hx).2.1
    (hH ▸ hU)
  change u x ≠ 0 at hu
  change x ∈ closure (if u x < 0 then tail else head) at hclosure
  obtain ⟨a', ha', _, ht, hh, _⟩ := (ends z.1.val).edge z.2
  have htail : IsStrictClusterAt U P.val.1 tail := by
    obtain ⟨y, hy, hv⟩ := ht
    simp only [IsStrictClusterAt, WithTop.coe_lt_coe]
    change tail = connectedComponentIn {x | U.U x < U.U s.val} y at hv
    rw [hH] at hv
    exact ⟨y, hH ▸ hy, hv⟩
  have hhead : IsStrictClusterAt U P.val.1 head := by
    obtain ⟨y, hy, hv⟩ := hh
    simp only [IsStrictClusterAt, WithTop.coe_lt_coe]
    change head = connectedComponentIn {x | U.U x < U.U s.val} y at hv
    rw [hH] at hv
    exact ⟨y, hH ▸ hy, hv⟩
  have hnot : x ∉ removedLabelBoxes B P.val.1 := by
    rw [← hH]
    exact Set.disjoint_left.mp hremoved hx
  have hcont : Continuous u := (continuous_id.sub continuous_const).inner continuous_const
  rcases hu.lt_or_gt with hneg | hpos
  · rw [ite_eq_left hneg] at hclosure
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hneg,
      cutoff_label_near_residual hb htail ⟨hclosure, hnot⟩] with y hy hlabel c
    change mergerClusterLabel P c tail +
      (mergerClusterLabel P c head - mergerClusterLabel P c tail) *
        (if 0 < u y then 1 else 0) = _
    rw [ite_eq_right hy.not_gt, mul_zero, add_zero]
    exact (hlabel c).symm
  · rw [ite_eq_right hpos.not_gt] at hclosure
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hpos,
      cutoff_label_near_residual hb hhead ⟨hclosure, hnot⟩] with y hy hlabel c
    change mergerClusterLabel P c tail +
      (mergerClusterLabel P c head - mergerClusterLabel P c tail) *
        (if 0 < u y then 1 else 0) = _
    rw [ite_eq_left hy, mul_one, add_sub_cancel]
    exact (hlabel c).symm

/-- One compact set above the merger height contains the side mismatch for every
signed coefficient vector at the given edge. -/
private theorem cutoff_side_gap {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) {ps : Finset (Merger U)}
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (z : LeafEdge ps) (hz : z.1.val.val.1 = P.val.1) :
    ∃ (K : Set (Point d)) (β : ℝ), IsCompact K ∧ 0 < β ∧
      (∀ x ∈ K, P.val.1 + β ≤ U.U x) ∧
      ∀ c : Child P → ℝ, tsupport (fun x =>
        (mergerBoxInterpolant ends P c
          (fun s y => if 0 < boxAxisCoordinate (separatingSaddlePoint s) y then 1 else 0)
          z x - compactMergerLabel b c x) • gradient (χ z.2.val) x) ⊆ K := by
  classical
  let S := cutoffStrip (χ z.2.val)
  let side (s : SeparatingSaddle U) (y : Point d) : ℝ :=
    if 0 < boxAxisCoordinate (separatingSaddlePoint s) y then 1 else 0
  let M := {x ∈ S | ∃ c : Child P → ℝ,
    mergerBoxInterpolant ends P c side z x ≠ compactMergerLabel b c x}
  let K := closure M
  have hsub : K ⊆ S := closure_minimal (fun _ hx => hx.1) (isClosed_tsupport _)
  have hK : IsCompact K := (hierarchy_cutoff_transition_strips B z.2.val
    (χ z.2.val) (hχ z.2.val)).1.of_isClosed_subset isClosed_closure hsub
  have hhigh (x : Point d) (hx : x ∈ K) : P.val.1 < U.U x := by
    apply lt_of_not_ge
    intro hxU
    exact (mem_closure_iff_frequently.mp hx)
      ((cutoff_side_near_low B ends P b hb χ hχ z hz x (hsub hx) hxU).mono
        fun _ hy ⟨_, c, hne⟩ => hne (hy c))
  obtain ⟨H, hH, hgap⟩ := hK.exists_forall_le' U.smooth.continuous.continuousOn hhigh
  refine ⟨K, H - P.val.1, hK, sub_pos.mpr hH, ?_, ?_⟩
  · intro x hx
    rw [add_sub_cancel]
    exact hgap x hx
  intro c
  apply closure_mono
  intro x hx
  change (mergerBoxInterpolant ends P c side z x - compactMergerLabel b c x) •
    gradient (χ z.2.val) x ≠ 0 at hx
  refine ⟨?_, c, ?_⟩
  · by_contra hn
    exact hx (by rw [image_eq_zero_of_notMem_tsupport hn, smul_zero])
  · intro heq
    exact hx (by rw [heq, sub_self, zero_smul])

private theorem cutoff_signed_amplitude_bound {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} {B : SaddleBoxFamily A} {P : Merger U}
    {b : Child P → Point d → ℝ} (hb : IsMergerLabelFamily B P b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : Child P → ℝ) (v w : Set (Point d)) (x : Point d),
      |mergerClusterLabel P c w - mergerClusterLabel P c v| ≤
        2 * Real.sqrt (∑ i, (c i) ^ 2) ∧
      ∀ p : ℝ, p = 0 ∨ p = 1 →
        |mergerClusterLabel P c v +
          (mergerClusterLabel P c w - mergerClusterLabel P c v) * p -
            compactMergerLabel b c x| ≤ M * Real.sqrt (∑ i, (c i) ^ 2) := by
  classical
  obtain ⟨K, hK, _, hb, _, _⟩ := hb
  have hbounded (v : Child P) : ∃ M : ℝ, ∀ x, ‖b v x‖ ≤ M := by
    have hs : HasCompactSupport (b v) :=
      hK.of_isClosed_subset (isClosed_tsupport _) (hb v).2
    exact hs.exists_bound_of_continuous (hb v).1.continuous
  choose M hM using hbounded
  have hM₀ (v : Child P) : 0 ≤ M v := (norm_nonneg _).trans (hM v 0)
  refine ⟨1 + ∑ v, M v,
    add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => hM₀ v), ?_⟩
  intro c v w x
  let R := Real.sqrt (∑ i, (c i) ^ 2)
  have hc (i : Child P) : |c i| ≤ R := by
    simpa only [R, EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      using PiLp.norm_apply_le (WithLp.toLp 2 c : EuclideanSpace ℝ (Child P)) i
  have hcluster (v : Set (Point d)) : |mergerClusterLabel P c v| ≤ R := by
    unfold mergerClusterLabel
    split_ifs with hv
    · exact hc ⟨v, hv⟩
    · exact (abs_zero.trans_le (Real.sqrt_nonneg _))
  have hF : |compactMergerLabel b c x| ≤ (∑ v, M v) * R := by
    change |∑ i, c i * b i x| ≤ _
    calc
      _ ≤ ∑ i, |c i * b i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, M i * R := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, mul_comm (M i)]
        exact mul_le_mul (hc i) (hM i x) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  refine ⟨(abs_sub _ _).trans (by linarith only [hcluster w, hcluster v]), ?_⟩
  intro p hp
  have hside : |mergerClusterLabel P c v +
      (mergerClusterLabel P c w - mergerClusterLabel P c v) * p| ≤ R := by
    rcases hp with rfl | rfl
    · simpa only [mul_zero, add_zero] using hcluster v
    · simpa only [mul_one, add_sub_cancel] using hcluster w
  exact (abs_sub _ _).trans (by nlinarith only [hside, hF])

private theorem cutoff_edge_bound {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) {ps : Finset (Merger U)}
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z))
    (qg : Noise → SeparatingSaddle U → Point d → Point d)
    (hopen : ∀ z, IsOpen (B.boxes z).domain)
    (hqg : ∀ ε z, TauCeti.HasWeakFDerivOn volume ⟨(B.boxes z).domain, hopen z⟩
      (q ε z) (fun x => innerSL ℝ (qg ε z x)))
    (z : LeafEdge ps) (hz : z.1.val.val.1 = P.val.1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ (ε : Noise) (c : Child P → ℝ),
      let w := fun x =>
        (mergerBoxInterpolant ends P c (q ε) z x - compactMergerLabel b c x) •
          gradient (χ z.2.val) x
      gibbsEnergyOn U.U ε (B.boxes z.2.val).domain w w ≤
        C * (∑ v, (c v) ^ 2) * Real.exp (-(P.val.1 + β) / ε) := by
  classical
  let s := z.2.val
  let N := B.boxes s
  let Z := cutoffStrip (χ s)
  let side (s : SeparatingSaddle U) (x : Point d) : ℝ :=
    if 0 < boxAxisCoordinate (separatingSaddlePoint s) x then 1 else 0
  let p := side s
  obtain ⟨K, β, hK, hβ, hgap, hsupp⟩ := cutoff_side_gap B ends P b hb χ hχ z hz
  obtain ⟨M, hM, hamp⟩ := cutoff_signed_amplitude_bound hb
  obtain ⟨α, τ, hα, hτ, _, _, hαzero, hτone, hτzero, hprod⟩ := hχ s
  obtain ⟨hreg, hcompact, _, _⟩ := hierarchy_box_cutoff_support N (χ s) hα hτ hαzero
    (hτone 0 (half_pos N.radius_pos).le) hτzero hprod
  obtain ⟨D, hD⟩ := hcompact.gradient.exists_bound_of_continuous
    (hreg.continuous_gradient (by simp))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  obtain ⟨hZ, hinner, _, _⟩ := hierarchy_cutoff_transition_strips B s (χ s) (hχ s)
  obtain ⟨C₀, hC₀, hcollar⟩ := original_collar_bound B s (hopen s) (χ s) (hχ s)
  let σ := 439 * N.r / 2048
  let γ := min β σ
  have hσ : 0 < σ := by dsimp only [σ]; positivity [N.radius_pos]
  have hγ : 0 < γ := lt_min hβ hσ
  let I := ∫ x, Real.exp (-U.U x) ∂volume
  let T := Real.exp (P.val.1 + β) * I
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hT : 0 ≤ T := mul_nonneg (Real.exp_pos _).le hI
  let A₀ := 8 * D ^ 2
  let B₀ := 2 * M ^ 2 * D ^ 2
  have hA₀ : 0 ≤ A₀ := by positivity
  have hB₀ : 0 ≤ B₀ := by positivity
  refine ⟨A₀ * C₀ + B₀ * T + 1, γ, by positivity, hγ, ?_⟩
  intro ε c w
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  let S := ∑ v, (c v) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => sq_nonneg (c v)
  let l := mergerClusterLabel P c ((ends z.1.val).tail z.2).val
  let r := mergerClusterLabel P c ((ends z.1.val).head z.2).val
  let a := r - l
  let m (x : Point d) :=
    (mergerBoxInterpolant ends P c side z x - compactMergerLabel b c x) • gradient (χ s) x
  let e (x : Point d) := (a * (q ε s x - p x)) • gradient (χ s) x
  let err := Z.indicator (fun x => q ε s x - p x)
  have ha : a ^ 2 ≤ 4 * S := by
    have h := pow_le_pow_left₀ (abs_nonneg a) (hamp c _ _ 0).1 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hS] at h
    norm_num at h
    exact h
  have hm (x : Point d) : ‖m x‖ ^ 2 ≤ M ^ 2 * D ^ 2 * S * K.indicator (fun _ => 1) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, mul_one]
      have hp : p x = 0 ∨ p x = 1 := by
        dsimp only [p, side]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      have h := pow_le_pow_left₀ (abs_nonneg _)
        ((hamp c ((ends z.1.val).tail z.2).val ((ends z.1.val).head z.2).val x).2 (p x) hp) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hS] at h
      have hg := pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
      change ‖(_ : ℝ) • gradient (χ s) x‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h' := mul_le_mul h hg (sq_nonneg ‖gradient (χ s) x‖) (by positivity : 0 ≤ M ^ 2 * S)
      dsimp only [mergerBoxInterpolant, side]
      convert h' using 1
      ring
    · rw [indicator_of_notMem hx, mul_zero]
      have hz : m x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsupp c h)
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have he (x : Point d) : ‖e x‖ ^ 2 ≤ 4 * D ^ 2 * S * err x ^ 2 := by
    by_cases hx : x ∈ Z
    · rw [show err x = q ε s x - p x from indicator_of_mem hx _]
      change ‖(_ : ℝ) • gradient (χ s) x‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
      have hg := pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
      have h := mul_le_mul ha hg (sq_nonneg ‖gradient (χ s) x‖) (by positivity : 0 ≤ 4 * S)
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (q ε s x - p x))
      nlinarith only [h']
    · have hg : gradient (χ s) x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [e, err, hg, smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
        indicator_of_notMem hx, mul_zero, le_rfl]
  let f (x : Point d) := A₀ * S * err x ^ 2 + B₀ * S * K.indicator (fun _ => 1) x
  have hf₀ (x : Point d) : 0 ≤ f x := by
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg hA₀ hS) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg hB₀ hS) (indicator_nonneg (fun _ _ => zero_le_one) x)
  have hpoint (x : Point d) : ‖w x‖ ^ 2 ≤ f x := by
    have hw : w x = e x + m x := by
      have hscalar : mergerBoxInterpolant ends P c (q ε) z x - compactMergerLabel b c x =
          a * (q ε s x - p x) +
            (mergerBoxInterpolant ends P c side z x - compactMergerLabel b c x) := by
        dsimp only [mergerBoxInterpolant, side, p, a, l, r, s]
        ring
      change (_ : ℝ) • gradient (χ s) x =
        (_ : ℝ) • gradient (χ s) x + (_ : ℝ) • gradient (χ s) x
      rw [← add_smul, hscalar]
    have hadd := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (e x) (m x)) 2).trans
      (add_sq_le (a := ‖e x‖) (b := ‖m x‖))
    rw [hw]
    dsimp only [f, A₀, B₀]
    nlinarith only [hadd, he x, hm x]
  -- Only the zero extension of the strip error enters the majorant.
  have herr : MemLp err 2 μ := by
    have hmeas : AEStronglyMeasurable (q ε s) (μ.restrict N.domain) :=
      (hqg ε s).locallyIntegrableOn.aestronglyMeasurable.mono_ac
        ((gibbs_absolutelyContinuous U.U ε).restrict N.domain)
    have hq₂ := memLp_of_bounded
      (local_box_minimizer_mem_Icc N ε (q ε s) (κ ε s) (hq ε s)).2 hmeas 2
    have hp : MemLp p 2 (μ.restrict Z) := by
      have hpos : MeasurableSet {x | 0 < boxAxisCoordinate (separatingSaddlePoint s) x} :=
        measurableSet_lt measurable_const
          ((continuous_id.sub continuous_const).inner continuous_const).measurable
      convert (memLp_const (μ := μ.restrict Z) (p := 2) (1 : ℝ)).indicator
        hpos.nullMeasurableSet using 1
      funext x
      simp only [p, side, indicator_apply, mem_ofPred_eq]
    have hsub : Z ⊆ N.domain := hinner.trans inter_subset_left
    exact (memLp_indicator_iff_restrict hZ.measurableSet.nullMeasurableSet).mpr
      ((hq₂.mono_measure (Measure.restrict_mono hsub le_rfl)).sub hp)
  have hik : Integrable (K.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hK.measurableSet
  have hfi : Integrable f μ :=
    (herr.integrable_sq.const_mul (A₀ * S)).add (hik.const_mul (B₀ * S))
  have henergy : gibbsEnergyOn U.U ε N.domain w w ≤ ∫ x, f x ∂μ := by
    simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
    calc
      _ ≤ (ε : ℝ) * (∫ x in N.domain, f x ∂μ) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (ae_of_all _ fun x => sq_nonneg ‖w x‖) hfi.restrict (ae_of_all _ hpoint)) ε.property.1.le
      _ ≤ (ε : ℝ) * (∫ x, f x ∂μ) := mul_le_mul_of_nonneg_left
        (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hf₀) hfi) ε.property.1.le
      _ ≤ ∫ x, f x ∂μ := mul_le_of_le_one_left (integral_nonneg hf₀) ε.property.2
  have herror : (∫ x, err x ^ 2 ∂μ) ≤ C₀ * Real.exp (-(P.val.1 + σ) / ε) := by
    have heq : (fun x => err x ^ 2) = Z.indicator (fun x => (q ε s x - p x) ^ 2) := by
      simp only [err, sq, Set.indicator_mul]
    rw [heq, integral_indicator hZ.measurableSet]
    have h := hcollar ε (q ε s) (qg ε s) (κ ε s) (hq ε s) (hqg ε s)
    have hnonneg : 0 ≤ gibbsEnergyOn U.U ε (innerBoxCollar N) (qg ε s) (qg ε s) := by
      simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
      exact mul_nonneg ε.property.1.le (integral_nonneg fun _ => sq_nonneg _)
    have hH : U.U (separatingSaddlePoint s).val = P.val.1 :=
      (height_eq_of_mem_merger_edges z.2.property).trans hz
    rw [hH] at h
    exact (le_add_of_nonneg_left hnonneg).trans h
  have hmass : μ.real K ≤ T * Real.exp (-(P.val.1 + β) / ε) := by
    have h := (ENNReal.toReal_le_toReal (measure_ne_top μ K) ENNReal.ofReal_ne_top).mpr
      ((Analytic.gibbs_tailmass_le U).2 ε K hK.measurableSet (P.val.1 + β) hgap)
    rwa [ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.exp (P.val.1 + β) * I * Real.exp (-(P.val.1 + β) / ε))] at h
  have hexp (t : ℝ) (ht : γ ≤ t) :
      Real.exp (-(P.val.1 + t) / ε) ≤ Real.exp (-(P.val.1 + γ) / ε) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right ht _)) ε.property.1.le
  have hc := herror.trans (mul_le_mul_of_nonneg_left (hexp σ (min_le_right _ _)) hC₀.le)
  have hk := hmass.trans (mul_le_mul_of_nonneg_left (hexp β (min_le_left _ _)) hT)
  calc
    _ ≤ ∫ x, f x ∂μ := henergy
    _ = A₀ * S * (∫ x, err x ^ 2 ∂μ) + B₀ * S * μ.real K := by
      rw [integral_add (herr.integrable_sq.const_mul _) (hik.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one]
    _ ≤ A₀ * S * (C₀ * Real.exp (-(P.val.1 + γ) / ε)) +
        B₀ * S * (T * Real.exp (-(P.val.1 + γ) / ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left hc (mul_nonneg hA₀ hS))
        (mul_le_mul_of_nonneg_left hk (mul_nonneg hB₀ hS))
    _ ≤ (A₀ * C₀ + B₀ * T + 1) * S * Real.exp (-(P.val.1 + γ) / ε) := by
      nlinarith only [mul_nonneg hS (Real.exp_pos (-(P.val.1 + γ) / ε)).le]

-- The estimate is local to each edge and does not use completeness of the merger family.
set_option linter.unusedVariables false in
/-- The Gibbs energy of the local interpolation mismatch times the cutoff gradient is at most
`C * exp(-(H + β) / ε)` times the squared norm of the coefficients, where `H` is the merger
height. Positive `C`, `β` and `δ ≤ 1` work for all edges at height `H` in the given family,
all coefficients and all noise `0 < ε ≤ δ`. -/
theorem merger_trial_cutoff_gradient_bound {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ends : ∀ P : Merger U, MergerEndpoints P) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ) (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z))
    (qg : Noise → SeparatingSaddle U → Point d → Point d)
    (hopen : ∀ z, IsOpen (B.boxes z).domain)
    (hqg : ∀ ε z, TauCeti.HasWeakFDerivOn volume ⟨(B.boxes z).domain, hopen z⟩
      (q ε z) (fun x => innerSL ℝ (qg ε z x))) :
    ∃ C β δ : ℝ, 0 < C ∧ 0 < β ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ (z : LeafEdge ps), z.1.val.val.1 = P.val.1 →
        ∀ c : Child P → ℝ,
          let w := fun x =>
            (mergerBoxInterpolant ends P c (q ε) z x - compactMergerLabel b c x) •
              gradient (χ z.2.val) x;
          gibbsEnergyOn U.U ε (B.boxes z.2.val).domain w w ≤
            C * (∑ v, (c v) ^ 2) * Real.exp (-(P.val.1 + β) / ε) := by
  classical
  let J := {z : LeafEdge ps // z.1.val.val.1 = P.val.1}
  have hlocal (j : J) := cutoff_edge_bound B ends P b hb χ hχ q κ hq qg hopen hqg j.val j.property
  choose C β hC hβ hbound using hlocal
  obtain ⟨γ, hγ, hγle⟩ := (Set.finite_range β).isCompact.exists_forall_le'
    continuous_id.continuousOn (fun t ht => by
      obtain ⟨j, rfl⟩ := ht
      exact hβ j)
  let C₁ := 1 + ∑ j : J, C j
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hC j).le)
  refine ⟨C₁, γ, 1, hC₁, hγ, zero_lt_one, le_rfl, ?_⟩
  intro ε _ z hz c
  let j : J := ⟨z, hz⟩
  have hS : 0 ≤ ∑ v, (c v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg (c v)
  have hCj : C j ≤ C₁ := (Finset.single_le_sum (fun k _ => (hC k).le)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hexp : Real.exp (-(P.val.1 + β j) / ε) ≤
      Real.exp (-(P.val.1 + γ) / ε) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (neg_le_neg (add_le_add_right (hγle _ (mem_range_self j)) _)) ε.property.1.le
  exact (hbound j ε c).trans (mul_le_mul (mul_le_mul_of_nonneg_right hCj hS)
    hexp (Real.exp_pos _).le (mul_nonneg hC₁.le hS))

open Classical in
private theorem trial_label_on_ball {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (c : Child P → ℝ) (m : Minimum U) :
    EqOn (compactMergerLabel b c)
      (fun _ => ∑ v : Child P, if m.val ∈ v.val then c v else 0)
      (Metric.closedBall m.val (A.radius m)) := by
  obtain ⟨K, _, hKF, hb, _, hlabels⟩ := hb
  obtain ⟨z, hz⟩ := (mergerEdge_endpoints_and_walks P).1
  have hball := (cluster_residuals_compact B
    ⟨P.val.1, z.val, z.property, height_eq_of_mem_merger_edges hz⟩).2.2.2.2.1
  let Ω := {x : Point d | U.U x < P.val.1}
  intro x hx
  unfold compactMergerLabel
  apply Finset.sum_congr rfl
  intro w _
  obtain ⟨y, _, hy⟩ : ∃ y ∈ Ω, w.val = connectedComponentIn Ω y := by
    simpa only [IsStrictClusterAt, WithTop.coe_lt_coe, Ω, mem_ofPred_eq] using
      merger_child_isStrictClusterAt P w
  rcases lt_or_ge (U.U m.val) P.val.1 with hm | hm
  · let v := connectedComponentIn Ω m.val
    have hv : IsStrictClusterAt U P.val.1 v := by
      simp only [IsStrictClusterAt, WithTop.coe_lt_coe]
      exact ⟨m.val, hm, rfl⟩
    obtain ⟨O, _, hO, hplateau⟩ := hlabels v hv
    have heq : m.val ∈ w.val ↔ w.val = v := by
      rw [hy]
      refine ⟨fun h => connectedComponentIn_eq h, fun h => ?_⟩
      rw [h]
      exact mem_connectedComponentIn (show m.val ∈ Ω from hm)
    simp only [hplateau w (hO (hball m hm hx)), heq, mul_ite, mul_one, mul_zero]
  · have hxm : x ∈ pinnedBalls A
        ((minima U).attach.filter fun m => P.val.1 ≤ U.U m.val) :=
      mem_pinnedBalls.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm⟩, hx⟩
    have hzero : b w x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      Set.disjoint_left.mp hKF ((hb w).2 h) hxm
    have hnot : m.val ∉ w.val := by
      rw [hy]
      exact fun h => hm.not_gt (connectedComponentIn_subset Ω y h)
    rw [hzero, mul_zero, ite_eq_right hnot]

private theorem mergerTrial_linear_map {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U)
    (b : Child P → Point d → ℝ) (χ q : SeparatingSaddle U → Point d → ℝ) :
    ∃ T : (Child P → ℝ) →ₗ[ℝ] (Point d → ℝ), ∀ c, T c = mergerTrial B ps ends P b χ q c := by
  classical
  let vertex (v : Set (Point d)) : (Child P → ℝ) →ₗ[ℝ] ℝ :=
    if hv : v ∈ P.children then LinearMap.proj ⟨v, hv⟩ else 0
  have hvertex (v : Set (Point d)) (c : Child P → ℝ) :
      vertex v c = mergerClusterLabel P c v := by
    by_cases hv : v ∈ P.children <;>
      simp only [vertex, mergerClusterLabel, hv, dite_true, dite_false,
        LinearMap.proj_apply, LinearMap.zero_apply]
  let F (x : Point d) : (Child P → ℝ) →ₗ[ℝ] ℝ :=
    ∑ v : Child P, (LinearMap.proj v).smulRight (b v x)
  have hF (x : Point d) (c : Child P → ℝ) : F x c = compactMergerLabel b c x := by
    simp only [F, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      smul_eq_mul, compactMergerLabel]
  let J (z : LeafEdge ps) (x : Point d) : (Child P → ℝ) →ₗ[ℝ] ℝ :=
    let L := vertex ((ends z.1.val).tail z.2).val
    let R := vertex ((ends z.1.val).head z.2).val
    L + (R - L).smulRight (q z.2.val x)
  let patch (z : LeafEdge ps) (x : Point d) : (Child P → ℝ) →ₗ[ℝ] ℝ :=
    if z.1.val.val.1 = P.val.1 then
      (B.boxes z.2.val).domain.indicator (fun y => χ z.2.val y • (J z y - F y)) x
    else 0
  refine ⟨LinearMap.pi fun x => F x + ∑ z, patch z x, ?_⟩
  intro c
  funext x
  simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply, hF, mergerTrial]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro z _
  by_cases hh : z.1.val.val.1 = P.val.1
  · by_cases hx : x ∈ (B.boxes z.2.val).domain
    · simp only [patch, hh, ite_true, indicator_of_mem hx, LinearMap.smul_apply,
        LinearMap.sub_apply, J, LinearMap.add_apply, LinearMap.smulRight_apply,
        smul_eq_mul, hvertex, hF, mergerBoxInterpolant]
    · simp only [patch, hh, ite_true, indicator_of_notMem hx, LinearMap.zero_apply]
  · simp only [patch, hh, ite_false, LinearMap.zero_apply]

private theorem mergerTrial_memWeightedH1 {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (ε : Noise) (q : SeparatingSaddle U → Point d → ℝ) (κ : SeparatingSaddle U → ℝ)
    (hq : ∀ z, IsLocalSaddleConductance (B.boxes z) ε (q z) (κ z)) (c : Child P → ℝ) :
    ∃ g, MemWeightedH1 U.U ε (mergerTrial B ps ends P b χ q c) g := by
  classical
  obtain ⟨K, hK, _, hb, _, _⟩ := hb
  let F := compactMergerLabel b c
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    ContDiff.sum fun v _ => contDiff_const.mul (hb v).1
  have hsupp : HasCompactSupport F :=
    hK.of_isClosed_subset (isClosed_tsupport F)
      (tsupport_compactMergerLabel_subset b c hK.isClosed (fun v => (hb v).2))
  have hbase : MemWeightedH1 U.U ε F (gradient F) := by
    obtain ⟨_, _, _, hconst⟩ := constant_weighted_pair U
    obtain ⟨M, _, hF, hg⟩ := (hsmooth.of_le (by simp)).exists_abs_le_and_norm_gradient_le hsupp
    simpa only [mul_one, Pi.zero_apply, smul_zero, zero_add, one_smul] using
      weightedPair_smoothMultiplier U ε F _ _ ((hconst ε).2.2.1 1) hsmooth
        ⟨M, fun x => ⟨hF x, hg x⟩⟩
  let patch (z : LeafEdge ps) (x : Point d) :=
    if z.1.val.val.1 = P.val.1 then
      (B.boxes z.2.val).domain.indicator
        (fun y => χ z.2.val y * (mergerBoxInterpolant ends P c q z y - F y)) x
    else 0
  have hpatch (z : LeafEdge ps) : ∃ g, MemWeightedH1 U.U ε (patch z) g := by
    by_cases hz : z.1.val.val.1 = P.val.1
    · simp only [patch, hz, ite_true]
      let N := B.boxes z.2.val
      obtain ⟨_, _, hα, hβ, _, _, hαzero, hβone, hβzero, hprod⟩ := hχ z.2.val
      obtain ⟨hreg, hc, hsub, _⟩ :=
        hierarchy_box_cutoff_support N (χ z.2.val) hα hβ hαzero
          (hβone 0 (half_pos N.radius_pos).le) hβzero hprod
      exact local_merger_box_correction_memWeightedH1 B z.2.val (χ z.2.val) hreg hc hsub
        ε (q z.2.val) (κ z.2.val) (hq z.2.val)
        (mergerClusterLabel P c ((ends z.1.val).tail z.2).val)
        (mergerClusterLabel P c ((ends z.1.val).head z.2).val) F hsmooth
    · simp only [patch, hz, ite_false]
      exact ⟨0, isWeakGradient_zero, MemLp.zero, MemLp.zero⟩
  choose g hg using hpatch
  have hsum (s : Finset (LeafEdge ps)) :
      MemWeightedH1 U.U ε (fun x => ∑ z ∈ s, patch z x) (fun x => ∑ z ∈ s, g z x) := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr ?_,
      memLp_finsetSum s fun i _ => (hg i).2.1, memLp_finsetSum s fun i _ => (hg i).2.2⟩
    simpa only [map_sum] using
      (TauCeti.HasWeakFDerivOn.sum s fun i _ =>
        Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hg i).1)
  have h := hsum Finset.univ
  exact ⟨_, hbase.1.add h.1, hbase.2.1.add h.2.1, hbase.2.2.add h.2.2⟩

open Classical in
/-- The signed local merger trial is linear, belongs to weighted H¹, and realizes the
assigned values pointwise on every closed minimum ball. -/
theorem exists_local_merger_trial {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ends : ∀ P : Merger U, MergerEndpoints P) (P : Merger U)
    (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ) (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z)) (ε : Noise) :
    ∃ T : (Child P → ℝ) →ₗ[ℝ] (Point d → ℝ),
      (∀ c, T c = mergerTrial B ps ends P b χ (q ε) c ∧
        ∃ g : Point d → Point d, MemWeightedH1 U.U ε (T c) g) ∧
      (∀ (c : Child P → ℝ) (m : Minimum U),
        EqOn (T c) (fun _ => ∑ v : Child P, if m.val ∈ v.val then c v else 0)
          (Metric.closedBall m.val (A.radius m))) := by
  let Q : ↥ps := ⟨P, complete P⟩
  obtain ⟨T, hT⟩ := mergerTrial_linear_map B ps ends Q.val b χ (q ε)
  refine ⟨T, fun c => ⟨hT c, ?_⟩, ?_⟩
  · rw [hT]
    exact mergerTrial_memWeightedH1 B ps ends P b hb χ hχ ε (q ε) (κ ε) (hq ε) c
  intro c m x hx
  rw [hT]
  have hzero (z : LeafEdge ps) : x ∉ (B.boxes z.2.val).domain := fun h =>
    Set.disjoint_left.mp (B.avoids_balls z.2.val m) (subset_closure h) hx
  unfold mergerTrial
  dsimp only
  refine Eq.trans ?_ (trial_label_on_ball B Q.val b hb c m hx)
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro z _
  simp only [indicator_of_notMem (hzero z), ite_self]

private theorem trial_leading_sum {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ Q, Q ∈ ps) (ends : ∀ Q : Merger U, MergerEndpoints Q)
    (P : Merger U) (χ : SeparatingSaddle U → Point d → ℝ)
    (qg : SeparatingSaddle U → Point d → Point d) (c : Child P → ℝ) (x : Point d) :
    mergerTrialLeadingField B P (ends P) χ qg c x =
      ∑ z : LeafEdge ps, if z.1.val.val.1 = P.val.1 then
        (mergerClusterLabel P c ((ends z.1.val).head z.2).val -
          mergerClusterLabel P c ((ends z.1.val).tail z.2).val) •
          (B.boxes z.2.val).domain.indicator (fun y => χ z.2.val y • qg z.2.val y) x
      else 0 := by
  classical
  let f (z : LeafEdge ps) :=
    if z.1.val.val.1 = P.val.1 then
      (mergerClusterLabel P c ((ends z.1.val).head z.2).val -
        mergerClusterLabel P c ((ends z.1.val).tail z.2).val) •
        (B.boxes z.2.val).domain.indicator (fun y => χ z.2.val y • qg z.2.val y) x
    else 0
  change _ = ∑ z, f z
  rw [Fintype.sum_sigma f, Fintype.sum_eq_single (⟨P, complete P⟩ : ↥ps)]
  · simp only [f, mergerTrialLeadingField, ite_true, mergerClusterLabel, Subtype.property,
      dite_true, Subtype.coe_eta]
  · intro Q hQ
    apply Finset.sum_eq_zero
    intro z _
    unfold f
    split_ifs with h
    · -- Either endpoint in P would index this very saddle a second time.
      have hinc : ¬ (((ends Q.val).tail z).val ∈ P.children ∨
          ((ends Q.val).head z).val ∈ P.children) := by
        intro he
        have hz : z.val ∈ P.edges := by
          change z.val ∈ Set.Finite.toFinset _
          rw [Set.Finite.mem_toFinset]
          refine ⟨(height_eq_of_mem_merger_edges z.property).trans h, _, _,
            (ends Q.val).edge z, ?_⟩
          simpa only [Merger.children, Set.Finite.mem_toFinset] using he
        have heq : (⟨Q, z⟩ : LeafEdge ps) = ⟨⟨P, complete P⟩, ⟨z.val, hz⟩⟩ :=
          bulk_leafEdge_saddle_injective rfl
        exact hQ (congrArg Sigma.fst heq)
      obtain ⟨ht, hh⟩ := not_or.mp hinc
      simp only [mergerClusterLabel, dite_eq_right ht, dite_eq_right hh, sub_self, zero_smul]
    · rfl

private theorem trial_patch_weak_gradient {d : ℕ} {N : Set (Point d)} (hN : IsOpen N)
    (χ F q : Point d → ℝ) (qg : Point d → Point d) (l a : ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcompact : HasCompactSupport χ) (hsub : tsupport χ ⊆ N)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hqg : TauCeti.HasWeakFDerivOn volume ⟨N, hN⟩ q (fun x => innerSL ℝ (qg x))) :
    IsWeakGradient (N.indicator fun x => χ x * (l + a * q x - F x))
      (N.indicator fun x => χ x • (a • qg x - gradient F x) +
        (l + a * q x - F x) • gradient χ x) := by
  let Ω : TopologicalSpace.Opens (Point d) := ⟨N, hN⟩
  have hbase : TauCeti.HasWeakFDerivOn volume Ω (fun x => l - F x)
      (fun x => innerSL ℝ (-gradient F x)) := by
    have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
      (((contDiff_const (c := l)).sub hF).of_le (by simp)).contDiffOn
    convert hw using 1
    funext x
    rw [show (fun y => l - F y) = (fun _ => l) - F from rfl,
      TauCeti.gradient_sub (differentiableAt_const l) (hF.differentiable (by simp) x),
      gradient_fun_const, zero_sub]
  have hlocal : TauCeti.HasWeakFDerivOn volume Ω (fun x => l + a * q x - F x)
      (fun x => innerSL ℝ (a • qg x - gradient F x)) := by
    convert (hqg.const_smul a).add hbase using 1
    · funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · funext x
      simp only [Pi.add_apply, Pi.smul_apply, map_smul, map_add, map_neg, sub_eq_add_neg]
  have hext := (hlocal.contDiff_smul_gradient hχ).indicator_of_isCompact hcompact hsub
    (Filter.Eventually.of_forall fun x hx => by
      simp only [(TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx).1, zero_smul])
    (Filter.Eventually.of_forall fun x hx => by
      obtain ⟨hzero, hg⟩ := TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
      simp only [hzero, hg, zero_smul, smul_zero, add_zero, map_zero])
  apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
  have heq : (fun x => innerSL ℝ ((N.indicator fun y =>
      χ y • (a • qg y - gradient F y) + (l + a * q y - F y) • gradient χ y) x)) =
      N.indicator (fun x => innerSL ℝ
        (χ x • (a • qg x - gradient F x) + (l + a * q x - F x) • gradient χ x)) := by
    funext x
    by_cases hx : x ∈ N
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, map_zero]
  rw [heq]
  exact hext

private theorem trial_bulk_energy_bound {d : ℕ} {U : MorsePotential d}
    (ε : Noise) {K : Set (Point d)} (hK : MeasurableSet K) {H M : ℝ}
    (hgap : ∀ x ∈ K, H ≤ U.U x)
    {g : Point d → Point d} (hsupp : tsupport g ⊆ K) (hnorm : ∀ x, ‖g x‖ ≤ M) :
    gibbsEnergy U.U ε g g ≤ M ^ 2 *
      (Real.exp H * ∫ x, Real.exp (-U.U x)) * Real.exp (-H / ε) := by
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  have hpoint (x : Point d) : ‖g x‖ ^ 2 ≤ K.indicator (fun _ => M ^ 2) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))]
      simp
  have hi := integral_mono_of_nonneg (ae_of_all μ fun x => sq_nonneg ‖g x‖)
    ((integrable_const (M ^ 2)).indicator hK) (ae_of_all μ hpoint)
  rw [integral_indicator_const _ hK, smul_eq_mul] at hi
  have hm := (ENNReal.toReal_le_toReal (measure_ne_top μ K) ENNReal.ofReal_ne_top).mpr
    ((Analytic.gibbs_tailmass_le U).2 ε K hK H hgap)
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∫ x, ‖g x‖ ^ 2 ∂μ :=
      mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) ε.property.2
    _ ≤ μ.real K * M ^ 2 := hi
    _ ≤ _ := by
      rw [mul_comm (μ.real K), mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

/-- The signed merger trial has a weighted Sobolev gradient given by the oriented leading
field plus a remainder. At merger height `H` the remainder's Gibbs energy is at most
`C * exp(-(H + β) / ε)` times the squared norm of the coefficients. Positive `C`, `β`
and `δ ≤ 1` work for all coefficients on `0 < ε ≤ δ` with the trial data fixed. -/
theorem merger_trial_gradient_expansion {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ends : ∀ P : Merger U, MergerEndpoints P)
    (P : Merger U) (b : Child P → Point d → ℝ) (hb : IsMergerLabelFamily B P b)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ) (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z))
    (qg : Noise → SeparatingSaddle U → Point d → Point d)
    (hopen : ∀ z, IsOpen (B.boxes z).domain)
    (hqg : ∀ ε z, TauCeti.HasWeakFDerivOn volume ⟨(B.boxes z).domain, hopen z⟩
      (q ε z) (fun x => innerSL ℝ (qg ε z x))) :
    ∃ C β δ : ℝ, 0 < C ∧ 0 < β ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ c : Child P → ℝ, ∃ R : Point d → Point d,
        let g := mergerTrialLeadingField B P (ends P) χ (qg ε) c + R
        MemWeightedH1 U.U ε (mergerTrial B ps ends P b χ (q ε) c) g ∧
          gibbsEnergy U.U ε R R ≤
            C * (∑ v, (c v) ^ 2) * Real.exp (-(P.val.1 + β) / ε) := by
  classical
  obtain ⟨K, βb, M, _, hK, hβb, _, _, _, hgap, hbulk⟩ :=
    merger_trial_bulk_gradient_gap B ps complete ends P b hb χ hχ
  obtain ⟨Cc, βc, δ, hCc, hβc, hδ, hδ₁, hcut⟩ :=
    merger_trial_cutoff_gradient_bound B ps complete ends P b hb χ hχ q κ hq qg hopen hqg
  have hbreg := hb.choose_spec.2.2.1
  obtain ⟨A₀, _, hamp⟩ := cutoff_signed_amplitude_bound hb
  have hχdata (s : SeparatingSaddle U) :
      ContDiff ℝ (⊤ : ℕ∞) (χ s) ∧ HasCompactSupport (χ s) ∧
        tsupport (χ s) ⊆ (B.boxes s).domain := by
    obtain ⟨_, _, hα, hτ, _, _, hαzero, hτone, hτzero, hprod⟩ := hχ s
    let N := B.boxes s
    obtain ⟨hr, hc, hsub, _⟩ := hierarchy_box_cutoff_support N (χ s) hα hτ hαzero
      (hτone 0 (half_pos N.radius_pos).le) hτzero hprod
    exact ⟨hr, hc, hsub⟩
  let β := min βb βc
  let T := Real.exp (P.val.1 + βb) * ∫ x, Real.exp (-U.U x)
  let C := M ^ 2 * T + Cc + 1
  let n : ℝ := Fintype.card (LeafEdge ps)
  have hT : 0 ≤ T := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ => Real.exp_nonneg _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨2 * (1 + n) * C, β, δ, by positivity, lt_min hβb hβc, hδ, hδ₁, ?_⟩
  intro ε hεδ c
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  let S := ∑ v, (c v) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => sq_nonneg (c v)
  let F := compactMergerLabel b c
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := ContDiff.sum fun v _ => contDiff_const.mul (hbreg v).1
  let N (z : LeafEdge ps) := (B.boxes z.2.val).domain
  have hNmeas (z : LeafEdge ps) : MeasurableSet (N z) := (hopen z.2.val).measurableSet
  let l (z : LeafEdge ps) := mergerClusterLabel P c ((ends z.1.val).tail z.2).val
  let a (z : LeafEdge ps) := mergerClusterLabel P c ((ends z.1.val).head z.2).val - l z
  let J := mergerBoxInterpolant (ps := ps) ends P c (q ε)
  let atHeight (z : LeafEdge ps) : Prop := z.1.val.val.1 = P.val.1
  let mask (z : LeafEdge ps) := if atHeight z then (N z).indicator (χ z.2.val) else 0
  let L (z : LeafEdge ps) := if atHeight z then
    a z • (N z).indicator (fun x => χ z.2.val x • qg ε z.2.val x) else 0
  let W (z : LeafEdge ps) (x : Point d) := (J z x - F x) • gradient (χ z.2.val) x
  let cutoff (z : LeafEdge ps) := if atHeight z then (N z).indicator (W z) else 0
  let bulk := mergerTrialBulkField B ps P b χ c
  let R (x : Point d) := bulk x + ∑ z, cutoff z x
  let g := mergerTrialLeadingField B P (ends P) χ (qg ε) c + R
  let f (z : LeafEdge ps) := if atHeight z then
    (N z).indicator (fun x => χ z.2.val x * (J z x - F x)) else 0
  let D (z : LeafEdge ps) (x : Point d) := L z x - mask z x • gradient F x + cutoff z x
  have hpatch (z : LeafEdge ps) : IsWeakGradient (f z) (D z) := by
    by_cases hz : atHeight z
    · have h := trial_patch_weak_gradient (N := N z) (hopen z.2.val) (χ z.2.val) F
        (q ε z.2.val) (qg ε z.2.val) (l z) (a z) (hχdata z.2.val).1
        (hχdata z.2.val).2.1 (hχdata z.2.val).2.2 hF (hqg ε z.2.val)
      change IsWeakGradient ((N z).indicator fun x => χ z.2.val x * (J z x - F x)) _ at h
      rw [show f z = _ from ite_eq_left hz]
      convert h using 1
      funext x
      by_cases hx : x ∈ N z
      · simp only [D, L, mask, cutoff, hz, ite_true, Pi.smul_apply, indicator_of_mem hx,
          W, smul_sub, smul_comm (a z) (χ z.2.val x)]
        rfl
      · simp only [D, L, mask, cutoff, hz, ite_true, Pi.smul_apply, indicator_of_notMem hx,
          smul_zero, zero_smul, sub_zero, add_zero]
    · simpa only [f, D, L, mask, cutoff, hz, ite_false, Pi.zero_apply, zero_smul, sub_zero,
        add_zero, ← Pi.zero_def] using (isWeakGradient_zero (d := d))
  have hsum : IsWeakGradient (fun x => ∑ z, f z x) (fun x => ∑ z, D z x) := by
    apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    simpa only [map_sum] using (TauCeti.HasWeakFDerivOn.sum Finset.univ fun z _ =>
      Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hpatch z))
  have hbase := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hF.of_le (by simp)).contDiffOn)
  have hbulk' (x : Point d) : bulk x = (1 - ∑ z, mask z x) • gradient F x := by
    simp only [bulk, mergerTrialBulkField, mask, atHeight, N, ite_apply, Pi.zero_apply, F]
  have hweak : IsWeakGradient (mergerTrial B ps ends P b χ (q ε) c) g := by
    have hvalue : mergerTrial B ps ends P b χ (q ε) c = F + fun x => ∑ z, f z x := by
      funext x
      simp only [mergerTrial, f, atHeight, N, F, J, Pi.add_apply, ite_apply, Pi.zero_apply]
    rw [hvalue]
    convert hbase.add hsum using 1
    funext x
    have hlead : mergerTrialLeadingField B P (ends P) χ (qg ε) c x = ∑ z, L z x := by
      simpa only [L, atHeight, N, a, l, ite_apply, Pi.smul_apply, Pi.zero_apply] using
        trial_leading_sum B ps complete ends P χ (qg ε) c x
    change _ + R x = gradient F x + ∑ z, D z x
    rw [hlead]
    simp only [R, hbulk', D, sub_smul, one_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_smul]
    abel
  obtain ⟨T₀, hT₀, _⟩ := exists_local_merger_trial B ps complete ends P b hb χ hχ q κ hq ε
  obtain ⟨hvalue, g₀, hg₀⟩ := hT₀ c
  rw [hvalue] at hg₀
  have heq : g₀ =ᵐ[μ] g := (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr
    (Spectral.Interfaces.isWeakGradient_unique _ _ _ hg₀.1 hweak)
  refine ⟨R, ⟨hweak, hg₀.2.1, hg₀.2.2.ae_eq heq⟩, ?_⟩
  have hmask (z : LeafEdge ps) : Measurable (mask z) := by
    by_cases hz : atHeight z
    · simpa only [mask, hz, ite_true] using
        (hχdata z.2.val).1.continuous.measurable.indicator (hNmeas z)
    · simp only [mask, hz, ite_false]
      exact measurable_const
  have hbulk_meas : AEStronglyMeasurable bulk μ := by
    rw [funext hbulk']
    have hm : Measurable (fun x => 1 - ∑ z, mask z x) :=
      measurable_const.sub (Finset.measurable_sum Finset.univ fun z _ => hmask z)
    exact hm.aestronglyMeasurable.smul (hF.continuous_gradient (by simp)).aestronglyMeasurable
  obtain ⟨_, hsupp, hnorm⟩ := hbulk c
  have hbulkLp : MemLp bulk 2 μ := MemLp.of_bound hbulk_meas (M * Real.sqrt S) (ae_of_all _ hnorm)
  have hcutLp (z : LeafEdge ps) : MemLp (cutoff z) 2 μ := by
    by_cases hz : atHeight z
    · let ν := μ.restrict (N z)
      have hqmeas : AEStronglyMeasurable (q ε z.2.val) ν :=
        (hqg ε z.2.val).locallyIntegrableOn.aestronglyMeasurable.mono_ac
          ((gibbs_absolutelyContinuous U.U ε).restrict (N z))
      have hgrad := (hχdata z.2.val).1.continuous_gradient (by simp)
      obtain ⟨D₀, hD₀⟩ := (hχdata z.2.val).2.1.gradient.exists_bound_of_continuous hgrad
      have hw : AEStronglyMeasurable (W z) ν :=
        ((aestronglyMeasurable_const.add (hqmeas.const_mul (a z))).sub
          hF.continuous.aestronglyMeasurable).smul hgrad.aestronglyMeasurable
      have hB (x : Point d) := hamp c ((ends z.1.val).tail z.2).val ((ends z.1.val).head z.2).val x
      have hLp : MemLp (W z) 2 ν := MemLp.of_bound hw ((A₀ + 2) * Real.sqrt S * D₀) (by
        filter_upwards [(local_box_minimizer_mem_Icc _ ε _ _ (hq ε z.2.val)).2] with x hx
        have hscalar : |J z x - F x| ≤ (A₀ + 2) * Real.sqrt S := by
          have hdiff : |a z * q ε z.2.val x| ≤ 2 * Real.sqrt S := by
            rw [abs_mul, abs_of_nonneg hx.1]
            exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (hB x).1
          have h := (abs_add_le (l z - F x) (a z * q ε z.2.val x)).trans
            (add_le_add (by simpa only [mul_zero, add_zero] using (hB x).2 0 (Or.inl rfl)) hdiff)
          rw [show J z x - F x = l z - F x + a z * q ε z.2.val x by
            dsimp only [J, mergerBoxInterpolant, l, a]; ring]
          simpa only [add_mul] using h
        rw [show W z x = _ from rfl, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hscalar (hD₀ x) (norm_nonneg _)
          ((abs_nonneg _).trans hscalar))
      simpa only [cutoff, hz, ite_true] using
        (memLp_indicator_iff_restrict (hNmeas z).nullMeasurableSet).mpr hLp
    · simpa only [cutoff, hz, ite_false] using (MemLp.zero : MemLp (0 : Point d → Point d) 2 μ)
  let E := Real.exp (-(P.val.1 + β) / ε)
  have hexp (t : ℝ) (ht : β ≤ t) : Real.exp (-(P.val.1 + t) / ε) ≤ E :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (add_le_add_right ht P.val.1)) ε.property.1.le)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hbulkE : gibbsEnergy U.U ε bulk bulk ≤ C * S * E := by
    have hbnd := trial_bulk_energy_bound ε hK.measurableSet
      hgap hsupp hnorm
    rw [mul_pow, Real.sq_sqrt hS, mul_right_comm (M ^ 2) S T] at hbnd
    exact hbnd.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hS) (hexp βb (min_le_left _ _))
      (Real.exp_nonneg _) (mul_nonneg hC.le hS))
  have hcutE (z : LeafEdge ps) : gibbsEnergy U.U ε (cutoff z) (cutoff z) ≤ C * S * E := by
    by_cases hz : atHeight z
    · have he : gibbsEnergy U.U ε (cutoff z) (cutoff z) =
          gibbsEnergyOn U.U ε (N z) (W z) (W z) := by
        simp only [cutoff, hz, ite_true, gibbsEnergy, gibbsEnergyOn]
        rw [← integral_indicator (hNmeas z)]
        congr 1
        apply integral_congr_ae
        apply ae_of_all
        intro x
        by_cases hx : x ∈ N z
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx, inner_zero_left]
      rw [he]
      have hCc' : Cc ≤ C := by
        dsimp only [C]
        linarith only [mul_nonneg (sq_nonneg M) hT]
      exact (hcut ε hεδ z hz c).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right hCc' hS)
        (hexp βc (min_le_right _ _)) (Real.exp_nonneg _) (mul_nonneg hC.le hS))
    · simpa only [cutoff, hz, ite_false, gibbsEnergy, Pi.zero_apply, inner_zero_left,
        integral_zero, mul_zero] using (mul_nonneg (mul_nonneg hC.le hS) hE)
  -- Distinct cutoff defects have disjoint box supports, so their energies add exactly.
  let V (x : Point d) := ∑ z, cutoff z x
  have hV : MemLp V 2 μ := memLp_finsetSum Finset.univ fun z _ => hcutLp z
  have horth {z w : LeafEdge ps} (hne : z ≠ w) (x : Point d) :
      ⟪cutoff z x, cutoff w x⟫ = 0 := by
    have hzero (i : LeafEdge ps) (hx : x ∉ N i) : cutoff i x = 0 := by
      simp only [cutoff, ite_apply, indicator_of_notMem hx, Pi.zero_apply, ite_self]
    by_cases hz : x ∈ N z
    · have hw : x ∉ N w := fun hx => Set.disjoint_left.mp
        (B.disjoint ((bulk_leafEdge_saddle_injective).ne hne))
        (subset_closure hz) (subset_closure hx)
      rw [hzero w hw, inner_zero_right]
    · rw [hzero z hz, inner_zero_left]
  have hVE : gibbsEnergy U.U ε V V ≤ n * (C * S * E) := by
    calc
      _ = ∑ z, gibbsEnergy U.U ε (cutoff z) (cutoff z) := by
        simp only [gibbsEnergy, real_inner_self_eq_norm_sq, ← Finset.mul_sum]
        congr 1
        apply TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
          (X := cutoff) (s := Finset.univ) (fun i _ j _ => (hcutLp i).integrable_inner (hcutLp j))
        intro i _ j _ hij
        simp only [horth hij, integral_zero]
      _ ≤ ∑ _ : LeafEdge ps, C * S * E := Finset.sum_le_sum fun z _ => hcutE z
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hadd := TauCeti.MeasureTheory.setIntegral_norm_add_sq_le
    (μ := μ) (s := univ) (g := bulk) (h := V)
    hbulkLp.norm.integrable_sq.integrableOn hV.norm.integrable_sq.integrableOn
  simp only [Measure.restrict_univ] at hadd
  calc
    _ ≤ 2 * gibbsEnergy U.U ε bulk bulk + 2 * gibbsEnergy U.U ε V V := by
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
      rw [mul_left_comm 2 (ε : ℝ), mul_left_comm 2 (ε : ℝ), ← mul_add]
      exact mul_le_mul_of_nonneg_left hadd ε.property.1.le
    _ ≤ 2 * (C * S * E) + 2 * (n * (C * S * E)) :=
      add_le_add (mul_le_mul_of_nonneg_left hbulkE (by norm_num))
        (mul_le_mul_of_nonneg_left hVE (by norm_num))
    _ = _ := by ring

open Classical in
/-- The telescoped trial, using the root representative as its constant term. -/
def leafTrial {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ Q : Merger U, MergerEndpoints Q) (b : ∀ P : Merger U, Child P → Point d → ℝ)
    (χ q : SeparatingSaddle U → Point d → ℝ) (a : Minimum U → ℝ) (x : Point d) : ℝ :=
  a ρ.root + ∑ P ∈ ps, mergerTrial B ps ends P (b P) χ q (leafChildDifference ρ P a) x

open Classical in
private theorem sum_leafChildDifference_eq_sub_root {d : ℕ} {U : MorsePotential d}
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (a : Minimum U → ℝ) (m : Minimum U) :
    (∑ P ∈ ps, ∑ v : Child P, if m.val ∈ v.val then leafChildDifference ρ P a v else 0) =
      a m - a ρ.root := by
  obtain ⟨_, hnonempty, _, _, hchild, _, _, _⟩ := mergerTree U
  let F (P : Merger U) := ∑ v : Child P, if m.val ∈ v.val then leafChildDifference ρ P a v else 0
  have childUnique {P : Merger U} {v w : Child P} {n : Minimum U}
      (hv : n.val ∈ v.val) (hw : n.val ∈ w.val) : v = w := by
    obtain ⟨x, _, hx⟩ := hchild P v
    obtain ⟨y, _, hy⟩ := hchild P w
    rw [hx] at hv
    rw [hy] at hw
    apply Subtype.ext
    rw [hx, hy, connectedComponentIn_eq hv, connectedComponentIn_eq hw]
  have onChild {P : Merger U} (v : Child P) (hv : m.val ∈ v.val) :
      F P = leafChildDifference ρ P a v := by
    have h (w : Child P) : m.val ∈ w.val ↔ w = v :=
      ⟨fun hw => childUnique hw hv, fun hw => hw.symm ▸ hv⟩
    simp only [F, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have offPath {P : Merger U} (hP : m ∉ mergerLeaves P) : F P = 0 :=
    Finset.sum_eq_zero fun v _ => ite_eq_right fun hv => hP ⟨v.val, v.property, hv⟩
  obtain ⟨hdown, hparent, _, _⟩ := mergerTree_nesting U
  obtain ⟨htop, hsingle⟩ := topMerger_and_singleLeaf U
  by_cases hcard : 2 ≤ (minima U).card
  · obtain ⟨⟨root, hr, hroot⟩, hmax⟩ := htop hcard
    -- Center at the leaf so that a singleton child contributes zero.
    let w (P : Merger U) := if m ∈ mergerLeaves P then a (ρ.merger P) - a m else 0
    let link (P Q : Merger U) := Q.val.1 < P.val.1 ∧
      ∃ v : Child P, m.val ∈ v.val ∧ mergerLeaves Q = clusterLeaves U v.val
    let term (P Q : Merger U) := if link P Q then w Q else 0
    have row (P : Merger U) : F P = (∑ Q ∈ ps, term P Q) - w P := by
      by_cases hP : m ∈ mergerLeaves P
      · have hw : w P = a (ρ.merger P) - a m := ite_eq_left hP
        obtain ⟨V, hV, hmV⟩ := hP
        let v : Child P := ⟨V, hV⟩
        have lower {Q} (h : link P Q) :
            Q.val.1 < P.val.1 ∧ mergerLeaves Q = clusterLeaves U v.val := by
          obtain ⟨hlt, u, hu, he⟩ := h
          exact ⟨hlt, childUnique (v := u) (w := v) hu hmV ▸ he⟩
        have value {Q} (hQ : mergerLeaves Q = clusterLeaves U v.val) :
            w Q = a (ρ.child P v) - a m := by
          have hmQ : m ∈ mergerLeaves Q := hQ.symm ▸ hmV
          have he := ρ.agrees P v Q (hQ.trans (Set.ext fun _ => mem_childMinima.symm))
          rw [he]
          exact ite_eq_left hmQ
        rw [onChild v hmV, leafChildDifference, hw]
        suffices (∑ Q ∈ ps, term P Q) = a (ρ.child P v) - a m by rw [this]; ring
        rcases hdown P v with ⟨n, hn⟩ | ⟨Q, ⟨hlt, hQ⟩, huniq⟩
        · have hv : ρ.child P v = m := by
            have hk : ρ.child P v ∈ clusterLeaves U v.val := mem_childMinima.mp (ρ.child_mem P v)
            exact (Set.mem_singleton_iff.mp (hn ▸ hk)).trans
              (Set.mem_singleton_iff.mp (hn ▸ (hmV : m ∈ clusterLeaves U v.val))).symm
          rw [hv, sub_self]
          refine Finset.sum_eq_zero fun Q _ => ?_
          unfold term
          split
          · next h => rw [value (lower h).2, hv, sub_self]
          · rfl
        · rw [Finset.sum_eq_single_of_mem Q (complete Q)]
          · exact (ite_eq_left (show link P Q from ⟨hlt, v, hmV, hQ⟩)).trans (value hQ)
          · exact fun R _ hne => ite_eq_right fun h => hne (huniq R (lower h))
      · have hz : (∑ Q ∈ ps, term P Q) = 0 := by
          refine Finset.sum_eq_zero fun Q _ => ite_eq_right ?_
          rintro ⟨_, v, hv, _⟩
          exact hP ⟨v.val, v.property, hv⟩
        rw [offPath hP, hz, show w P = 0 from ite_eq_right hP, sub_zero]
    -- Each nonroot merger occurs exactly once as a child of its parent.
    have col (Q : Merger U) :
        (∑ P ∈ ps, term P Q) = w Q - (if Q = root then w root else 0) := by
      by_cases he : Q = root
      · subst Q
        rw [ite_eq_left rfl, sub_self]
        refine Finset.sum_eq_zero fun P _ => ite_eq_right fun h => ?_
        have hne : P ≠ root := fun he => h.1.ne (congrArg (fun R : Merger U => R.val.1) he.symm)
        exact (hmax root hr P hne).not_gt h.1
      rw [ite_eq_right he, sub_zero]
      by_cases hm : m ∈ mergerLeaves Q
      · obtain ⟨⟨P, v⟩, ⟨hlt, hQ⟩, huniq⟩ :=
          (hparent Q).resolve_left fun h => he (hroot Q h)
        rw [Finset.sum_eq_single_of_mem P (complete P)]
        · have hv : m ∈ clusterLeaves U v.val := hQ ▸ hm
          exact ite_eq_left (show link P Q from ⟨hlt, v, hv, hQ⟩)
        · intro R _ hne
          apply ite_eq_right
          rintro ⟨hlt', u, _, hu⟩
          exact hne (congrArg Sigma.fst (huniq ⟨R, u⟩ ⟨hlt', hu⟩))
      · simp [term, w, hm]
    change ∑ P ∈ ps, F P = _
    simp_rw [row]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [col]
    have hm : m ∈ mergerLeaves root := hr.symm ▸ Set.mem_univ _
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (complete root),
      show w root = a (ρ.merger root) - a m from ite_eq_left hm, ρ.root_eq root hr]
    ring
  · have hpos := Finset.card_pos.mpr hnonempty
    have hone : (minima U).card = 1 := by omega
    let : IsEmpty (Merger U) := (hsingle hone).1
    have : Subsingleton (Minimum U) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe, hone])
    simp only [Finset.eq_empty_of_isEmpty ps, Finset.sum_empty,
      Subsingleton.elim m ρ.root, sub_self]

/-- The sum of the signed merger trials realizes each leaf value on its minimum ball. -/
theorem exists_telescoped_leaf_trial {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (b : ∀ P : Merger U, Child P → Point d → ℝ) (hb : ∀ P, IsMergerLabelFamily B P (b P))
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ) (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z)) (ε : Noise) :
    ∃ T : (Minimum U → ℝ) →ₗ[ℝ] (Point d → ℝ),
      (∀ a, T a = leafTrial B ps ρ ends b χ (q ε) a ∧
        ∃ g : Point d → Point d, MemWeightedH1 U.U ε (T a) g) ∧
      (∀ a m, EqOn (T a) (fun _ => a m) (Metric.closedBall m.val (A.radius m))) ∧
      ∀ c : ℝ, T (fun _ => c) = fun _ => c := by
  classical
  choose T hT hball using fun P =>
    exists_local_merger_trial B ps complete ends P (b P) (hb P) χ hχ q κ hq ε
  let ev (m : Minimum U) : (Minimum U → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj m
  let D (P : Merger U) : (Minimum U → ℝ) →ₗ[ℝ] (Child P → ℝ) :=
    LinearMap.pi fun v => ev (ρ.child P v) - ev (ρ.merger P)
  have hD (P : Merger U) (a : Minimum U → ℝ) : D P a = leafChildDifference ρ P a := rfl
  let base : (Minimum U → ℝ) →ₗ[ℝ] (Point d → ℝ) := LinearMap.pi fun _ => ev ρ.root
  let L := base + ∑ P ∈ ps, (T P).comp (D P)
  have hL (a : Minimum U → ℝ) (x : Point d) :
      L a x = a ρ.root + ∑ P ∈ ps, T P (D P a) x := by
    simp only [L, base, ev, LinearMap.add_apply, Pi.add_apply, LinearMap.pi_apply,
      LinearMap.proj_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply]
  refine ⟨L, fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · funext x
    simp only [hL, hD, fun P c => (hT P c).1, leafTrial]
  · choose g hg using fun P => (hT P (D P a)).2
    have hs : MemWeightedH1 U.U ε (fun x => ∑ P ∈ ps, T P (D P a) x)
        (fun x => ∑ P ∈ ps, g P x) := by
      refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr ?_,
        memLp_finsetSum ps fun P _ => (hg P).2.1, memLp_finsetSum ps fun P _ => (hg P).2.2⟩
      simpa only [map_sum] using
        (TauCeti.HasWeakFDerivOn.sum ps fun P _ =>
          Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hg P).1)
    obtain ⟨_, _, _, hconst⟩ := constant_weighted_pair U
    have hc := (hconst ε).2.2.1 (a ρ.root)
    have he : L a = (fun _ => a ρ.root) + (fun x => ∑ P ∈ ps, T P (D P a) x) := funext (hL a)
    rw [he]
    exact ⟨_, hc.1.add hs.1, hc.2.1.add hs.2.1, hc.2.2.add hs.2.2⟩
  · intro a m x hx
    rw [hL]
    simp_rw [fun P => hball P (D P a) m hx, hD]
    rw [sum_leafChildDifference_eq_sub_root ps complete ρ a m]
    exact add_sub_cancel _ _
  · intro c
    have hzero (P : Merger U) : D P (fun _ => c) = 0 := by
      rw [hD]
      funext v
      exact sub_self _
    funext x
    simp only [hL, hzero, map_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]

private theorem leaf_trial_box_gradient {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z) (hN : IsOpen N.domain)
    (ε : Noise) (q : Point d → ℝ) (κ : ℝ) (hq : IsLocalSaddleConductance N ε q κ) :
    ∃ g : Point d → Point d,
      TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q (fun x => innerSL ℝ (g x)) ∧
      MemLp g 2 ((gibbs U.U ε).restrict N.domain) ∧
      gibbsEnergyOn U.U ε N.domain g g = κ := by
  obtain ⟨_, v, hqv, hκ, _⟩ := hq
  let Ω : TopologicalSpace.Opens (Point d) := ⟨N.domain, hN⟩
  let H := TauCeti.W1p volume Ω 2
  let f (x : Point d) := N.p (⟪x - z.val, (saddleGeometry z).1⟫)
  obtain ⟨p, hp, hpg⟩ := local_box_profile_sobolev N hN
  let u := p + (v : H)
  let g (x : Point d) := gradient f x + TauCeti.W1p.gradient (v : H) x
  have hu : TauCeti.W1p.value u =ᵐ[volume.restrict N.domain] q := by
    filter_upwards [TauCeti.W1p.value_add_ae p (v : H), hp, hqv] with x hadd hp' hq'
    exact hadd.trans ((congrArg (· + _) hp').trans hq'.symm)
  have hg : TauCeti.W1p.gradient u =ᵐ[volume.restrict N.domain] g := by
    filter_upwards [TauCeti.W1p.gradient_add_ae p (v : H), hpg] with x hadd hp'
    exact hadd.trans (congrArg (· + _) hp')
  obtain ⟨_, _, _, _, _, _, _, hLp, _⟩ := local_box_fixed_noise_weight_equivalence N ε
  refine ⟨g, ((TauCeti.W1p.hasWeakFDerivOn u).congr_ae hu).congr_ae_deriv
    (hg.fun_comp (innerSL ℝ)), (hLp g).2 ((Lp.memLp (TauCeti.W1p.gradient u)).ae_eq hg), ?_⟩
  rw [gibbsEnergyOn_eq_integral_density _ U.smooth.continuous ε hN.measurableSet]
  simpa only [real_inner_self_eq_norm_sq, gibbsDensity, g, f] using hκ.symm

private theorem leaf_trial_leading_energy {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z)) (ε : Noise)
    (g : SeparatingSaddle U → Point d → Point d) (κ : SeparatingSaddle U → ℝ)
    (hopen : ∀ z, IsOpen (B.boxes z).domain)
    (hg : ∀ z, MemLp (g z) 2 ((gibbs U.U ε).restrict (B.boxes z).domain) ∧
      gibbsEnergyOn U.U ε (B.boxes z).domain (g z) (g z) = κ z) (a : Minimum U → ℝ) :
    let L (x : Point d) := ∑ P ∈ ps,
      mergerTrialLeadingField B P (ends P) χ g (leafChildDifference ρ P a) x
    MemLp L 2 (gibbs U.U ε) ∧ gibbsEnergy U.U ε L L ≤ leafEnergy ps ρ ends κ a := by
  classical
  intro L
  let μ := gibbs U.U ε
  let N (e : LeafEdge ps) := (B.boxes e.2.val).domain
  let Δ (e : LeafEdge ps) := edgeDifference (leafTail ρ ends) (leafHead ρ ends) a e
  let F (e : LeafEdge ps) := (N e).indicator (fun x => (Δ e * χ e.2.val x) • g e.2.val x)
  have hL : L = fun x => ∑ e, F e x := by
    funext x
    change (∑ P ∈ ps, mergerTrialLeadingField B P (ends P) χ g (leafChildDifference ρ P a) x) =
      ∑ e, F e x
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort ps (fun P =>
      mergerTrialLeadingField B P (ends P) χ g (leafChildDifference ρ P a) x)]
    apply Finset.sum_congr rfl
    intro P _
    unfold mergerTrialLeadingField
    apply Finset.sum_congr rfl
    intro z _
    let e : LeafEdge ps := ⟨P, z⟩
    have hΔ : leafChildDifference ρ P.val a ((ends P.val).head z) -
        leafChildDifference ρ P.val a ((ends P.val).tail z) = Δ e := by
      simp only [leafChildDifference, Δ, edgeDifference, leafTail, leafHead, e]
      ring
    change _ = F e x
    rw [hΔ]
    change Δ e • (N e).indicator (fun y => χ e.2.val y • g e.2.val y) x = F e x
    by_cases hx : x ∈ N e
    · simp only [F, indicator_of_mem hx, mul_smul]
    · simp only [F, indicator_of_notMem hx, smul_zero]
  have hF (e : LeafEdge ps) : MemLp (F e) 2 μ ∧ gibbsEnergy U.U ε (F e) (F e) ≤
      κ e.2.val * Δ e ^ 2 := by
    let s := e.2.val
    let f (x : Point d) := (Δ e * χ s x) • g s x
    have hN := (hopen s).measurableSet
    obtain ⟨_, _, hα, hβ, hb, _, hαzero, hβone, hβzero, hprod⟩ := hχ s
    obtain ⟨hr, hc, _, _⟩ := hierarchy_box_cutoff_support (B.boxes s) (χ s) hα hβ hαzero
      (hβone 0 (half_pos (B.boxes s).radius_pos).le) hβzero hprod
    have hχsq (x : Point d) : χ s x ^ 2 ≤ 1 := by
      have hχx : χ s x ∈ Icc 0 1 := by
        rw [hprod]
        split
        · simpa only [mul_one] using (hb _).1
        · exact ⟨mul_nonneg (hb _).1.1 (hb _).2.1,
            (mul_le_of_le_one_left (hb _).2.1 (hb _).1.2).trans (hb _).2.2⟩
      exact (pow_le_pow_left₀ hχx.1 hχx.2 2).trans_eq (one_pow _)
    have hf : MemLp f 2 (μ.restrict (N e)) := by
      have hf_eq : f = Δ e • (χ s • g s) := funext fun x => mul_smul _ _ _
      rw [hf_eq]
      exact ((hr.continuous.memLp_top_of_hasCompactSupport hc _).smul (hg s).1).const_smul (Δ e)
    refine ⟨(memLp_indicator_iff_restrict hN.nullMeasurableSet).2 hf, ?_⟩
    rw [← (hg s).2]
    simp only [gibbsEnergy, gibbsEnergyOn, real_inner_self_eq_norm_sq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N e) (fun x hx => by
      simp only [F, indicator_of_notMem hx, norm_zero, zero_pow (by decide : 2 ≠ 0)])]
    have hi : (∫ x in N e, ‖F e x‖ ^ 2 ∂μ) ≤
        ∫ x in N e, Δ e ^ 2 * ‖g s x‖ ^ 2 ∂μ := by
      refine setIntegral_mono_on
        (((memLp_indicator_iff_restrict hN.nullMeasurableSet).2 hf).norm.integrable_sq.integrableOn)
        ((hg s).1.norm.integrable_sq.const_mul _) hN fun x hx => ?_
      simp only [F, indicator_of_mem hx, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hχsq x)) (sq_nonneg _)
    rw [integral_const_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi ε.property.1.le).trans_eq (by ring)
  have horth {e j : LeafEdge ps} (hne : e ≠ j) (x : Point d) : ⟪F e x, F j x⟫ = 0 := by
    by_cases hx : x ∈ N e
    · have hnot : x ∉ N j := fun hj => Set.disjoint_left.mp
        (B.disjoint ((bulk_leafEdge_saddle_injective).ne hne))
        (subset_closure hx) (subset_closure hj)
      simp only [F, indicator_of_notMem hnot, inner_zero_right]
    · simp only [F, indicator_of_notMem hx, inner_zero_left]
  rw [hL]
  refine ⟨memLp_finsetSum Finset.univ fun e _ => (hF e).1, ?_⟩
  calc
    _ = ∑ e, gibbsEnergy U.U ε (F e) (F e) := by
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq, ← Finset.mul_sum]
      congr 1
      apply TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
        (X := F) (s := Finset.univ) (fun i _ j _ => (hF i).1.integrable_inner (hF j).1)
      intro i _ j _ hij
      simp only [horth hij, integral_zero]
    _ ≤ ∑ e : LeafEdge ps, κ e.2.val * Δ e ^ 2 := Finset.sum_le_sum fun e _ => (hF e).2
    _ = _ := by
      rw [Fintype.sum_sigma, leafEnergy,
        ← Finset.sum_coe_sort ps (fun P => mergerLeafEnergy ρ P (ends P) κ a)]
      rfl

private theorem leaf_trial_mass_bound {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (ε : Noise) (a : Minimum U → ℝ) (f : Spectral.ScalarL2 U ε)
    (hf : ∀ m : Minimum U, (fun x => f x) =ᵐ[(gibbs U.U ε).restrict
      (Metric.closedBall m.val (A.radius m))] fun _ => a m) :
    (∑ m, minimumBallMass A m ε * (a m) ^ 2) ≤ Spectral.massSq U ε f := by
  classical
  let K (m : Minimum U) := Metric.closedBall m.val (A.radius m)
  have hint := (Lp.memLp f).integrable_sq
  calc
    _ = ∑ m : Minimum U, ∫ x in K m, (f x) ^ 2 ∂gibbs U.U ε := by
      apply Finset.sum_congr rfl
      intro m _
      have h := (minimum_ball_weighted_mass A m ε).2.2.2.2.2.2.2.2.2 f (a m) (hf m)
      have hi : (∫ x in K m, (f x) ^ 2 ∂gibbs U.U ε) =
          (a m) ^ 2 * minimumBallMass A m ε := by simpa only [sq_abs] using h
      rw [hi, mul_comm]
    _ = ∫ x in ⋃ m, K m, (f x) ^ 2 ∂gibbs U.U ε :=
      (integral_iUnion_fintype (fun _ => measurableSet_closedBall)
        A.disjoint (fun _ => hint.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)

private theorem leaf_trial_weighted_energy {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P)
    (b : ∀ P : Merger U, Child P → Point d → ℝ) (hb : ∀ P, IsMergerLabelFamily B P (b P))
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ) (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z)) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      ∀ a : Minimum U → ℝ, ∃ g : Point d → Point d,
        MemWeightedH1 U.U ε (leafTrial B ps ρ ends b χ (q ε) a) g ∧
        gibbsEnergy U.U ε g g ≤ (1 + C * Real.exp (-c / ε)) * leafEnergy ps ρ ends (κ ε) a := by
  classical
  have hopen (z : SeparatingSaddle U) : IsOpen (B.boxes z).domain :=
    (local_saddle_box_product_domain (B.boxes z)).2.1
  choose qg hweak hqg using fun ε z =>
    leaf_trial_box_gradient (B.boxes z) (hopen z) ε (q ε z) (κ ε z) (hq ε z)
  have hk (ε : Noise) (z : SeparatingSaddle U) : 0 < κ ε z :=
    local_box_conductance_pos (B.boxes z) ε (q ε z) (κ ε z) (hq ε z)
  obtain ⟨D, δ₀, hD, hδ₀, hδ₁, hdiff⟩ :=
    leaf_child_differences_le A B κ (fun ε z => ⟨⟨q ε z, hq ε z⟩, hk ε z⟩) ρ ends
  choose C β η _hC hβ hη _hη₁ hglue using fun P : ↥ps =>
    merger_trial_gradient_expansion B ps complete ends P.val (b P.val) (hb P.val)
      χ hχ q κ hq qg hopen hweak
  obtain ⟨M, hM⟩ := Finite.exists_le C
  let w : Option ↥ps → ℝ := fun o => o.elim δ₀ (fun P => min (β P) (η P))
  let γ := Finset.univ.inf' Finset.univ_nonempty w
  have hγ : 0 < γ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (by
    intro o _
    cases o with
    | none => exact hδ₀
    | some P => exact lt_min (hβ P) (hη P))
  have hγ₀ : γ ≤ δ₀ := Finset.inf'_le w (Finset.mem_univ none)
  have hγP (P : ↥ps) : γ ≤ min (β P) (η P) := Finset.inf'_le w (Finset.mem_univ (some P))
  let c := γ / 4
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨W, hW, habsorb⟩ :=
    Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity) (γ / 2) (half_pos hγ)
  let J := max M 1 * W * D
  have hJ : 0 < J := mul_pos (mul_pos (zero_lt_one.trans_le (le_max_right M 1)) hW) hD
  let K := 1 + (ps.card : ℝ) * Real.sqrt J
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨2 * K + K ^ 2, c, γ, by positivity, hc, hγ, hγ₀.trans hδ₁, ?_⟩
  intro ε hε a
  let μ := gibbs U.U ε
  let t := Real.exp (-c / (ε : ℝ))
  have ht : 0 < t := Real.exp_pos _
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) ε.property.1.le)
  let E := leafEnergy ps ρ ends (κ ε) a
  let EP (P : ↥ps) := mergerLeafEnergy ρ P.val (ends P.val) (κ ε) a
  have hEP (P : ↥ps) : 0 ≤ EP P :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hk ε z.val).le (sq_nonneg _)
  have hE : E = ∑ P, EP P := (Finset.sum_coe_sort ps (fun P =>
    mergerLeafEnergy ρ P (ends P) (κ ε) a)).symm
  have hE₀ : 0 ≤ E := hE ▸ (Finset.sum_nonneg fun P _ => hEP P)
  let f (P : ↥ps) := mergerTrial B ps ends P.val (b P.val) χ (q ε) (leafChildDifference ρ P.val a)
  let F (P : ↥ps) := mergerTrialLeadingField B P.val (ends P.val) χ (qg ε)
    (leafChildDifference ρ P.val a)
  choose R hR hRE using fun P : ↥ps =>
    hglue P ε (hε.trans ((hγP P).trans (min_le_right _ _))) (leafChildDifference ρ P.val a)
  let L (x : Point d) := ∑ P, F P x
  let S (x : Point d) := ∑ P, R P x
  have hL : MemLp L 2 μ ∧ gibbsEnergy U.U ε L L ≤ E := by
    have he : L = fun x => ∑ P ∈ ps,
        mergerTrialLeadingField B P (ends P) χ (qg ε) (leafChildDifference ρ P a) x := by
      funext x
      exact Finset.sum_coe_sort ps (fun P =>
        mergerTrialLeadingField B P (ends P) χ (qg ε) (leafChildDifference ρ P a) x)
    rw [he]
    exact leaf_trial_leading_energy B ps ρ ends χ hχ ε (qg ε) (κ ε) hopen (hqg ε) a
  have hF (P : ↥ps) : MemLp (F P) 2 μ := by
    -- Apply the same disjoint-edge estimate to a singleton merger.
    simpa only [Finset.sum_singleton] using
      (leaf_trial_leading_energy B {P.val} ρ ends χ hχ ε (qg ε) (κ ε) hopen (hqg ε) a).1
  have hRLp (P : ↥ps) : MemLp (R P) 2 μ := by
    have h : MemLp (F P + R P) 2 μ := (hR P).2.2
    simpa only [add_sub_cancel_left] using h.sub (hF P)
  have hS : MemLp S 2 μ := memLp_finsetSum Finset.univ fun P _ => hRLp P
  have hsumPair : MemWeightedH1 U.U ε (fun x => ∑ P, f P x) (L + S) := by
    have hg : (fun x => ∑ P, (F P + R P) x) = L + S := by
      funext x
      simp only [Pi.add_apply, Finset.sum_add_distrib, L, S]
    rw [← hg]
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr ?_,
      memLp_finsetSum Finset.univ fun P _ => (hR P).2.1,
      memLp_finsetSum Finset.univ fun P _ => (hR P).2.2⟩
    simpa only [map_sum] using (TauCeti.HasWeakFDerivOn.sum Finset.univ fun P _ =>
      Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hR P).1)
  have htrial : MemWeightedH1 U.U ε (leafTrial B ps ρ ends b χ (q ε) a) (L + S) := by
    obtain ⟨_, _, _, hconst⟩ := constant_weighted_pair U
    have h := (hconst ε).2.2.1 (a ρ.root)
    have hv : leafTrial B ps ρ ends b χ (q ε) a = (fun _ => a ρ.root) + (fun x => ∑ P, f P x) := by
      funext x
      simp only [leafTrial, Pi.add_apply]
      congr 1
      exact (Finset.sum_coe_sort ps (fun P =>
        mergerTrial B ps ends P (b P) χ (q ε) (leafChildDifference ρ P a) x)).symm
    rw [hv]
    simpa only [zero_add] using
      (show MemWeightedH1 U.U ε _ (0 + (L + S)) from
        ⟨h.1.add hsumPair.1, h.2.1.add hsumPair.2.1, h.2.2.add hsumPair.2.2⟩)
  refine ⟨L + S, htrial, ?_⟩
  have hrelative (P : ↥ps) : gibbsEnergy U.U ε (R P) (R P) ≤ J * t ^ 2 * EP P := by
    let H := P.val.val.1
    let σ := ∑ v : Child P.val, leafChildDifference ρ P.val a v ^ 2
    have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : Real.exp (-(H + β P) / ε) ≤ W * (thermalScale d H ε * t ^ 2) := by
      calc
        _ ≤ Real.exp (-(H + γ) / ε) := Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right
            ((hγP P).trans (min_le_left _ _)) H)) ε.property.1.le)
        _ = (ε : ℝ) ^ ((d : ℝ) / 2) *
            ((ε : ℝ) ^ (-((d : ℝ) / 2)) * Real.exp (-(H + γ) / ε)) := by
          rw [Real.rpow_neg ε.property.1.le, ← mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos ε.property.1 _).ne', one_mul]
        _ ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * (W * Real.exp (-(H + γ / 2) / ε)) :=
          mul_le_mul_of_nonneg_left ((habsorb ε).2 _ _ (by ring))
            (Real.rpow_nonneg ε.property.1.le _)
        _ = _ := by
          rw [show -(H + γ / 2) / (ε : ℝ) = -H / ε + (-c / ε + -c / ε) from by
            dsimp only [c]; ring, Real.exp_add, Real.exp_add]
          unfold thermalScale t
          ring
    calc
      _ ≤ C P * σ * Real.exp (-(H + β P) / ε) := hRE P
      _ ≤ max M 1 * σ * (W * (thermalScale d H ε * t ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ((hM P).trans (le_max_left _ _)) hσ)
          hexp (Real.exp_nonneg _) (by positivity)
      _ = (max M 1 * W * t ^ 2) * (thermalScale d H ε * σ) := by ring
      _ ≤ (max M 1 * W * t ^ 2) * (D * EP P) :=
        mul_le_mul_of_nonneg_left (hdiff ε (hε.trans hγ₀) P.val a) (by positivity)
      _ = _ := by unfold J; ring
  -- Apply the triangle inequality in Gibbs L² with the energy normalization.
  have hnorm (v : Point d → Point d) (hv : MemLp v 2 μ) :
      gibbsEnergy U.U ε v v = (ε : ℝ) * ‖hv.toLp v‖ ^ 2 := by
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
    rw [Lp.norm_sq_eq_integral_of_ae_eq hv.coeFn_toLp]
  let m := Real.sqrt (E / (ε : ℝ))
  have hm : (ε : ℝ) * m ^ 2 = E := by
    rw [Real.sq_sqrt (div_nonneg hE₀ ε.property.1.le), mul_div_cancel₀ _ ε.property.1.ne']
  have hLn : ‖hL.1.toLp L‖ ≤ m := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    apply (mul_le_mul_iff_right₀ ε.property.1).mp
    rw [hm, ← hnorm]
    exact hL.2
  have hRn (P : ↥ps) : ‖(hRLp P).toLp (R P)‖ ≤ Real.sqrt J * t * m := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (mul_le_mul_iff_right₀ ε.property.1).mp
    rw [← hnorm, mul_pow, mul_pow, Real.sq_sqrt hJ.le, mul_left_comm (ε : ℝ), hm]
    exact (hrelative P).trans
      (mul_le_mul_of_nonneg_left (hE ▸ Finset.single_le_sum (fun Q _ => hEP Q)
        (Finset.mem_univ P)) (by positivity))
  have hSn : ‖hS.toLp S‖ ≤ K * t * m := by
    rw [hS.toLp_finsetSum hRLp]
    calc
      _ ≤ ∑ P, ‖(hRLp P).toLp (R P)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ↥ps, Real.sqrt J * t * m := Finset.sum_le_sum fun P _ => hRn P
      _ = (ps.card : ℝ) * (Real.sqrt J * t * m) := by simp only [Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = ((ps.card : ℝ) * Real.sqrt J) * (t * m) := by ring
      _ ≤ K * (t * m) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg ht.le (Real.sqrt_nonneg _))
      _ = K * t * m := (mul_assoc _ _ _).symm
  have htotal : ‖(hL.1.add hS).toLp (L + S)‖ ≤ (1 + K * t) * m := by
    rw [MemLp.toLp_add hL.1 hS]
    exact (norm_add_le _ _).trans ((add_le_add hLn hSn).trans_eq (by ring))
  have hfactor : (1 + K * t) ^ 2 ≤ 1 + (2 * K + K ^ 2) * t := by
    nlinarith only [mul_nonneg (sq_nonneg K) (mul_nonneg ht.le (sub_nonneg.mpr ht₁))]
  calc
    _ ≤ (ε : ℝ) * ((1 + K * t) * m) ^ 2 := by
      rw [hnorm _ (hL.1.add hS)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htotal 2) ε.property.1.le
    _ = (1 + K * t) ^ 2 * E := by rw [mul_pow, mul_left_comm (ε : ℝ), hm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hE₀

/-- The telescoped trial preserves pinned values and gives a relative upper energy bound
and an exact lower mass bound. -/
theorem leaf_trial_relative_energy {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P)
    (b : ∀ P : Merger U, Child P → Point d → ℝ) (hb : ∀ P, IsMergerLabelFamily B P (b P))
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z))
    (q : Noise → SeparatingSaddle U → Point d → ℝ) (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z)) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      ∃ (T : (Minimum U → ℝ) →ₗ[ℝ] Spectral.ScalarL2 U ε)
        (G : (Minimum U → ℝ) →ₗ[ℝ] Spectral.VectorL2 U ε),
        (∀ a : Minimum U → ℝ, (∀ᵐ x ∂gibbs U.U ε, T a x = leafTrial B ps ρ ends b χ (q ε) a x) ∧
          Spectral.DirichletGradient U ε ∅ (T a) (G a) ∧
          Spectral.formEnergy U ε (G a) ≤
            (1 + C * Real.exp (-c / ε)) * leafEnergy ps ρ ends (κ ε) a ∧
          leafMassPair A ε a a ≤ Spectral.massSq U ε (T a)) ∧
        ∀ D : Pins U, ∀ a ∈ pinnedLeafSpace D,
          Spectral.DirichletGradient U ε (pinnedBalls A D) (T a) (G a) := by
  classical
  obtain ⟨C, c, δ, hC, hc, hδ, hδ₁, henergy⟩ :=
    leaf_trial_weighted_energy B ps complete ρ ends b hb χ hχ q κ hq
  refine ⟨C, c, δ, hC, hc, hδ, hδ₁, fun ε hε => ?_⟩
  obtain ⟨F, hF, hball, _⟩ := exists_telescoped_leaf_trial B ps complete ρ ends b hb χ hχ q κ hq ε
  choose g hg hgE using henergy ε hε
  have hpair (a : Minimum U → ℝ) : MemWeightedH1 U.U ε (F a) (g a) := (hF a).1 ▸ hg a
  let T₀ (a) : Spectral.ScalarL2 U ε := (hpair a).2.1.toLp (F a)
  let G₀ (a) : Spectral.VectorL2 U ε := (hpair a).2.2.toLp (g a)
  have hT₀ (a) : (fun x => T₀ a x) =ᵐ[gibbs U.U ε] F a := (hpair a).2.1.coeFn_toLp
  let T : (Minimum U → ℝ) →ₗ[ℝ] Spectral.ScalarL2 U ε :=
    { toFun := T₀
      map_add' := by
        intro a b
        apply Lp.ext
        exact (hT₀ (a + b)).trans (by rw [map_add]; exact
          ((Lp.coeFn_add (T₀ a) (T₀ b)).trans ((hT₀ a).add (hT₀ b))).symm)
      map_smul' := by
        intro r a
        apply Lp.ext
        exact (hT₀ (r • a)).trans (by rw [map_smul]; exact
          ((Lp.coeFn_smul r (T₀ a)).trans ((hT₀ a).const_smul r)).symm) }
  have hdir (a) : Spectral.DirichletGradient U ε ∅ (T a) (G₀ a) :=
    (weighted_ae_and_pinned_representatives U ε ∅).2.2 _ _
      ⟨hpair a, ae_of_all _ fun _ hx => hx.elim⟩
  let Fdom := T.codRestrict (pinnedFormDomain U ε ∅) fun a => ⟨G₀ a, hdir a⟩
  obtain ⟨Gdom, ⟨hGdom, _⟩, _⟩ := pinnedFormDomain_gradient U ε ∅
  let G := Gdom.comp Fdom
  have hG (a) : G a = G₀ a := ((hGdom (Fdom a) (G₀ a)).mp (hdir a)).symm
  refine ⟨T, G, fun a => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change (fun x => T₀ a x) =ᵐ[gibbs U.U ε] leafTrial B ps ρ ends b χ (q ε) a
    rw [← (hF a).1]
    exact hT₀ a
  · rw [hG]
    exact hdir a
  · rw [hG, Spectral.formEnergy_eq_gibbsEnergy]
    have he : gibbsEnergy U.U ε (G₀ a) (G₀ a) = gibbsEnergy U.U ε (g a) (g a) := by
      unfold gibbsEnergy
      congr 1
      apply integral_congr_ae
      filter_upwards [(hpair a).2.2.coeFn_toLp] with x hx
      change G₀ a x = g a x at hx
      rw [hx]
    rw [he]
    exact hgE a
  · rw [(leaf_forms_eq A ps ρ ends (κ ε) ∅ ε a 0).1]
    apply leaf_trial_mass_bound A ε a
    intro m
    filter_upwards [ae_restrict_of_ae (hT₀ a), ae_restrict_mem measurableSet_closedBall]
      with x hx hm
    exact hx.trans (hball a m hm)
  · intro D a ha
    rw [hG]
    apply (weighted_ae_and_pinned_representatives U ε (pinnedBalls A D)).2.2
    refine ⟨hpair a, ae_of_all _ fun x hx => ?_⟩
    obtain ⟨m, hm, hx⟩ := mem_pinnedBalls.mp hx
    have hm₀ : a m = 0 := congrFun (LinearMap.mem_ker.mp ha) ⟨m, hm⟩
    exact (hball a m hx).trans hm₀

end EyringKramer.Multiwell.Hierarchy

end
