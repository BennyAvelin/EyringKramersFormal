/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.DescendingField
public import EyringKramer.Frozen.Defs.WellA
public import EyringKramer.Frozen.Defs.WellB
public import EyringKramer.Frozen.Defs.IsPiecewiseC1
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Passage.NeckScaleChoice
import EyringKramer.Passage.CommunicationPath
import EyringKramer.Passage.DescendingFieldConstruction
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.SaddleBasin
import EyringKramer.Setting.Assumptions
import TauCeti.Analysis.Calculus.ContDiff.Approximation
import TauCeti.Analysis.ODE.ForwardSemiflow.Regularity

/-!
# Wells and attraction basins below the saddle height

The forward orbit together with its limit is connected and stays below the
saddle height. The two open, disjoint attraction basins therefore identify the
two connected components of the strict saddle sublevel.
-/

public noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- Below the saddle height, the two wells are exactly the two attraction basins
restricted to the strict sublevel, and every forward orbit stays in that sublevel. -/
theorem IsDescendingField.wells_eq_flowBasins {d : ℕ} {V : EKPotential d} {r : ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) :
    {x | V.U x < V.U V.z} ⊆ flowBasin X V.mA ∪ flowBasin X V.mB ∧
      (∀ x, V.U x < V.U V.z → ∀ t, 0 ≤ t →
        V.U (TauCeti.forwardSemiflow X univ t x) < V.U V.z) ∧
      wellA V = {x | V.U x < V.U V.z} ∩ flowBasin X V.mA ∧
      wellB V = {x | V.U x < V.U V.z} ∩ flowBasin X V.mB ∧
      {x | V.U x < V.U V.z} = wellA V ∪ wellB V ∧
      Disjoint (wellA V) (wellB V) := by
  have hV := potential_assumptions V
  have hA : V.U V.mA < V.U V.z := (le_max_left _ _).trans_lt hV.height
  have hB : V.U V.mB < V.U V.z := (le_max_right _ _).trans_lt hV.height
  have hcover : {x | V.U x < V.U V.z} ⊆ flowBasin X V.mA ∪ flowBasin X V.mB := by
    intro x hx
    obtain ⟨_, htrap, m, hm, hlim⟩ := hX.tendsto_criticalPoint x
    rcases hm with rfl | rfl | rfl
    · exact Or.inl hlim
    · exact Or.inr hlim
    · have hle : V.U V.z ≤ V.U x := isClosed_Iic.mem_of_tendsto
        (hV.smooth.continuous.continuousAt.tendsto.comp hlim)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => htrap t ht)
      exact (hx.not_ge hle).elim
  have hstay (x : EuclideanSpace ℝ (Fin d)) (hx : V.U x < V.U V.z)
      (t : ℝ) (ht : 0 ≤ t) :
      V.U (TauCeti.forwardSemiflow X univ t x) < V.U V.z :=
    ((hX.forwardSemiflow_global x).2.2 t ht).trans_lt hx
  have hdisj : Disjoint (flowBasin X V.mA) (flowBasin X V.mB) := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hV.mA_ne_mB (tendsto_nhds_unique hxA hxB)
  have hopenA := (hX.minimum_invariant_nhds_isOpen_flowBasin (Or.inl rfl)).2
  have hopenB := (hX.minimum_invariant_nhds_isOpen_flowBasin (Or.inr rfl)).2
  have hself (m : EuclideanSpace ℝ (Fin d)) (hm : m = V.mA ∨ m = V.mB) :
      m ∈ flowBasin X m := by
    obtain ⟨c, hmc, _, _, hconv⟩ :=
      (hX.minimum_invariant_nhds_isOpen_flowBasin hm).1 1 zero_lt_one
    exact hconv m (mem_connectedComponentIn hmc)
  have hbasin_component (m : EuclideanSpace ℝ (Fin d)) (hm : V.U m < V.U V.z)
      (x : EuclideanSpace ℝ (Fin d)) (hx : V.U x < V.U V.z)
      (hlim : x ∈ flowBasin X m) :
      x ∈ connectedComponentIn {y | V.U y < V.U V.z} m := by
    let u := fun t : ℝ => TauCeti.forwardSemiflow X univ t x
    have hlip : LocallyLipschitzOn univ X :=
      (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
    have hcont : ContinuousOn u (Ici 0) := by
      rw [← (hX.forwardSemiflow_global x).2.1]
      exact (hlip.contDiffOn_forwardSemiflow_time hX.contDiff.contDiffOn x).continuousOn
    have himage : IsPreconnected (u '' Ici 0) := isPreconnected_Ici.image u hcont
    have hmclosure : m ∈ closure (u '' Ici 0) :=
      mem_closure_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono
        fun t ht => mem_image_of_mem u ht)
    have hinsert : IsPreconnected (insert m (u '' Ici 0)) :=
      himage.subset_closure (subset_insert _ _)
        (insert_subset hmclosure subset_closure)
    have hsub : insert m (u '' Ici 0) ⊆ {y | V.U y < V.U V.z} := by
      refine insert_subset hm ?_
      rintro y ⟨t, ht, rfl⟩
      exact hstay x hx t ht
    apply hinsert.subset_connectedComponentIn (mem_insert _ _) hsub
    exact mem_insert_of_mem _ ⟨0, le_rfl, TauCeti.forwardSemiflow_zero X univ x⟩
  have hcompA : wellA V ⊆ flowBasin X V.mA :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hopenA hopenB hdisj
      (fun x hx => hcover (connectedComponentIn_subset _ _ hx))
      ⟨V.mA, mem_connectedComponentIn hA, hself V.mA (Or.inl rfl)⟩
  have hcompB : wellB V ⊆ flowBasin X V.mB :=
    isPreconnected_connectedComponentIn.subset_right_of_subset_union hopenA hopenB hdisj
      (fun x hx => hcover (connectedComponentIn_subset _ _ hx))
      ⟨V.mB, mem_connectedComponentIn hB, hself V.mB (Or.inr rfl)⟩
  have heqA : wellA V = {x | V.U x < V.U V.z} ∩ flowBasin X V.mA := by
    apply Subset.antisymm
    · exact fun x hx => ⟨connectedComponentIn_subset _ _ hx, hcompA hx⟩
    · exact fun x hx => hbasin_component V.mA hA x hx.1 hx.2
  have heqB : wellB V = {x | V.U x < V.U V.z} ∩ flowBasin X V.mB := by
    apply Subset.antisymm
    · exact fun x hx => ⟨connectedComponentIn_subset _ _ hx, hcompB hx⟩
    · exact fun x hx => hbasin_component V.mB hB x hx.1 hx.2
  refine ⟨hcover, hstay, heqA, heqB, ?_, hdisj.mono hcompA hcompB⟩
  rw [heqA, heqB, ← inter_union_distrib_left]
  exact (inter_eq_left.mpr hcover).symm

private theorem path_saddle_height_le {d : ℕ} {V : EKPotential d} {r : ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) (γ : Path V.mA V.mB) :
    V.U V.z ≤ ⨆ t, V.U (γ t) := by
  have hV := potential_assumptions V
  have hA : V.U V.mA < V.U V.z := (le_max_left _ _).trans_lt hV.height
  have hB : V.U V.mB < V.U V.z := (le_max_right _ _).trans_lt hV.height
  have hopen : IsOpen {x | V.U x < V.U V.z} := isOpen_lt hV.smooth.continuous continuous_const
  have hopenA : IsOpen (wellA V) := hopen.connectedComponentIn
  have hopenB : IsOpen (wellB V) := hopen.connectedComponentIn
  obtain ⟨_, _, _, _, hcover, hsep⟩ := hX.wells_eq_flowBasins
  have hbounded : BddAbove (range (fun t => V.U (γ t))) :=
    (isCompact_range (hV.smooth.continuous.comp γ.continuous)).bddAbove
  by_contra! h
  have hsub : range γ ⊆ wellA V ∪ wellB V := by
    rw [← hcover]
    rintro x ⟨t, rfl⟩
    exact (le_ciSup hbounded t).trans_lt h
  have htoA : range γ ⊆ wellA V :=
    (isPreconnected_range γ.continuous).subset_left_of_subset_union hopenA hopenB hsep
      hsub ⟨V.mA, ⟨0, γ.source⟩, mem_connectedComponentIn hA⟩
  exact Set.disjoint_left.mp hsep (htoA ⟨1, γ.target⟩) (mem_connectedComponentIn hB)

/-- A short closed axis segment lies below the saddle height, with equality only at its center. -/
private theorem exists_saddle_axis_sublevel_interval {d : ℕ} {V : EKPotential d} {r : ℝ}
    (hr : IsNeckScale V r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (-ε) ε,
      V.U (V.z + s • saddleAxis V) ≤ V.U V.z ∧
        (s ≠ 0 → V.U (V.z + s • saddleAxis V) < V.U V.z) := by
  obtain ⟨r', hrr', hbounds⟩ := hr.potential_bounds
  have hr' : 0 < r' := hr.pos.trans hrr'
  have hcont : Continuous (saddleLongQuad V) := by unfold saddleLongQuad; fun_prop
  have hzero : saddleLongQuad V 0 = 0 := by
    rw [saddleLongQuad, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), saddleLongQuad V s < 5 * r' :=
    (isOpen_lt hcont continuous_const).mem_nhds (by
      change saddleLongQuad V 0 < 5 * r'
      rw [hzero]
      positivity)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ / 2, half_pos hδ, fun s hs => ?_⟩
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith only [hs.1, hs.2, hδ]
  have hlong := hδbound hsδ
  have hee : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (saddleAxis_spec V).2.1, one_pow]
  have hS : saddleS V (V.z + s • saddleAxis V) = s := by
    rw [saddleS, add_sub_cancel_left, inner_smul_right, hee, mul_one]
  have hY : saddleY V (V.z + s • saddleAxis V) = 0 := by
    rw [saddleY, hS, add_sub_cancel_left, sub_self]
  have hG : saddleTransQuad V (saddleY V (V.z + s • saddleAxis V)) = 0 := by
    rw [hY, saddleTransQuad, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
  have hbox : V.z + s • saddleAxis V ∈ neckBox V r' := by
    change saddleLongQuad V (saddleS V _) < 5 * r' ∧
      saddleTransQuad V (saddleY V _) < 2 * r'
    rw [hS, hG]
    exact ⟨hlong, by positivity⟩
  have hU := (hbounds _ hbox).2
  rw [hS, hG, mul_zero, zero_sub] at hU
  have hnonneg : 0 ≤ saddleLongQuad V s := by
    unfold saddleLongQuad
    exact mul_nonneg (div_nonneg (saddleAxis_spec V).1.le (by norm_num)) (sq_nonneg _)
  refine ⟨by linarith only [hU, hnonneg], fun hs0 => ?_⟩
  have hpos : 0 < saddleLongQuad V s := by
    unfold saddleLongQuad
    exact mul_pos (div_pos (saddleAxis_spec V).1 (by norm_num)) (sq_pos_of_ne_zero hs0)
  linarith only [hU, hpos]

/-- The saddle height is attained by a piecewise smooth connecting path and is
the infimum of the maximum potential over all connecting paths. -/
theorem saddle_communication_height {d : ℕ} (V : EKPotential d) :
    (∃ γ : Path V.mA V.mB, IsPiecewiseC1 (fun t => γ.extend t) ∧
      ⨆ t, V.U (γ t) = V.U V.z) ∧
      V.U V.z = ⨅ γ : Path V.mA V.mB, ⨆ t, V.U (γ t) := by
  obtain ⟨r₁, hr₁, hneck⟩ := exists_isNeckScale V
  obtain ⟨r₂, hr₂, hfield⟩ := exists_isDescendingField V
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hnr : IsNeckScale V r := hneck r ⟨hr, min_le_left _ _⟩
  obtain ⟨X, hX⟩ := hfield r ⟨hr, min_le_right _ _⟩
  obtain ⟨h₀, hh₀, horientation⟩ := hX.exists_isFlowOrientation hnr
  obtain ⟨_, ς, horient, _⟩ := horientation h₀ ⟨hh₀, le_rfl⟩
  obtain ⟨hsign, t₀, ht₀, hbasins⟩ := horient
  obtain ⟨ε, hε, haxis⟩ := exists_saddle_axis_sublevel_interval hnr
  let t := min ε t₀ / 2
  have ht : 0 < t := half_pos (lt_min hε ht₀)
  have htε : t ≤ ε := (half_le_self (lt_min hε ht₀).le).trans (min_le_left _ _)
  have htt₀ : t < t₀ := (half_lt_self (lt_min hε ht₀)).trans_le (min_le_right _ _)
  let p := V.z + (-(t * ς)) • saddleAxis V
  let q := V.z + (t * ς) • saddleAxis V
  have hpbasin : p ∈ flowBasin X V.mA := by
    simpa only [p, sub_eq_add_neg, neg_smul] using (hbasins t ⟨ht, htt₀⟩).1
  have hqbasin : q ∈ flowBasin X V.mB := (hbasins t ⟨ht, htt₀⟩).2
  have hsmall (s : ℝ) (hs : s ∈ Icc (-t) t) : s ∈ Icc (-ε) ε :=
    ⟨(neg_le_neg htε).trans hs.1, hs.2.trans htε⟩
  have hsigned (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      t * σ ∈ Icc (-t) t ∧ t * σ ≠ 0 := by
    rcases hσ with rfl | rfl
    · simpa only [mul_one] using And.intro
        (show t ∈ Icc (-t) t from ⟨by linarith only [ht], le_rfl⟩) ht.ne'
    · simpa only [mul_neg_one] using And.intro
        (show -t ∈ Icc (-t) t from ⟨le_rfl, by linarith only [ht]⟩) (neg_ne_zero.mpr ht.ne')
  have hqU : V.U q < V.U V.z :=
    (haxis _ (hsmall _ (hsigned ς hsign).1)).2 (hsigned ς hsign).2
  have hpU : V.U p < V.U V.z := by
    have hneg : -(t * ς) ∈ Icc (-t) t :=
      ⟨neg_le_neg (hsigned ς hsign).1.2, by
        simpa only [neg_neg] using neg_le_neg (hsigned ς hsign).1.1⟩
    exact (haxis _ (hsmall _ hneg)).2 (neg_ne_zero.mpr (hsigned ς hsign).2)
  have hV := potential_assumptions V
  have hmA : V.U V.mA < V.U V.z := (le_max_left _ _).trans_lt hV.height
  have hmB : V.U V.mB < V.U V.z := (le_max_right _ _).trans_lt hV.height
  have hopen : IsOpen {x | V.U x < V.U V.z} := isOpen_lt hV.smooth.continuous continuous_const
  obtain ⟨_, _, heqA, heqB, _, _⟩ := hX.wells_eq_flowBasins
  have hp : p ∈ wellA V := heqA ▸ ⟨hpU, hpbasin⟩
  have hq : q ∈ wellB V := heqB ▸ ⟨hqU, hqbasin⟩
  have hpcA : IsPathConnected (wellA V) :=
    hopen.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hmA)
  have hpcB : IsPathConnected (wellB V) :=
    hopen.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hmB)
  obtain ⟨a, ha, ha0, ha1, haS⟩ :=
    ((hpcA.joinedIn _ (mem_connectedComponentIn hmA) _ hp).mono
      (connectedComponentIn_subset _ _)).exists_contDiff_mapsTo hopen
  obtain ⟨c, hc, hc0, hc1, hcS⟩ :=
    ((hpcB.joinedIn _ hq _ (mem_connectedComponentIn hmB)).mono
      (connectedComponentIn_subset _ _)).exists_contDiff_mapsTo hopen
  let b := fun u : ℝ => V.z + ((2 * u - 1) * t * ς) • saddleAxis V
  have hb : ContDiff ℝ 1 b := by dsimp only [b]; fun_prop
  have hb0 : b 0 = p := by
    simp only [b, p, mul_zero, zero_sub, neg_mul, one_mul, neg_smul]
  have hb1 : b 1 = q := by norm_num [b, q]
  have hbS : MapsTo b (Icc 0 1) {x | V.U x ≤ V.U V.z} := by
    intro u hu
    apply (haxis _ (hsmall _ ?_)).1
    rcases hsign with rfl | rfl <;> simp only [mul_one, mul_neg_one]
    · constructor <;> nlinarith only [hu.1, hu.2, ht]
    · constructor <;> nlinarith only [hu.1, hu.2, ht]
  obtain ⟨γ, hγ, hγS⟩ := exists_piecewiseC1_path_three a b c
    (ha.of_le (by simp)) hb (hc.of_le (by simp)) (ha1.trans hb0.symm) (hb1.trans hc0.symm)
    (fun u hu => show V.U (a u) ≤ V.U V.z from (haS hu).le) hbS
    (fun u hu => show V.U (c u) ≤ V.U V.z from (hcS hu).le)
  have hγ0 : a 0 = V.mA := ha0
  have hγ1 : c 1 = V.mB := hc1
  let γ' : Path V.mA V.mB := γ.cast hγ0.symm hγ1.symm
  have hγ'reg : IsPiecewiseC1 (fun t => γ'.extend t) := by
    simpa only [γ', Path.extend_cast] using hγ
  have hmax : ⨆ u, V.U (γ' u) = V.U V.z :=
    le_antisymm (ciSup_le hγS) (path_saddle_height_le hX γ')
  refine ⟨⟨γ', hγ'reg, hmax⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty (Path V.mA V.mB) := ⟨γ'⟩
    exact le_ciInf (path_saddle_height_le hX)
  · rw [← hmax]
    exact ciInf_le ⟨V.U V.z, by rintro x ⟨η, rfl⟩; exact path_saddle_height_le hX η⟩ γ'

/-- The strict saddle sublevel is the disjoint union of the two wells, and the saddle height
is the communication height between the minima. -/
theorem saddle_sublevel_two_wells {d : ℕ} (V : EKPotential d) :
    {x | V.U x < V.U V.z} = wellA V ∪ wellB V ∧ Disjoint (wellA V) (wellB V) ∧
      V.U V.z = ⨅ γ : Path V.mA V.mB, ⨆ t, V.U (γ t) := by
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  obtain ⟨_, _, _, _, hcover, hdisjoint⟩ := hX.wells_eq_flowBasins
  exact ⟨hcover, hdisjoint, (saddle_communication_height V).2⟩

end EyringKramer

end
