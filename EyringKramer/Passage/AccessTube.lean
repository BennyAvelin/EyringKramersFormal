/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.AccessTubeMap
public import EyringKramer.Passage.NeckScale
public import EyringKramer.Frozen.Defs.Terminals
public import EyringKramer.Foundations.Passage
import EyringKramer.Passage.NeckFaces
import EyringKramer.Passage.SaddleBasin
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.InjectiveExtension
import EyringKramer.Passage.DescendingFieldGeometry
import EyringKramer.Lib.Calculus.InverseFunction
import EyringKramer.Lib.ODE.SmoothFlow
import EyringKramer.Frozen.Thm.SaddleAxisSpec

/-! # The flowed access tube on its closed parameter product
-/

public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Transverse (V : EKPotential d) := (ℝ ∙ saddleAxis V)ᗮ
private abbrev Parameters (V : EKPotential d) := ℝ × Transverse V
private abbrev flow (X : Ambient d → Ambient d) := TauCeti.forwardSemiflow X univ

/-- The linear part of the oriented saddle chart is an equivalence. -/
private def saddleChartLinear (V : EKPotential d) {ς : ℝ} (hς : ς ≠ 0) :
    Parameters V ≃L[ℝ] Ambient d :=
  let e := saddleAxis V
  let K := ℝ ∙ e
  let hne : e ≠ 0 := ne_zero_of_norm_ne_zero (by rw [(saddleAxis_spec V).2.1]; exact one_ne_zero)
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 ς hς)
  ((A.trans (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ e hne)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Transverse V))).trans
      (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal).toContinuousLinearEquiv

private theorem saddleChart_eq_add_linear (V : EKPotential d) {ς : ℝ} (hς : ς ≠ 0)
    (q : Parameters V) : saddleChart V ς q = V.z + saddleChartLinear V hς q := by
  change V.z + (q.1 * ς) • saddleAxis V + (q.2 : Ambient d) =
    V.z + ((ς * q.1) • saddleAxis V + (q.2 : Ambient d))
  rw [mul_comm q.1, add_assoc]

/-- Recover the canonical coordinates of a point in the oriented chart. -/
private theorem saddleChart_coordinates {V : EKPotential d} (ς : ℝ) (q : Parameters V) :
    saddleS V (saddleChart V ς q) = q.1 * ς ∧ saddleY V (saddleChart V ς q) = q.2 := by
  simpa only [saddleChart] using
    saddle_coords_add_axis_transverse V (q.1 * ς) q.2.property

private theorem saddleChart_closed_neck {V : EKPotential d} {r ς : ℝ}
    (hL : 0 < neckL V r) (hς : ς = 1 ∨ ς = -1) :
    MapsTo (saddleChart V ς) (Icc (-neckL V r) (neckL V r) ×ˢ closure (neckY V r))
      (closure (neck V r)) := by
  have hne : ς ≠ 0 := by rcases hς with h | h <;> norm_num [h]
  have hcont : Continuous (saddleChart V ς) := by
    rw [funext (saddleChart_eq_add_linear V hne)]
    exact continuous_const.add (saddleChartLinear V hne).continuous
  have hmap : MapsTo (saddleChart V ς) (Ioo (-neckL V r) (neckL V r) ×ˢ neckY V r)
      (neck V r) := by
    intro q hq
    obtain ⟨hs, hy⟩ := saddleChart_coordinates ς q
    change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 4 * r ∧
      saddleTransQuad V (saddleY V (saddleChart V ς q)) < r
    rw [hs, hy]
    refine ⟨?_, hq.2⟩
    change q.1 * ς ∈ neckI V r
    rw [neckI_eq_Ioo V (saddleAxis_spec V).1]
    have ht : q.1 ∈ Ioo (-neckL V r) (neckL V r) := hq.1
    rcases hς with h | h
    · simpa only [h, mul_one] using ht
    · rw [h, mul_neg_one]
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  simpa only [closure_prod_eq, closure_Ioo (neg_lt_self hL).ne] using hmap.closure hcont

private theorem neckFace_saddleChart {V : EKPotential d} {r ς ε : ℝ}
    (y : Transverse V) (hy : y ∈ closure (neckY V r)) :
    saddleChart V ς (ε * neckL V r, y) ∈ neckFace V r (ε * ς) := by
  obtain ⟨hs, hY⟩ := saddleChart_coordinates ς (ε * neckL V r, y)
  constructor
  · rw [hs]
    ring
  · rw [hY]
    have hcont : Continuous (fun y : Transverse V => saddleTransQuad V (y : Ambient d)) :=
      (continuous_saddleTransQuad V).comp continuous_subtypeVal
    have hsub : neckY V r ⊆ {y : Transverse V | saddleTransQuad V (y : Ambient d) ≤ r} :=
      fun _ hz => (show saddleTransQuad V _ < r from hz).le
    exact closure_minimal hsub (isClosed_le hcont continuous_const) hy

private theorem accessTubeMap_eq_chart {V : EKPotential d} {X : Ambient d → Ambient d}
    {r ς : ℝ} {q : Parameters V} (hq : q.1 ∈ Icc (-neckL V r) (neckL V r)) :
    accessTubeMap V X r ς q = saddleChart V ς q := by
  rw [accessTubeMap, ite_eq_right (not_lt_of_ge hq.1), ite_eq_right (not_lt_of_ge hq.2)]

private theorem accessTubeMap_eq_flow {V : EKPotential d} {X : Ambient d → Ambient d}
    {r ς ε : ℝ} (hL : 0 ≤ neckL V r) (hε : ε = 1 ∨ ε = -1) {q : Parameters V}
    (hq : neckL V r < ε * q.1) :
    accessTubeMap V X r ς q =
      flow X (ε * q.1 - neckL V r) (saddleChart V ς (ε * neckL V r, q.2)) := by
  rcases hε with h | h
  · simp only [h, one_mul] at hq ⊢
    rw [accessTubeMap, ite_eq_right (by linarith only [hL, hq]), ite_eq_left hq]
  · simp only [h, neg_one_mul] at hq ⊢
    rw [accessTubeMap, ite_eq_left (by linarith only [hq])]
    rw [show -neckL V r - q.1 = -q.1 - neckL V r by ring]

/-- Flowing a small positive time from either face is exactly an axial translation,
also for transverse parameters near the closed disk. -/
private theorem straight_face_collar {V : EKPotential d} {r ς ε : ℝ}
    {X : Ambient d → Ambient d} (hX : IsDescendingField V r X)
    (hς : ς = 1 ∨ ς = -1) (hε : ε = 1 ∨ ε = -1)
    (y₀ : Transverse V) (hy₀ : y₀ ∈ closure (neckY V r)) :
    ∃ B ∈ 𝓝 y₀, ∃ δ > 0, ∀ y ∈ B, ∀ u ∈ Ico 0 δ,
      flow X u (saddleChart V ς (ε * neckL V r, y)) =
        saddleChart V ς (ε * (neckL V r + u), y) := by
  let L := neckL V r
  let γ := fun p : Parameters V => saddleChart V ς (ε * (L + p.1), p.2)
  have hL : 0 ≤ neckL V r := Real.sqrt_nonneg _
  have hσ : ε * ς = 1 ∨ ε * ς = -1 := by
    rcases hε with h | h <;> rcases hς with h' | h' <;> norm_num [h, h']
  have hγ0 (y : Transverse V) : γ (0, y) = saddleChart V ς (ε * L, y) := by
    simp only [γ, add_zero]
  have hface : γ (0, y₀) ∈ neckFace V r (ε * ς) := by
    rw [hγ0]
    exact neckFace_saddleChart y₀ hy₀
  have hfield : {x | X x = (ε * ς) • saddleAxis V} ∈ 𝓝 (γ (0, y₀)) := by
    rcases hσ with h | h
    · simp only [h, one_smul]
      apply mem_nhdsSet_iff_forall.mp hX.eq_axis_right
      rw [mem_ofPred_eq, hface.1, h, one_mul]
      exact ⟨le_rfl, by linarith only [hL], hface.2⟩
    · simp only [h, neg_one_smul]
      apply mem_nhdsSet_iff_forall.mp hX.eq_axis_left
      rw [mem_ofPred_eq, hface.1, h, neg_one_mul]
      exact ⟨by linarith only [hL], le_rfl, hface.2⟩
  have hγcont : Continuous γ := by unfold γ saddleChart; fun_prop
  obtain ⟨U, hU, B, hB, hprod⟩ :=
    mem_nhds_prod_iff.mp (hγcont.continuousAt.preimage_mem_nhds hfield)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨B, hB, δ, hδ, fun y hy u hu => ?_⟩
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hderiv (t : ℝ) :
      HasDerivAt (fun s => γ (s, y)) ((ε * ς) • saddleAxis V) t := by
    have hline : (fun s => γ (s, y)) =
        fun s : ℝ => saddleChart V ς (ε * L, y) + s • ((ε * ς) • saddleAxis V) := by
      funext s
      simp only [γ, saddleChart, mul_add, add_mul, add_smul, smul_smul]
      rw [show ε * s * ς = s * (ε * ς) by ring]
      abel
    rw [hline]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id t).smul_const ((ε * ς) • saddleAxis V)).const_add
        (saddleChart V ς (ε * L, y))
  refine (hlip.eqOn_forwardSemiflow (γ := fun t => γ (t, y)) hδ (hγ0 y)
    (mapsTo_univ _ _) (fun t ht => ?_) hu).symm
  have htU : t ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2)
  have heq : X (γ (t, y)) = (ε * ς) • saddleAxis V := hprod ⟨htU, hy⟩
  rw [heq]
  exact (hderiv t).hasDerivWithinAt

private theorem forwardTime_mem {V : EKPotential d} {r : ℝ} {X : Ambient d → Ambient d}
    (hX : IsDescendingField V r X) (x : Ambient d) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ TauCeti.forwardSemiflowInterval X univ x := by
  rw [(hX.forwardSemiflow_global x).2.1]
  exact ht

/-- At each parameter the tube agrees locally with a translate of the straight chart
followed by a fixed-time flow. For an outer point, stop the variable-time part inside
the straight collar and hold the remaining flight time fixed. -/
private theorem accessTubeMap_eventuallyEq_flow_chart {V : EKPotential d} {r ς : ℝ}
    {X : Ambient d → Ambient d} (hX : IsDescendingField V r X)
    (hL : 0 < neckL V r) (hς : ς = 1 ∨ ς = -1) (q : Parameters V)
    (hy : q.2 ∈ closure (neckY V r)) :
    ∃ c ≥ 0, ∃ a : ℝ, accessTubeMap V X r ς =ᶠ[𝓝 q]
      fun p => flow X c (saddleChart V ς (p + (a, 0))) := by
  let L := neckL V r
  have hside {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : L ≤ ε * q.1) :
      ∃ c ≥ 0, ∃ a : ℝ, accessTubeMap V X r ς =ᶠ[𝓝 q]
        fun p => flow X c (saddleChart V ς (p + (a, 0))) := by
    obtain ⟨B, hB, δ, hδ, hcollar⟩ := straight_face_collar hX hς hε q.2 hy
    have hss (s : ℝ) : ε * (ε * s) = s := by rcases hε with h | h <;> simp only [h,
      one_mul, neg_one_mul, neg_neg]
    have hB' : ∀ᶠ p : Parameters V in 𝓝 q, p.2 ∈ B :=
      continuous_snd.continuousAt.preimage_mem_nhds hB
    let time := fun p : Parameters V => ε * p.1 - L
    have htime : Continuous time := by unfold time; fun_prop
    rcases hq.eq_or_lt with he | hlt
    · refine ⟨0, le_rfl, 0, ?_⟩
      have hnear : ∀ᶠ p in 𝓝 q, time p ∈ Ioo (-(2 * L)) δ :=
        htime.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by dsimp [time]; linarith)
          (by dsimp [time]; linarith))
      filter_upwards [hnear, hB'] with p hp hpB
      simp only [Prod.mk_zero_zero, add_zero, TauCeti.forwardSemiflow_zero]
      by_cases hout : L < ε * p.1
      · rw [accessTubeMap_eq_flow hL.le hε hout,
          hcollar p.2 hpB _ ⟨sub_nonneg.mpr hout.le, hp.2⟩]
        congr 2
        rw [show L + (ε * p.1 - L) = ε * p.1 by ring, hss]
      · apply accessTubeMap_eq_chart
        have hlow : -(2 * L) < ε * p.1 - L := hp.1
        rcases hε with h | h <;> rw [h] at hlow hout <;> simp only [one_mul, neg_one_mul] at *
        · exact ⟨by linarith only [hlow], le_of_not_gt hout⟩
        · exact ⟨by linarith only [le_of_not_gt hout], by linarith only [hlow]⟩
    · let u := min (time q) δ / 2
      have hqtime : 0 < time q := sub_pos.mpr hlt
      have hu : 0 < u := half_pos (lt_min hqtime hδ)
      have huq : u < time q := (half_lt_self (lt_min hqtime hδ)).trans_le (min_le_left _ _)
      have huδ : u < δ := (half_lt_self (lt_min hqtime hδ)).trans_le (min_le_right _ _)
      let c := time q - u
      have hc : 0 ≤ c := sub_nonneg.mpr huq.le
      have hct : Continuous (fun p => time p - c) := htime.sub continuous_const
      have hnear : ∀ᶠ p in 𝓝 q, time p - c ∈ Ioo 0 δ :=
        hct.continuousAt.preimage_mem_nhds
          (show Ioo 0 δ ∈ 𝓝 (time q - c) by
            rw [show time q - c = u by dsimp only [c]; ring]
            exact Ioo_mem_nhds hu huδ)
      refine ⟨c, hc, -(ε * c), ?_⟩
      have hlip : LocallyLipschitzOn univ X :=
        (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
      filter_upwards [hnear, hB'] with p hp hpB
      have hp₀ : 0 < time p - c := hp.1
      have hout : L < ε * p.1 := by dsimp only [time] at hp₀; linarith only [hp₀, hc]
      let x := saddleChart V ς (ε * L, p.2)
      have hadd := hlip.forwardSemiflow_add
        (forwardTime_mem hX x hp₀.le) (forwardTime_mem hX _ hc)
      rw [add_sub_cancel] at hadd
      change flow X (time p) x = flow X c (flow X (time p - c) x) at hadd
      have he := hcollar p.2 hpB (time p - c) ⟨hp₀.le, hp.2⟩
      change flow X (time p - c) x = _ at he
      rw [he] at hadd
      rw [accessTubeMap_eq_flow hL.le hε hout]
      change flow X (time p) x = _
      rw [hadd]
      apply congrArg (flow X c ∘ saddleChart V ς)
      apply Prod.ext
      · change ε * (L + (ε * p.1 - L - c)) = p.1 + -(ε * c)
        rw [show L + (ε * p.1 - L - c) = ε * p.1 - c by ring, mul_sub, hss, sub_eq_add_neg]
      · change p.2 = p.2 + 0
        rw [add_zero]
  by_cases hright : L ≤ q.1
  · exact hside (ε := 1) (Or.inl rfl) (by rwa [one_mul])
  by_cases hleft : q.1 ≤ -L
  · exact hside (ε := -1) (Or.inr rfl) (by rw [neg_one_mul]; linarith only [hleft])
  refine ⟨0, le_rfl, 0, ?_⟩
  have hnear : ∀ᶠ p : Parameters V in 𝓝 q, p.1 ∈ Ioo (-L) L :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (lt_of_not_ge hleft) (lt_of_not_ge hright))
  filter_upwards [hnear] with p hp
  simpa only [Prod.mk_zero_zero, add_zero, TauCeti.forwardSemiflow_zero] using
    (accessTubeMap_eq_chart (V := V) (X := X) (r := r) (ς := ς) (q := p) ⟨hp.1.le, hp.2.le⟩)

private theorem accessTubeMap_smooth_derivative {V : EKPotential d} {r ς : ℝ}
    {X : Ambient d → Ambient d} (hX : IsDescendingField V r X)
    (hL : 0 < neckL V r) (hς : ς = 1 ∨ ς = -1) (q : Parameters V)
    (hy : q.2 ∈ closure (neckY V r)) :
    (∃ W ∈ 𝓝 q, ContDiffOn ℝ (⊤ : ℕ∞) (accessTubeMap V X r ς) W) ∧
      ∃ A : Parameters V ≃L[ℝ] Ambient d,
        HasFDerivAt (accessTubeMap V X r ς) (A : Parameters V →L[ℝ] Ambient d) q := by
  obtain ⟨c, hc, a, heq⟩ := accessTubeMap_eventuallyEq_flow_chart hX hL hς q hy
  have hne : ς ≠ 0 := by rcases hς with h | h <;> norm_num [h]
  let A := saddleChartLinear V hne
  let F : Parameters V → Ambient d := fun p => saddleChart V ς (p + (a, 0))
  have hF : F = fun p => A p + (V.z + A (a, 0)) := by
    funext p
    change saddleChart V ς (p + (a, 0)) = _
    rw [saddleChart_eq_add_linear V hne, map_add]
    change V.z + (A p + A (a, 0)) = A p + (V.z + A (a, 0))
    abel
  have hFsm : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [hF]
    exact A.toContinuousLinearMap.contDiff.add contDiff_const
  have hFder : HasFDerivAt F (A : Parameters V →L[ℝ] Ambient d) q := by
    rw [hF]
    exact A.toContinuousLinearMap.hasFDerivAt.add_const _
  have hflow := forwardSemiflow_smooth_flow isOpen_univ hX.contDiff.contDiffOn
  have htime := forwardTime_mem hX (F q) hc
  obtain ⟨W, hW, δ, hδ, _, hsm⟩ := hflow.2.2.2.1 (F q) c htime
  obtain ⟨D, hD⟩ := (hflow.2.2.2.2 (F q) c htime).2.2
  have hder : HasFDerivAt (accessTubeMap V X r ς)
      (A.trans D : Parameters V →L[ℝ] Ambient d) q :=
    (hD.comp q hFder).congr_of_eventuallyEq heq
  have hsmooth : ∃ N ∈ 𝓝 q, ContDiffOn ℝ (⊤ : ℕ∞) (accessTubeMap V X r ς) N := by
    let N := (F ⁻¹' W) ∩ {p | accessTubeMap V X r ς p = flow X c (F p)}
    refine ⟨N, inter_mem (hFsm.continuous.continuousAt.preimage_mem_nhds hW) heq, ?_⟩
    have hmaps : MapsTo (fun p => (c, F p)) N (Icc 0 (c + δ) ×ˢ W) :=
      fun _ hp => ⟨⟨hc, le_add_of_nonneg_right hδ.le⟩, hp.1⟩
    exact (hsm.comp (contDiff_const.prodMk hFsm).contDiffOn hmaps).congr (fun _ hp => hp.2)
  obtain ⟨e, hq, hagree, hesmooth, _⟩ :=
    exists_openPartialHomeomorph_contDiffOn (by simp) hsmooth hder
  exact ⟨⟨e.source, e.open_source.mem_nhds hq,
    hesmooth.congr (fun x hx => (hagree x hx).symm)⟩, A.trans D, hder⟩

/-- Cancel the earlier time in a collision using the inverse of the fixed-time flow. -/
private theorem accessTubeMap_injOn {V : EKPotential d} {r ς : ℝ} {X : Ambient d → Ambient d}
    (hX : IsDescendingField V r X) (hL : 0 < neckL V r) (hς : ς = 1 ∨ ς = -1)
    (hexit : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ x ∈ neckFace V r σ,
      ∀ t > 0, flow X t x ∉ closure (neck V r)) :
    InjOn (accessTubeMap V X r ς) (univ ×ˢ closure (neckY V r)) := by
  let L := neckL V r
  let C := saddleChart V ς
  have hne : ς ≠ 0 := by rcases hς with h | h <;> norm_num [h]
  have hCinj : Function.Injective C := by
    intro p q hpq
    change saddleChart V ς p = saddleChart V ς q at hpq
    rw [saddleChart_eq_add_linear V hne, saddleChart_eq_add_linear V hne] at hpq
    exact (saddleChartLinear V hne).injective (add_left_cancel hpq)
  have hparam (q : Parameters V) (hq : q.2 ∈ closure (neckY V r)) :
      ∃ p ∈ Icc (-L) L ×ˢ closure (neckY V r), ∃ u ≥ 0,
        q.1 = p.1 + (p.1 / L) * u ∧ q.2 = p.2 ∧
        accessTubeMap V X r ς q = flow X u (C p) ∧
        (0 < u → ∀ v > 0, flow X v (C p) ∉ closure (neck V r)) := by
    have hside {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hout : L < ε * q.1) :
        ∃ p ∈ Icc (-L) L ×ˢ closure (neckY V r), ∃ u ≥ 0,
          q.1 = p.1 + (p.1 / L) * u ∧ q.2 = p.2 ∧
          accessTubeMap V X r ς q = flow X u (C p) ∧
          (0 < u → ∀ v > 0, flow X v (C p) ∉ closure (neck V r)) := by
      have hp : ε * L ∈ Icc (-L) L := by
        rcases hε with h | h
        · rw [h, one_mul]
          exact ⟨(neg_lt_self hL).le, le_rfl⟩
        · rw [h, neg_one_mul]
          exact ⟨le_rfl, (neg_lt_self hL).le⟩
      refine ⟨(ε * L, q.2), ⟨hp, hq⟩, ε * q.1 - L, sub_nonneg.mpr hout.le,
        ?_, rfl, accessTubeMap_eq_flow hL.le hε hout, fun _ => ?_⟩
      · change q.1 = ε * L + ((ε * L) / L) * (ε * q.1 - L)
        rw [mul_div_cancel_right₀ _ hL.ne']
        rcases hε with h | h <;> rw [h] <;> ring
      · have hσ : ε * ς = 1 ∨ ε * ς = -1 := by
          rcases hε with h | h <;> rcases hς with h' | h' <;> norm_num [h, h']
        exact hexit _ hσ _ (neckFace_saddleChart q.2 hq)
    by_cases hright : L < q.1
    · exact hside (ε := 1) (Or.inl rfl) (by rwa [one_mul])
    by_cases hleft : q.1 < -L
    · exact hside (ε := -1) (Or.inr rfl) (by rw [neg_one_mul]; linarith only [hleft])
    have ht : q.1 ∈ Icc (-L) L := ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
    refine ⟨q, ⟨ht, hq⟩, 0, le_rfl, by rw [mul_zero, add_zero], rfl, ?_, fun h => ?_⟩
    · change _ = TauCeti.forwardSemiflow X univ 0 (C q)
      rw [TauCeti.forwardSemiflow_zero]
      exact accessTubeMap_eq_chart ht
    · exact (lt_irrefl _ h).elim
  have hflow := forwardSemiflow_smooth_flow isOpen_univ hX.contDiff.contDiffOn
  have hinj (t : ℝ) (ht : 0 ≤ t) : Function.Injective (flow X t) := by
    intro x y heq
    have hx := (hflow.2.2.2.2 x t (forwardTime_mem hX x ht)).2.1
    have hy := (hflow.2.2.2.2 y t (forwardTime_mem hX y ht)).2.1
    exact hx.symm.trans ((congrArg (TauCeti.forwardSemiflow (-X) univ t) heq).trans hy)
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hcollision {u v : ℝ} {x y : Ambient d} (hu : 0 ≤ u) (huv : u < v)
      (hx : x ∈ closure (neck V r))
      (havoid : ∀ t > 0, flow X t y ∉ closure (neck V r))
      (heq : flow X u x = flow X v y) : False := by
    have hsub := sub_pos.mpr huv
    have hadd := hlip.forwardSemiflow_add
      (forwardTime_mem hX y hsub.le) (forwardTime_mem hX _ hu)
    rw [add_sub_cancel] at hadd
    change flow X v y = flow X u (flow X (v - u) y) at hadd
    rw [hadd] at heq
    exact havoid (v - u) hsub (hinj u hu heq ▸ hx)
  intro q hq q' hq' heq
  obtain ⟨p, hp, u, hu, ht, hy, hmap, hout⟩ := hparam q hq.2
  obtain ⟨p', hp', u', hu', ht', hy', hmap', hout'⟩ := hparam q' hq'.2
  rw [hmap, hmap'] at heq
  have hcentral := saddleChart_closed_neck (V := V) (r := r) hL hς
  have htime : u = u' := le_antisymm
    (le_of_not_gt fun h => hcollision hu' h (hcentral hp') (hout (hu'.trans_lt h)) heq.symm)
    (le_of_not_gt fun h => hcollision hu h (hcentral hp) (hout' (hu.trans_lt h)) heq)
  have hstart : p = p' := hCinj (hinj u hu (by rwa [← htime] at heq))
  exact Prod.ext (by rw [ht, ht', htime, hstart]) (hy.trans (hstart ▸ hy'.symm))

/-- At every sufficiently small neck scale, each descending field with compatible
flow orientation gives an access tube map reaching both terminal interiors. It is
injective on the closed parameter product and smooth with invertible differential
near every parameter in that product. -/
theorem exists_accessTubeMap_embedding {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, IsNeckScale V r →
      ∀ X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), IsDescendingField V r X →
      ∀ ς, IsFlowOrientation V X ς → ∃ tm tp : ℝ, tm < -neckL V r ∧ neckL V r < tp ∧
        (∀ y ∈ closure (neckY V r),
          accessTubeMap V X r ς (tm, y) ∈ interior Tm.A ∧
          accessTubeMap V X r ς (tp, y) ∈ interior Tm.B) ∧
        InjOn (accessTubeMap V X r ς) (Icc tm tp ×ˢ closure (neckY V r)) ∧
        ∀ q ∈ Icc tm tp ×ˢ closure (neckY V r),
          (∃ W ∈ 𝓝 q, ContDiffOn ℝ (⊤ : ℕ∞) (accessTubeMap V X r ς) W) ∧
          ∃ L : (ℝ × (ℝ ∙ saddleAxis V)ᗮ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
            HasFDerivAt (accessTubeMap V X r ς)
              (L : ℝ × (ℝ ∙ saddleAxis V)ᗮ →L[ℝ] EuclideanSpace ℝ (Fin d)) q := by
  obtain ⟨_, r₀, hr₀, hexit⟩ := exists_neckFace_flow_exit V
  refine ⟨r₀, hr₀, fun r hr hscale X hX ς hς => ?_⟩
  let L := neckL V r
  have hL : 0 < L :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hr.1) (saddleAxis_spec V).1)
  obtain ⟨_, _, T, hT, c, hc, hentry⟩ := hX.exists_neckFace_flow_mem_terminals Tm hscale hς
  obtain ⟨hleft, hright⟩ := hentry T ⟨by linarith only [hc.1], le_rfl⟩
  refine ⟨-L - T, L + T, by linarith only [hT], by linarith only [hT], ?_, ?_, ?_⟩
  · intro y hy
    have hm : L < (-1 : ℝ) * (-L - T) := by linarith only [hT]
    have hp : L < (1 : ℝ) * (L + T) := by linarith only [hT]
    rw [accessTubeMap_eq_flow hL.le (Or.inr rfl) hm,
      accessTubeMap_eq_flow hL.le (Or.inl rfl) hp]
    have htimeA : (-1 : ℝ) * (-L - T) - L = T := by ring
    have htimeB : (1 : ℝ) * (L + T) - L = T := by ring
    rw [htimeA, htimeB]
    exact ⟨hleft _ (by simpa only [neg_one_mul] using
      (neckFace_saddleChart (ε := -1) (ς := ς) y hy)),
      hright _ (by simpa only [one_mul] using (neckFace_saddleChart (ε := 1) (ς := ς) y hy))⟩
  · exact (accessTubeMap_injOn hX hL hς.1 (fun σ hσ x hx =>
      (hexit r hr hscale X hX σ hσ x hx).2.2.1)).mono
      (prod_mono (subset_univ _) Subset.rfl)
  · exact fun q hq => accessTubeMap_smooth_derivative hX hL hς.1 q hq.2

/-- At every sufficiently small neck scale, each descending field with compatible
flow orientation gives an `AccessTube` with map `accessTubeMap V X r ς` and energy gap `2r`. -/
theorem exists_accessTube_eq_accessTubeMap {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, IsNeckScale V r →
      ∀ X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), IsDescendingField V r X →
      ∀ ς, IsFlowOrientation V X ς → ∃ T : AccessTube V Tm r ς,
        T.Ψ = accessTubeMap V X r ς ∧ T.δa = 2 * r := by
  obtain ⟨r₁, hr₁, hcore⟩ := exists_accessTubeMap_embedding Tm
  obtain ⟨_, r₂, hr₂, hexit⟩ := exists_neckFace_flow_exit V
  obtain ⟨R, hR, hcompact, _⟩ := exists_compact_saddle_slabs V
  refine ⟨min r₁ (min r₂ R), lt_min hr₁ (lt_min hr₂ hR), ?_⟩
  intro r hr hscale X hX ς hς
  have hr₁' : r ∈ Ioc 0 r₁ := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hr₂' : r ∈ Ioc 0 r₂ :=
    ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hrR : r ≤ R := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨tm, tp, htm, htp, hends, hinj, hlocal⟩ := hcore r hr₁' hscale X hX ς hς
  have hL : 0 < neckL V r :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hr.1) (saddleAxis_spec V).1)
  have hG (y : Transverse V) (hy : y ∈ closure (neckY V r)) :
      saddleTransQuad V (y : Ambient d) ≤ r := by
    have h := (neckFace_saddleChart (ς := 1) (ε := 1) y hy).2
    rwa [(saddleChart_coordinates (V := V) 1 (1 * neckL V r, y)).2] at h
  have hY : IsCompact (closure (neckY V r)) := by
    let e := saddleChartLinear V (ς := 1) one_ne_zero
    let f : Ambient d → Transverse V := fun x => (e.symm (x - V.z)).2
    have hf : Continuous f :=
      continuous_snd.comp (e.symm.continuous.comp (continuous_id.sub continuous_const))
    apply ((hcompact 0 0 r hrR).image hf).of_isClosed_subset isClosed_closure
    intro y hy
    refine ⟨saddleChart V 1 (0, y), ?_, ?_⟩
    · obtain ⟨hs, hY⟩ := saddleChart_coordinates (V := V) 1 (0, y)
      change saddleS V _ ∈ Icc 0 0 ∧ saddleTransQuad V (saddleY V _) ≤ r
      rw [hs, hY, zero_mul]
      exact ⟨⟨le_rfl, le_rfl⟩, hG y hy⟩
    · change (e.symm (saddleChart V 1 (0, y) - V.z)).2 = y
      rw [saddleChart_eq_add_linear V one_ne_zero, add_sub_cancel_left]
      exact congrArg Prod.snd (e.symm_apply_apply (0, y))
  obtain ⟨W, hW, hKW, hsm, hinjW, hderW, hbound⟩ :=
    exists_open_injOn_of_injOn_isCompact (isCompact_Icc.prod hY)
      (fun q hq => (hlocal q hq).1) hinj (fun q hq => (hlocal q hq).2)
  have hface {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (y : Transverse V)
      (hy : y ∈ closure (neckY V r)) :
      V.U (saddleChart V ς (ε * neckL V r, y)) ≤ V.U V.z - 2 * r := by
    have hσ : ε * ς = 1 ∨ ε * ς = -1 := by
      rcases hε with h | h <;> rcases hς.1 with h' | h' <;> norm_num [h, h']
    exact (hexit r hr₂' hscale X hX _ hσ _ (neckFace_saddleChart y hy)).1
  have haccess (t : ℝ) (ht : t ∉ Ioo (-neckL V r) (neckL V r))
      (y : Transverse V) (hy : y ∈ closure (neckY V r)) :
      V.U (accessTubeMap V X r ς (t, y)) ≤ V.U V.z - 2 * r := by
    by_cases hm : t < -neckL V r
    · rw [accessTubeMap_eq_flow hL.le (Or.inr rfl)
        (show neckL V r < (-1 : ℝ) * t by linarith only [hm])]
      exact ((hX.forwardSemiflow_global _).2.2 _ (by linarith only [hm])).trans
        (hface (Or.inr rfl) y hy)
    by_cases hp : neckL V r < t
    · rw [accessTubeMap_eq_flow hL.le (Or.inl rfl)
        (show neckL V r < (1 : ℝ) * t by rwa [one_mul])]
      exact ((hX.forwardSemiflow_global _).2.2 _ (by linarith only [hp])).trans
        (hface (Or.inl rfl) y hy)
    have hcentral : t ∈ Icc (-neckL V r) (neckL V r) :=
      ⟨le_of_not_gt hm, le_of_not_gt hp⟩
    rw [accessTubeMap_eq_chart hcentral]
    have hedge : t = -neckL V r ∨ t = neckL V r := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      exact ht.elim (fun h => Or.inl (le_antisymm h hcentral.1))
        (fun h => Or.inr (le_antisymm hcentral.2 h))
    rcases hedge with rfl | rfl
    · simpa only [neg_one_mul] using hface (Or.inr rfl) y hy
    · simpa only [one_mul] using hface (Or.inl rfl) y hy
  refine ⟨{
    tMinus := tm
    tPlus := tp
    Ψ := accessTubeMap V X r ς
    δa := 2 * r
    tMinus_lt := htm
    lt_tPlus := htp
    exists_open_diffeo := ⟨W, hW, hKW, hsm, hinjW, hderW⟩
    eq_saddleChart := ?_
    left_end_mem := fun y hy => (hends y hy).1
    right_end_mem := fun y hy => (hends y hy).2
    δa_pos := mul_pos (by norm_num) hr.1
    access := fun t _ ht y hy => haccess t ht y hy
    jacobian_bound := hbound }, rfl, rfl⟩
  intro q hq
  apply accessTubeMap_eq_chart
  rw [neckI_eq_Ioo V (saddleAxis_spec V).1, closure_Ioo (neg_lt_self hL).ne] at hq
  exact hq.1

end EyringKramer

end
