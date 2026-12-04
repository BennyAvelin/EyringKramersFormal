/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.Slicing
public import EyringKramer.Lib.Sobolev.IntervalRepresentative

/-! # The fundamental theorem on Sobolev product fibers

Slicing an `H¹` function along the interval coordinate gives absolutely continuous
representatives on almost every fiber. Constant values near the end faces determine
the endpoint values of these representatives.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace Distributions Topology ENNReal

namespace EyringKramer

/-- An `H¹` function on an interval times a relatively compact open set has, on almost
every interval fiber, an absolutely continuous representative on `[a, b]`.
Its derivative almost everywhere is the weak differential in direction `(1, 0)`,
and its increments are the oriented integrals of that derivative. -/
theorem MemH1On.ae_exists_interval_representative {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {a b : ℝ} (hab : a < b) {D : Set Y} (hD : IsOpen D)
    (hDc : IsCompact (closure D)) {u : ℝ × Y → ℝ}
    {G : ℝ × Y → (ℝ × Y) →L[ℝ] ℝ} (hu : MemH1On u G (Ioo a b ×ˢ D)) :
    ∀ᵐ y ∂volume.restrict D, ∃ v : ℝ → ℝ,
      AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Icc a b)] (fun t => u (t, y)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (G (t, y) (1, 0)) t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        (∫ r in s..t, G (r, y) (1, 0)) = v t - v s := by
  have hΩfin : volume (Ioo a b ×ˢ D) < ⊤ :=
    (measure_mono (Set.prod_mono Ioo_subset_Icc_self subset_closure)).trans_lt
      (isCompact_Icc.prod hDc).measure_lt_top
  let : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ D)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩfin⟩
  have hui : IntegrableOn u (Ioo a b ×ˢ D) := hu.2.1.integrable (by norm_num)
  have hgi : IntegrableOn (fun q => G q (1, 0)) (Ioo a b ×ˢ D) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp_memLp' hu.2.2
    exact h.integrable (by norm_num)
  have hw := ((hasWeakDifferentialOn_iff_hasWeakFDerivOn (isOpen_Ioo.prod hD)).1
    hu.1).hasWeakLineDerivOn (1, 0)
  have hμ : (volume : Measure (ℝ × Y)).restrict (Ioo a b ×ˢ D) =
      (volume.restrict (Ioo a b)).prod (volume.restrict D) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hgi' : Integrable (fun q => G q (1, 0))
      ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    simpa only [IntegrableOn, hμ] using hgi
  filter_upwards [ae_hasWeakLineDerivOn_fiber hab hD hui hgi hw, hgi'.prod_left_ae]
    with y hy hgy
  exact exists_interval_representative hab hy hgy

private theorem eq_of_ae_const_of_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    {v f : ℝ → ℝ} (hv : ContinuousOn v (Icc a b))
    (hvf : v =ᵐ[volume.restrict (Icc a b)] f) {c : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 x)
    (hfc : ∀ᵐ t ∂volume, t ∈ S → f t = c) : v x = c := by
  obtain ⟨l, r, ⟨hlx, hxr⟩, hlrS⟩ := mem_nhds_iff_exists_Ioo_subset.1 hS
  let lo := max a l
  let hi := min b r
  have hlohi : lo < hi := max_lt
    (lt_min hab (hx.1.trans_lt hxr)) (lt_min (hlx.trans_le hx.2) (hlx.trans hxr))
  have hsub : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hvc : v =ᵐ[volume.restrict (Ioo lo hi)] (fun _ => c) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub) hvf,
      ae_restrict_of_ae hfc, ae_restrict_mem measurableSet_Ioo] with t ht htS hmem
    exact ht.trans (htS (hlrS ⟨(le_max_right _ _).trans_lt hmem.1,
      hmem.2.trans_le (min_le_right _ _)⟩))
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))] at hvc
  exact Measure.eqOn_Icc_of_ae_eq volume hlohi.ne hvc (hv.mono hsub) continuousOn_const
    ⟨max_le hx.1 hlx.le, le_min hx.2 hxr.le⟩

/-- If an `H¹` function on an interval times a relatively compact open set is constant
almost everywhere in open neighborhoods of the end faces, the absolutely continuous
representatives on almost every fiber take those constants as endpoint values.
The interval integral of the weak differential in direction `(1, 0)` equals the
difference between the endpoint values. -/
theorem MemH1On.fiber_fundamental_theorem {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {a b : ℝ} (hab : a < b) {D : Set Y} (hD : IsOpen D)
    (hDc : IsCompact (closure D)) {u : ℝ × Y → ℝ}
    {G : ℝ × Y → (ℝ × Y) →L[ℝ] ℝ} (hu : MemH1On u G (Ioo a b ×ˢ D))
    {A B : Set (ℝ × Y)} (hA : IsOpen A) (hB : IsOpen B)
    (hendA : ∀ y ∈ D, (a, y) ∈ A) (hendB : ∀ y ∈ D, (b, y) ∈ B)
    {cA cB : ℝ} (huA : ∀ᵐ q ∂volume.restrict A, u q = cA)
    (huB : ∀ᵐ q ∂volume.restrict B, u q = cB) :
    ∀ᵐ y ∂volume.restrict D, ∃ v : ℝ → ℝ,
      AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Icc a b)] (fun t => u (t, y)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (G (t, y) (1, 0)) t) ∧
      v a = cA ∧ v b = cB ∧ (∫ t in a..b, G (t, y) (1, 0)) = cB - cA := by
  have hAe : ∀ᵐ y ∂volume, ∀ᵐ t ∂volume, (t, y) ∈ A → u (t, y) = cA := by
    have h := (ae_restrict_iff' hA.measurableSet).1 huA
    rw [Measure.volume_eq_prod] at h
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have hBe : ∀ᵐ y ∂volume, ∀ᵐ t ∂volume, (t, y) ∈ B → u (t, y) = cB := by
    have h := (ae_restrict_iff' hB.measurableSet).1 huB
    rw [Measure.volume_eq_prod] at h
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [hu.ae_exists_interval_representative hab hD hDc,
    ae_restrict_of_ae hAe, ae_restrict_of_ae hBe, ae_restrict_mem hD.measurableSet]
    with y hy hyA hyB hyD
  obtain ⟨v, hv, hve, hvd, hFTC⟩ := hy
  have hvc : ContinuousOn v (Icc a b) := uIcc_of_le hab.le ▸ hv.continuousOn
  have hvA : v a = cA := eq_of_ae_const_of_mem_Icc hab (left_mem_Icc.2 hab.le) hvc hve
    ((hA.preimage (Continuous.prodMk_left y)).mem_nhds (hendA y hyD)) hyA
  have hvB : v b = cB := eq_of_ae_const_of_mem_Icc hab (right_mem_Icc.2 hab.le) hvc hve
    ((hB.preimage (Continuous.prodMk_left y)).mem_nhds (hendB y hyD)) hyB
  refine ⟨v, hv, hve, hvd, hvA, hvB, ?_⟩
  rw [hFTC a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le), hvA, hvB]

end EyringKramer

end
