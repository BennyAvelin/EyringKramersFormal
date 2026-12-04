/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.BoundaryTrace

/-!
# Properties of the one-sided approximate trace

One-sided traces on an open set agree almost everywhere on the frontier when the
function is locally in `H¹` across that frontier. The file also gives congruence,
constant-value and empty-frontier lemmas for `HasBoundaryTrace`.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace EyringKramer

/-- Changing a function on a volume-null set preserves local Sobolev membership. -/
theorem MemH1NearBoundary.congr_ae {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemH1NearBoundary D u) (huv : u =ᵐ[volume] v) : MemH1NearBoundary D v := by
  intro x hx
  obtain ⟨Ω, hxΩ, w, hw⟩ := hu x hx
  exact ⟨Ω, hxΩ, w, hw.trans (ae_restrict_of_ae huv)⟩

/-- Near a boundary point the function is integrable on a whole ball across the boundary. -/
theorem MemH1NearBoundary.exists_integrableOn_ball {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemH1NearBoundary D u) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D) :
    ∃ R > 0, IntegrableOn u (Metric.ball x R) := by
  obtain ⟨Ω, hxΩ, w, hw⟩ := hu x hx
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
  refine ⟨R, hR, ?_⟩
  have hm : MemLp u 2 (volume.restrict (Metric.ball x R)) :=
    ((memLp_congr_ae hw).1 (Lp.memLp (TauCeti.W1p.value w))).mono_measure
      (Measure.restrict_mono hRΩ le_rfl)
  have : IsFiniteMeasure (volume.restrict (Metric.ball x R)) :=
    isFiniteMeasure_restrict.2 measure_ball_ne_top
  exact hm.integrable (by norm_num)

/-- Changing the interior representative almost everywhere preserves its trace. -/
theorem HasBoundaryTrace.congr_left {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u v t : EuclideanSpace ℝ (Fin d) → ℝ}
    (huv : u =ᵐ[volume.restrict D] v) (hu : HasBoundaryTrace D u t) :
    HasBoundaryTrace D v t := by
  filter_upwards [hu] with x hx
  apply hx.congr
  intro r
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left huv] with y hy
  rw [hy]

/-- Changing the boundary representative surface-almost everywhere preserves the trace. -/
theorem HasBoundaryTrace.congr_right {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u s t : EuclideanSpace ℝ (Fin d) → ℝ}
    (hst : s =ᵐ[(μHE[d - 1]).restrict (frontier D)] t)
    (hu : HasBoundaryTrace D u s) : HasBoundaryTrace D u t := by
  filter_upwards [hu, hst] with x hx hstx
  simpa only [hstx] using hx

/-- An almost-everywhere constant function has its constant value as a one-sided trace. -/
theorem hasBoundaryTrace_of_ae_eq_const {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hu : u =ᵐ[volume.restrict D] fun _ => c) :
    HasBoundaryTrace D u (fun _ => c) := by
  have hc : HasBoundaryTrace D (fun _ => c) (fun _ => c) := by
    apply ae_of_all
    intro x
    simpa only [sub_self, abs_zero, integral_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  exact HasBoundaryTrace.congr_left hu.symm hc

private theorem volume_inter_ball_pos {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure D) {r : ℝ} (hr : 0 < r) :
    0 < volume (D ∩ Metric.ball x r) := by
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx r hr
  apply (hD.inter Metric.isOpen_ball).measure_pos (μ := volume)
  exact ⟨y, hy, by simpa only [Metric.mem_ball, dist_comm] using hxy⟩

/-- If `u = c` volume-almost everywhere in the open set `D`, any trace of `u` from
within `D` equals `c` surface-almost everywhere on its frontier. -/
theorem HasBoundaryTrace.ae_eq_const_of_ae_eq_const {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u t : EuclideanSpace ℝ (Fin d) → ℝ} (ht : HasBoundaryTrace D u t)
    {c : ℝ} (hu : u =ᵐ[volume.restrict D] fun _ => c) :
    t =ᵐ[(μHE[d - 1]).restrict (frontier D)] fun _ => c := by
  have ht' := HasBoundaryTrace.congr_left hu ht
  filter_upwards [ht', ae_restrict_mem measurableSet_frontier] with x hx hxb
  have heq : (fun r : ℝ => (volume (D ∩ Metric.ball x r)).toReal⁻¹ *
      ∫ _y in D ∩ Metric.ball x r, |c - t x|) =ᶠ[𝓝[>] 0]
      fun _ => |c - t x| := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos := volume_inter_ball_pos hD (frontier_subset_closure hxb) hr
    have hfin : volume (D ∩ Metric.ball x r) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top |>.ne
    rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hpos.ne', hfin⟩), one_mul]
  have hz : |c - t x| = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hx.congr' heq)
  exact (sub_eq_zero.1 (abs_eq_zero.1 hz)).symm

/-- The one-sided approximate trace of a locally Sobolev function on an open set is unique. -/
theorem HasBoundaryTrace.ae_eq {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u s t : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemH1NearBoundary D u)
    (hs : HasBoundaryTrace D u s) (ht : HasBoundaryTrace D u t) :
    s =ᵐ[(μHE[d - 1]).restrict (frontier D)] t := by
  filter_upwards [hs, ht, ae_restrict_mem measurableSet_frontier] with x hsx htx hx
  obtain ⟨R, hR, huR⟩ := hu.exists_integrableOn_ball hx
  have hbound (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      |s x - t x| ≤
        (volume (D ∩ Metric.ball x r)).toReal⁻¹ *
          (∫ y in D ∩ Metric.ball x r, |u y - s x|) +
        (volume (D ∩ Metric.ball x r)).toReal⁻¹ *
          (∫ y in D ∩ Metric.ball x r, |u y - t x|) := by
    have hfin : volume (D ∩ Metric.ball x r) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top |>.ne
    have : IsFiniteMeasure (volume.restrict (D ∩ Metric.ball x r)) :=
      isFiniteMeasure_restrict.2 hfin
    have hui : IntegrableOn u (D ∩ Metric.ball x r) :=
      huR.mono_set (inter_subset_right.trans (Metric.ball_subset_ball hrR.le))
    have hsi : IntegrableOn (fun y => |u y - s x|) (D ∩ Metric.ball x r) :=
      (hui.sub (integrable_const _)).abs
    have hti : IntegrableOn (fun y => |u y - t x|) (D ∩ Metric.ball x r) :=
      (hui.sub (integrable_const _)).abs
    have hint : (∫ _y in D ∩ Metric.ball x r, |s x - t x|) ≤
        ∫ y in D ∩ Metric.ball x r, |u y - s x| + |u y - t x| := by
      apply integral_mono_ae (integrable_const _) (hsi.add hti)
      apply ae_of_all
      intro y
      calc
        |s x - t x| = |(u y - t x) - (u y - s x)| := by
          congr 1
          ring
        _ ≤ |u y - t x| + |u y - s x| := abs_sub _ _
        _ = |u y - s x| + |u y - t x| := add_comm _ _
    have hpos := volume_inter_ball_pos hD (frontier_subset_closure hx) hr
    have hne := ENNReal.toReal_ne_zero.2 ⟨hpos.ne', hfin⟩
    have hmul := mul_le_mul_of_nonneg_left hint
      (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume (D ∩ Metric.ball x r))))
    rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hne, one_mul, integral_add hsi hti, mul_add] at hmul
    exact hmul
  have hle : |s x - t x| ≤ 0 := by
    apply ge_of_tendsto (by simpa only [add_zero] using hsx.add htx)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
      with r hr hrR
    exact hbound r hr hrR
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))

/-- Every pair satisfies the trace predicate when the frontier is empty. -/
theorem hasBoundaryTrace_of_frontier_eq_empty {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : frontier D = ∅)
    (u t : EuclideanSpace ℝ (Fin d) → ℝ) : HasBoundaryTrace D u t := by
  simp only [HasBoundaryTrace, hD, Measure.restrict_empty, ae_zero, eventually_bot]

/-- The joint-trace conclusion holds when the frontier is empty. -/
theorem sobolev_traces_match_of_frontier_eq_empty {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : frontier D = ∅)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ t : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp t 2 ((μHE[d - 1]).restrict (frontier D)) ∧
      HasBoundaryTrace D u t ∧ HasBoundaryTrace (closure D)ᶜ u t ∧
      ∀ c : ℝ, (∀ᵐ x ∂volume.restrict D, u x = c) →
        t =ᵐ[(μHE[d - 1]).restrict (frontier D)] (fun _ => c) := by
  have hext : frontier (closure D)ᶜ = ∅ := by
    rw [frontier_compl]
    exact subset_empty_iff.1 (hD ▸ frontier_closure_subset)
  refine ⟨fun _ => 0, ?_, hasBoundaryTrace_of_frontier_eq_empty hD u _,
    hasBoundaryTrace_of_frontier_eq_empty hext u _, ?_⟩
  · exact MemLp.zero
  · intro c _
    simp only [hD, Measure.restrict_empty, Filter.EventuallyEq, ae_zero, eventually_bot]

end EyringKramer

end
