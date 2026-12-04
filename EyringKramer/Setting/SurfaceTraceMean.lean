/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.ChartTraceMean
import TauCeti.Analysis.Sobolev.W1p.Density
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-!
# Identifying surface traces by ambient ball means

Bounded surface trace operators with classical values on test functions agree
locally with whole-space graph traces. Strong approximation and almost-everywhere
subsequences identify the two representatives on each frontier patch.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped NNReal Distributions

namespace EyringKramer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A bounded surface operator with classical test-function values agrees with the
whole-space chart trace on every Lipschitz frontier patch. -/
theorem surfaceTrace_ae_eq_chartTrace
    {D : Set F} {K : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {ψ : E → ℝ} {a b : ℝ} (h : D.IsLipschitzChartWith K e ψ a b)
    {n : ℕ} (hn : n = Module.finrank ℝ E)
    (T : TauCeti.W1p (volume : Measure F) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((μHE[n] : Measure F).restrict (frontier D)))
    (hT : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      T (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
        =ᵐ[(μHE[n] : Measure F).restrict (frontier D)] φ)
    (w : TauCeti.W1p (volume : Measure F) ⊤ 2) :
    ∀ᵐ x ∂(μHE[n] : Measure F).restrict
        (frontier D ∩ e ⁻¹' TauCeti.normalCylinder a b),
      T w x = wholeSpaceChartTrace e (φ := ⟨ψ, h.lipschitzWith.continuous⟩)
        h.lipschitzWith w (e x).snd := by
  let S := wholeSpaceChartTrace e (φ := ⟨ψ, h.lipschitzWith.continuous⟩)
    h.lipschitzWith
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
      (E := F) ENNReal.ofNat_ne_top w)
  choose φ hφ using hv
  let W : ℕ → TauCeti.W1p (volume : Measure F) ⊤ 2 :=
    fun k => TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)
  have hlim : Tendsto W atTop (𝓝 w) := by simpa only [W, hφ] using hvlim
  have hTlim := (T.continuous.tendsto w).comp hlim
  obtain ⟨ns, hns, haeT⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hTlim).exists_seq_tendsto_ae
  have hSlim := (S.continuous.tendsto w).comp (hlim.comp hns.tendsto_atTop)
  obtain ⟨ms, hms, haeS⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hSlim).exists_seq_tendsto_ae
  have hTall : ∀ᵐ x ∂(μHE[n] : Measure F).restrict (frontier D), ∀ k : ℕ,
      T (W (ns (ms k))) x = φ (ns (ms k)) x :=
    ae_all_iff.2 fun k => hT (φ (ns (ms k)))
  have hSall : ∀ᵐ y ∂(volume : Measure E), ∀ k : ℕ,
      S (W (ns (ms k))) y = φ (ns (ms k))
        (e.symm (WithLp.toLp 2 (ψ y, y))) :=
    ae_all_iff.2 fun k => wholeSpaceChartTrace_ae_eq_of_continuous e h.lipschitzWith
      (φ (ns (ms k))).continuous
      (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (φ (ns (ms k))))
  have hpar : ∀ᵐ y ∂(volume : Measure E),
      Tendsto (fun k => φ (ns (ms k)) (e.symm (WithLp.toLp 2 (ψ y, y))))
        atTop (𝓝 (S w y)) := by
    filter_upwards [haeS, hSall] with y hy hyall
    exact hy.congr fun k => hyall k
  have hs := h.ae_restrict_frontier_inter_iff.2 (ae_restrict_of_ae hpar)
  rw [← hn] at hs
  have hle : (μHE[n] : Measure F).restrict
      (frontier D ∩ e ⁻¹' TauCeti.normalCylinder a b) ≤
      (μHE[n] : Measure F).restrict (frontier D) :=
    Measure.restrict_mono inter_subset_left le_rfl
  filter_upwards [hs, haeT.filter_mono (ae_mono hle), hTall.filter_mono (ae_mono hle),
    ae_restrict_mem (TauCeti.measurableSet_frontier_inter_preimage_normalCylinder D e a b)]
    with x hx hxT hxall hxmem
  have heq : e.symm (WithLp.toLp 2 (ψ (e x).snd, (e x).snd)) = x := by
    rw [← h.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hxmem.1 hxmem.2]
    exact e.symm_apply_apply x
  simp only [heq] at hx
  have hTx : Tendsto (fun k => φ (ns (ms k)) x) atTop (𝓝 (T w x)) :=
    (hxT.comp hms.tendsto_atTop).congr fun k => hxall k
  exact tendsto_nhds_unique hTx hx

/-- The mean characterization holds surface-almost everywhere on one chart patch. -/
theorem surfaceTrace_ae_tendsto_ball_mean_on_chart
    {D : Set F} {K : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {ψ : E → ℝ} {a b : ℝ} (h : D.IsLipschitzChartWith K e ψ a b)
    {n : ℕ} (hn : n = Module.finrank ℝ E)
    (T : TauCeti.W1p (volume : Measure F) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((μHE[n] : Measure F).restrict (frontier D)))
    (hT : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      T (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
        =ᵐ[(μHE[n] : Measure F).restrict (frontier D)] φ)
    (w : TauCeti.W1p (volume : Measure F) ⊤ 2) :
    ∀ᵐ x ∂(μHE[n] : Measure F).restrict
        (frontier D ∩ e ⁻¹' TauCeti.normalCylinder a b),
      Tendsto (ballMeanDeviation (TauCeti.W1p.value w) (T w x) x)
        (𝓝[>] 0) (𝓝 0) := by
  have hmean := wholeSpaceChartTrace_ae_tendsto_ball_mean_on_frontier h w
  rw [← hn] at hmean
  filter_upwards [surfaceTrace_ae_eq_chartTrace h hn T hT w, hmean] with x hx hxm
  simpa only [hx] using hxm

/-- On a compact Lipschitz frontier, every bounded surface trace operator with the
classical values on test functions has the full-ball mean characterization. -/
theorem surfaceTrace_ae_tendsto_ball_mean
    {D : Set F} (hD : D.IsLipschitzDomain E) (hc : IsCompact (frontier D))
    {n : ℕ} (hn : n = Module.finrank ℝ E)
    (T : TauCeti.W1p (volume : Measure F) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((μHE[n] : Measure F).restrict (frontier D)))
    (hT : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      T (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
        =ᵐ[(μHE[n] : Measure F).restrict (frontier D)] φ)
    (w : TauCeti.W1p (volume : Measure F) ⊤ 2) :
    ∀ᵐ x ∂(μHE[n] : Measure F).restrict (frontier D),
      Tendsto (ballMeanDeviation (TauCeti.W1p.value w) (T w x) x)
        (𝓝[>] 0) (𝓝 0) := by
  classical
  have hexist (x : F) (hx : x ∈ frontier D) :
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (K : ℝ≥0) (a b : ℝ),
        e x = 0 ∧ D.IsLipschitzChartWith K e ψ a b := by
    obtain ⟨K, hK⟩ :=
      Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hD x hx
    obtain ⟨e, ψ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff D K x).mp hK
    exact ⟨e, ψ, K, a, b, hex, hchart⟩
  choose e ψ K a b hex hchart using fun x : frontier D => hexist x x.property
  let U : frontier D → Set F := fun i => e i ⁻¹' TauCeti.normalCylinder (a i) (b i)
  have hU (i : frontier D) : IsOpen (U i) :=
    (TauCeti.isOpen_normalCylinder _ _).preimage (e i).continuous
  have hcover : ∀ x ∈ frontier D, ∃ i : frontier D, x ∈ U i := by
    intro x hx
    refine ⟨⟨x, hx⟩, ?_⟩
    change e ⟨x, hx⟩ x ∈ TauCeti.normalCylinder (a ⟨x, hx⟩) (b ⟨x, hx⟩)
    rw [hex]
    exact TauCeti.zero_mem_normalCylinder (hchart ⟨x, hx⟩).toIsLipschitzChart.height_pos
      (hchart ⟨x, hx⟩).toIsLipschitzChart.radius_pos
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.2 (hcover x hx))
  have hpatch : ∀ i : frontier D,
      ∀ᵐ x ∂(μHE[n] : Measure F).restrict (frontier D), x ∈ U i →
        Tendsto (ballMeanDeviation (TauCeti.W1p.value w) (T w x) x)
          (𝓝[>] 0) (𝓝 0) := by
    intro i
    have h := surfaceTrace_ae_tendsto_ball_mean_on_chart (hchart i) hn T hT w
    change ∀ᵐ x ∂(μHE[n] : Measure F).restrict (frontier D ∩ U i), _ at h
    rw [inter_comm (frontier D) (U i),
      ← Measure.restrict_restrict (hU i).measurableSet] at h
    exact (ae_restrict_iff' (hU i).measurableSet).1 h
  have hall := (eventually_all_finset s).2 fun i _ => hpatch i
  filter_upwards [hall, ae_restrict_mem measurableSet_frontier] with x hx hxD
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hxD)
  exact hx i hi hxi

end EyringKramer

end
