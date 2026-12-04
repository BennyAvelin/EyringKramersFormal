/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.GraphTraceMean
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Traces in rigid Lipschitz coordinates

Rigid coordinates transport the graph trace characterization to each Lipschitz chart.
At surface-almost every point of the frontier patch, the full-ball mean absolute
deviation from the chart trace tends to zero in the ambient space.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped NNReal

namespace EyringKramer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Rigid coordinates preserve normalized ambient ball means exactly. -/
theorem ballMeanDeviation_comp_affineIsometry (g : F ≃ᵃⁱ[ℝ] E)
    (u : E → ℝ) (c : ℝ) (x : F) (r : ℝ) :
    ballMeanDeviation (u ∘ g) c x r = ballMeanDeviation u c (g x) r := by
  have hpre : g ⁻¹' ball (g x) r = ball x r := g.isometry.preimage_ball x r
  have hm := g.measurePreserving.measure_preimage
    (s := ball (g x) r) measurableSet_ball.nullMeasurableSet
  have hint := g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
    (fun z => |u z - c|) (ball (g x) r)
  rw [hpre] at hint
  unfold ballMeanDeviation
  rw [show (volume : Measure F) (ball x r) = volume (ball (g x) r) by
    simpa only [hpre] using hm]
  exact congrArg (_ * ·) hint

variable {φ : C(E, ℝ)} {K : ℝ≥0}

/-- Whole-space Sobolev trace in a rigid graph chart. -/
@[expose] def wholeSpaceChartTrace (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hφ : LipschitzWith K φ) :
    TauCeti.W1p (volume : Measure F) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (wholeSpaceGraphTrace hφ).comp
    (TauCeti.W1p.compAffineIsometryEquivL e.symm (by simp only [Opens.coe_top, preimage_univ]))

/-- A continuous representative has its classical values as chart trace. -/
theorem wholeSpaceChartTrace_ae_eq_of_continuous
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hφ : LipschitzWith K φ)
    {w : TauCeti.W1p (volume : Measure F) ⊤ 2} {f : F → ℝ}
    (hf : Continuous f) (hw : TauCeti.W1p.value w =ᵐ[volume] f) :
    ∀ᵐ y ∂(volume : Measure E),
      wholeSpaceChartTrace e hφ w y = f (e.symm (WithLp.toLp 2 (φ y, y))) := by
  have hv := TauCeti.W1p.value_compAffineIsometryEquivL_ae
    (U := ⊤) (V := ⊤) e.symm (by simp only [Opens.coe_top, preimage_univ]) w
  simp only [Opens.coe_top, Measure.restrict_univ] at hv
  let v : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm (by simp only [Opens.coe_top, preimage_univ]) w
  let f' : WithLp 2 (ℝ × E) → ℝ := f ∘ e.symm
  have hvf : TauCeti.W1p.value v =ᵐ[volume] f' :=
    hv.trans (e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hw)
  change ∀ᵐ y ∂(volume : Measure E),
    wholeSpaceGraphTrace hφ v y = f' (WithLp.toLp 2 (φ y, y))
  exact wholeSpaceGraphTrace_ae_eq_of_continuous hφ (w := v) (f := f')
    (hf.comp e.symm.continuous) hvf

/-- Full-ball mean characterization at almost every parameter of a rigid graph chart. -/
theorem wholeSpaceChartTrace_ae_tendsto_ball_mean
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hφ : LipschitzWith K φ)
    (w : TauCeti.W1p (volume : Measure F) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E), Tendsto
      (ballMeanDeviation (TauCeti.W1p.value w) (wholeSpaceChartTrace e hφ w y)
        (e.symm (WithLp.toLp 2 (φ y, y)))) (𝓝[>] 0) (𝓝 0) := by
  let v := TauCeti.W1p.compAffineIsometryEquivL (p := 2)
    (U := ⊤) (V := ⊤) e.symm (by simp only [Opens.coe_top, preimage_univ]) w
  have hv : TauCeti.W1p.value v =ᵐ[volume] fun z => TauCeti.W1p.value w (e.symm z) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.value_compAffineIsometryEquivL_ae
        (U := ⊤) (V := ⊤) e.symm (by simp only [Opens.coe_top, preimage_univ]) w
  filter_upwards [wholeSpaceGraphTrace_ae_tendsto_ball_mean hφ v] with y hy
  apply hy.congr
  intro r
  exact (ballMeanDeviation_congr hv _ _ r).trans
    (ballMeanDeviation_comp_affineIsometry e.symm _ _ _ r)

/-- The chart limit holds surface-almost everywhere on its frontier patch. -/
theorem wholeSpaceChartTrace_ae_tendsto_ball_mean_on_frontier
    {D : Set F} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {ψ : E → ℝ} {a b : ℝ}
    (h : D.IsLipschitzChartWith K e ψ a b)
    (w : TauCeti.W1p (volume : Measure F) ⊤ 2) :
    ∀ᵐ x ∂(μHE[Module.finrank ℝ E] : Measure F).restrict
        (frontier D ∩ e ⁻¹' TauCeti.normalCylinder a b),
      Tendsto (ballMeanDeviation (TauCeti.W1p.value w)
        (wholeSpaceChartTrace e (φ := ⟨ψ, h.lipschitzWith.continuous⟩)
          h.lipschitzWith w (e x).snd) x) (𝓝[>] 0) (𝓝 0) := by
  have hpar := wholeSpaceChartTrace_ae_tendsto_ball_mean e
    (φ := ⟨ψ, h.lipschitzWith.continuous⟩) h.lipschitzWith w
  have hs := h.ae_restrict_frontier_inter_iff.2 (ae_restrict_of_ae hpar)
  filter_upwards [hs, ae_restrict_mem
    (TauCeti.measurableSet_frontier_inter_preimage_normalCylinder D e a b)] with x hx hxmem
  have heq : e.symm (WithLp.toLp 2 (ψ (e x).snd, (e x).snd)) = x := by
    rw [← h.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hxmem.1 hxmem.2]
    exact e.symm_apply_apply x
  simpa only [ContinuousMap.coe_mk, heq] using hx

end EyringKramer

end
