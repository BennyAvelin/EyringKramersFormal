/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.BallMeanTransport
public import TauCeti.Analysis.Sobolev.Trace.Continuous

/-!
# Mean characterization on a Lipschitz graph

Whole-space Sobolev functions can be flattened on both sides at once. The flat trace
then gives full-ball mean limits at almost every tangential parameter of the graph.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped NNReal

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : C(E, ℝ)} {K : ℝ≥0}

/-- Pull back a whole-space Sobolev class by inverse graph flattening. -/
@[expose] def wholeSpaceGraphPullback (hφ : LipschitzWith K φ) :
    TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 →L[ℝ]
      TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
  TauCeti.W1p.compMeasurePreservingL (M := 1 + K)
    (TauCeti.measurePreserving_graphFlattening_symm φ φ.continuous)
    (by simp)
    (TauCeti.lipschitzWith_graphFlattening_symm hφ).locallyLipschitz.locallyLipschitzOn
    fun _ _ => by
      simpa using norm_fderiv_le_of_lipschitz ℝ
        (TauCeti.lipschitzWith_graphFlattening_symm hφ)

/-- For a Lipschitz graph, the value of `wholeSpaceGraphPullback` equals the whole-space
Sobolev value composed with inverse graph flattening, volume-almost everywhere. -/
theorem wholeSpaceGraphPullback_value_ae_eq (hφ : LipschitzWith K φ)
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    TauCeti.W1p.value (wholeSpaceGraphPullback hφ w) =ᵐ[volume]
      fun z => TauCeti.W1p.value w ((TauCeti.graphFlattening φ φ.continuous).symm z) := by
  have h := TauCeti.W1p.value_compMeasurePreservingL_ae
    (U := ⊤) (V := ⊤) (M := 1 + K)
    (TauCeti.measurePreserving_graphFlattening_symm φ φ.continuous)
    (by simp)
    (TauCeti.lipschitzWith_graphFlattening_symm hφ).locallyLipschitz.locallyLipschitzOn
    (fun _ _ => by
      simpa using norm_fderiv_le_of_lipschitz ℝ
        (TauCeti.lipschitzWith_graphFlattening_symm hφ)) w
  simpa only [Opens.coe_top, Measure.restrict_univ, wholeSpaceGraphPullback] using h

/-- The whole-space trace on a Lipschitz graph, parameterized by its tangential variable. -/
@[expose] def wholeSpaceGraphTrace (hφ : LipschitzWith K φ) :
    TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure E) :=
  (TauCeti.W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0).comp
    (wholeSpaceGraphPullback hφ)

/-- A continuous representative has its classical values as graph trace. -/
theorem wholeSpaceGraphTrace_ae_eq_of_continuous (hφ : LipschitzWith K φ)
    {w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : Continuous f)
    (hw : TauCeti.W1p.value w =ᵐ[volume] f) :
    ∀ᵐ y ∂(volume : Measure E),
      wholeSpaceGraphTrace hφ w y = f (WithLp.toLp 2 (φ y, y)) := by
  have hv := (wholeSpaceGraphPullback_value_ae_eq hφ w).trans
    ((TauCeti.measurePreserving_graphFlattening_symm φ φ.continuous).quasiMeasurePreserving
      |>.ae_eq_comp hw)
  have h := TauCeti.W1p.hyperplaneTrace_apply_ae_of_continuous
    (p := 2) ENNReal.ofNat_ne_top 0
    (hf.comp (TauCeti.graphFlattening φ φ.continuous).symm.continuous) hv
  simpa only [wholeSpaceGraphTrace, ContinuousLinearMap.comp_apply,
    Function.comp_apply, TauCeti.graphFlattening_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, zero_add] using h

/-- At almost every parameter of a Lipschitz graph, the graph trace is the limit of
full ambient ball mean absolute deviations of any whole-space `H¹` representative. -/
theorem wholeSpaceGraphTrace_ae_tendsto_ball_mean (hφ : LipschitzWith K φ)
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E), Tendsto
      (ballMeanDeviation (TauCeti.W1p.value w) (wholeSpaceGraphTrace hφ w y)
        (WithLp.toLp 2 (φ y, y))) (𝓝[>] 0) (𝓝 0) := by
  let e := TauCeti.graphFlattening φ φ.continuous
  let v := wholeSpaceGraphPullback hφ w
  let U : WithLp 2 (ℝ × E) → ℝ := TauCeti.W1p.value v
  have hv : U ∘ e =ᵐ[volume] TauCeti.W1p.value w := by
    have he := TauCeti.measurePreserving_graphFlattening φ φ.continuous
    have h := he.quasiMeasurePreserving.ae_eq_comp (wholeSpaceGraphPullback_value_ae_eq hφ w)
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply, e, U, v] using h
  filter_upwards [hyperplaneTrace_ae_tendsto_ball_mean v] with y hy
  have hcenter : e (WithLp.toLp 2 (φ y, y)) = WithLp.toLp 2 ((0 : ℝ), y) := by
    simp [e]
  have hflat : Tendsto
      (ballMeanDeviation U (wholeSpaceGraphTrace hφ w y)
        (e (WithLp.toLp 2 (φ y, y)))) (𝓝[>] 0) (𝓝 0) := by
    rw [hcenter]
    exact hy
  have h := tendsto_ballMeanDeviation_comp e
    (TauCeti.measurePreserving_graphFlattening φ φ.continuous)
    (show (0 : ℝ≥0) < 1 + K by positivity)
    (TauCeti.lipschitzWith_graphFlattening hφ)
    ((TauCeti.W1p.memLp_value v).locallyIntegrable (by norm_num)) hflat
  exact h.congr fun r => ballMeanDeviation_congr hv _ _ r

end EyringKramer

end
