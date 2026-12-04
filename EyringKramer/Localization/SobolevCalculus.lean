/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Measure

/-! # Sobolev composition and truncation

Smooth primitives of cutoffs around compact null sets show that a weak derivative vanishes
on their preimages. Inner regularity extends this to all scalar null sets, so mollification
proves the Lipschitz chain rule with the ordinary total derivative. For a function that is C¹
only on an interval, the essential range on a small ball is convex; a Lipschitz extension
from this range gives the local chain rule. These local statements glue on the open domain.
The unit truncation is the difference of the positive part and the positive part above one.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
open scoped Convolution

namespace EyringKramer.Localization

private theorem hasWeakFDerivOn_contDiff_lipschitz_comp {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn volume W u Du) {G : ℝ → ℝ} {L : ℝ≥0}
    (hG : ContDiff ℝ 1 G) (hL : LipschitzWith L G) :
    TauCeti.HasWeakFDerivOn volume W (fun x => G (u x))
      (fun x => deriv G (u x) • Du x) := by
  have h := hu.contDiff_comp_of_lipschitzWith hG hL
  convert h using 1
  ext x v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, fderiv_eq_deriv_mul, smul_eq_mul]

private theorem exists_primitive_seq_of_compact_null {C : Set ℝ} (hC : IsCompact C)
    (hC0 : volume C = 0) :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 1 (F n)) ∧ (∀ n, LipschitzWith 1 (F n)) ∧
      (∀ n, F n 0 = 0) ∧ (∀ t, Tendsto (fun n => F n t) atTop (𝓝 0)) ∧
      ∀ t, Tendsto (fun n => deriv (F n) t) atTop (𝓝 (C.indicator 1 t)) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by positivity
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ψ hψ hψ01 hψ1 hψc hψs using fun n =>
    hC.exists_contDiff_cutoff Metric.isOpen_thickening
      (Metric.self_subset_thickening (hr n) C)
  have hψlim (t : ℝ) :
      Tendsto (fun n => ψ n t) atTop (𝓝 (C.indicator 1 t)) := by
    by_cases ht : t ∈ C
    · have h1 (n : ℕ) : ψ n t = 1 := interior_subset (hψ1 n ht)
      simpa only [h1, indicator_of_mem ht, Pi.one_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · rw [indicator_of_notMem ht]
      apply tendsto_const_nhds.congr'
      filter_upwards [hrt.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos
        (by rwa [hC.isClosed.closure_eq]))] with n hn
      exact (image_eq_zero_of_notMem_tsupport (fun h => hn (hψs n h))).symm
  let F : ℕ → ℝ → ℝ := fun n t => ∫ s in 0..t, ψ n s
  have hFd (n : ℕ) (t : ℝ) : HasDerivAt (F n) (ψ n t) t :=
    ((hψ n).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFderiv (n : ℕ) : deriv (F n) = ψ n := funext fun t => (hFd n t).deriv
  have hF1 (n : ℕ) : ContDiff ℝ 1 (F n) := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t => (hFd n t).differentiableAt, by rw [hFderiv]; exact (hψ n).continuous⟩
  have hFL (n : ℕ) : LipschitzWith 1 (F n) :=
    lipschitzWith_of_nnNorm_deriv_le (hF1 n |>.differentiable one_ne_zero) fun t => by
      rw [hFderiv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
        Real.norm_of_nonneg (hψ01 n (mem_range_self t)).1]
      exact (hψ01 n (mem_range_self t)).2
  refine ⟨F, hF1, hFL, fun n => by simp only [F, intervalIntegral.integral_same], ?_, ?_⟩
  · intro t
    have hlim : ∀ᵐ s ∂volume,
        s ∈ uIoc 0 t → Tendsto (fun n => ψ n s) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hC0] with s hs _
      simpa only [indicator_of_notMem hs] using hψlim s
    simpa only [F, intervalIntegral.integral_zero] using
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := ψ) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (.of_forall fun n => (hψ n).continuous.aestronglyMeasurable)
        (.of_forall fun n => .of_forall fun s _ => by
          rw [Real.norm_of_nonneg (hψ01 n (mem_range_self s)).1]
          exact (hψ01 n (mem_range_self s)).2)
        intervalIntegrable_const hlim
  · intro t
    simpa only [hFderiv] using hψlim t

private theorem weakDeriv_zero_on_compact_null_preimage {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn volume W u Du)
    {C : Set ℝ} (hC : IsCompact C) (hC0 : volume C = 0) :
    ∀ᵐ x ∂volume.restrict (W : Set _), u x ∈ C → Du x = 0 := by
  obtain ⟨F, hF1, hFL, hF0, hFt, hFdt⟩ := exists_primitive_seq_of_compact_null hC hC0
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x => C.indicator 1 (u x)
  have hc (x : EuclideanSpace ℝ (Fin d)) : ‖c x‖ ≤ 1 := by
    by_cases hx : u x ∈ C
    · simp only [c, indicator_of_mem hx, Pi.one_apply, norm_one, le_refl]
    · simp only [c, indicator_of_notMem hx, norm_zero, zero_le_one]
  have hzero : TauCeti.HasWeakFDerivOn volume W (fun _ => (0 : ℝ))
      (fun x => c x • Du x) := by
    apply TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure.mpr
    intro V hVc hVW
    have hui : IntegrableOn u V :=
      (hu.locallyIntegrableOn.integrableOn_compact_subset hVW hVc).mono_set subset_closure
    have hDi : IntegrableOn Du V :=
      (hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hVW hVc).mono_set subset_closure
    have hcoef (n : ℕ) : AEStronglyMeasurable (fun x => deriv (F n) (u x))
        (volume.restrict (V : Set _)) :=
      ((contDiff_one_iff_deriv.mp (hF1 n)).2).comp_aestronglyMeasurable hui.aestronglyMeasurable
    have hct : ∀ᵐ x ∂volume.restrict (V : Set _),
        Tendsto (fun n => deriv (F n) (u x)) atTop (𝓝 (c x)) :=
      .of_forall fun x => hFdt (u x)
    have hcm : AEStronglyMeasurable c (volume.restrict (V : Set _)) :=
      aestronglyMeasurable_of_tendsto_ae atTop hcoef hct
    have hci : IntegrableOn (fun x => c x • Du x) V :=
      Integrable.mono' hDi.norm (hcm.smul hDi.aestronglyMeasurable) <|
        .of_forall fun x => by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)).trans_eq (one_mul _)
    apply TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
      (μ := volume) (Ω := V) (w := fun _ => (0 : ℝ)) (W := fun x => c x • Du x)
      (TauCeti.hasWeakFDerivOn_zero.locallyIntegrableOn)
      (fun v => IntegrableOn.locallyIntegrableOn
        ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hci))
      (fun n => (hasWeakFDerivOn_contDiff_lipschitz_comp hu (hF1 n) (hFL n)).mono
        (subset_closure.trans hVW))
    · have hbound (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖F n (u x)‖ₑ ≤ ‖u x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        simpa only [hF0 n, sub_zero, NNReal.coe_one, one_mul] using
          (hFL n).norm_sub_le (u x) 0
      simpa only [Pi.zero_apply, sub_zero, lintegral_zero] using
        tendsto_lintegral_of_dominated_convergence' (fun x => ‖u x‖ₑ)
          (f := fun _ => (0 : ℝ≥0∞))
          (fun n => ((hF1 n).continuous.comp_aestronglyMeasurable
            hui.aestronglyMeasurable).eNorm)
          (fun n => .of_forall (hbound n)) hui.hasFiniteIntegral.ne
          (.of_forall fun x => by simpa only [eNorm_zero] using (hFt (u x)).eNorm)
    · exact TauCeti.tendsto_lintegral_enorm_smul_sub hcoef hDi.aestronglyMeasurable
        (M := 1) (fun n => .of_forall fun x => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
          exact norm_deriv_le_of_lipschitz (hFL n)) hct hDi.hasFiniteIntegral.ne
        (by simp only [sub_self, eNorm_zero, lintegral_zero]; exact tendsto_const_nhds)
  filter_upwards [hzero.ae_eq TauCeti.hasWeakFDerivOn_zero] with x hx hxc
  simpa only [c, indicator_of_mem hxc, Pi.one_apply, one_smul, Pi.zero_apply] using hx

private theorem weakDeriv_zero_on_null_preimage {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn volume W u Du)
    (hW : volume (W : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    {N : Set ℝ} (hN : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ x ∂volume.restrict (W : Set _), u x ∈ N → Du x = 0 := by
  have instFiniteSourceVolume :
    IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hW
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  let ν := Measure.map u μ
  have hum : AEMeasurable u μ := hu.locallyIntegrableOn.aestronglyMeasurable.aemeasurable
  have hbad : μ {x | u x ∈ N ∧ Du x ≠ 0} = 0 := by
    apply le_antisymm ?_ bot_le
    apply le_of_forall_gt
    intro ε hε
    obtain ⟨K, hKN, hK, hKε⟩ :=
      hN.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν N) hε.ne'
    have hK0 : volume K = 0 := measure_mono_null hKN hN0
    have hzero := weakDeriv_zero_on_compact_null_preimage hu hK hK0
    calc
      μ {x | u x ∈ N ∧ Du x ≠ 0} ≤ μ (u ⁻¹' (N \ K)) := by
        apply measure_mono_ae
        filter_upwards [hzero] with x hx
        exact fun h => ⟨h.1, fun hKx => h.2 (hx hKx)⟩
      _ = ν (N \ K) := (Measure.map_apply_of_aemeasurable hum (hN.diff hK.measurableSet)).symm
      _ < ε := hKε
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with x hx hNx
  exact not_ne_iff.mp (fun hDx => hx ⟨hNx, hDx⟩)

private theorem exists_smooth_lipschitz_seq {G : ℝ → ℝ} {L : ℝ≥0}
    (hG : LipschitzWith L G) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 1 (F n)) ∧ (∀ n, LipschitzWith L (F n)) ∧
      TendstoUniformly F G atTop ∧
      ∀ᵐ t ∂volume, Tendsto (fun n => deriv (F n) t) atTop (𝓝 (deriv G t)) := by
  let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  have hr : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  let F : ℕ → ℝ → ℝ := fun n =>
    (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
  refine ⟨F, fun n => (ρ n).contDiff_normed_convolution hG.continuous.locallyIntegrable,
    fun n => hG.normed_convolution (ρ n),
    ContDiffBump.tendstoUniformly_normed_convolution hr hG.uniformContinuous, ?_⟩
  have h := hG.ae_tendsto_fderiv_normed_convolution_apply (μ := volume) hr
    (.of_forall fun n => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_one n).le) 1
  simpa only [F, fderiv_apply_one_eq_deriv, TauCeti.lineDeriv_one] using h

private theorem hasWeakFDerivOn_lipschitz_comp {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn volume W u Du) {G : ℝ → ℝ} {L : ℝ≥0}
    (hG : LipschitzWith L G) :
    TauCeti.HasWeakFDerivOn volume W (fun x => G (u x))
      (fun x => deriv G (u x) • Du x) := by
  obtain ⟨F, hF1, hFL, hFt, hFdt⟩ := exists_smooth_lipschitz_seq hG
  let N := toMeasurable volume {t | ¬Tendsto (fun n => deriv (F n) t) atTop (𝓝 (deriv G t))}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]
    exact measure_eq_zero_iff_ae_notMem.mpr (hFdt.mono fun t ht => not_not.mpr ht)
  apply TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure.mpr
  intro V hVc hVW
  have hV : volume (V : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have instFiniteTargetVolume :
    IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hV
  have hui : IntegrableOn u V :=
    (hu.locallyIntegrableOn.integrableOn_compact_subset hVW hVc).mono_set subset_closure
  have hDi : IntegrableOn Du V :=
    (hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hVW hVc).mono_set subset_closure
  have hcoef : AEStronglyMeasurable (fun x => deriv G (u x)) (volume.restrict (V : Set _)) :=
    ((measurable_deriv G).comp_aemeasurable
      hui.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hDGi : IntegrableOn (fun x => deriv G (u x) • Du x) V :=
    Integrable.mono' (hDi.norm.const_mul L) (hcoef.smul hDi.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hG) (norm_nonneg _))
  have hFcoef (n : ℕ) : AEStronglyMeasurable (fun x => deriv (F n) (u x))
      (volume.restrict (V : Set _)) :=
    ((contDiff_one_iff_deriv.mp (hF1 n)).2).comp_aestronglyMeasurable hui.aestronglyMeasurable
  have hzero := weakDeriv_zero_on_null_preimage
    (hu.mono (subset_closure.trans hVW)) hV hN hN0
  have hlim : ∀ᵐ x ∂volume.restrict (V : Set _),
      Tendsto (fun n => deriv (F n) (u x) • Du x) atTop (𝓝 (deriv G (u x) • Du x)) := by
    filter_upwards [hzero] with x hx
    by_cases hNx : u x ∈ N
    · simp only [hx hNx, smul_zero]
      exact tendsto_const_nhds
    · have hnot : ¬¬Tendsto (fun n => deriv (F n) (u x)) atTop (𝓝 (deriv G (u x))) :=
        fun h => hNx (subset_toMeasurable volume _ h)
      exact (not_not.mp hnot).smul_const (Du x)
  refine TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (μ := volume) (Ω := V)
    (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp
      (hG.comp_memLp_of_isFiniteMeasure (memLp_one_iff_integrable.mpr hui))))
    (fun v => IntegrableOn.locallyIntegrableOn
      ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hDGi))
    (fun n => (hasWeakFDerivOn_contDiff_lipschitz_comp hu (hF1 n) (hFL n)).mono
      (subset_closure.trans hVW)) ?_ ?_
  · exact ((hFt.comp u).tendstoUniformlyOn).tendsto_setLIntegral_enorm_sub hV
  · have hb (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
        ‖deriv (F n) (u x) • Du x - deriv G (u x) • Du x‖ₑ ≤
          ENNReal.ofReal ((L : ℝ) + L) * ‖Du x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖deriv (F n) (u x) • Du x - deriv G (u x) • Du x‖ ≤
            ‖deriv (F n) (u x) • Du x‖ + ‖deriv G (u x) • Du x‖ := norm_sub_le _ _
        _ ≤ L * ‖Du x‖ + L * ‖Du x‖ := by
          simp only [norm_smul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz (hFL n)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hG) (norm_nonneg _))
        _ = _ := (add_mul _ _ _).symm
    simpa only [Pi.sub_apply, Pi.smul_apply', lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence'
        (fun x => ENNReal.ofReal ((L : ℝ) + L) * ‖Du x‖ₑ) (f := fun _ => (0 : ℝ≥0∞))
        (fun n => ((hFcoef n |>.smul hDi.aestronglyMeasurable).sub
          (hcoef.smul hDi.aestronglyMeasurable)).eNorm)
        (fun n => .of_forall (hb n))
        (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDi.hasFiniteIntegral.ne)
        (hlim.mono fun x hx => by
          simpa only [Pi.sub_apply, Pi.smul_apply', sub_self, eNorm_zero] using
            (hx.sub_const (deriv G (u x) • Du x)).eNorm)

private theorem memLp_lipschitz_comp_and_gradient {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hu : MemLp u 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict K))
    {G : ℝ → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G) :
    MemLp (fun x => G (u x)) 2 (volume.restrict K) ∧
      MemLp (fun x => deriv G (u x) • g x) 2 (volume.restrict K) := by
  have instFiniteCompactVolume : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  refine ⟨hG.comp_memLp_of_isFiniteMeasure hu, ?_⟩
  apply MemLp.of_le (hg.const_smul (L : ℝ))
  · exact ((measurable_deriv G).comp_aemeasurable hu.aestronglyMeasurable.aemeasurable
      |>.aestronglyMeasurable).smul hg.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hG) (norm_nonneg _)

private theorem memH1LocOn_lipschitz_comp {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : Poisson.MemH1LocOn W u g) {G : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L G) :
    Poisson.MemH1LocOn W (fun x => G (u x)) (fun x => deriv G (u x) • g x) := by
  refine ⟨?_, fun K hK hKW =>
    memLp_lipschitz_comp_and_gradient hK (hu.2 K hK hKW).1 (hu.2 K hK hKW).2 hL⟩
  have h := hasWeakFDerivOn_lipschitz_comp hu.1 hL
  convert h using 1
  ext x y
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_left,
    starRingEnd_apply, star_trivial]

private theorem exists_convex_essential_range {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn volume V u Du)
    (hVc : IsPreconnected (V : Set (EuclideanSpace ℝ (Fin d))))
    {I : Set ℝ} (hI : IsOpen I) (hIconv : Convex ℝ I)
    (huI : MapsTo u (V : Set (EuclideanSpace ℝ (Fin d))) I)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G I) {L : ℝ≥0}
    (hL : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin d))), ‖deriv G (u x)‖ ≤ L) :
    ∃ S : Set ℝ, Convex ℝ S ∧ S ⊆ I ∧
      (∀ᵐ x ∂volume.restrict (V : Set _), u x ∈ S) ∧
      ∀ t ∈ S, ‖deriv G t‖ ≤ L := by
  have haL : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun t => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.deriv_arctan,
        Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith only [sq_nonneg t])
  let a := fun x => Real.arctan (u x)
  let ν := Measure.map a (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))
  have ham : AEMeasurable a (volume.restrict (V : Set _)) :=
    Real.continuous_arctan.measurable.comp_aemeasurable
      hu.locallyIntegrableOn.aestronglyMeasurable.aemeasurable
  have haw := hu.contDiff_comp_of_lipschitzWith Real.contDiff_arctan haL
  have hT : IsPreconnected ν.support :=
    haw.isPreconnected_support_map hVc
      (K := Icc (-(Real.pi / 2)) (Real.pi / 2)) isCompact_Icc
      (.of_forall fun x => ⟨(Real.neg_pi_div_two_lt_arctan (u x)).le,
        (Real.arctan_lt_pi_div_two (u x)).le⟩)
  have hTcl : ν.support ⊆ closure (a '' (V : Set (EuclideanSpace ℝ (Fin d)))) :=
    Measure.support_subset_of_isClosed isClosed_closure
      ((ae_map_iff ham isClosed_closure.measurableSet).mpr <|
        (ae_restrict_mem V.isOpen.measurableSet).mono fun x hx =>
          subset_closure ⟨x, hx, rfl⟩)
  let S := (Real.arctan ⁻¹' ν.support) ∩ I
  have hSconv : Convex ℝ S :=
    ((hT.ordConnected.preimage_mono Real.arctan_strictMono.monotone).inter
      hIconv.ordConnected).convex
  refine ⟨S, hSconv, inter_subset_right, ?_, ?_⟩
  · filter_upwards [ae_of_ae_map ham Measure.support_mem_ae,
      ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    exact ⟨hx, huI hxV⟩
  · intro t ht
    obtain ⟨z, hz, hzt⟩ := mem_closure_iff_seq_limit.mp (hTcl ht.1)
    choose x hxV hxeq using hz
    have hzt' : Tendsto (fun n => Real.arctan (u (x n))) atTop (𝓝 (Real.arctan t)) := by
      exact hzt.congr' (.of_forall fun n => (hxeq n).symm)
    have hxt : Tendsto (fun n => u (x n)) atTop (𝓝 t) := by
      simpa only [Function.comp_def, Real.tan_arctan] using
        ((Real.continuousAt_tan.mpr (Real.cos_arctan_pos t).ne').tendsto.comp hzt')
    have hderiv : Tendsto (fun n => deriv G (u (x n))) atTop (𝓝 (deriv G t)) :=
      ((hG.continuousOn_deriv_of_isOpen hI le_rfl).continuousWithinAt ht.2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hxt, .of_forall fun n => huI (hxV n)⟩)
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp hderiv) fun n => hL (x n) (hxV n)

private theorem exists_lipschitz_comp_ae_eq {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn volume V u Du)
    (hVc : IsPreconnected (V : Set (EuclideanSpace ℝ (Fin d))))
    (hVfin : volume (V : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    {I : Set ℝ} (hI : IsOpen I) (hIconv : Convex ℝ I)
    (huI : MapsTo u (V : Set (EuclideanSpace ℝ (Fin d))) I)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G I) {L : ℝ≥0}
    (hL : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin d))), ‖deriv G (u x)‖ ≤ L) :
    ∃ F : ℝ → ℝ, LipschitzWith L F ∧
      (fun x => G (u x)) =ᵐ[volume.restrict (V : Set _)] (fun x => F (u x)) ∧
      (fun x => deriv G (u x) • Du x) =ᵐ[volume.restrict (V : Set _)]
        (fun x => deriv F (u x) • Du x) := by
  obtain ⟨S, hSconv, hSI, huS, hSbound⟩ := exists_convex_essential_range hu hVc hI hIconv huI hG hL
  have hGS : LipschitzOnWith L G S := hSconv.lipschitzOnWith_of_nnNorm_deriv_le
    (fun t ht => (hG.differentiableOn one_ne_zero t (hSI ht)).differentiableAt
      (hI.mem_nhds (hSI ht)))
    (fun t ht => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hSbound t ht)
  obtain ⟨F, hF, hGF⟩ := hGS.extend_real
  refine ⟨F, hF, huS.mono fun x hx => hGF hx, ?_⟩
  have hzero := weakDeriv_zero_on_null_preimage hu hVfin isClosed_frontier.measurableSet
    (hSconv.addHaar_frontier volume)
  filter_upwards [huS, hzero] with x hxS hxzero
  by_cases hxfr : u x ∈ frontier S
  · simp only [hxzero hxfr, smul_zero]
  · have hxint : u x ∈ interior S := (mem_interior_iff_notMem_frontier hxS).mpr hxfr
    have heq : G =ᶠ[𝓝 (u x)] F := by
      filter_upwards [isOpen_interior.mem_nhds hxint] with t ht
      exact hGF (interior_subset ht)
    rw [heq.deriv_eq]

private theorem memH1LocOn_congr_ae {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : Poisson.MemH1LocOn V u g)
    (huv : u =ᵐ[volume.restrict (V : Set _)] v)
    (hgh : g =ᵐ[volume.restrict (V : Set _)] h) : Poisson.MemH1LocOn V v h := by
  refine ⟨(hu.1.congr_ae huv).congr_ae_deriv (hgh.fun_comp (innerSL ℝ)), ?_⟩
  intro K hK hKV
  exact ⟨MemLp.ae_eq (ae_restrict_of_ae_restrict_of_subset hKV huv) (hu.2 K hK hKV).1,
    MemLp.ae_eq (ae_restrict_of_ae_restrict_of_subset hKV hgh) (hu.2 K hK hKV).2⟩

private theorem memH1LocOn_mono {d : ℕ}
    {V W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : Poisson.MemH1LocOn W u g) (hVW : V ≤ W) : Poisson.MemH1LocOn V u g :=
  ⟨hu.1.mono hVW, fun K hK hKV => hu.2 K hK (hKV.trans hVW)⟩

private theorem memLp_restrict_of_local {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {W : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    (hloc : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))),
      ∃ V : Opens (EuclideanSpace ℝ (Fin d)), x ∈ V ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ V →
          MemLp f 2 (volume.restrict K))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKW : K ⊆ W) :
    MemLp f 2 (volume.restrict K) := by
  apply hK.memLp_restrict_of_forall_nhdsWithin
  intro x hx
  obtain ⟨V, hxV, hV⟩ := hloc x (hKW hx)
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  refine ⟨K ∩ Metric.closedBall x (r / 2),
    inter_mem_nhdsWithin K (Metric.closedBall_mem_nhds x (half_pos hr)),
    hV _ (hK.inter_right Metric.isClosed_closedBall) ?_⟩
  exact inter_subset_right.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hBr)

private theorem memH1LocOn_of_locally {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hloc : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))),
      ∃ V : Opens (EuclideanSpace ℝ (Fin d)), x ∈ V ∧ Poisson.MemH1LocOn V u g) :
    Poisson.MemH1LocOn W u g := by
  refine ⟨TauCeti.hasWeakFDerivOn_iff_locally.mpr ?_, fun K hK hKW => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨V, hxV, hV⟩ := hloc x hx
    exact ⟨V, hxV, hV.1⟩
  · apply memLp_restrict_of_local (K := K) ?_ hK hKW
    intro x hx
    obtain ⟨V, hxV, hV⟩ := hloc x hx
    exact ⟨V, hxV, fun K hK hKV => (hV.2 K hK hKV).1⟩
  · apply memLp_restrict_of_local (K := K) ?_ hK hKW
    intro x hx
    obtain ⟨V, hxV, hV⟩ := hloc x hx
    exact ⟨V, hxV, fun K hK hKV => (hV.2 K hK hKV).2⟩

private theorem memH1LocOn_contDiffOn_comp {d : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : Poisson.MemH1LocOn W u g) {I : Set ℝ} (hI : IsOpen I) (hIconv : Convex ℝ I)
    (huI : MapsTo u (W : Set (EuclideanSpace ℝ (Fin d))) I)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G I)
    (hbound : ∃ L : ℝ, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))), |deriv G (u x)| ≤ L) :
    Poisson.MemH1LocOn W (fun x => G (u x)) (fun x => deriv G (u x) • g x) := by
  obtain ⟨M, hM⟩ := hbound
  apply memH1LocOn_of_locally
  intro x hx
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp W.isOpen x hx
  let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hVW : V ≤ W :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans hBr
  have hVfin : volume (V : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    apply ne_top_of_le_ne_top ((isCompact_closedBall x (r / 2)).measure_lt_top
      (μ := volume)).ne
    exact measure_mono Metric.ball_subset_closedBall
  have huV := memH1LocOn_mono hu hVW
  obtain ⟨F, hF, hval, hgrad⟩ := exists_lipschitz_comp_ae_eq huV.1
    (convex_ball x (r / 2)).isPreconnected hVfin hI hIconv (huI.mono_left hVW) hG
    (L := M.toNNReal) (fun y hy => by
      rw [Real.norm_eq_abs]
      exact (hM y (hVW hy)).trans (Real.le_coe_toNNReal M))
  refine ⟨V, Metric.mem_ball_self (half_pos hr),
    memH1LocOn_congr_ae (memH1LocOn_lipschitz_comp huV hF) hval.symm ?_⟩
  filter_upwards [hgrad] with y hy
  apply (innerSL_inj (𝕜 := ℝ)).mp
  simpa only [map_smul] using hy.symm

private theorem sobolev_unit_truncation {d : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin d))) (u : TauCeti.W1p0 volume W 2) :
    ∃ v : TauCeti.W1p0 volume W 2,
      (TauCeti.W1p.value (v : TauCeti.W1p volume W 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (W : Set _)]
          (fun x => min (max (TauCeti.W1p.value (u : TauCeti.W1p volume W 2) x) 0) 1) ∧
      ∀ᵐ x ∂volume.restrict (W : Set _),
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume W 2) x‖ ≤
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume W 2) x‖ := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let w : TauCeti.W1p volume W 2 := u
  let a := TauCeti.W1p.posPart hp w
  let b := TauCeti.W1p.posPartAbove hp (show (0 : ℝ) ≤ 1 by norm_num) w
  have ha : a ∈ TauCeti.w1p0Submodule volume W 2 :=
    TauCeti.W1p.posPart_mem_w1p0Submodule hp u.property
  have hb : b ∈ TauCeti.w1p0Submodule volume W 2 :=
    TauCeti.W1p.posPartAbove_mem_w1p0Submodule hp (by norm_num) u.property
  refine ⟨⟨a - b, (TauCeti.w1p0Submodule volume W 2).sub_mem ha hb⟩, ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_sub_ae a b,
      Lp.coeFn_posPart (TauCeti.W1p.value w),
      TauCeti.W1p.value_posPartAbove_ae hp (show (0 : ℝ) ≤ 1 by norm_num) w] with
      x hx hax hbx
    rw [hx]
    change TauCeti.W1p.value a x - TauCeti.W1p.value b x = _
    rw [hbx]
    have hax' : TauCeti.W1p.value a x = max (TauCeti.W1p.value w x) 0 := by
      simpa only [a, TauCeti.W1p.value_posPart, posPart_def] using hax
    rw [hax']
    dsimp only [w]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · filter_upwards [TauCeti.W1p.gradient_sub_ae a b,
      TauCeti.W1p.gradient_posPart_ae hp w,
      TauCeti.W1p.gradient_posPartAbove_ae hp (show (0 : ℝ) ≤ 1 by norm_num) w] with
      x hx hax hbx
    change ‖TauCeti.W1p.gradient (a - b) x‖ ≤ ‖TauCeti.W1p.gradient w x‖
    rw [hx]
    change ‖TauCeti.W1p.gradient a x - TauCeti.W1p.gradient b x‖ ≤ _
    rw [hax, hbx]
    simp only [indicator_apply, mem_ofPred_eq]
    by_cases h0 : 0 < TauCeti.W1p.value w x
    · by_cases h1 : 1 < TauCeti.W1p.value w x
      · simp only [h0, h1, ite_true, sub_self, norm_zero, norm_nonneg]
      · simp only [h0, h1, ite_true, ite_false, sub_zero, le_refl]
    · have h1 : ¬1 < TauCeti.W1p.value w x := fun h => h0 (lt_trans zero_lt_one h)
      simp only [h0, h1, ite_false, sub_self, norm_zero, norm_nonneg]

/-- The Lipschitz and interval C¹ chain rules in local H¹, and unit truncation in H¹₀. -/
theorem sobolev_chain_and_truncation {d : ℕ} (_hd : 1 ≤ d) :
    (∀ (W : Opens (EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Poisson.MemH1LocOn W u g → ∀ (G : ℝ → ℝ) (L : ℝ≥0),
        LipschitzWith L G →
          Poisson.MemH1LocOn W (fun x => G (u x)) (fun x => deriv G (u x) • g x)) ∧
    (∀ (W : Opens (EuclideanSpace ℝ (Fin d))) (u : TauCeti.W1p0 volume W 2),
      ∃ v : TauCeti.W1p0 volume W 2,
        (TauCeti.W1p.value (v : TauCeti.W1p volume W 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x => min (max (TauCeti.W1p.value (u : TauCeti.W1p volume W 2) x) 0) 1) ∧
        ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))),
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume W 2) x‖ ≤
            ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume W 2) x‖) ∧
    (∀ (W : Opens (EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Poisson.MemH1LocOn W u g → ∀ (I : Set ℝ), IsOpen I → Convex ℝ I →
        MapsTo u (W : Set (EuclideanSpace ℝ (Fin d))) I → ∀ (G : ℝ → ℝ),
          ContDiffOn ℝ 1 G I →
            (∃ L : ℝ, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))), |deriv G (u x)| ≤ L) →
              Poisson.MemH1LocOn W (fun x => G (u x)) (fun x => deriv G (u x) • g x)) := by
  exact ⟨fun _ _ _ hu _ _ hG => memH1LocOn_lipschitz_comp hu hG,
    sobolev_unit_truncation,
    fun _ _ _ hu _ hI hIconv huI _ hG hbound =>
      memH1LocOn_contDiffOn_comp hu hI hIconv huI hG hbound⟩

end EyringKramer.Localization

end
