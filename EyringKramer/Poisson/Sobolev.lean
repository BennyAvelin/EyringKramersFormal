/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, The Tau Ceti contributors
-/
module

public import EyringKramer.Poisson.Objects
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Compact
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Local Sobolev approximation and chain rules

Convolution with normalized smooth bumps approximates a compactly supported Sobolev function
and its weak gradient in `L²`, with support in the same open set for sufficiently small radii.

A partition of unity localizes a compactly supported Sobolev function near the boundary.
Small inward translations of the boundary pieces vanish near the closure of the domain and
converge in `H¹`. Localization and an exhaustion by compact sets give local `H¹` convergence.

The partition-of-unity assembly is adapted from the Apache-2.0 Tau Ceti module
`Analysis.Sobolev.W1p.BoundaryPart.Localization` at the pinned revision
`1fb0789b2d6f20cffded6f99a9f4739c45dbb791`.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace Distributions

namespace EyringKramer.Poisson

variable {d : ℕ}

/-- On the whole space, `g` is the weak gradient of `u` exactly when the field
`fun x => innerSL ℝ (g x)` is its weak Fréchet derivative. -/
theorem isWeakGradient_iff_hasWeakFDerivOn_top
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsWeakGradient u g ↔
      TauCeti.HasWeakFDerivOn volume ⊤ u (fun x => innerSL ℝ (g x)) := by
  have hline (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (x v : EuclideanSpace ℝ (Fin d)) :
      lineDeriv ℝ ψ x v = fderiv ℝ ψ x v :=
    (hψ.differentiable (by simp) x).lineDeriv_eq_fderiv
  constructor
  · intro h
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hgv : LocallyIntegrable (fun x => innerSL ℝ (g x) v) volume :=
      fun x => ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (innerSL ℝ)).integrableAtFilter_comp (h.2.1 x)
    apply (TauCeti.hasWeakLineDerivOn_iff (h.1.locallyIntegrableOn _)
      (hgv.locallyIntegrableOn _)).2
    intro ψ hψ hψc _
    simpa only [hline ψ hψ, smul_eq_mul, innerSL_apply_apply, mul_comm] using h.2.2 ψ hψ hψc v
  · intro h
    have hu := locallyIntegrableOn_univ.mp h.locallyIntegrableOn
    have hg := locallyIntegrableOn_univ.mp h.locallyIntegrableOn_gradient
    refine ⟨hu, hg, fun ψ hψ hψc v => ?_⟩
    have hv := (TauCeti.hasWeakFDerivOn_iff.mp h) v
    have hψs : tsupport ψ ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) := subset_univ _
    have hIBP := (TauCeti.hasWeakLineDerivOn_iff hv.locallyIntegrableOn
      hv.locallyIntegrableOn_deriv).mp hv ψ hψ hψc hψs
    simpa only [hline ψ hψ, smul_eq_mul, innerSL_apply_apply, mul_comm] using hIBP

private theorem memH1LocOn_of_memLp_withDensity {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsWeakGradient u g)
    (hu : MemLp u 2 (volume.withDensity (fun x => ENNReal.ofReal (ρ x))))
    (hg : MemLp g 2 (volume.withDensity (fun x => ENNReal.ofReal (ρ x))))
    (W : Opens (EuclideanSpace ℝ (Fin d))) : MemH1LocOn W u g := by
  refine ⟨(isWeakGradient_iff_hasWeakFDerivOn_top.mp h).mono le_top, fun K hK _ => ?_⟩
  obtain ⟨c, hc, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hK
    hρ.continuousOn (fun x _ => hpos x)
  exact ⟨hu.of_measure_le_smul hc hle, hg.of_measure_le_smul hc hle⟩

/-- A function and weak gradient in the weighted Gibbs Sobolev space have local unweighted
Sobolev bounds on every open set. -/
theorem memH1LocOn_of_memWeightedH1 {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g)
    (W : Opens (EuclideanSpace ℝ (Fin d))) : MemH1LocOn W u g :=
  memH1LocOn_of_memLp_withDensity (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε) hu.1
    (by simpa only [← gibbs_eq_withDensity V ε] using hu.2.1)
    (by simpa only [← gibbs_eq_withDensity V ε] using hu.2.2) W

private theorem isWeakGradient_normed_convolution
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hug : IsWeakGradient u g) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    IsWeakGradient (convolution (ρ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume)
      (convolution (ρ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    innerSL ℝ
  have hU : LocallyIntegrable (fun x => L (g x)) volume :=
    fun x => L.integrableAtFilter_comp (hug.2.1 x)
  have hder : fderiv ℝ (convolution (ρ.normed volume) u
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
      fun x => L (convolution (ρ.normed volume)
        g (ContinuousLinearMap.lsmul ℝ ℝ) volume x) := by
    funext x
    have h := isWeakGradient_iff_hasWeakFDerivOn_top.mp hug
    exact (h.fderiv_convolution_left hug.1 hU _ ρ.contDiff_normed ρ.hasCompactSupport_normed x
      (fun _ _ => mem_univ _)).trans (L.convolution_lsmul_comp_comm
        (ρ.hasCompactSupport_normed.convolutionExists_left _
          ρ.continuous_normed hug.2.1 x))
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤
      (convolution (ρ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume) _ :=
    (ρ.contDiff_normed_convolution hug.1 : ContDiff ℝ 1 _).contDiffOn.hasWeakFDerivOn_fderiv
  rw [hder] at hweak
  exact isWeakGradient_iff_hasWeakFDerivOn_top.mpr hweak

/-- Let `u` be a whole-space `H¹` function with weak gradient `g` and compact support in `W`.
As the outer radii of the normalized bumps tend to zero along a filter, the mollifications
of `u` are eventually smooth and compactly supported in `W`, with the mollifications of `g`
as weak gradients. Both mollifications converge to their respective inputs in `L²`. -/
theorem sobolev_mollification {d : ℕ} {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (W : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hug : IsWeakGradient u g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hc : HasCompactSupport u) (hW : tsupport u ⊆ W) :
    (∀ᶠ i in l,
      ContDiff ℝ (⊤ : ℕ∞) (convolution ((φ i).normed volume) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      HasCompactSupport (convolution ((φ i).normed volume) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      tsupport (convolution ((φ i).normed volume) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsWeakGradient (convolution ((φ i).normed volume) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume)
        (convolution ((φ i).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume)) ∧
    Tendsto (fun i => eLpNorm ((convolution ((φ i).normed volume) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) - u) 2 volume +
      eLpNorm ((convolution ((φ i).normed volume) g
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) - g) 2 volume) l (𝓝 0) := by
  constructor
  · obtain ⟨δ, hδ, hδW⟩ := hc.isCompact.exists_cthickening_subset_open W.isOpen hW
    filter_upwards [hφ.eventually (eventually_le_nhds hδ)] with i hi
    have hsub := (φ i).tsupport_normed_convolution_subset (μ := volume) (g := u)
    refine ⟨(φ i).contDiff_normed_convolution hug.1,
      ((isCompact_closedBall _ _).add hc.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans ?_, isWeakGradient_normed_convolution hug (φ i)⟩
    apply Subset.trans _ hδW
    rintro x ⟨a, ha, b, hb, rfl⟩
    apply Metric.closedBall_subset_cthickening hb δ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
    exact (Metric.mem_closedBall.mp ha).trans hi
  · have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    simpa only [add_zero] using
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ hu).add
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ hg)

private theorem memH1LocOn_congr_ae
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemH1LocOn W u g)
    (huv : u =ᵐ[volume.restrict (W : Set _)] v)
    (hgh : g =ᵐ[volume.restrict (W : Set _)] h) : MemH1LocOn W v h := by
  refine ⟨(hu.1.congr_ae huv).congr_ae_deriv (hgh.mono fun x hx => congrArg _ hx), ?_⟩
  intro K hK hKW
  have hμ := Measure.restrict_mono hKW (le_refl volume)
  exact ⟨(hu.2 K hK hKW).1.ae_eq (huv.filter_mono (ae_mono hμ)),
    (hu.2 K hK hKW).2.ae_eq (hgh.filter_mono (ae_mono hμ))⟩

private theorem memH1LocOn_of_w1p
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    MemH1LocOn ⊤ (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) := by
  refine ⟨TauCeti.W1p.hasWeakFDerivOn w, fun K _ _ => ?_⟩
  exact ⟨(TauCeti.W1p.memLp_value w).mono_measure Measure.restrict_le_self,
    (TauCeti.W1p.memLp_gradient w).mono_measure Measure.restrict_le_self⟩

private theorem exists_w1p_on_relatively_compact
    {W V : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemH1LocOn W u g)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))))
    (hVW : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ W) :
    ∃ w : TauCeti.W1p volume V 2,
      (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (V : Set _)] u ∧
      (TauCeti.W1p.gradient w : EuclideanSpace ℝ (Fin d) → _) =ᵐ[
        volume.restrict (V : Set _)] g := by
  have hLp := hu.2 _ hV hVW
  have hv := hLp.1.mono_measure (Measure.restrict_mono subset_closure (le_refl volume))
  have hg := hLp.2.mono_measure (Measure.restrict_mono subset_closure (le_refl volume))
  have hweak := (hu.1.mono (subset_closure.trans hVW)).congr_ae hv.coeFn_toLp.symm
  have hweak' := hweak.congr_ae_deriv
    (hg.coeFn_toLp.symm.mono fun x hx => congrArg (innerSL ℝ) hx)
  refine ⟨TauCeti.W1p.mk (hv.toLp u) (hg.toLp g) hweak', ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]
    exact hv.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]
    exact hg.coeFn_toLp

private theorem tendsto_w1p_translate
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    Tendsto (fun h => TauCeti.W1p.translate (h := h) (V := ⊤)
      (fun _ _ => mem_univ _) w) (𝓝 0) (𝓝 w) := by
  rw [TauCeti.W1p.tendsto_iff_value_gradient]
  constructor
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine (MemLp.tendsto_eLpNorm_comp_add_sub (TauCeti.W1p.memLp_value w)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).congr fun h => ?_
    have hv := TauCeti.W1p.value_translate_ae (h := h) (V := ⊤)
      (fun _ _ => mem_univ _) w
    simp only [Opens.coe_top, Measure.restrict_univ] at hv
    exact eLpNorm_congr_ae (hv.sub EventuallyEq.rfl).symm
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine (MemLp.tendsto_eLpNorm_comp_add_sub (TauCeti.W1p.memLp_gradient w)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).congr fun h => ?_
    have hg := TauCeti.W1p.gradient_translate_ae (h := h) (V := ⊤)
      (fun _ _ => mem_univ _) w
    simp only [Opens.coe_top, Measure.restrict_univ] at hg
    exact eLpNorm_congr_ae (hg.sub EventuallyEq.rfl).symm

/-- Whole-space Sobolev classes whose values vanish almost everywhere near `closure D`. -/
private def zeroNearSubmodule (D : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) where
  carrier := {w | ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ closure D ⊆ O ∧
    ∀ᵐ x, x ∈ O → TauCeti.W1p.value w x = 0}
  zero_mem' := by
    refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
    have h := Lp.coeFn_zero ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx _
    simpa only [TauCeti.W1p.value_zero, Pi.zero_apply] using hx
  add_mem' := by
    rintro u v ⟨O, hOo, hDO, hu⟩ ⟨P, hPo, hDP, hv⟩
    refine ⟨O ∩ P, hOo.inter hPo, subset_inter hDO hDP, ?_⟩
    have hadd := TauCeti.W1p.value_add_ae u v
    simp only [Opens.coe_top, Measure.restrict_univ] at hadd
    filter_upwards [hadd, hu, hv] with x hx hy hz hxOP
    rw [hx, Pi.add_apply, hy hxOP.1, hz hxOP.2, add_zero]
  smul_mem' := by
    rintro c u ⟨O, hOo, hDO, hu⟩
    refine ⟨O, hOo, hDO, ?_⟩
    have hsmul := TauCeti.W1p.value_smul_ae c u
    simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
    filter_upwards [hsmul, hu] with x hx hy hxO
    rw [hx, Pi.smul_apply, hy hxO, smul_zero]

/-- A fixed inward direction works uniformly on a small boundary neighborhood. -/
private theorem exists_inward_translation
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D) :
    ∃ r > 0, ∃ v : EuclideanSpace ℝ (Fin d), ∃ δ > 0,
      ∀ t : ℝ, 0 < t → t < δ → ∀ y ∈ closure D,
        y + t • v ∈ Metric.closedBall x r → y + t • v ∈ D := by
  obtain ⟨W, hW, φ, hφ, hreg, hdef⟩ := hD.2.2.2 x hx
  have hne : (fderiv ℝ φ x).toLinearMap ≠ 0 := by
    intro heq
    apply hreg x (mem_of_mem_nhds hW)
    ext z
    exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ => A z) heq
  obtain ⟨v, hv⟩ := (LinearMap.surjective_iff_ne_zero.mpr hne) (-1)
  have hv' : fderiv ℝ φ x v = -1 := hv
  have herr := (hφ.hasStrictFDerivAt (x := x) (by simp)).isLittleO.bound
    (show 0 < (‖v‖ + 1)⁻¹ by positivity)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp herr
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem hV hW))
  have herror {a b : EuclideanSpace ℝ (Fin d)}
      (ha : a ∈ Metric.ball x R) (hb : b ∈ Metric.ball x R) :
      ‖φ a - φ b - fderiv ℝ φ x (a - b)‖ ≤ (‖v‖ + 1)⁻¹ * ‖a - b‖ :=
    hUV (show (a, b) ∈ U ×ˢ V from ⟨(hball ha).1, (hball hb).2.1⟩)
  have hsign {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure D)
      (hyB : y ∈ Metric.ball x R) : φ y ≤ 0 := by
    have hsub : D ⊆ (Metric.ball x R)ᶜ ∪ {z | φ z ≤ 0} := by
      intro z hz
      by_cases hzB : z ∈ Metric.ball x R
      · exact Or.inr ((hdef z (hball hzB).2.2).mp hz).le
      · exact Or.inl hzB
    have hcl := closure_minimal hsub
      ((Metric.isOpen_ball.isClosed_compl).union
        (isClosed_le hφ.continuous continuous_const)) hy
    exact hcl.resolve_left (not_not.mpr hyB)
  refine ⟨R / 4, by positivity, v, (R / 4) / (‖v‖ + 1), by positivity, ?_⟩
  intro t ht htδ y hy hyend
  have htbound : t * (‖v‖ + 1) < R / 4 := (lt_div_iff₀ (by positivity)).mp htδ
  have htshift : t * ‖v‖ < R / 4 := by nlinarith only [htbound, ht]
  have hnorm : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hyend' : y + t • v ∈ Metric.ball x R :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hyend) (by linarith))
  have hdist : dist y x ≤ t * ‖v‖ + R / 4 := by
    calc
      dist y x ≤ dist y (y + t • v) + dist (y + t • v) x := dist_triangle _ _ _
      _ ≤ t * ‖v‖ + R / 4 := by
        rw [dist_self_add_right, hnorm]
        exact add_le_add le_rfl (Metric.mem_closedBall.mp hyend)
  have hy' : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
  have he := herror hyend' hy'
  have hsub : y + t • v - y = t • v := add_sub_cancel_left y (t • v)
  rw [hsub, map_smul, hv', smul_eq_mul, mul_neg_one, sub_neg_eq_add, hnorm] at he
  have hc : (‖v‖ + 1)⁻¹ * ‖v‖ < 1 := by
    rw [← div_eq_inv_mul]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have her : φ (y + t • v) - φ y + t ≤ (‖v‖ + 1)⁻¹ * (t * ‖v‖) :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using he)
  have hepos : (‖v‖ + 1)⁻¹ * (t * ‖v‖) < t := by
    calc
      (‖v‖ + 1)⁻¹ * (t * ‖v‖) = t * ((‖v‖ + 1)⁻¹ * ‖v‖) := by ring
      _ < t * 1 := mul_lt_mul_of_pos_left hc ht
      _ = t := mul_one t
  apply (hdef _ (hball hyend').2.2).mpr
  linarith only [her, hepos, hsign hy hy']

private theorem mem_closure_zeroNear_of_inward_translation
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D) :
    ∃ r > 0, ∀ w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Metric.closedBall x r →
      (∀ᵐ y, y ∉ K → TauCeti.W1p.value w y = 0) →
      (∀ᵐ y, y ∈ D → TauCeti.W1p.value w y = 0) →
      w ∈ (zeroNearSubmodule D).topologicalClosure := by
  obtain ⟨r, hr, v, δ, hδ, hin⟩ := exists_inward_translation hD hx
  refine ⟨r, hr, fun w K hK hKr hsup hz => ?_⟩
  have hmem {t : ℝ} (ht : 0 < t) (htδ : t < δ) :
      TauCeti.W1p.translate (h := t • v) (V := ⊤)
        (fun _ _ => mem_univ _) w ∈ zeroNearSubmodule D := by
    let O := (fun y => y + t • v) ⁻¹' (Kᶜ ∪ D)
    refine ⟨O, (hK.isClosed.isOpen_compl.union hD.1).preimage
      (continuous_id.add continuous_const), ?_, ?_⟩
    · intro y hy
      by_cases hyK : y + t • v ∈ K
      · exact Or.inr (hin t ht htδ y hy (hKr hyK))
      · exact Or.inl hyK
    · have hmp := (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving
      have hval := TauCeti.W1p.value_translate_ae (h := t • v) (V := ⊤)
        (fun _ _ => mem_univ _) w
      simp only [Opens.coe_top, Measure.restrict_univ] at hval
      filter_upwards [hval, hmp.ae hsup, hmp.ae hz]
        with y hy hs hz' hyO
      rw [hy]
      rcases hyO with hyO | hyO
      · exact hs hyO
      · exact hz' hyO
  have hlim : Tendsto (fun t : ℝ => TauCeti.W1p.translate (h := t • v) (V := ⊤)
      (fun _ _ => mem_univ _) w) (𝓝[>] 0) (𝓝 w) := by
    apply (tendsto_w1p_translate w).comp
    exact ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
      inf_le_left
  apply (zeroNearSubmodule D).isClosed_topologicalClosure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with t ht htδ
  exact (zeroNearSubmodule D).le_topologicalClosure (hmem ht htδ)

private theorem compact_w1p_mem_closure_zeroNear
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D)
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hsup : ∀ᵐ y, y ∉ K → TauCeti.W1p.value w y = 0)
    (hz : ∀ᵐ y, y ∈ D → TauCeti.W1p.value w y = 0) :
    w ∈ (zeroNearSubmodule D).topologicalClosure := by
  classical
  have hlocal (x : EuclideanSpace ℝ (Fin d)) :
      ∃ U ∈ 𝓝 x, ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
        (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
        (M : ℝ) (hM : 0 ≤ M) (hv : ∀ y, |ψ y| ≤ M)
        (hg : ∀ y, ‖gradient ψ y‖ ≤ M), tsupport ψ ⊆ U →
        TauCeti.W1p.contDiffSMul ψ hψ hM (fun y _ => hv y) (fun y _ => hg y) w ∈
          (zeroNearSubmodule D).topologicalClosure := by
    by_cases hxD : x ∈ D
    · refine ⟨D, hD.1.mem_nhds hxD, fun ψ hψ _ M hM hv hg hts => ?_⟩
      apply (zeroNearSubmodule D).le_topologicalClosure
      refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
      have hval := TauCeti.W1p.value_contDiffSMul_ae hψ hM
        (fun y _ => hv y) (fun y _ => hg y) w
      simp only [Opens.coe_top, Measure.restrict_univ] at hval
      filter_upwards [hval, hz] with y hy hz' _
      rw [hy, smul_eq_mul]
      by_cases hyD : y ∈ D
      · rw [hz' hyD, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun hyts => hyD (hts hyts)), zero_mul]
    by_cases hxcl : x ∈ closure D
    · have hxf : x ∈ frontier D := by
        change x ∈ closure D \ interior D
        rw [hD.1.interior_eq]
        exact ⟨hxcl, hxD⟩
      obtain ⟨r, hr, hin⟩ := mem_closure_zeroNear_of_inward_translation hD hxf
      refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr,
        fun ψ hψ hc M hM hv hg hts => ?_⟩
      have hval := TauCeti.W1p.value_contDiffSMul_ae hψ hM
        (fun y _ => hv y) (fun y _ => hg y) w
      simp only [Opens.coe_top, Measure.restrict_univ] at hval
      refine hin _ (tsupport ψ) hc.isCompact (hts.trans Metric.ball_subset_closedBall) ?_ ?_
      · filter_upwards [hval] with y hy hyts
        rw [hy, image_eq_zero_of_notMem_tsupport hyts, zero_smul]
      · filter_upwards [hval, hz] with y hy hz' hyD
        rw [hy, hz' hyD, smul_zero]
    · refine ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxcl,
        fun ψ hψ _ M hM hv hg hts => ?_⟩
      apply (zeroNearSubmodule D).le_topologicalClosure
      refine ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl, ?_, ?_⟩
      · intro y hy hyts
        exact hts hyts hy
      · have hval := TauCeti.W1p.value_contDiffSMul_ae hψ hM
          (fun y _ => hv y) (fun y _ => hg y) w
        simp only [Opens.coe_top, Measure.restrict_univ] at hval
        filter_upwards [hval] with y hy hyts
        rw [hy, image_eq_zero_of_notMem_tsupport hyts, zero_smul]
  choose U hU hloc using hlocal
  obtain ⟨s, χ, hχ, _, _, hsum⟩ :=
    hK.exists_contDiff_tsupport_subset_finset_sum_eq_one
      (U := fun x => interior (U x)) (fun _ => isOpen_interior) fun x _ =>
        mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩
  choose M hM hv hg using fun i =>
    ((hχ i).1.of_le (by simp)).exists_abs_le_and_norm_gradient_le (hχ i).2.1
  have hsplit : w = ∑ i ∈ s, TauCeti.W1p.contDiffSMul (χ i) (hχ i).1 (hM i)
      (fun y _ => hv i y) (fun y _ => hg i y) w := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    have hsumval := TauCeti.W1p.value_finsetSum_ae s fun i =>
      TauCeti.W1p.contDiffSMul (χ i) (hχ i).1 (hM i)
        (fun y _ => hv i y) (fun y _ => hg i y) w
    have hvals := (eventually_all_finset s).mpr fun i _ =>
      TauCeti.W1p.value_contDiffSMul_ae (hχ i).1 (hM i)
        (fun y _ => hv i y) (fun y _ => hg i y) w
    simp only [Opens.coe_top, Measure.restrict_univ] at hsumval hvals ⊢
    filter_upwards [hsumval, hvals, hsup] with y hsumy hi hy
    rw [hsumy, Finset.sum_congr rfl hi]
    simp only [smul_eq_mul, ← Finset.sum_mul]
    by_cases hyK : y ∈ K
    · rw [hsum y hyK, one_mul]
    · rw [hy hyK, mul_zero]
  rw [hsplit]
  exact Submodule.sum_mem _ fun i _ => hloc i (χ i) (hχ i).1 (hχ i).2.1
    (M i) (hM i) (hv i) (hg i) ((hχ i).2.2.trans interior_subset)

private theorem exists_compact_global_w1p_eq_on_compact
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemH1LocOn ⊤ u g) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      (∃ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S ∧
        ∀ᵐ x, x ∉ S → TauCeti.W1p.value w x = 0) ∧
      (∀ᵐ x, x ∈ K → TauCeti.W1p.value w x = u x) ∧
      ∀ᵐ x, x ∈ K → TauCeti.W1p.gradient w x = g x := by
  obtain ⟨V, hVo, hKV, hVtop, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  obtain ⟨v, hv, hg⟩ := exists_w1p_on_relatively_compact (V := ⟨V, hVo⟩) hu hVc hVtop
  obtain ⟨χ, hχ, _, hχone, hχc, hχV⟩ := hK.exists_contDiff_cutoff hVo hKV
  obtain ⟨w, hval, hgrad⟩ := TauCeti.W1p.exists_top_value_gradient_ae_eq_mul_sub_const
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) v hχ hχc hχV 0
  have hv' := (ae_restrict_iff' hVo.measurableSet).mp hv
  have hg' := (ae_restrict_iff' hVo.measurableSet).mp hg
  have hχK (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : χ x = 1 ∧ gradient χ x = 0 := by
    have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (hχone hx)) fun y hy => hy
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  refine ⟨w, ⟨tsupport χ, hχc.isCompact, ?_⟩, ?_, ?_⟩
  · filter_upwards [hval] with x hx hxχ
    rw [hx, image_eq_zero_of_notMem_tsupport hxχ, zero_mul]
  · filter_upwards [hval, hv'] with x hx hy hxK
    rw [hx, (hχK x hxK).1, one_mul, sub_zero, hy (hKV hxK)]
  · filter_upwards [hgrad, hg'] with x hx hy hxK
    rw [hx, (hχK x hxK).1, (hχK x hxK).2, one_smul, smul_zero, add_zero, hy (hKV hxK)]

private theorem eLpNorm_w1p_sub_le
    (v w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    eLpNorm (fun x => TauCeti.W1p.value v x - TauCeti.W1p.value w x)
        2 (volume.restrict K) ≤ ‖v - w‖ₑ ∧
      eLpNorm (fun x => TauCeti.W1p.gradient v x - TauCeti.W1p.gradient w x)
        2 (volume.restrict K) ≤ ‖v - w‖ₑ := by
  have hv := TauCeti.W1p.enorm_value_le (v - w)
  have hg := TauCeti.W1p.enorm_gradient_le (v - w)
  rw [Lp.eNorm_def] at hv hg
  have hvsub := TauCeti.W1p.value_sub_ae v w
  have hgsub := TauCeti.W1p.gradient_sub_ae v w
  simp only [Opens.coe_top, Measure.restrict_univ] at hv hg hvsub hgsub
  rw [eLpNorm_congr_ae hvsub] at hv
  rw [eLpNorm_congr_ae hgsub] at hg
  exact ⟨(eLpNorm_restrict_le _ _ _ _).trans hv, (eLpNorm_restrict_le _ _ _ _).trans hg⟩

/-- A whole-space `H¹_loc` function vanishing almost everywhere in a smooth bounded domain
is a local `H¹` limit of functions vanishing on neighborhoods of the domain's closure.
The functions and their weak gradients converge in `L²` on every compact set. -/
theorem local_zero_trace_density (D : Set (EuclideanSpace ℝ (Fin d)))
    (hD : IsSmoothBoundedDomain D) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu : MemH1LocOn ⊤ u g) (hz : ∀ᵐ x, x ∈ D → u x = 0) :
    ∃ uN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ gN : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ n, MemH1LocOn ⊤ (uN n) (gN n) ∧
          ∀ᶠ x in 𝓝ˢ (closure D), uN n x = 0) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          Tendsto (fun n => eLpNorm (uN n - u) 2 (volume.restrict K) +
            eLpNorm (gN n - g) 2 (volume.restrict K)) atTop (𝓝 0) := by
  classical
  let K (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (n : ℝ) ∪ closure D
  have hK (n : ℕ) : IsCompact (K n) :=
    (isCompact_closedBall 0 (n : ℝ)).union hD.2.2.1.isCompact_closure
  have happ (n : ℕ) :
      ∃ w z : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
        (∀ᵐ x, x ∈ K n → TauCeti.W1p.value w x = u x) ∧
        (∀ᵐ x, x ∈ K n → TauCeti.W1p.gradient w x = g x) ∧
        z ∈ zeroNearSubmodule D ∧ ‖z - w‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨w, ⟨S, hS, hsup⟩, hwv, hwg⟩ :=
      exists_compact_global_w1p_eq_on_compact hu (hK n)
    have hwz : ∀ᵐ x, x ∈ D → TauCeti.W1p.value w x = 0 := by
      filter_upwards [hwv, hz] with x hx hy hxD
      exact (hx (Or.inr (subset_closure hxD))).trans (hy hxD)
    have hcl := compact_w1p_mem_closure_zeroNear hD w hS hsup hwz
    obtain ⟨z, hz', hdist⟩ := Metric.mem_closure_iff.mp hcl
      (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨w, z, hwv, hwg, hz', ?_⟩
    rw [dist_comm, dist_eq_norm] at hdist
    exact hdist
  choose w z hwv hwg hz' hdist using happ
  have hnear (n : ℕ) : ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ closure D ⊆ O ∧
      ∀ᵐ x, x ∈ O → TauCeti.W1p.value (z n) x = 0 := hz' n
  choose O hOo hDO hzero using hnear
  let uN (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if x ∈ O n then 0 else TauCeti.W1p.value (z n) x
  let gN (n : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    TauCeti.W1p.gradient (z n)
  have hrep (n : ℕ) :
      (TauCeti.W1p.value (z n) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] uN n := by
    filter_upwards [hzero n] with x hx
    dsimp only [uN]
    split_ifs with hxO
    · exact hx hxO
    · rfl
  refine ⟨uN, gN, ?_, ?_⟩
  · intro n
    constructor
    · apply memH1LocOn_congr_ae (memH1LocOn_of_w1p (z n))
      · simpa only [Opens.coe_top, Measure.restrict_univ] using hrep n
      · exact EventuallyEq.rfl
    · filter_upwards [(hOo n).mem_nhdsSet.mpr (hDO n)] with x hx
      exact ite_eq_left hx
  · intro L hL
    obtain ⟨R, hR⟩ := hL.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    obtain ⟨N, hN⟩ := exists_nat_ge R
    have hLK : ∀ᶠ n : ℕ in atTop, L ⊆ K n := by
      filter_upwards [eventually_ge_atTop N] with n hn x hx
      apply Or.inl
      apply Metric.mem_closedBall.mpr
      exact ((Metric.mem_ball.mp (hR hx)).le.trans hN).trans (Nat.cast_le.mpr hn)
    have hnorm : Tendsto (fun n => ‖z n - w n‖) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun n => norm_nonneg _) (fun n => (hdist n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have henorm : Tendsto (fun n => ‖z n - w n‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    have hbound : ∀ᶠ n in atTop,
        eLpNorm (uN n - u) 2 (volume.restrict L) +
          eLpNorm (gN n - g) 2 (volume.restrict L) ≤ ‖z n - w n‖ₑ + ‖z n - w n‖ₑ := by
      filter_upwards [hLK] with n hn
      have hv : (uN n - u) =ᵐ[volume.restrict L]
          fun x => TauCeti.W1p.value (z n) x - TauCeti.W1p.value (w n) x := by
        filter_upwards [ae_restrict_of_ae (hrep n), ae_restrict_of_ae (hwv n),
          ae_restrict_mem hL.measurableSet] with x hx hy hxL
        simp only [Pi.sub_apply, ← hx, hy (hn hxL)]
      have hg : (gN n - g) =ᵐ[volume.restrict L]
          fun x => TauCeti.W1p.gradient (z n) x - TauCeti.W1p.gradient (w n) x := by
        filter_upwards [ae_restrict_of_ae (hwg n), ae_restrict_mem hL.measurableSet]
          with x hx hxL
        simp only [gN, Pi.sub_apply, hx (hn hxL)]
      rw [eLpNorm_congr_ae hv, eLpNorm_congr_ae hg]
      exact add_le_add (eLpNorm_w1p_sub_le (z n) (w n) L).1
        (eLpNorm_w1p_sub_le (z n) (w n) L).2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using henorm.add henorm)
      (Eventually.of_forall fun _ => bot_le) hbound

open TauCeti (Sobolev1JetLp W1p)

private theorem isWeakGradient_iff_on_bounded_opens
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsWeakGradient u g ↔ ∀ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      TauCeti.HasWeakFDerivOn volume Ω u (fun x => innerSL ℝ (g x)) := by
  rw [isWeakGradient_iff_hasWeakFDerivOn_top]
  refine ⟨fun h Ω _ => h.mono (le_top (a := Ω)), fun h => ?_⟩
  apply TauCeti.hasWeakFDerivOn_iff_locally.mpr
  intro x _
  exact ⟨⟨Metric.ball x 1, Metric.isOpen_ball⟩, Metric.mem_ball_self zero_lt_one,
    h _ Metric.isBounded_ball⟩

private theorem isClosed_weighted_weak_gradient
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) :
    IsClosed {J : Sobolev1JetLp (volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 |
      IsWeakGradient (Sobolev1JetLp.value J) (Sobolev1JetLp.gradient J)} := by
  simp_rw [isWeakGradient_iff_on_bounded_opens, Set.ofPred_forall]
  apply isClosed_iInter
  intro Ω
  apply isClosed_iInter
  intro hΩ
  obtain ⟨c, hc, hbound⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume
    hΩ.isCompact_closure hρ.continuousOn (fun x _ => hpos x)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x => ENNReal.ofReal (ρ x)
  let Ωtop : Opens (EuclideanSpace ℝ (Fin d)) := ⊤
  have hsubset : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure (Ω : Set _) := subset_closure
  have hle : volume.restrict (Ω : Set _) ≤ c • μ.restrict (Ωtop : Set _) := by
    simpa only [Ωtop, Opens.coe_top, Measure.restrict_univ] using
      (Measure.restrict_mono_set volume hsubset).trans hbound
  let R : Sobolev1JetLp μ Ωtop 2 →L[ℝ] Sobolev1JetLp volume Ω 2 :=
    Lp.LpToLpOfMeasureLeSMul hc hle
  have hclosed := (TauCeti.w1pSubmodule volume Ω 2).isClosed.preimage R.continuous
  convert hclosed using 1
  ext J
  have hJ : R J =ᵐ[volume.restrict (Ω : Set _)] J :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hc hle J
  have hν := Measure.absolutelyContinuous_of_le_smul hle
  have hv : Sobolev1JetLp.value (R J) =ᵐ[volume.restrict (Ω : Set _)] Sobolev1JetLp.value J := by
    filter_upwards [Sobolev1JetLp.value_apply_ae (R J), hJ,
      hν.ae_eq (Sobolev1JetLp.value_apply_ae J)] with x hRx hx hJx
    rw [hRx, hx, hJx]
  have hg : Sobolev1JetLp.gradient (R J) =ᵐ[volume.restrict (Ω : Set _)]
      Sobolev1JetLp.gradient J := by
    filter_upwards [Sobolev1JetLp.gradient_apply_ae (R J), hJ,
      hν.ae_eq (Sobolev1JetLp.gradient_apply_ae J)] with x hRx hx hJx
    rw [hRx, hx, hJx]
  have hD : (fun x => innerSL ℝ (Sobolev1JetLp.gradient (R J) x)) =ᵐ[
      volume.restrict (Ω : Set _)] fun x => innerSL ℝ (Sobolev1JetLp.gradient J x) :=
    hg.mono fun _ hx => congrArg (innerSL ℝ) hx
  change TauCeti.HasWeakFDerivOn volume Ω (Sobolev1JetLp.value J)
    (fun x => innerSL ℝ (Sobolev1JetLp.gradient J x)) ↔ R J ∈ TauCeti.w1pSubmodule volume Ω 2
  rw [TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn,
    funext (Sobolev1JetLp.candidateWeakFDeriv_def (R J))]
  exact ⟨fun h => (h.congr_ae hv.symm).congr_ae_deriv hD.symm,
    fun h => (h.congr_ae hv).congr_ae_deriv hD⟩

private theorem isClosed_weighted_jet_vanishing
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed {J : Sobolev1JetLp (volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 |
      ∀ᵐ x ∂volume, x ∈ interior K → Sobolev1JetLp.value J x = 0} := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x => ENNReal.ofReal (ρ x)
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⊤
  have hν : volume ≪ μ.restrict (Ω : Set _) := by
    simpa only [Ω, Opens.coe_top, Measure.restrict_univ] using
      (absolutelyContinuous_withDensity_ofReal (μ := volume) hρ.measurable.aemeasurable
        (Eventually.of_forall hpos))
  have hμ : μ.restrict (Ω : Set _) ≪ volume :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  have hclosed := (Lp.isClosed_setOf_ae_notMem_imp_eq_zero
    (μ := μ.restrict (Ω : Set _)) (F := ℝ) (p := 2) (interior K)ᶜ).preimage
      (Sobolev1JetLp.valueL (Omega := Ω)).continuous
  convert hclosed using 1
  ext J
  simp only [mem_ofPred_eq, mem_preimage, Sobolev1JetLp.valueL_apply, mem_compl_iff, not_not]
  exact ⟨fun h => hμ.ae_le h, fun h => hν.ae_le h⟩

/-- For a continuous positive density, the Lebesgue weak-gradient relation and the condition
of vanishing almost everywhere on any set's interior are closed in the weighted `L²` space
of value-gradient pairs. The squared norm is the sum of the two squared component norms,
and the sum of the component norms lies between the pair norm and `√2` times that norm.
A weighted `L²` pair satisfies the weak-gradient relation exactly when it is represented in
unweighted `H¹` on each bounded open set. The Gibbs spaces `weightedH1`, `spaceVD`, and
`spaceVB` are complete and closed in `H1Jet`. -/
theorem weighted_weak_gradient_closed {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) :
    (IsClosed {J : Sobolev1JetLp (volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 |
      IsWeakGradient (Sobolev1JetLp.value J : EuclideanSpace ℝ (Fin d) → ℝ)
        (Sobolev1JetLp.gradient J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin d)),
      IsClosed {J : Sobolev1JetLp (volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
          (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 |
        ∀ᵐ x ∂volume, x ∈ interior K →
          (Sobolev1JetLp.value J : EuclideanSpace ℝ (Fin d) → ℝ) x = 0}) ∧
    (∀ J : Sobolev1JetLp (volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      ‖J‖ ^ 2 = (∫ x, ((Sobolev1JetLp.value J : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2
          ∂(volume.withDensity (fun x => ENNReal.ofReal (ρ x)))) +
        ∫ x, ‖(Sobolev1JetLp.gradient J : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) x‖ ^ 2
            ∂(volume.withDensity (fun x => ENNReal.ofReal (ρ x)))) ∧
    (∀ J : Sobolev1JetLp (volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      ‖J‖ ≤ ‖Sobolev1JetLp.value J‖ + ‖Sobolev1JetLp.gradient J‖ ∧
        ‖Sobolev1JetLp.value J‖ + ‖Sobolev1JetLp.gradient J‖ ≤ Real.sqrt 2 * ‖J‖) ∧
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemLp u 2 (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) →
      MemLp g 2 (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) →
      (IsWeakGradient u g ↔ ∀ Ω : Opens (EuclideanSpace ℝ (Fin d)),
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) → ∃ w : W1p volume Ω 2,
          (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set _)] u ∧
          (W1p.gradient w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
            volume.restrict (Ω : Set _)] g)) ∧
    ∀ (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1),
      CompleteSpace (weightedH1 V ε) ∧ CompleteSpace (spaceVD Tm ε) ∧
        CompleteSpace (spaceVB Tm ε) ∧ IsClosed (weightedH1 V ε : Set (H1Jet V ε)) ∧
        IsClosed (spaceVD Tm ε : Set (H1Jet V ε)) ∧
          IsClosed (spaceVB Tm ε : Set (H1Jet V ε)) := by
  refine ⟨⟨isClosed_weighted_weak_gradient hρ hpos, isClosed_weighted_jet_vanishing hρ hpos,
    ?_, ?_, ?_⟩, ?_⟩
  · intro J
    rw [Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← Lp.integral_norm_sq_eq_norm_sq (Sobolev1JetLp.value J),
      ← Lp.integral_norm_sq_eq_norm_sq (Sobolev1JetLp.gradient J)]
    simp only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs, sq_abs]
  · intro J
    refine ⟨Sobolev1JetLp.norm_le_norm_value_add_norm_gradient J, ?_⟩
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    exact add_sq_le
  · intro u g hu hg
    constructor
    · intro h
      have hloc := memH1LocOn_of_memLp_withDensity hρ hpos h hu hg ⊤
      intro Ω hΩ
      exact exists_w1p_on_relatively_compact hloc hΩ.isCompact_closure (subset_univ _)
    · intro h
      apply isWeakGradient_iff_on_bounded_opens.mpr
      intro Ω hΩ
      obtain ⟨w, hwv, hwg⟩ := h Ω hΩ
      exact ((W1p.hasWeakFDerivOn w).congr_ae hwv).congr_ae_deriv
        (hwg.mono fun _ hx => congrArg (innerSL ℝ) hx)
  · intro V Tm ε
    have hH : IsClosed (weightedH1 V ε : Set (H1Jet V ε)) :=
      isClosed_weighted_weak_gradient (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε)
    have hzero (K : Set (EuclideanSpace ℝ (Fin d))) :
        IsClosed (jetsVanishingOn V ε K : Set (H1Jet V ε)) :=
      isClosed_weighted_jet_vanishing (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε) K
    have hD : IsClosed (spaceVD Tm ε : Set (H1Jet V ε)) :=
      (hH.inter (hzero Tm.A)).inter (hzero Tm.B)
    have hB : IsClosed (spaceVB Tm ε : Set (H1Jet V ε)) := hH.inter (hzero Tm.B)
    exact ⟨hH.completeSpace_coe, hD.completeSpace_coe, hB.completeSpace_coe, hH, hD, hB⟩

/-! ## Piecewise affine compositions -/

private theorem mollified_deriv_tendsto {F : ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {t : ℝ}
    (hlin : ∃ a b : ℝ, ∀ᶠ s in 𝓝 t, F s = a * s + b) :
    Tendsto (fun n => deriv (convolution
      ((ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).normed volume) F
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) t) atTop (𝓝 (deriv F t)) := by
  obtain ⟨a, b, hab⟩ := hlin
  have heq : F =ᶠ[𝓝 t] fun s => a * s + b := hab
  have hD : ContinuousAt (fderiv ℝ F) t := by
    have hcd : ContDiff ℝ 1 (fun s : ℝ => a * s + b) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact (hcd.continuous_fderiv one_ne_zero).continuousAt.congr
      (heq.fderiv (𝕜 := ℝ)).symm
  have hmeas : AEStronglyMeasurable (fderiv ℝ F) (volume : Measure ℝ) :=
    (measurable_fderiv ℝ F).aestronglyMeasurable
  have hconv := ContDiffBump.convolution_tendsto_right (μ := (volume : Measure ℝ))
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
    (Eventually.of_forall fun _ : ℕ => hmeas) (hD.tendsto.comp tendsto_snd)
    (tendsto_const_nhds (x := t))
  have happ := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp hconv
  simpa only [Function.comp_def, ← hF.fderiv_normed_convolution,
    ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using happ

private theorem memLp_breakpoint_gradient {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {u : α → ℝ} {g : α → E} (hu : AEStronglyMeasurable u μ) (hg : MemLp g 2 μ)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (B : Finset ℝ) :
    MemLp (fun x => (if u x ∈ B then 0 else deriv F (u x)) • g x) 2 μ := by
  classical
  have hm : Measurable (fun t => if t ∈ B then (0 : ℝ) else deriv F t) :=
    Measurable.ite B.measurableSet measurable_const (measurable_deriv F)
  apply (hg.const_smul (L : ℝ)).of_le
    ((hm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable.smul hg.aestronglyMeasurable)
  filter_upwards with x
  change ‖(if u x ∈ B then (0 : ℝ) else deriv F (u x)) • g x‖ ≤ ‖(L : ℝ) • g x‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg L.coe_nonneg]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  split_ifs
  · simpa only [norm_zero] using L.coe_nonneg
  · exact norm_deriv_le_of_lipschitz hF

private theorem w1p_piecewise_affine_chain {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))]
    (w : TauCeti.W1p volume V 2) (F : ℝ → ℝ) (L : ℝ≥0)
    (hF : LipschitzWith L F) (B : Finset ℝ)
    (hlin : ∀ t : ℝ, t ∉ B → ∃ a b : ℝ, ∀ᶠ s in 𝓝 t, F s = a * s + b) :
    TauCeti.HasWeakFDerivOn volume V (F ∘ TauCeti.W1p.value w)
      (fun x => innerSL ℝ
        ((if TauCeti.W1p.value w x ∈ B then 0 else deriv F (TauCeti.W1p.value w x)) •
          TauCeti.W1p.gradient w x)) := by
  classical
  let ρ (n : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one n
  let Fn (n : ℕ) : ℝ → ℝ :=
    convolution ((ρ n).normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hFn (n : ℕ) : ContDiff ℝ 1 (Fn n) :=
    (ρ n).contDiff_normed_convolution hF.continuous.locallyIntegrable
  have hFnLip (n : ℕ) : LipschitzWith L (Fn n) := hF.normed_convolution (ρ n)
  have hbound (n : ℕ) (t : ℝ) : ‖deriv (Fn n) t‖₊ ≤ L :=
    show ‖deriv (Fn n) t‖ ≤ (L : ℝ) from norm_deriv_le_of_lipschitz (hFnLip n)
  let c (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if TauCeti.W1p.value w x ∈ B then 0 else deriv (Fn n) (TauCeti.W1p.value w x)
  let c₀ (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if TauCeti.W1p.value w x ∈ B then 0 else deriv F (TauCeti.W1p.value w x)
  have hzero : ∀ᵐ x ∂volume.restrict (V : Set _),
      TauCeti.W1p.value w x ∈ B → TauCeti.W1p.gradient w x = 0 := by
    have hz := (eventually_all_finset B).mpr fun b _ =>
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w b
    filter_upwards [hz] with x hx hxb
    exact hx _ hxb rfl
  have hweak (n : ℕ) : TauCeti.HasWeakFDerivOn volume V
      (fun x => Fn n (TauCeti.W1p.value w x))
      (fun x => innerSL ℝ (c n x • TauCeti.W1p.gradient w x)) := by
    apply (TauCeti.W1p.hasWeakFDerivOn_comp (by norm_num) (hFn n) (hbound n) w).congr_ae_deriv
    filter_upwards [hzero] with x hx
    dsimp only [c]
    by_cases hxb : TauCeti.W1p.value w x ∈ B
    · rw [ite_eq_left hxb, hx hxb, smul_zero, smul_zero]
    · rw [ite_eq_right hxb]
  have hmem := memLp_breakpoint_gradient (Lp.memLp (TauCeti.W1p.value w)).aestronglyMeasurable
    (Lp.memLp (TauCeti.W1p.gradient w)) hF B
  have hv : LocallyIntegrableOn (F ∘ TauCeti.W1p.value w) V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hF.comp_memLp_of_isFiniteMeasure (Lp.memLp (TauCeti.W1p.value w))).integrable
        (by norm_num)).locallyIntegrable
  have hg (v : EuclideanSpace ℝ (Fin d)) : LocallyIntegrableOn
      (fun x => innerSL ℝ (c₀ x • TauCeti.W1p.gradient w x) v) V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((((ContinuousLinearMap.apply ℝ ℝ v).comp (innerSL ℝ)).integrable_comp
        (hmem.integrable (by norm_num))).locallyIntegrable)
  -- The Lipschitz error bound gives convergence of the values in `L¹`.
  have hconv₁ : Tendsto (fun n => ∫⁻ x in (V : Set _),
      ‖Fn n (TauCeti.W1p.value w x) - F (TauCeti.W1p.value w x)‖ₑ) atTop (𝓝 0) := by
    have hVfin : volume (V : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
      simpa only [Measure.restrict_apply_univ] using
        (measure_ne_top (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) univ)
    have ht := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (L : ℝ))).mul hρ))
      (Or.inr hVfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, ENNReal.ofReal_zero, zero_mul] using ht)
      (fun _ => zero_le) fun n => ?_
    rw [← setLIntegral_const]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [dist_eq_norm] using hF.dist_normed_convolution_le (ρ n)
        (TauCeti.W1p.value w x))
  -- Zeroing the coefficients on `B` gives pointwise convergence at every value.
  have hcmeas (n : ℕ) : AEStronglyMeasurable (c n) (volume.restrict (V : Set _)) := by
    have hm : Measurable (fun t => if t ∈ B then (0 : ℝ) else deriv (Fn n) t) :=
      Measurable.ite B.measurableSet measurable_const (measurable_deriv (Fn n))
    exact (hm.comp_aemeasurable
      (Lp.memLp (TauCeti.W1p.value w)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hcM (n : ℕ) : ∀ᵐ x ∂volume.restrict (V : Set _), ‖c n x‖₊ ≤ L := by
    filter_upwards with x
    dsimp only [c]
    split_ifs
    · simp only [nnNorm_zero]; positivity
    · exact hbound n _
  have hlim : ∀ᵐ x ∂volume.restrict (V : Set _),
      Tendsto (fun n => c n x) atTop (𝓝 (c₀ x)) := by
    filter_upwards with x
    dsimp only [c, c₀]
    by_cases hxb : TauCeti.W1p.value w x ∈ B
    · simp only [ite_eq_left hxb]; exact tendsto_const_nhds
    · simp only [ite_eq_right hxb]
      exact mollified_deriv_tendsto hF (hlin _ hxb)
  have hconv₂ := TauCeti.tendsto_lintegral_enorm_smul_sub hcmeas
    (Lp.memLp (TauCeti.W1p.gradient w)).aestronglyMeasurable hcM hlim
    (((Lp.memLp (TauCeti.W1p.gradient w)).integrable (by norm_num)).2.ne)
    (g := fun _ => TauCeti.W1p.gradient w) (by simp)
  have henorm (v z : EuclideanSpace ℝ (Fin d)) :
      ‖innerSL ℝ v - innerSL ℝ z‖ₑ = ‖v - z‖ₑ := by
    rw [← map_sub, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]
  exact TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub hv hg hweak hconv₁
    (by simpa only [henorm] using hconv₂)

private theorem memH1LocOn_gradient_ae_zero_on_level
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemH1LocOn W u g) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))), u x = c → g x = 0 := by
  obtain ⟨V, hVc, hVW, _, hcover, _⟩ := W.exists_monotone_isCompact_closure_iUnion_eq
  rw [← hcover, ae_restrict_iUnion_iff]
  intro n
  obtain ⟨w, hwv, hwg⟩ := exists_w1p_on_relatively_compact hu (hVc n) (hVW n)
  filter_upwards [hwv, hwg,
    TauCeti.W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w c] with x hx hy hz hxc
  exact hy.symm.trans (hz (hx.trans hxc))

/-- Composing a local `H¹` function `u` with a Lipschitz scalar function `F` that is locally
affine off a finite set `B` preserves local `H¹`. The weak gradient is `deriv F (u x)` times
the weak gradient of `u` off those levels and zero on them. The weak gradient of `u` vanishes
almost everywhere on each level set of `u`. -/
theorem sobolev_piecewise_affine_chain {d : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hu : MemH1LocOn W u g)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) (B : Finset ℝ)
    (hlin : ∀ t : ℝ, t ∉ B → ∃ a b : ℝ, ∀ᶠ s in 𝓝 t, F s = a * s + b) :
    MemH1LocOn W (F ∘ u)
      (fun x => (if u x ∈ B then 0 else deriv F (u x)) • g x) ∧
      ∀ c : ℝ, ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))),
        u x = c → g x = 0 := by
  classical
  refine ⟨⟨?_, ?_⟩, memH1LocOn_gradient_ae_zero_on_level hu⟩
  · apply TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure.mpr
    intro V hVc hVW
    have : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.mpr
        ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    obtain ⟨w, hwv, hwg⟩ := exists_w1p_on_relatively_compact hu hVc hVW
    apply ((w1p_piecewise_affine_chain w F L hF B hlin).congr_ae
      (hwv.fun_comp F)).congr_ae_deriv
    filter_upwards [hwv, hwg] with x hx hy
    rw [hx, hy]
  · intro K hK hKW
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hmem := hu.2 K hK hKW
    exact ⟨hF.comp_memLp_of_isFiniteMeasure hmem.1,
      memLp_breakpoint_gradient hmem.1.aestronglyMeasurable hmem.2 hF B⟩

/-- On a smooth bounded domain `W`, the zero extension of a function in `H¹₀(W)` is in
`H¹(ℝᵈ)`. Its value and weak gradient agree almost everywhere with the zero extensions of
the original value and gradient. -/
theorem zero_extension_sobolev {d : ℕ} (W : Opens (EuclideanSpace ℝ (Fin d)))
    (hW : IsSmoothBoundedDomain (W : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.W1p0 volume W 2) :
    ∃ w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (W : Set (EuclideanSpace ℝ (Fin d))).indicator
            (TauCeti.W1p.value (u : TauCeti.W1p volume W 2) :
              EuclideanSpace ℝ (Fin d) → ℝ) ∧
        (TauCeti.W1p.gradient w :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
          (W : Set (EuclideanSpace ℝ (Fin d))).indicator
            (TauCeti.W1p.gradient (u : TauCeti.W1p volume W 2) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  let _ := hW
  ⟨TauCeti.W1p0.extendByZeroL le_top u, TauCeti.W1p0.value_extendByZeroL_top_ae u,
    TauCeti.W1p0.gradient_extendByZeroL_top_ae u⟩

end EyringKramer.Poisson

end
