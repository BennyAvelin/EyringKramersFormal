/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.Chart
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Foundations.WeakGradient
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Dual

/-! # Gluing a compact Sobolev patch

Extend `f - u` by zero from the open patch domain. Its weak derivative vanishes away from
`K` by uniqueness on `D \ K`, so Tau Ceti's compact-support extension theorem applies.
Compact support of the resulting value and almost-everywhere compact support of its gradient
then allow comparison with any continuous density.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

private theorem tau_to_weakGradient {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : TauCeti.HasWeakFDerivOn volume ⊤ u (fun x => innerSL ℝ (g x))) :
    IsWeakGradient u g := by
  refine ⟨locallyIntegrableOn_univ.1 hu.locallyIntegrableOn,
    locallyIntegrableOn_univ.1 hu.locallyIntegrableOn_gradient, ?_⟩
  intro φ hφ hφc v
  have h := (TauCeti.hasWeakLineDerivOn_iff
    hu.locallyIntegrableOn (hu.hasWeakLineDerivOn v).locallyIntegrableOn_deriv).1
    (hu.hasWeakLineDerivOn v) φ hφ hφc (subset_univ _)
  simpa only [DifferentiableAt.lineDeriv_eq_fderiv (hφ.differentiable (by simp only [ne_eq,
    WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]) _),
    smul_eq_mul, innerSL_apply_apply, real_inner_comm, mul_comm] using h

private theorem glue_weakGradient {d : ℕ}
    {D K : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D)
    {u f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g gF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g)
    (hf : HasWeakDifferentialOn f (fun x => innerSL ℝ (gF x)) D)
    (hagree : EqOn f u (D \ K)) :
    IsWeakGradient (u + D.indicator (f - u)) (g + D.indicator (gF - g)) := by
  have hd := ((hasWeakDifferentialOn_iff_hasWeakFDerivOn hD).mp hf).sub
    (hu.hasWeakFDerivOn ⟨D, hD⟩)
  have hz : ∀ᵐ x ∂volume.restrict D, x ∉ K → (f - u) x = 0 := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx hxK
    exact sub_eq_zero.2 (hagree ⟨hx, hxK⟩)
  let W : Opens (EuclideanSpace ℝ (Fin d)) := ⟨D \ K, hD.sdiff hK.isClosed⟩
  have hW : (f - u) =ᵐ[volume.restrict (W : Set _)] 0 := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    exact sub_eq_zero.2 (hagree hx)
  -- Uniqueness on the open collar makes the differential vanish away from `K`.
  have hder := ((hd.mono (show W ≤ ⟨D, hD⟩ from sdiff_subset)).congr_ae hW).ae_eq
    (TauCeti.hasWeakFDerivOn_zero (μ := volume) (Ω := W))
  have hdz : ∀ᵐ x ∂volume.restrict D, x ∉ K →
      ((fun x => innerSL ℝ (gF x)) - (fun x => innerSL ℝ (g x))) x = 0 := by
    have he := (ae_restrict_iff' W.isOpen.measurableSet).1 hder
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hD.measurableSet]
      with x hx hxD hxK
    exact hx ⟨hxD, hxK⟩
  have hext := hd.indicator_of_isCompact hK hKD hz hdz
  have hext' : TauCeti.HasWeakFDerivOn volume ⊤ (D.indicator (f - u))
      (fun x => innerSL ℝ (D.indicator (gF - g) x)) := by
    apply hext.congr_ae_deriv
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ D
      · simp only [Opens.coe_mk, indicator_of_mem hx, Pi.sub_apply, map_sub]
      · simp only [Opens.coe_mk, indicator_of_notMem hx, map_zero]
  exact hu.add (tau_to_weakGradient hext')

private theorem memLp_weighted_compact {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {v : EuclideanSpace ℝ (Fin d) → F} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) (hv : MemLp v 2 (volume.restrict S))
    (hz : ∀ᵐ x ∂volume, x ∉ S → v x = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w) :
    MemLp v 2 (volume.withDensity (fun x => ENNReal.ofReal (w x))) := by
  obtain ⟨C, hC⟩ := hS.bddAbove_image hw.continuousOn
  have hle : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) ≤
      ENNReal.ofReal C • volume.restrict S := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem w hx))
  have hvw : MemLp v 2
      ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict S) := by
    rw [restrict_withDensity hS.measurableSet]
    exact (hv.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have hi := (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 hvw
  apply hi.ae_eq
  apply (withDensity_absolutelyContinuous volume (fun x => ENNReal.ofReal (w x))).ae_le
  filter_upwards [hz] with x hx
  by_cases hxS : x ∈ S
  · simp only [indicator_of_mem hxS]
  · simp only [indicator_of_notMem hxS, hx hxS]

/-- A compactly supported, locally `H¹` function `u` can be replaced on a bounded open
domain `D` by an `H¹` function `f` that agrees with `u` off a compact subset of `D`.
The piecewise weak gradients give the global weak gradient. The resulting function
and gradient are square integrable against any smooth positive density, and the
function agrees with `u` outside `D`. -/
theorem weighted_h1_glue_compact_patch {d : ℕ}
    (D K : Set (EuclideanSpace ℝ (Fin d))) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g gF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu : IsWeakGradient u g)
    (hu2 : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      MemLp u 2 (volume.restrict L))
    (hg2 : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      MemLp g 2 (volume.restrict L))
    (huc : HasCompactSupport u)
    (hf : MemH1On f (fun x => innerSL ℝ (gF x)) D)
    (hagree : EqOn f u (D \ K)) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (_hwpos : ∀ x, 0 < w x) :
    IsWeakGradient (u + D.indicator (f - u)) (g + D.indicator (gF - g)) ∧
      MemLp (u + D.indicator (f - u)) 2
        (volume.withDensity (fun x => ENNReal.ofReal (w x))) ∧
      MemLp (g + D.indicator (gF - g)) 2
        (volume.withDensity (fun x => ENNReal.ofReal (w x))) ∧
      EqOn (u + D.indicator (f - u)) u Dᶜ := by
  have hDc : IsCompact (closure D) := hDb.isCompact_closure
  have huD : MemLp u 2 (volume.restrict D) :=
    (hu2 (closure D) hDc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hgD : MemLp g 2 (volume.restrict D) :=
    (hg2 (closure D) hDc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hgFD : MemLp gF 2 (volume.restrict D) := by
    simpa only [InnerProductSpace.toDualSymmL_apply,
      InnerProductSpace.toDual_symm_innerSL] using
      hf.2.2.continuousLinearMap_comp InnerProductSpace.toDualSymmL
  have hp : MemLp (D.indicator (f - u)) 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 (hf.2.1.sub huD)
  have hpG : MemLp (D.indicator (gF - g)) 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 (hgFD.sub hgD)
  let S := tsupport u ∪ closure D
  have hS : IsCompact S := huc.union hDc
  have hzG : ∀ᵐ x ∂volume, x ∉ tsupport u → g x = 0 := by
    have hz : ∀ᵐ x ∂volume, x ∉ tsupport u → innerSL ℝ (g x) = 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (hu.hasWeakFDerivOn ⊤).ae_eq_zero_of_notMem_tsupport
    filter_upwards [hz] with x hx hxu
    apply (innerSL_inj (𝕜 := ℝ)).1
    simpa only [map_zero] using hx hxu
  have hz : ∀ᵐ x ∂volume, x ∉ S → (u + D.indicator (f - u)) x = 0 := by
    apply Eventually.of_forall
    intro x hx
    have hxu : x ∉ tsupport u := fun h => hx (Or.inl h)
    have hxD : x ∉ D := fun h => hx (Or.inr (subset_closure h))
    simp only [Pi.add_apply, indicator_of_notMem hxD,
      image_eq_zero_of_notMem_tsupport hxu, add_zero]
  have hz' : ∀ᵐ x ∂volume, x ∉ S → (g + D.indicator (gF - g)) x = 0 := by
    filter_upwards [hzG] with x hx hxS
    have hxu : x ∉ tsupport u := fun h => hxS (Or.inl h)
    have hxD : x ∉ D := fun h => hxS (Or.inr (subset_closure h))
    simp only [Pi.add_apply, indicator_of_notMem hxD, hx hxu, add_zero]
  refine ⟨glue_weakGradient hD hK hKD hu hf.1 hagree,
    memLp_weighted_compact hS ((hu2 S hS).add (hp.restrict S)) hz hw.continuous,
    memLp_weighted_compact hS ((hg2 S hS).add (hpG.restrict S)) hz' hw.continuous, ?_⟩
  intro x hx
  simp only [Pi.add_apply, indicator_of_notMem hx, add_zero]

end EyringKramer

end
