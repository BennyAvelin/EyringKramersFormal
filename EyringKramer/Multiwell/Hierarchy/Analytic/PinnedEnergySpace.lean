/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient
public import EyringKramer.Foundations.WeakGradient
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Multiwell.Spectral.Local.Sobolev
import EyringKramer.Poisson.Sobolev
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # The pinned Gibbs form domain

The form domain consists of Gibbs `L²` classes with a weak gradient and zero data on
the pinning set. The gradient is a linear map, and smooth bounded multipliers with
bounded gradients preserve the weighted Sobolev pairs. -/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise ScalarL2 VectorL2)

/-- Gibbs and volume have the same null sets, and pinning passes to the weighted L² classes. -/
theorem weighted_ae_and_pinned_representatives {d : ℕ} (U : MorsePotential d)
    (ε : Noise) (B : Set (Point d)) :
    (∀ p : Point d → Prop, (∀ᵐ x ∂gibbs U.U ε, p x) ↔ ∀ᵐ x ∂volume, p x) ∧
    (∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
      Spectral.DirichletGradient U ε B f g ↔ MemWeightedH1ZeroOn U.U ε B f g) ∧
    ∀ (f : Point d → ℝ) (g : Point d → Point d) (h : MemWeightedH1ZeroOn U.U ε B f g),
      Spectral.DirichletGradient U ε B (h.1.2.1.toLp f) (h.1.2.2.toLp g) := by
  have hU : Measurable U.U := U.smooth.continuous.measurable
  refine ⟨fun _ => ae_gibbs_iff hU ε, ?_, ?_⟩
  · intro f g
    exact ⟨fun h => ⟨⟨h.1, Lp.memLp f, Lp.memLp g⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · intro f g h
    have hf := (ae_eq_gibbs_iff hU ε).mp h.1.2.1.coeFn_toLp
    have hg := (ae_eq_gibbs_iff hU ε).mp h.1.2.2.coeFn_toLp
    refine ⟨h.1.1.congr_ae hf.symm hg.symm, ?_⟩
    filter_upwards [hf, h.2] with x hx hzero hxB
    exact hx.trans (hzero hxB)

/-- Quadratic confinement gives Gaussian domination and constant weighted Sobolev pairs. -/
theorem constant_weighted_pair {d : ℕ} (U : MorsePotential d) :
    ∃ (a b : ℝ), 0 < a ∧ ∀ ε : Noise, IsFiniteMeasure (gibbs U.U ε) ∧
      (∀ x : Point d, gibbsDensity U.U ε x ≤
        Real.exp (b / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) ∧
      (∀ c : ℝ, MemWeightedH1 U.U ε (fun _ => c) (0 : Point d → Point d)) ∧
      ∃ f : ScalarL2 U ε, f ≠ 0 ∧ Spectral.DirichletGradient U ε ∅ f 0 ∧
        (∀ᵐ x ∂gibbs U.U ε, f x = 1) ∧ Spectral.formEnergy U ε 0 = 0 := by
  obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
  refine ⟨a, b, ha, fun ε => ?_⟩
  have : IsFiniteMeasure (gibbs U.U ε) := Analytic.isFiniteMeasure_gibbs U ε
  have hU : Measurable U.U := U.smooth.continuous.measurable
  have hconst (c : ℝ) : MemWeightedH1 U.U ε (fun _ => c) (0 : Point d → Point d) := by
    refine ⟨?_, memLp_const c, MemLp.zero⟩
    apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    simpa only [gradient_fun_const, Pi.zero_apply] using
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤)
        (u := fun _ : Point d => c) contDiffOn_const)
  refine ⟨inferInstance, ?_, hconst, ?_⟩
  · intro x
    rw [gibbsDensity, ← Real.exp_add, Real.exp_le_exp]
    calc
      -U.U x / (ε : ℝ) ≤ -(a * ‖x‖ ^ 2 - b) / ε :=
        div_le_div_of_nonneg_right (neg_le_neg (hb x)) ε.property.1.le
      _ = b / ε + -(a / ε) * ‖x‖ ^ 2 := by ring
  · let f : ScalarL2 U ε := (hconst 1).2.1.toLp (fun _ => 1)
    have hf : (fun x => f x) =ᵐ[gibbs U.U ε] (fun _ => 1) :=
      (hconst 1).2.1.coeFn_toLp
    have hz : (fun x => (0 : VectorL2 U ε) x) =ᵐ[volume] (0 : Point d → Point d) :=
      (ae_eq_gibbs_iff hU ε).mp (Lp.coeFn_zero _ _ _)
    refine ⟨f, ?_, ?_, hf, ?_⟩
    · intro hzero
      have hzero' : (fun x => f x) =ᵐ[gibbs U.U ε] (0 : Point d → ℝ) := by
        rw [hzero]
        exact Lp.coeFn_zero _ _ _
      have hbad := (ae_eq_gibbs_iff hU ε).mp (hf.symm.trans hzero')
      obtain ⟨x, hx⟩ := hbad.exists
      exact one_ne_zero hx
    · refine ⟨(hconst 1).1.congr_ae ((ae_eq_gibbs_iff hU ε).mp hf).symm hz.symm, ?_⟩
      exact ae_of_all _ fun _ hx => hx.elim
    · rw [Spectral.formEnergy_eq_integral, Spectral.gibbs_eq_withDensity_exp,
        Lp.integral_norm_sq_eq_norm_sq]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]

/-- The subspace of Gibbs value classes with a weak gradient and zero data on the pin set. -/
def pinnedFormDomain {d : ℕ} (U : MorsePotential d) (ε : Noise) (B : Set (Point d)) :
    Submodule ℝ (ScalarL2 U ε) where
  carrier := {f | ∃ g : VectorL2 U ε, Spectral.DirichletGradient U ε B f g}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have hu := U.smooth.continuous.measurable
    have hs : (fun x => (0 : ScalarL2 U ε) x) =ᵐ[volume] (0 : Point d → ℝ) :=
      (ae_eq_gibbs_iff hu ε).mp (Lp.coeFn_zero _ _ _)
    have hv : (fun x => (0 : VectorL2 U ε) x) =ᵐ[volume] (0 : Point d → Point d) :=
      (ae_eq_gibbs_iff hu ε).mp (Lp.coeFn_zero _ _ _)
    exact ⟨IsWeakGradient.congr_ae isWeakGradient_zero hs.symm hv.symm,
      hs.mono fun _ hx _ => hx⟩
  add_mem' {f h} hf hh := by
    obtain ⟨g, hg⟩ := hf
    obtain ⟨k, hk⟩ := hh
    refine ⟨g + k, ?_⟩
    have hu := U.smooth.continuous.measurable
    have hs := (ae_eq_gibbs_iff hu ε).mp (Lp.coeFn_add f h)
    have hv := (ae_eq_gibbs_iff hu ε).mp (Lp.coeFn_add g k)
    have hw := IsWeakGradient.add hg.1 hk.1
    refine ⟨IsWeakGradient.congr_ae hw hs.symm hv.symm, ?_⟩
    filter_upwards [hs, hg.2, hk.2] with x hx hfx hhx hB
    exact hx.trans (by simp [hfx hB, hhx hB])
  smul_mem' a f hf := by
    obtain ⟨g, hg⟩ := hf
    refine ⟨a • g, ?_⟩
    have hu := U.smooth.continuous.measurable
    have hs := (ae_eq_gibbs_iff hu ε).mp (Lp.coeFn_smul a f)
    have hv := (ae_eq_gibbs_iff hu ε).mp (Lp.coeFn_smul a g)
    have hw := IsWeakGradient.const_smul hg.1 a
    refine ⟨IsWeakGradient.congr_ae hw hs.symm hv.symm, ?_⟩
    filter_upwards [hs, hg.2] with x hx hfx hB
    exact hx.trans (by simp [hfx hB])

/-- The pinned form domain has a unique linear weak gradient, with its Gibbs L² energy. -/
theorem pinnedFormDomain_gradient {d : ℕ} (U : MorsePotential d) (ε : Noise)
    (B : Set (Point d)) :
    ∃! G : pinnedFormDomain U ε B →ₗ[ℝ] VectorL2 U ε,
      (∀ f : pinnedFormDomain U ε B, ∀ g : VectorL2 U ε,
        Spectral.DirichletGradient U ε B f.val g ↔ g = G f) ∧
      ∀ f : pinnedFormDomain U ε B,
        Spectral.formEnergy U ε (G f) = (ε : ℝ) * ‖G f‖ ^ 2 := by
  classical
  choose G hG using fun f : pinnedFormDomain U ε B => f.property
  have hU : Measurable U.U := U.smooth.continuous.measurable
  have huniq (f : pinnedFormDomain U ε B) (g : VectorL2 U ε)
      (hg : IsWeakGradient (fun x => f.val x) (fun x => g x)) : g = G f := by
    apply Lp.ext
    exact (ae_eq_gibbs_iff hU ε).mpr
      (Spectral.Interfaces.isWeakGradient_unique f.val g (G f) hg (hG f).1)
  have hlinear (f h : pinnedFormDomain U ε B) (a b : ℝ) :
      IsWeakGradient (fun x => (a • f.val + b • h.val) x)
        (fun x => (a • G f + b • G h) x) := by
    have hf := (ae_eq_gibbs_iff hU ε).mp
      ((Lp.coeFn_add (a • f.val) (b • h.val)).trans
        ((Lp.coeFn_smul a f.val).add (Lp.coeFn_smul b h.val)))
    have hg := (ae_eq_gibbs_iff hU ε).mp
      ((Lp.coeFn_add (a • G f) (b • G h)).trans
        ((Lp.coeFn_smul a (G f)).add (Lp.coeFn_smul b (G h))))
    exact (Spectral.Interfaces.isWeakGradient_linear_combination
      f.val h.val (G f) (G h) (hG f).1 (hG h).1 a b).congr_ae hf.symm hg.symm
  let T : pinnedFormDomain U ε B →ₗ[ℝ] VectorL2 U ε :=
    { toFun := G
      map_add' := by
        intro f h
        apply (huniq (f + h) (G f + G h) _).symm
        simpa only [one_smul, Submodule.coe_add] using hlinear f h 1 1
      map_smul' := by
        intro a f
        apply (huniq (a • f) (a • G f) _).symm
        simpa only [zero_smul, add_zero, Submodule.coe_smul] using hlinear f f a 0 }
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro f g
    exact ⟨fun hg => huniq f g hg.1, fun hg => hg ▸ hG f⟩
  · intro f
    rw [Spectral.formEnergy_eq_integral, Spectral.gibbs_eq_withDensity_exp,
      Lp.integral_norm_sq_eq_norm_sq]
  · intro S hS
    apply LinearMap.ext
    intro f
    exact (hS.1 f (T f)).mp (hG f) |>.symm

/-- A Gibbs-weighted Sobolev pair has local volume `H¹` regularity with the same gradient. -/
theorem weightedPair_volumeLocalH1 {d : ℕ} (U : MorsePotential d) (ε : Noise)
    (f : Point d → ℝ) (g : Point d → Point d) (h : MemWeightedH1 U.U ε f g) :
    IsWeakGradient f g ∧ Poisson.MemH1LocOn ⊤ f g := by
  have hlocal := Spectral.Interfaces.weighted_H1_local U.U U.smooth (ε : ℝ)
    ε.property.1 f g h.1 h.2.1 h.2.2
  exact ⟨hlocal.1, Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hlocal.1,
    fun K hK _ => hlocal.2 K hK⟩

/-- Bounded smooth multipliers with bounded gradient preserve Gibbs-weighted Sobolev pairs. -/
theorem weightedPair_smoothMultiplier {d : ℕ} (U : MorsePotential d) (ε : Noise)
    (χ f : Point d → ℝ) (g : Point d → Point d) (hf : MemWeightedH1 U.U ε f g)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hbound : ∃ C : ℝ, ∀ x, |χ x| ≤ C ∧ ‖gradient χ x‖ ≤ C) :
    MemWeightedH1 U.U ε (fun x => χ x * f x)
      (fun x => χ x • g x + f x • gradient χ x) := by
  obtain ⟨C, hC⟩ := hbound
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (gibbsDensity U.U ε) := (U.smooth.neg.div_const _).exp
  have hμ : (volume.withDensity (fun x => ENNReal.ofReal (gibbsDensity U.U ε x))).restrict
      (⊤ : TopologicalSpace.Opens (Point d)) = gibbs U.U ε := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, gibbs_eq_withDensity]
  have hproduct := Spectral.weighted_smooth_multiplier ⊤ (gibbsDensity U.U ε)
    hρ.contDiffOn (fun x _ => gibbsDensity_pos U.U ε x) f g
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hf.1)
    (hμ.symm ▸ hf.2.1) (hμ.symm ▸ hf.2.2) χ hχ.contDiffOn C (fun x _ => hC x)
  exact ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hproduct.1, hμ ▸ hproduct.2⟩

end EyringKramer.Multiwell.Hierarchy

end
