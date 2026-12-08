/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Poisson.Objects
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-! # The scalar weak equation for exterior variational solutions -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped RealInnerProductSpace ENNReal

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

-- Extracted from the Apache-2.0 `weak_elliptic_exterior` proof in ExteriorIntervals.
/-- An exterior variational identity is the scalar weak Gibbs equation on the open side. -/
theorem weak_elliptic_exterior {U : (EuclideanSpace ℝ (Fin d)) → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    {ε : Ioc (0 : ℝ) 1} {W : Opens (EuclideanSpace ℝ (Fin d))}
    {w : (EuclideanSpace ℝ (Fin d)) → ℝ}
    {g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hw : MemWeightedH1 U ε w g) (c : ℝ)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (W : Set (EuclideanSpace ℝ (Fin d)))ᶜ φ k →
      gibbsEnergy U ε g k =
        c * ∫ x, φ x ∂(gibbs U ε).restrict (W : Set (EuclideanSpace ℝ (Fin d)))) :
    Poisson.IsWeakEllipticSolution W (fun x => (ε : ℝ) * gibbsDensity U ε x)
      (fun x => c * gibbsDensity U ε x) w g := by
  let : IsLocallyFiniteMeasure (gibbs U ε) := isLocallyFiniteMeasure_gibbs hU.continuous ε
  have hρ := continuous_gibbsDensity hU.continuous ε
  have hμ : gibbs U ε = volume.withDensity (fun x => ENNReal.ofReal (gibbsDensity U ε x)) :=
    gibbs_eq_withDensity U ε
  have hρm := hρ.measurable.ennreal_ofReal
  have hρfin : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (gibbsDensity U ε x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨⟨IsWeakGradient.hasWeakFDerivOn hw.1 W, fun K hK _ => ?_⟩, ?_⟩
  · obtain ⟨C, hC, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hK
      hρ.continuousOn (fun x _ => gibbsDensity_pos U ε x)
    rw [← hμ] at hle
    exact ⟨hw.2.1.of_measure_le_smul hC hle, hw.2.2.of_measure_le_smul hC hle⟩
  · intro φ hφ hc hs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hφw : IsWeakGradient φ (gradient φ) :=
      Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hφ1.contDiffOn)
    have htest : MemWeightedH1ZeroOn U ε (W : Set (EuclideanSpace ℝ (Fin d)))ᶜ φ (gradient φ) :=
      ⟨⟨hφw, hφ.continuous.memLp_of_hasCompactSupport hc, hc.memLp_gradient hφ1⟩,
        ae_of_all _ fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))⟩
    have hlhs : (∫ x in (W : Set (EuclideanSpace ℝ (Fin d))), (ε : ℝ) * gibbsDensity U ε x *
        ⟪g x, gradient φ x⟫) = gibbsEnergy U ε g (gradient φ) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [TauCeti.gradient_of_notMem_tsupport (fun h => hx (hs h)),
          inner_zero_right, mul_zero])]
      rw [gibbsEnergy, hμ,
        integral_withDensity_eq_integral_toReal_smul hρm hρfin]
      simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U ε _).le, smul_eq_mul, mul_assoc]
      rw [integral_const_mul]
    rw [hlhs, he φ (gradient φ) htest, hμ,
      restrict_withDensity W.isOpen.measurableSet,
      integral_withDensity_eq_integral_toReal_smul hρm (ae_restrict_of_ae hρfin)]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U ε _).le, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]

end EyringKramer.Multiwell.Analytic

end
