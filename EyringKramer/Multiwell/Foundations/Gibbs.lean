/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import Mathlib.Tactic.Ring

/-!
# Unnormalized Gibbs density, generator and energy

The definitions take the potential as a function. Smoothness and confinement enter the
results that use them. The formulas extend the two-well Gibbs and weighted Sobolev definitions.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Multiwell

variable {d : ℕ}

/-- The unnormalized Gibbs density with respect to Lebesgue measure. -/
def gibbsDensity (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-U x / ε)

/-- Lebesgue measure weighted by the unnormalized Gibbs density. -/
def gibbs (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (gibbsDensity U ε x)

/-- The Gibbs measure of the exterior of a closed target, viewed as a measure on the ambient
space. -/
def exteriorGibbs (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (B : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (gibbs U ε).restrict Bᶜ

/-- The generator on scalar functions for potential `U` and noise `ε`. -/
def gibbsGenerator (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε : ℝ) * Δ f x - ⟪gradient U x, gradient f x⟫

/-- The real Gibbs energy pairing of gradient fields, including the factor `ε`. -/
def gibbsEnergy (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε : ℝ) * ∫ x, ⟪g x, k x⟫ ∂gibbs U ε

/-- The real Gibbs energy pairing restricted to a set, including the factor `ε`. -/
def gibbsEnergyOn (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (s : Set (EuclideanSpace ℝ (Fin d)))
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε : ℝ) * ∫ x in s, ⟪g x, k x⟫ ∂gibbs U ε

/-- The Gibbs density is strictly positive. -/
theorem gibbsDensity_pos (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsDensity U ε x :=
  Real.exp_pos _

/-- A continuous potential has continuous Gibbs density. -/
theorem continuous_gibbsDensity {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Continuous U)
    (ε : Ioc (0 : ℝ) 1) : Continuous (gibbsDensity U ε) :=
  Real.continuous_exp.comp (hU.neg.div_const _)

/-- The Gibbs measure is Lebesgue measure with the unnormalized Gibbs density. -/
theorem gibbs_eq_withDensity (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1) :
    gibbs U ε = volume.withDensity fun x => ENNReal.ofReal (gibbsDensity U ε x) :=
  rfl

/-- The Gibbs measure vanishes on Lebesgue null sets. -/
theorem gibbs_absolutelyContinuous (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1) :
    gibbs U ε ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- For a measurable potential, Lebesgue measure vanishes on Gibbs null sets. -/
theorem volume_absolutelyContinuous_gibbs {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Measurable U) (ε : Ioc (0 : ℝ) 1) : volume ≪ gibbs U ε := by
  have hρ : Measurable (gibbsDensity U ε) :=
    Real.continuous_exp.measurable.comp (hU.neg.div_const _)
  refine withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hρ).aemeasurable ?_
  exact Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (gibbsDensity_pos U ε x)).ne'

/-- The Gibbs and Lebesgue almost-everywhere filters agree for measurable potentials. -/
theorem ae_gibbs_iff {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Measurable U)
    (ε : Ioc (0 : ℝ) 1) {p : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂gibbs U ε, p x) ↔ ∀ᵐ x ∂volume, p x :=
  ⟨fun h => volume_absolutelyContinuous_gibbs hU ε h,
    fun h => gibbs_absolutelyContinuous U ε h⟩

/-- The Gibbs and Lebesgue almost-everywhere equalities agree for measurable potentials. -/
theorem ae_eq_gibbs_iff {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Measurable U)
    (ε : Ioc (0 : ℝ) 1) {α : Type*} {f g : EuclideanSpace ℝ (Fin d) → α} :
    f =ᵐ[gibbs U ε] g ↔ f =ᵐ[volume] g :=
  ae_gibbs_iff hU ε

/-- A continuous potential gives a locally finite Gibbs measure. -/
theorem isLocallyFiniteMeasure_gibbs {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Continuous U)
    (ε : Ioc (0 : ℝ) 1) : IsLocallyFiniteMeasure (gibbs U ε) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_gibbsDensity hU ε)

/-- Restriction to the entire space gives the whole-space energy. -/
theorem gibbsEnergyOn_univ (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gibbsEnergyOn U ε univ g k = gibbsEnergy U ε g k := by
  rw [gibbsEnergyOn, gibbsEnergy, Measure.restrict_univ]

/-- The real Gibbs energy is symmetric in its gradient fields. -/
theorem gibbsEnergy_comm (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gibbsEnergy U ε g k = gibbsEnergy U ε k g := by
  simp only [gibbsEnergy, real_inner_comm]

/-- Expansion of the diagonal energy on the sum of two square-integrable gradients. -/
theorem gibbsEnergy_add_add_self (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    {g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (gibbs U ε)) (hk : MemLp k 2 (gibbs U ε)) :
    gibbsEnergy U ε (g + k) (g + k) =
      gibbsEnergy U ε g g + 2 * gibbsEnergy U ε g k + gibbsEnergy U ε k k := by
  have hgg := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U ε) g g hg hg).1
  have hgk := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U ε) g k hg hk).1
  have hkk := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U ε) k k hk hk).1
  have hsum : Integrable (fun x => ⟪g x, g x⟫ + 2 * ⟪g x, k x⟫) (gibbs U ε) :=
    hgg.add (hgk.const_mul 2)
  simp only [gibbsEnergy, Pi.add_apply, real_inner_add_add_self]
  rw [integral_add hsum hkk, integral_add hgg (hgk.const_mul 2), integral_const_mul]
  ring

end EyringKramer.Multiwell

end
