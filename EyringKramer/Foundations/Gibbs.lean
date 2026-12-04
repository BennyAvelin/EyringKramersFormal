/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Gibbs
public import EyringKramer.Frozen.Defs.IsNonnegPoissonSolution

/-!
# The noise parameter, the Gibbs density and the generator

Define the Gibbs density and the diffusion generator for noise `ε ∈ (0, 1]`.
The Gibbs measure and Lebesgue measure have the same null sets, which allows
almost-everywhere statements to pass between them.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-! ### The noise parameter -/

/-- The noise parameter is positive. -/
theorem noise_pos (ε : Ioc (0 : ℝ) 1) : 0 < (ε : ℝ) := ε.property.1

/-- The noise parameter is at most one. -/
theorem noise_le_one (ε : Ioc (0 : ℝ) 1) : (ε : ℝ) ≤ 1 := ε.property.2

/-- The noise parameter is nonzero. -/
theorem noise_ne_zero (ε : Ioc (0 : ℝ) 1) : (ε : ℝ) ≠ 0 := (noise_pos ε).ne'

/-! ### The Gibbs density -/

/-- The Gibbs density `ρ_ε(x) = e^{-U(x)/ε}` with respect to Lebesgue measure. -/
def gibbsDensity (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-V.U x / ε)

/-- The Gibbs density is positive at every point. -/
theorem gibbsDensity_pos (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsDensity V ε x :=
  Real.exp_pos _

/-- The Gibbs density is continuous. -/
theorem continuous_gibbsDensity (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    Continuous (gibbsDensity V ε) :=
  Real.continuous_exp.comp
    ((V.isEKPotential.smooth.continuous.neg).div_const _)

/-- The Gibbs measure is Lebesgue measure with density `ρ_ε`. -/
theorem gibbs_eq_withDensity (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    gibbs V ε = volume.withDensity fun x => ENNReal.ofReal (gibbsDensity V ε x) :=
  rfl

/-- The Gibbs measure is absolutely continuous with respect to Lebesgue measure. -/
theorem gibbs_absolutelyContinuous (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    gibbs V ε ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Lebesgue measure is absolutely continuous with respect to the Gibbs measure. -/
theorem volume_absolutelyContinuous_gibbs (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ gibbs V ε := by
  refine withDensity_absolutelyContinuous' ?_ (Eventually.of_forall fun x => ?_)
  · exact (ENNReal.measurable_ofReal.comp
      (continuous_gibbsDensity V ε).measurable).aemeasurable
  · simpa only [gibbsDensity, ← pos_iff_ne_zero, ENNReal.ofReal_pos] using
      gibbsDensity_pos V ε x

/-- Almost-everywhere statements for the Gibbs measure and for Lebesgue measure agree. -/
theorem ae_gibbs_iff (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂gibbs V ε, p x) ↔ ∀ᵐ x, p x :=
  ⟨fun h => volume_absolutelyContinuous_gibbs V ε h,
    fun h => gibbs_absolutelyContinuous V ε h⟩

/-- Equality almost everywhere is equivalent for the Gibbs and Lebesgue measures. -/
theorem ae_eq_gibbs_iff (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) {α : Type*}
    {f g : EuclideanSpace ℝ (Fin d) → α} :
    f =ᵐ[gibbs V ε] g ↔ f =ᵐ[volume] g :=
  ae_gibbs_iff V ε

/-! ### The generator -/

/-- The diffusion generator `L_ε f = ε Δf - ∇U · ∇f`. -/
def ekGenerator (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε : ℝ) * Δ f x - ⟪gradient V.U x, gradient f x⟫

/-- A nonnegative classical Poisson solution is continuous and nonnegative everywhere,
vanishes on `B`, and is `C²` with `-L_ε T = 1` on the complement of `B`. -/
theorem isNonnegPoissonSolution_iff {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNonnegPoissonSolution Tm ε T ↔
      Continuous T ∧ (∀ x ∈ Tm.B, T x = 0) ∧ ContDiffOn ℝ 2 T Tm.Bᶜ ∧
        (∀ x ∈ Tm.Bᶜ, ekGenerator V ε T x = -1) ∧ ∀ x, 0 ≤ T x :=
  Iff.rfl

/-- The Gibbs measure is locally finite. -/
instance isLocallyFiniteMeasure_gibbs (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    IsLocallyFiniteMeasure (gibbs V ε) := by
  rw [gibbs_eq_withDensity]
  exact IsLocallyFiniteMeasure.withDensity_ofReal (continuous_gibbsDensity V ε)

end EyringKramer

end
