/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers

/-! # The target and the continuum quadratic expressions

The target is the union of minimum balls selected by the grounded clusters.
The Rayleigh quotient divides the Gibbs gradient energy by the squared Gibbs L² norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The union of minimum balls whose centers lie in the grounded clusters. -/
def targetSet (A : MinimumBalls L) (D : Finset (Set (Point d))) : Set (Point d) :=
  ⋃ m : ↥A.minima, ⋃ _ : ∃ v ∈ D, m.val ∈ v, Metric.closedBall m.val (A.radius m)

/-- The target set equals the minimum-ball union used to certify compactness. -/
theorem targetSet_eq_closedBallUnion (A : MinimumBalls L) (D : Finset (Set (Point d))) :
    targetSet A D = EyringKramer.Multiwell.closedBallUnion Subtype.val A.radius
      {m | ∃ v ∈ D, m.val ∈ v} := rfl

/-- The exterior of the target union. -/
def exteriorSet (A : MinimumBalls L) (D : Finset (Set (Point d))) : Set (Point d) :=
  (targetSet A D)ᶜ

/-- A point is in the target exactly when it belongs to a minimum ball
whose center is in a grounded cluster. -/
theorem mem_targetSet (A : MinimumBalls L) (D : Finset (Set (Point d))) (x : Point d) :
    x ∈ targetSet A D ↔
      ∃ m : ↥A.minima, (∃ v ∈ D, m.val ∈ v) ∧ x ∈ Metric.closedBall m.val (A.radius m) := by
  simp only [targetSet, mem_iUnion, exists_prop]

/-- A point is in the exterior exactly when it lies outside the target set. -/
@[simp] theorem mem_exteriorSet (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (x : Point d) : x ∈ exteriorSet A D ↔ x ∉ targetSet A D := Iff.rfl

/-- The scalar squared mass in the unnormalized Gibbs measure. -/
def massSq (U : MorsePotential d) (ε : Noise) (f : ScalarL2 U ε) : ℝ :=
  ∫ x, (f x) ^ 2 ∂(EyringKramer.Multiwell.gibbs U.U ε)

/-- The Gibbs integral of the squared gradient norm multiplied by the noise. -/
def formEnergy (U : MorsePotential d) (ε : Noise) (g : VectorL2 U ε) : ℝ :=
  (ε : ℝ) * ∫ x, ‖g x‖ ^ 2 ∂(EyringKramer.Multiwell.gibbs U.U ε)

/-- The Rayleigh quotient of the supplied scalar and gradient classes. -/
def rayleighValue (U : MorsePotential d) (ε : Noise) (f : ScalarL2 U ε)
    (g : VectorL2 U ε) : ℝ := formEnergy U ε g / massSq U ε f

/-- The scalar squared mass is the integral of the square against the Gibbs measure. -/
theorem massSq_eq_integral (U : MorsePotential d) (ε : Noise) (f : ScalarL2 U ε) :
    massSq U ε f = ∫ x, (f x) ^ 2 ∂(EyringKramer.Multiwell.gibbs U.U ε) := rfl

/-- The form energy is the Gibbs integral of the squared gradient norm times the noise. -/
theorem formEnergy_eq_integral (U : MorsePotential d) (ε : Noise) (g : VectorL2 U ε) :
    formEnergy U ε g =
      (ε : ℝ) * ∫ x, ‖g x‖ ^ 2 ∂(EyringKramer.Multiwell.gibbs U.U ε) := rfl

/-- The squared-gradient energy equals the Gibbs pairing of the gradient with itself. -/
theorem formEnergy_eq_gibbsEnergy (U : MorsePotential d) (ε : Noise) (g : VectorL2 U ε) :
    formEnergy U ε g = EyringKramer.Multiwell.gibbsEnergy U.U ε g g := by
  simp only [formEnergy, EyringKramer.Multiwell.gibbsEnergy, real_inner_self_eq_norm_sq]

/-- The Gibbs pairing of a vector field with itself is nonnegative. -/
theorem gibbsEnergy_self_nonneg (U : MorsePotential d) (ε : Noise)
    (g : Point d → Point d) : 0 ≤ gibbsEnergy U.U ε g g :=
  mul_nonneg ε.property.1.le (integral_nonneg fun _ => real_inner_self_nonneg)

/-- The Rayleigh value is the form energy divided by the squared mass. -/
theorem rayleighValue_eq (U : MorsePotential d) (ε : Noise) (f : ScalarL2 U ε)
    (g : VectorL2 U ε) : rayleighValue U ε f g = formEnergy U ε g / massSq U ε f := rfl

end EyringKramer.Multiwell.Spectral

end
