/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Localization.Objects

/-!
# Dirichlet data for the multiwell Poisson problem

The path condition records the height loss in the compact coercivity estimate.
The Poisson predicates specify the weighted equation and the classical zero extension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

/-- A bounded open set with a smooth defining function at each boundary point.
The set may be disconnected, including in dimension one. -/
def IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧
    ∀ x ∈ frontier D, ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ x ∈ O ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        (∀ y ∈ O, gradient ψ y ≠ 0) ∧ (∀ y ∈ O, y ∈ D ↔ ψ y < 0)

/-- Every point can reach the interior of the zero set below its initial height plus
the height increment and arbitrarily small positive slack. -/
def HasHeightIncrement (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (J : ℝ) : Prop :=
  ∀ x (η : ℝ), 0 < η →
    ∃ y ∈ interior F, JoinedIn {z | U z < U x + J + η} x y

/-- The weak exterior Poisson equation on the weighted space with zero values on the target. -/
def IsVariationalPoisson (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (ε : Ioc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  MemWeightedH1ZeroOn U ε B u g ∧
    ∀ φ k, MemWeightedH1ZeroOn U ε B φ k →
      gibbsEnergy U ε g k = ∫ x, φ x ∂exteriorGibbs U ε B

/-- The continuous zero extension of a classical solution of the Poisson equation
with homogeneous Dirichlet data. -/
def IsZeroDirichletPoisson (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ε : Ioc (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous w ∧ EqOn w 0 Dᶜ ∧ ContDiffOn ℝ 2 w D ∧
    ∀ x ∈ D, -gibbsGenerator U ε w x = 1

/-- A one-sided weak inequality for the scalar drift operator, tested against nonnegative
smooth functions of compact support. -/
def IsWeakDriftSubsolution (W : Opens (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  Poisson.MemH1LocOn W u g ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ W → (∀ x, 0 ≤ φ x) →
      (∫ x in W, ⟪g x, gradient φ x⟫) + (∫ x in W, ⟪b x, g x⟫ * φ x) ≤
        ∫ x in W, f x * φ x

end EyringKramer.Multiwell.Analytic

end
