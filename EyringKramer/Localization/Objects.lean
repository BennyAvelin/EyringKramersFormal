/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
public import EyringKramer.Frozen.Defs.WellMass

/-! # Objects for localization and relative flatness

Components, extensions by zero, logarithmic normalization, the weak drift equation,
and the graph of the killed form operator.
No operator, semigroup, cutoff, or solution is selected by these definitions.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Localization

variable {d : ℕ}

/-- The connected component of `{x | V.U x < b}` containing the starting minimum `V.mA`. -/
def wellSublevel (V : EKPotential d) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  connectedComponentIn {x | V.U x < b} V.mA

/-- The starting component of every strict potential sublevel is open. -/
theorem isOpen_wellSublevel (V : EKPotential d) (b : ℝ) : IsOpen (wellSublevel V b) :=
  (isOpen_lt V.isEKPotential.smooth.continuous continuous_const).connectedComponentIn

/-- The closure of `wellSublevel V b`; at regular levels above the starting minimum and below the
saddle, it is the component of `{x | V.U x ≤ b}` containing `V.mA`. -/
def closedWellSublevel (V : EKPotential d) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (wellSublevel V b)

/-- A smooth scalar cutoff valued in `[0, 1]`, equal to one on `(-∞, b]` and zero on `[a, ∞)`
for some `a < c`. -/
def IsScalarCutoff (b c : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, θ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t, t ≤ b → θ t = 1) ∧ ∃ a < c, ∀ t, a ≤ t → θ t = 0

/-- The function `θ ∘ V.U` on `wellSublevel V c`, extended by zero outside that component. -/
def wellCutoff (V : EKPotential d) (c : ℝ) (θ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (wellSublevel V c).indicator (fun y => θ (V.U y)) x

/-- The logarithm of the regularized Poisson solution. -/
def poissonLog (T : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (T x + δ)

/-- The exponential of the Lebesgue average of `poissonLog T δ` over `Q`. -/
def poissonLogScale (Q : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) : ℝ :=
  Real.exp (⨍ x in Q, poissonLog T δ x)

/-- The regularized solution `T x + δ` divided by the positive scale `poissonLogScale Q T δ`. -/
def normalizedPoisson (Q : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T x + δ) / poissonLogScale Q T δ

/-- Local weak equation `-Delta u + b dot grad u = f`, using the existing local H1 predicate and its
specified weak gradient. -/
def IsWeakDriftSolution (W : Opens (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Poisson.MemH1LocOn W u g ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
        (∫ x in W, ⟪g x, gradient φ x⟫) + (∫ x in W, ⟪b x, g x⟫ * φ x) =
          ∫ x in W, f x * φ x

/-- The killed measure. Its Lp classes live on the whole ambient measurable space; extensions by
zero are therefore written explicitly when whole-space norms are used. -/
def killedGibbs {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (gibbs V ε).restrict (Tm.A ∪ Tm.B)ᶜ

/-- The literal weak graph relation for the operator associated with `energyForm` on `MemVD`. It
assumes no closedness, density, self-adjointness, or existence theorem. -/
def IsDirichletOperator {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε)) : Prop :=
  ∀ x y : Lp ℝ 2 (killedGibbs Tm ε), (x, y) ∈ A.graph ↔
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        MemVD Tm ε u g ∧ x =ᵐ[killedGibbs Tm ε] u ∧
          ∀ v w, MemVD Tm ε v w →
            energyForm V ε g w = ∫ z, y z * v z ∂killedGibbs Tm ε

/-- The C0 semigroup with generator `-A`, stated on Mathlib operators without selecting one. The
graph equivalence specifies the entire generator domain, not only its action on a core. This is
the unbundled right-derivative characterization used by Tau Ceti. -/
def IsHeatSemigroup {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (P : ℝ≥0 → H →L[ℝ] H) : Prop :=
  P 0 = ContinuousLinearMap.id ℝ H ∧
    (∀ s t, P (s + t) = (P s).comp (P t)) ∧
      (∀ x, Continuous (fun t => P t x)) ∧
        ∀ x y : H, (x, y) ∈ A.graph ↔
          Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (P t x - x)) (𝓝[>] 0) (𝓝 (-y))

end EyringKramer.Localization

end
