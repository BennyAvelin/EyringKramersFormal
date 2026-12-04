/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Terminals
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Foundations.Gaussian

/-! # Data for the coupled example

The longitudinal profile and transverse coupling define the planar potential. The
local analysis uses a rectangle on which the potential equals its saddle polynomial
and a product Gaussian with variances `ε / a` and `ε / b`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- A smooth, strictly positive even multiplier satisfying the reciprocal formulas near
`0` and `1` and on `|s| ≥ 2`. -/
structure IsMultiplier (a α κ : ℝ) (θ : ℝ → ℝ) : Prop where
  /-- Smoothness of the multiplier. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) θ
  /-- Strict positivity at every point. -/
  positive : ∀ s, 0 < θ s
  /-- Evenness in the longitudinal coordinate. -/
  even : Function.Even θ
  /-- The reciprocal prescription near the saddle. -/
  near_zero : ∀ᶠ s in nhds 0, θ s = 1 / (1 - s ^ 2)
  /-- The reciprocal prescription near the right well. -/
  near_one : ∀ᶠ s in nhds 1, θ s = α / (a * s * (s + 1))
  /-- The reciprocal prescription on both tails. -/
  tail : ∀ s, 2 ≤ |s| → θ s = κ / (a * (s ^ 2 - 1))

/-- The integral of `a * t * (t² - 1) * θ t` from `1` to `s`,
so the profile has value zero at `1`. -/
def integratedProfile (a : ℝ) (θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, a * t * (t ^ 2 - 1) * θ t

/-- A smooth even profile with zero values at `±1`, positive height at `0`, and no
other critical points. It is exactly quadratic near each critical point and has
quadratic tails for `|s| ≥ 2`. -/
structure IsProfile (W : ℝ → ℝ) (a α κ : ℝ) : Prop where
  /-- Smoothness of the profile. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) W
  /-- Evenness in the longitudinal coordinate. -/
  even : Function.Even W
  /-- The normalized value at the right minimum. -/
  zero_one : W 1 = 0
  /-- The normalized value at the left minimum. -/
  zero_neg_one : W (-1) = 0
  /-- The saddle height is positive. -/
  height_pos : 0 < W 0
  /-- The exact quadratic formula at the saddle. -/
  near_zero : ∀ᶠ s in nhds 0, W s = W 0 - a * s ^ 2 / 2
  /-- The exact quadratic formula at the right minimum. -/
  near_one : ∀ᶠ s in nhds 1, W s = α * (s - 1) ^ 2 / 2
  /-- The exact quadratic formula at the left minimum. -/
  near_neg_one : ∀ᶠ s in nhds (-1), W s = α * (s + 1) ^ 2 / 2
  /-- The only critical points are the two minima and the saddle. -/
  critical : ∀ s, deriv W s = 0 ↔ s = -1 ∨ s = 0 ∨ s = 1
  /-- The common quadratic formula on both tails. -/
  tail : ∃ q : ℝ, ∀ s, 2 ≤ |s| → W s = κ * s ^ 2 / 2 + q

/-- A double-well profile with positive saddle curvature magnitude and positive
well and tail curvatures. -/
structure Profile where
  /-- The magnitude of the longitudinal curvature at the saddle. -/
  a : ℝ
  /-- The longitudinal curvature at either minimum. -/
  α : ℝ
  /-- The curvature on both tails. -/
  κ : ℝ
  /-- Positivity of the saddle parameter. -/
  a_pos : 0 < a
  /-- Positivity of the well curvature. -/
  α_pos : 0 < α
  /-- Positivity of the tail curvature. -/
  κ_pos : 0 < κ
  /-- The longitudinal potential. -/
  W : ℝ → ℝ
  /-- The profile formulas and critical-point characterization. -/
  spec : IsProfile W a α κ

/-- A smooth nonnegative cutoff with topological support in `(-1/2, 1/2)`,
equal to `s²` near zero. -/
structure Coupling where
  /-- The coupling cutoff function. -/
  φ : ℝ → ℝ
  /-- Smoothness of the cutoff. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  /-- Pointwise nonnegativity. -/
  nonneg : ∀ s, 0 ≤ φ s
  /-- The topological support is inside the prescribed interval. -/
  support : tsupport φ ⊆ Ioo (-(1 / 2 : ℝ)) (1 / 2)
  /-- The exact quadratic formula near zero. -/
  near_zero : ∀ᶠ s in nhds 0, φ s = s ^ 2

/-- The coupled potential `W(s) + b y²/2 + c φ(s) y²` in longitudinal and transverse
coordinates `s` and `y`. -/
def potential (W φ : ℝ → ℝ) (b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  W (x 0) + b * (x 1) ^ 2 / 2 + c * φ (x 0) * (x 1) ^ 2

/-- The point with longitudinal coordinate `s` and transverse coordinate `y`. -/
def point (s y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, y]

/-- The coefficient of `y²` in `‖∇U‖² / 4 - ΔU / 2` for the coupled potential `U`. -/
def confinementQuadratic (W φ : ℝ → ℝ) (b c s : ℝ) : ℝ :=
  (b + 2 * c * φ s) ^ 2 / 4 + c * deriv W s * deriv φ s / 2 -
    c * deriv (deriv φ) s / 2

/-- An admissible planar potential of the form `potential profile.W coupling.φ b c`,
with `b, c > 0`, minima at `(-1, 0)` and `(1, 0)`, and saddle at `(0, 0)`. -/
structure Model where
  /-- The longitudinal double-well profile. -/
  profile : Profile
  /-- The coupling cutoff. -/
  coupling : Coupling
  /-- The transverse quadratic coefficient. -/
  b : ℝ
  /-- The strength of the quartic coupling. -/
  c : ℝ
  /-- Positivity of the transverse coefficient. -/
  b_pos : 0 < b
  /-- Positivity of the coupling strength. -/
  c_pos : 0 < c
  /-- The resulting admissible two-dimensional potential. -/
  V : EKPotential 2
  /-- The physical-coordinate formula for the potential. -/
  potential_eq : V.U = potential profile.W coupling.φ b c
  /-- The location of the starting minimum. -/
  mA_eq : V.mA = point (-1) 0
  /-- The location of the target minimum. -/
  mB_eq : V.mB = point 1 0
  /-- The location of the saddle. -/
  z_eq : V.z = point 0 0

/-- A symmetric physical rectangle. -/
def rectangle (l t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| < l ∧ |x 1| < t}

/-- Points in the closed rectangle satisfy both weak coordinate bounds. -/
theorem closure_rectangle_bounds {l t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure (rectangle l t)) :
    |x 0| ≤ l ∧ |x 1| ≤ t := by
  apply closure_minimal (s := rectangle l t)
    (t := {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ l ∧ |x 1| ≤ t})
    (fun _ h => ⟨h.1.le, h.2.le⟩) ?_ hx
  exact (isClosed_le
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => |x 0|))
    continuous_const).inter (isClosed_le
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => |x 1|))
      continuous_const)

/-- A rectangle with positive half-widths whose closure has the exact saddle
polynomial. There the absolute mixed quartic is at most one eighth of
`a s²/2 + b y²/2`, and `c y² < a/2`. -/
def IsExactRectangle (M : Model) (l t : ℝ) : Prop :=
  0 < l ∧ 0 < t ∧ ∀ x ∈ closure (rectangle l t),
    M.V.U x = M.V.U M.V.z - M.profile.a * (x 0) ^ 2 / 2 +
      M.b * (x 1) ^ 2 / 2 + M.c * (x 0) ^ 2 * (x 1) ^ 2 ∧
    |M.c * (x 0) ^ 2 * (x 1) ^ 2| ≤
      (M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) / 8 ∧
    M.c * (x 1) ^ 2 < M.profile.a / 2

/-- A smooth even weight taking values in `[0, 1]` and equal to one near zero. -/
def IsEvenWeight (χ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
    Function.Even χ ∧ ∀ᶠ x in nhds 0, χ x = 1

/-- A compactly supported weight inside the fixed rectangle. -/
def IsEvenCutoff (D : Set (EuclideanSpace ℝ (Fin 2)))
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsEvenWeight χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D

/-- The centered product Gaussian at noise `0 < ε ≤ 1` with longitudinal variance
`ε / a` and transverse variance `ε / b`. -/
def productGaussian (M : Model) (ε : Ioc (0 : ℝ) 1) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian 0 (diagonal ![(ε : ℝ) / M.profile.a, (ε : ℝ) / M.b])

/-- The explicit local fourth-order polynomial. -/
def quarticPoly (c : ℝ) : MvPolynomial (Fin 2) ℝ := C c * X 0 ^ 2 * X 1 ^ 2

/-- The explicit polynomial `c/(a+b) * s * (y² + 1/a)` that inverts the model's saddle
Ornstein–Uhlenbeck operator on the longitudinal derivative of the quartic. -/
def inverseQuarticSource (a b c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (c / (a + b)) * X 0 * (X 1 ^ 2 + C (1 / a))

end EyringKramer.Sharpness

end
