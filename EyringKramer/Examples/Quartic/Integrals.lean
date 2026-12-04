/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.QuarticPotential

/-!
# The two local integrals of the quartic double well

Interval radii lie in `(0, 1/2)`, a fixed
small-interval regime common to both phases. No positive quartic exponential
is integrated on the whole line. Gaussian integrals below contain polynomials only.
The inverse branch and its Jacobian have their actual domain `u < 1/2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory

namespace EyringKramer.Quartic

/-- The longitudinal double-well potential `(s² - 1)² / 4`. -/
def well (s : ℝ) : ℝ := (s ^ 2 - 1) ^ 2 / 4

/-- The exact longitudinal neck phase `1/4 - well s`. -/
def neckPhase (s : ℝ) : ℝ := 1 / 4 - well s

/-- The minimum substitution `u = t - t²/2`. -/
def minimumChange (t : ℝ) : ℝ := t - t ^ 2 / 2

/-- The inverse branch `1 - sqrt(1 - 2u)` of `minimumChange`, for `u < 1/2`. -/
def minimumInverse (u : Iio (1 / 2 : ℝ)) : ℝ := 1 - Real.sqrt (1 - 2 * (u : ℝ))

/-- The positive Jacobian `dt/du` on the same branch. -/
def minimumJacobian (u : Iio (1 / 2 : ℝ)) : ℝ := (Real.sqrt (1 - 2 * (u : ℝ)))⁻¹

/-- The finite Taylor coefficient of the Jacobian at zero. Derivatives are
taken within its natural open domain, without an off-domain extension choice. -/
def jacobianCoefficient (k : ℕ) : ℝ :=
  iteratedDerivWithin k (fun u : ℝ => (Real.sqrt (1 - 2 * u))⁻¹)
    (Iio (1 / 2 : ℝ)) 0 / (k.factorial : ℝ)

/-- The saddle integral of `exp(-neckPhase s / ε)` over `(-ℓ, ℓ)`. -/
def saddleIntegral (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ s in Ioo (-(ℓ : ℝ)) ℓ, Real.exp ((well s - 1 / 4) / ε)

/-- The minimum integral of `exp(-well (-1 + t) / ε)` over `(-ℓ, ℓ)`. -/
def minimumIntegral (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ t in Ioo (-(ℓ : ℝ)) ℓ, Real.exp (-well (-1 + t) / ε)

/-- The exact local capacity normalization for the quartic neck. -/
def capacityLeading (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  (ε : ℝ) * Real.exp (-1 / (4 * ε)) * Real.sqrt (2 * Real.pi * ε) / saddleIntegral ℓ ε

/-- Coefficient of `δ^k` in `exp(δ² x⁴/4)`, before integration. -/
def saddleWeightCoefficient (k : ℕ) (x : ℝ) : ℝ :=
  if Even k then x ^ (2 * k) / (4 ^ (k / 2) * ((k / 2).factorial : ℝ)) else 0

/-- Coefficient of `δ^k` in `exp(δ x³ - δ² x⁴/4)`, before integration. -/
def minimumWeightCoefficient (k : ℕ) (x : ℝ) : ℝ :=
  ∑ b ∈ Finset.range (k / 2 + 1),
    x ^ (3 * (k - 2 * b)) * (-x ^ 4 / 4) ^ b /
      (((k - 2 * b).factorial : ℝ) * (b.factorial : ℝ))

/-- The unevaluated normalized saddle coefficient at order `ε^n`. -/
def saddleCoefficient (n : ℕ) : ℝ :=
  ∫ x : ℝ, saddleWeightCoefficient (2 * n) x ∂gaussianReal 0 1

/-- The unevaluated normalized minimum coefficient after the exact substitution. -/
def minimumCoefficient (n : ℕ) : ℝ :=
  jacobianCoefficient (2 * n) * ∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 (1 / 2)

/-- The factorial coefficient `(4n)! / (16^n (2n)! n!)` of the normalized integrals. -/
def factorialCoefficient (n : ℕ) : ℝ :=
  (4 * n).factorial / (16 ^ n * ((2 * n).factorial : ℝ) * (n.factorial : ℝ))

/-- The finite convolution of the saddle and minimum factorial coefficients. -/
def convolutionCoefficient (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), factorialCoefficient k * factorialCoefficient (n - k)

end EyringKramer.Quartic

end
