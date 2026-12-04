/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.CorrectorData

/-!
# Local corrector profiles and the quadratic saddle generator

The local profiles use the longitudinal variable `σ = e · ξ`. The leading profile
is a Gaussian tail. At positive order `k` the profile is the tail derivative at `σ`
times the polynomial `p_k`. The model Hessian `S - 2λeeᵀ` gives the drift of the
quadratic generator.
-/

@[expose] public noncomputable section

open MeasureTheory Matrix MvPolynomial Set
open scoped Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The leading committor profile `q_0(σ) = √(λ/(2π)) ∫_σ^∞ e^{-λt²/2} dt`. -/
def leadingProfile (lam σ : ℝ) : ℝ :=
  Real.sqrt (lam / (2 * Real.pi)) * ∫ t in Set.Ioi σ, Real.exp (-(lam * t ^ 2 / 2))

/-- The signed Gaussian `f(σ) = -√(λ/(2π)) e^{-λσ²/2}`, the derivative of `leadingProfile`
for positive `λ`. -/
def leadingProfileDeriv (lam σ : ℝ) : ℝ :=
  -(Real.sqrt (lam / (2 * Real.pi)) * Real.exp (-(lam * σ ^ 2 / 2)))

/-- The local profiles `h_0 = q_0(σ)` and `h_k = f(σ) p_k` for `k ≥ 1`, `σ = e · ξ`. -/
def correctorProfile (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if k = 0 then leadingProfile D.lam ⟪D.e, ξ⟫
  else leadingProfileDeriv D.lam ⟪D.e, ξ⟫ * eval (WithLp.ofLp ξ) (p k)

/-- The differential operator `Δu - (Hξ) · ∇u`, the generator for the quadratic potential
`ξᵀHξ/2` when `H` is symmetric. -/
def quadGenerator (H : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ u ξ - ⟪WithLp.toLp 2 (H *ᵥ WithLp.ofLp ξ), gradient u ξ⟫

/-- The matrix `S - 2λeeᵀ` obtained by subtracting the longitudinal rank-one term from the
precision. For canonical saddle data it is the saddle Hessian `D²U(z)`. -/
def modelHessian (D : CorrectorData d) : Matrix (Fin d) (Fin d) ℝ :=
  D.S - (2 * D.lam) • vecMulVec (WithLp.ofLp D.e) (WithLp.ofLp D.e)

/-- For `λ > 0`, the Gaussian `e^{-λt²/2}` used in `leadingProfile` is integrable on `ℝ`. -/
theorem profile_gaussian_integrable {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t : ℝ => Real.exp (-(lam * t ^ 2 / 2))) := by
  have h := integrable_exp_neg_mul_sq (show 0 < lam / 2 by positivity)
  convert h using 1
  ext t
  congr 1
  ring

/-- For `λ > 0`, the Gaussian `e^{-λt²/2}` has unit mass after normalization by `√(λ/(2π))`. -/
theorem profile_gaussian_mass {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (lam / (2 * Real.pi)) *
      (∫ t : ℝ, Real.exp (-(lam * t ^ 2 / 2))) = 1 := by
  have heq : (fun t : ℝ => Real.exp (-(lam * t ^ 2 / 2))) =
      (fun t : ℝ => Real.exp (-(lam / 2) * t ^ 2)) := by
    ext t
    congr 1
    ring
  rw [heq, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have hprod : lam / (2 * Real.pi) * (Real.pi / (lam / 2)) = 1 := by
    field_simp
  rw [hprod, Real.sqrt_one]

/-- For `λ > 0`, the Gaussian tails satisfy `q_0(-x) + q_0(x) = 1` for every `x`. -/
theorem leadingProfile_reflect {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    leadingProfile lam (-x) + leadingProfile lam x = 1 := by
  have hi := profile_gaussian_integrable hlam
  have hn : (∫ t in Iic x, Real.exp (-(lam * t ^ 2 / 2))) =
      ∫ t in Ioi (-x), Real.exp (-(lam * t ^ 2 / 2)) := by
    calc
      _ = ∫ t in Iic x, Real.exp (-(lam * (-t) ^ 2 / 2)) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change Real.exp (-(lam * t ^ 2 / 2)) = Real.exp (-(lam * (-t) ^ 2 / 2))
        rw [neg_sq]
      _ = _ := integral_comp_neg_Iic x (fun t : ℝ => Real.exp (-(lam * t ^ 2 / 2)))
  unfold leadingProfile
  rw [← mul_add, ← hn,
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  exact profile_gaussian_mass hlam

end EyringKramer

end
