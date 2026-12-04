/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Profile
public import EyringKramer.Correctors.Algebra.Frame
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Foundations.Gaussian
public import EyringKramer.Lib.Calculus.Taylor
public import EyringKramer.Lib.Gaussian.Density
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian

/-! # Finite local corrector formulas

The finite saddle profile and its current and energy polynomials are built from the corrector
profiles and weight coefficients. The weight uses the integral Taylor continuation at zero.
-/

@[expose] public noncomputable section

open MeasureTheory Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- The quadratic saddle potential `V₂(ξ) = ξᵀH_z ξ/2` in ambient coordinates, where `H_z` is the
Hessian of `V.U` at `V.z`. -/
def modelPotential (V : EKPotential d) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.z) ξ

/-- The saddle phase `F(ξ) = ξᵀS ξ/2` with positive definite precision `S = saddleAbsHessian V`. -/
def modelPhase (V : EKPotential d) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  quadraticPhase (saddleAbsHessian V) ξ

/-- The smooth weight `exp(-secondOrderRemainder V.U V.z t ξ)` is defined also at `t = 0` by the
integral Taylor remainder. -/
def weight (V : EKPotential d) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-secondOrderRemainder V.U V.z t ξ)

/-- The finite profile `Q_M(t, ξ)` sums `correctorProfile` through order `M` with weights `t^k`. -/
def profileSum (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), t ^ k * correctorProfile D p k ξ

/-- The integral of `exp(-modelPotential V)` times the square of the leading profile derivative
along the saddle axis. -/
def modelMass (V : EKPotential d) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-modelPotential V ξ) *
    leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2

/-- The current coefficient of order `l` sums `∇h_k` times the weight polynomial of order `l - k`
over `k ≤ l`, where `h_k` is `correctorProfile D p k`. -/
def current (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (l : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range (l + 1),
    eval (WithLp.ofLp ξ) (weightPoly D.P (l - k)) • gradient (correctorProfile D p k) ξ

/-- The exact difference between the weighted gradient of `profileSum` and the sum of `current`
through degree `M` with weights `t^l`. -/
def vectorRemainder (V : EKPotential d) (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  weight V t ξ • gradient (profileSum D p M t) ξ -
    ∑ l ∈ Finset.range (M + 1), t ^ l • current D p l ξ

/-- The coefficient of `t^l` in the formal product of the Taylor weight and the squared finite sum
of `correctorField`. Only pairs of profile orders `k, j ≤ M` with `k + j ≤ l` contribute. -/
def energyPolynomial (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (M l : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
    if k + j ≤ l then
      weightPoly D.P (l - k - j) * ∑ i, correctorField D p k i * correctorField D p j i
    else 0

/-- The mean of `energyPolynomial D p M (2 * n)` under the centered Gaussian with precision `D.S`.
-/
def energyCoeff (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (M n : ℕ) : ℝ :=
  gaussMean D.S D.posDef (energyPolynomial D p M (2 * n))

/-- If each corrector profile has the prescribed gradient at `ξ`, then the gradient of `profileSum`
there is the leading profile derivative times the sum of the vector fields `correctorField`,
evaluated at `ξ` and weighted by `t^k`. -/
theorem gradient_profileSum_eq (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ k, HasGradientAt (correctorProfile D p k)
      (leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ) ξ) :
    gradient (profileSum D p M t) ξ =
      leadingProfileDeriv D.lam ⟪D.e, ξ⟫ •
        ∑ k ∈ Finset.range (M + 1), t ^ k • evalVec (correctorField D p k) ξ := by
  let f := leadingProfileDeriv D.lam ⟪D.e, ξ⟫
  let R := fun k => evalVec (correctorField D p k) ξ
  suffices HasGradientAt (profileSum D p M t)
      (f • ∑ k ∈ Finset.range (M + 1), t ^ k • R k) ξ from this.gradient
  rw [hasGradientAt_iff_hasFDerivAt, Finset.smul_sum, map_sum]
  simp only [map_smul, smul_comm f (t ^ _) (R _)]
  apply HasFDerivAt.fun_sum
  intro k _
  simpa only [map_smul] using (hgrad k).hasFDerivAt.const_mul (t ^ k)

/-- If all corrector profiles have the prescribed gradients everywhere, the finite sum `profileSum`
is continuously differentiable. -/
theorem contDiff_profileSum (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) (t : ℝ)
    (hgrad : ∀ k ξ, HasGradientAt (correctorProfile D p k)
      (leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ) ξ) :
    ContDiff ℝ 1 (profileSum D p M t) := by
  let E := EuclideanSpace ℝ (Fin d)
  change ContDiff ℝ 1
    (fun ξ => ∑ k ∈ Finset.range (M + 1), t ^ k * correctorProfile D p k ξ)
  refine ContDiff.sum fun k _ => contDiff_const.mul ?_
  let F : E → E := fun ξ =>
    leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ
  have hF : Continuous F := by
    have hscalar : Continuous (fun ξ : E => leadingProfileDeriv D.lam ⟪D.e, ξ⟫) := by
      unfold leadingProfileDeriv
      fun_prop
    have hvec : Continuous (evalVec (correctorField D p k)) := by
      unfold evalVec
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
        (continuous_pi fun i =>
          (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1)
            (correctorField D p k i)).continuous)
    exact hscalar.smul hvec
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun ξ => InnerProductSpace.toDual ℝ E (F ξ),
      (InnerProductSpace.toDual ℝ E).continuous.comp hF,
      fun ξ => (hgrad k ξ).hasFDerivAt⟩

end EyringKramer.CorrectorAnalysis

end
