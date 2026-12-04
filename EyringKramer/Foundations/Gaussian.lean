/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.GaussMean
public import EyringKramer.Frozen.Defs.CorrectorData
public import EyringKramer.Frozen.Defs.SaddleAbsHessian

/-!
# Gaussian measures with prescribed precision

Define the centered Gaussian with positive-definite precision `S` and identify polynomial
expectations with `gaussMean`. The saddle and starting-well Gaussians have precisions
`D²U(z) + 2λeeᵀ` and `D²U(m_a)`, respectively, where `-λ` and `e` are the negative
eigenvalue and its unit eigenvector at the saddle.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial ProbabilityTheory

namespace EyringKramer

variable {d : ℕ}

/-- The centered Gaussian measure on `ℝ^d` with positive-definite precision matrix `S`, that is,
covariance `S⁻¹`. -/
def gaussianOfPrecision (S : Matrix (Fin d) (Fin d) ℝ) (_hS : S.PosDef) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 S⁻¹

/-- The centered Gaussian of positive-definite precision has total mass one. -/
instance instIsProbabilityMeasureEuclideanSpaceRealFinGaussianOfPrecision
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    IsProbabilityMeasure (gaussianOfPrecision S hS) := by
  unfold gaussianOfPrecision
  infer_instance

/-- The polynomial Gaussian expectation is its integral against the centered Gaussian with the given
precision. -/
theorem gaussMean_eq_integral (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (q : MvPolynomial (Fin d) ℝ) :
    gaussMean S hS q = ∫ ξ, eval (WithLp.ofLp ξ) q ∂gaussianOfPrecision S hS :=
  rfl

/-- The centered Gaussian with the precision `D.S` of the corrector data. -/
def correctorGaussian (D : CorrectorData d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianOfPrecision D.S D.posDef

/-- The centered saddle Gaussian has precision `saddleAbsHessian V = D²U(z) + 2λeeᵀ`,
assumed positive definite. -/
def saddleGaussian (V : EKPotential d) (hS : (saddleAbsHessian V).PosDef) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianOfPrecision (saddleAbsHessian V) hS

/-- The centered Gaussian for the starting well has precision `D²U(m_a)`, assumed positive
definite. -/
def wellGaussian (V : EKPotential d)
    (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianOfPrecision (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa

end EyringKramer

end
