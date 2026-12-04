/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.CorrectorData`

Algebraic data for polynomial correctors: a positive scalar, a unit direction, a
positive-definite Gaussian precision matrix, and a sequence of polynomials.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- Generic algebraic data for the polynomial corrector calculus: `λ > 0`, a unit vector `e`
(`σ = e · ξ`), a positive-definite precision matrix `S` and polynomials `P_j`. These data need
not come from a potential: no relation between `S`, `e` and `λ` and no homogeneity of `P_j` is
required. The saddle data `saddleCorrectorData V h` are built from the potential, with
`S = D²U(z) + 2λeeᵀ = diag(λ, Q)` and `P_j` the Taylor jets at `z`. -/
structure CorrectorData (d : ℕ) where
  lam : ℝ
  e : EuclideanSpace ℝ (Fin d)
  S : Matrix (Fin d) (Fin d) ℝ
  P : ℕ → MvPolynomial (Fin d) ℝ
  lam_pos : 0 < lam
  norm_e : ‖e‖ = 1
  posDef : S.PosDef

end EyringKramer

end
