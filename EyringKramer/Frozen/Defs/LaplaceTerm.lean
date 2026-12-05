/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.DerivTensor

/-!
# `EyringKramer.laplaceTerm`

The first Laplace correction of a smooth function at a point, as an explicit contraction of its
third and fourth derivative tensors with a covariance matrix.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The Laplace correction `G(x; C)` of a smooth `U` at `x` for a covariance matrix `C`, a
contraction of `T = D³U(x)` and `F = D⁴U(x)`: with `t_k = ∑_{ij} T_{ijk} C_{ij}`,
`G = (1/8) tᵀ C t + (1/12) ∑ T_{ijk} T_{lmn} C_{il} C_{jm} C_{kn}
  - (1/8) ∑ F_{ijkl} C_{ij} C_{kl}`.
For positive definite `C` it is the Gaussian mean `E[P₃²/2 - P₄]` under `N(0, C)`. -/
noncomputable def laplaceTerm {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let T : Fin d → Fin d → Fin d → ℝ := fun i j k => derivTensor U hU x 3 ![i, j, k]
  let F : Fin d → Fin d → Fin d → Fin d → ℝ := fun i j k l =>
    derivTensor U hU x 4 ![i, j, k, l]
  let t : Fin d → ℝ := fun k => ∑ i, ∑ j, T i j k * C i j
  (1 / 8) * ∑ k, ∑ l, t k * C k l * t l +
    (1 / 12) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
      T i j k * T l m n * C i l * C j m * C k n -
    (1 / 8) * ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * C i j * C k l

end EyringKramer

end
