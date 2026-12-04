/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
public import EyringKramer.Poisson.RegularityGenerator

/-!
# Identifying the inhomogeneous Gibbs generator equation

A smooth weak solution with Gibbs density as forcing satisfies the pointwise generator
equation with right-hand side `-1`.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Laplacian

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- A smooth weak solution with coefficient `ε * gibbsDensity V ε` and forcing
`gibbsDensity V ε` on `W` satisfies `ekGenerator V ε q x = -1` at every `x ∈ W`. -/
theorem ekGenerator_eq_neg_one_of_isWeakEllipticSolution (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) (W : Opens 𝓔) {q : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q W)
    (hweak : IsWeakEllipticSolution W (fun x => (ε : ℝ) * gibbsDensity V ε x)
      (gibbsDensity V ε) q g) :
    ∀ x ∈ W, ekGenerator V ε q x = -1 := by
  intro x hx
  have heq := gibbsDensity_mul_ekGenerator_eq_neg_of_isWeakEllipticSolution V ε W hq
    (continuous_gibbsDensity V ε).continuousOn hweak x hx
  refine mul_left_cancel₀ (gibbsDensity_pos V ε x).ne' ?_
  simpa only [mul_neg, mul_one] using heq

end EyringKramer.Poisson

end
