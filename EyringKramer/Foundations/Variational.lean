/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Foundations.WeightedSobolev

/-!
# The committor and the variational Poisson solution

The committor minimizes the energy over the admissible class for capacity. The weak Poisson
solution lies in `𝒱_B` and satisfies the variational equation for every test function in that
space.
Both predicates use a function paired with its weak gradient.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The pair `(h, g)` is a committor if it is capacity admissible and its energy equals
`capacity Tm ε`. -/
def IsCommittor {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsCapacityAdmissible Tm ε h g ∧ energy V ε g = capacity Tm ε

/-- A weak Poisson solution `(T, g)` belongs to `𝒱_B` and satisfies
`energyForm V ε g w = ∫ v dμ_ε` for every pair `(v, w)` in `𝒱_B`. -/
def IsWeakPoissonSolution {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemVB Tm ε T g ∧
    ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemVB Tm ε v w → energyForm V ε g w = ∫ x, v x ∂gibbs V ε

/-- A committor is admissible for capacity. -/
theorem IsCommittor.isCapacityAdmissible {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hc : IsCommittor Tm ε h g) :
    IsCapacityAdmissible Tm ε h g :=
  hc.1

/-- The committor energy equals the capacity of the terminal pair. -/
theorem IsCommittor.energy_eq {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hc : IsCommittor Tm ε h g) :
    energy V ε g = capacity Tm ε :=
  hc.2

/-- A weak Poisson solution belongs to the Sobolev space `𝒱_B` with zero data on `B`. -/
theorem IsWeakPoissonSolution.memVB {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : IsWeakPoissonSolution Tm ε T g) : MemVB Tm ε T g :=
  hT.1

end EyringKramer

end
