/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.Admissibility
import EyringKramer.Correctors.Analysis.Residual
import EyringKramer.Correctors.Analysis.EnergyExpansion

/-! # The global corrector

The global trial is admissible for capacity. Its squared pairing against unit-energy tests is
small, and its normalized energy has a finite expansion with coefficients `energyCoeff`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

/-- For each corrector sequence and order `M`, `trial` and `trialGradient` are admissible for
capacity at every `0 < ε ≤ 1`. The squared pairing with any test in `MemVD` of energy at most one
is bounded by a constant times `ε^(M+1) * saddleK V ε`. The energy divided by `saddleK V ε` has the
degree `M` expansion with coefficients `energyCoeff` and error `O(ε^(M+1))` as `ε` decreases to
zero. -/
theorem global_corrector {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ,
      ∃ (u : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
        (g : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        u = trial Z χs χy (saddleCorrectorData V hS) p M ∧
        g = trialGradient Z χs χy (saddleCorrectorData V hS) p M ∧
        (∀ ε : Ioc (0 : ℝ) 1, IsCapacityAdmissible Tm ε (u ε) (g ε)) ∧
        (∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
          ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
            (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            MemVD Tm ε v w → energyForm V ε w w ≤ 1 →
            |energyForm V ε (g ε) w| ^ 2 ≤
              C * (ε : ℝ) ^ (M + 1) * saddleK V ε) ∧
        (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |energyForm V ε (g ε) (g ε) / saddleK V ε -
            (∑ n ∈ Finset.range (M + 1),
              energyCoeff (saddleCorrectorData V hS) p M n * (ε : ℝ) ^ n)| ≤
            C * (ε : ℝ) ^ (M + 1)) := by
  obtain ⟨hS, hadmissible⟩ := trial_admissible V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hresidual⟩ := trial_residual V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, henergy⟩ := trial_energy_expansion V Tm r hN ς hς q hq Z χs χy hχ
  refine ⟨hS, fun p hp M => ?_⟩
  exact ⟨trial Z χs χy (saddleCorrectorData V hS) p M,
    trialGradient Z χs χy (saddleCorrectorData V hS) p M,
    rfl, rfl, fun ε => (hadmissible p hp M ε).1, hresidual p hp M, henergy p hp M⟩

end EyringKramer.CorrectorAnalysis
