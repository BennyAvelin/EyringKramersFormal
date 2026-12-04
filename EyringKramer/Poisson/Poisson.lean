/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Exhaustion
import EyringKramer.Poisson.Flux
import EyringKramer.Poisson.Regularity
import EyringKramer.Poisson.Variational
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Variational Poisson solutions and capacity averaging

The committor and the weak Poisson solution have continuous representatives. The latter is
the minimal nonnegative Poisson solution. The boundary averaging identity relates the two
solutions to capacity, and two-terminal coercivity bounds the weighted norm by the energy.
-/

public section

open MeasureTheory Set Topology

namespace EyringKramer.Poisson

/-- For each `ε ∈ (0, 1]`, there exist a continuous committor `h` valued in `[0, 1]`
and a continuous weak Poisson solution `T` satisfying `IsMeanHittingTime`. Both weak
solutions are unique in value and gradient Lebesgue-almost everywhere. A finite measure
concentrated on `frontier Tm.A` has mass `capacity Tm ε` and integrates `T` to the Gibbs
integral of `h`. For each `η > 0`, the Gibbs-weighted `L²` norm squared of a `MemVD`
function is at most `C ε⁻¹ exp(η / ε)` times its energy, with `C > 0` uniform in `ε`. -/
theorem poisson_variational_and_averaging {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    (∀ ε : Ioc (0 : ℝ) 1, ∃ h T : C(EuclideanSpace ℝ (Fin d), ℝ),
      ∃ g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCommittor Tm ε h g ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        (∀ (q : EuclideanSpace ℝ (Fin d) → ℝ)
          (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsCommittor Tm ε q w → q =ᵐ[volume] h ∧ w =ᵐ[volume] g) ∧
        IsWeakPoissonSolution Tm ε T k ∧
        (∀ (S : EuclideanSpace ℝ (Fin d) → ℝ)
          (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsWeakPoissonSolution Tm ε S w → S =ᵐ[volume] T ∧ w =ᵐ[volume] k) ∧
        IsMeanHittingTime Tm ε T ∧
        ∃ η : Measure (EuclideanSpace ℝ (Fin d)),
          IsFiniteMeasure η ∧ η (frontier Tm.A)ᶜ = 0 ∧
          η (frontier Tm.A) = capacity Tm ε ∧ (∫ x, T x ∂η) = ∫ x, h x ∂gibbs V ε) ∧
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVD Tm ε u g → (∫ x, (u x) ^ 2 ∂gibbs V ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)) * energyForm V ε g g := by
  refine ⟨?_, two_terminal_coercivity V Tm⟩
  intro ε
  obtain ⟨h₀, g, hh₀, hUnique, _⟩ := committor_exists_unique V Tm ε
  obtain ⟨h, hEq, hh, _⟩ := committor_smooth_representative V Tm ε h₀ g hh₀
  have hBounds : ∀ᵐ x ∂volume, 0 ≤ h x ∧ h x ≤ 1 :=
    (ae_gibbs_iff V ε).mp (committor_bounds V Tm ε h g hh)
  have hLower := (Continuous.ae_le_iff_le volume continuous_const h.continuous).mp
    (hBounds.mono fun _ hx => hx.1)
  have hUpper := (Continuous.ae_le_iff_le volume h.continuous continuous_const).mp
    (hBounds.mono fun _ hx => hx.2)
  obtain ⟨T₀, k, hT₀, tUnique⟩ := weak_poisson_exists_unique V Tm ε
  obtain ⟨T, tEq, hT, tNonneg⟩ := weak_poisson_classical_representative V Tm ε T₀ k hT₀
  refine ⟨h, T, g, k, hh, fun x => ⟨hLower x, hUpper x⟩, ?_, hT, ?_,
    ⟨tNonneg, weak_poisson_minimal V Tm ε T k hT⟩, capacity_averaging V Tm ε h g hh T k hT⟩
  · intro q w hq
    obtain ⟨hqEq, hwEq⟩ := hUnique q w hq
    exact ⟨hqEq.trans hEq.symm, hwEq⟩
  · intro S w hS
    obtain ⟨hSEq, hwEq⟩ := tUnique S w hS
    exact ⟨hSEq.trans tEq.symm, hwEq⟩

end EyringKramer.Poisson

end
