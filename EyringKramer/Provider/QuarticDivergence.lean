/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.RecurrenceCoefficients
import EyringKramer.Examples.Quartic.RatioGrowth
import EyringKramer.Examples.Quartic.SeriesRadius
import EyringKramer.Examples.Quartic.TimeConvolution

/-!
# Divergence of the quartic mean-time series

Identify the mean-time coefficients with a factorial convolution and prove divergence
of the resulting power series at every nonzero real argument.
-/

public noncomputable section

namespace EyringKramer.Provider

/-- For `quarticPotential` with starting minimum `(-1, 0)`, the mean-time coefficients for
any saddle corrector sequence are the self-convolution of `(4k)! / (16^k (2k)! k!)`.
Their power series diverges at every nonzero real argument. -/
theorem quartic_divergence (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        (∀ n, timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n =
          ∑ k ∈ Finset.range (n + 1),
            ((4 * k).factorial / (16 ^ k * (2 * k).factorial * k.factorial) : ℝ) *
              ((4 * (n - k)).factorial /
                (16 ^ (n - k) * (2 * (n - k)).factorial * (n - k).factorial) : ℝ)) ∧
        ∀ x : ℝ, x ≠ 0 → ¬ Summable fun n =>
          timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n *
            x ^ n := by
  obtain ⟨hS, hHa, hCoeff⟩ := Quartic.recurrence_coefficients_eq_convolution V hU hA
  refine ⟨hS, hHa, fun p hp => ⟨?_, ?_⟩⟩
  · intro n
    exact (hCoeff p hp n).1
  · exact Quartic.not_summable_of_ratio_growth_and_domination Quartic.factorialCoefficient _
      (fun n => ((Quartic.mean_time_convolution V hU hA).1 n).1)
      Quartic.factorial_ratio_growth.2 (fun n => (hCoeff p hp n).2.1)

end EyringKramer.Provider

end
