/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Correctors.Algebra.JetDependence

/-!
# Saddle jet dependence of the capacity coefficients

The capacity coefficient of order `n` is determined by the saddle Taylor jets through
order `2 * n + 2`.
-/

public section

namespace EyringKramer

/-- If the saddle Taylor jets of two potentials agree through order `2 * n + 2`, then the
capacity coefficients of order `n` agree for any solutions of their canonical recursions. -/
theorem saddleCapCoeff_eq_of_jet_eq {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjet : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef)),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        capCoeff (saddleCorrectorData V hS) p hp n =
          capCoeff (saddleCorrectorData V' hS') p' hp' n := by
  obtain ⟨hS, hS', hfinite⟩ := capCoeff_eq_of_jet_eq n V V'
  refine ⟨hS, hS', ?_⟩
  intro p hp p' hp'
  obtain ⟨_, _, _, hcoeff⟩ := hfinite p hp p' hp'
  exact hcoeff hjet

end EyringKramer

end
