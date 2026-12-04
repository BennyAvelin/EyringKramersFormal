/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Correctors.Algebra.SaddleJetDependence

/-!
# Dependence of capacity coefficients on saddle jets

The corrector recursion gives finite-jet dependence of the capacity coefficients.
-/

public section

namespace EyringKramer.Provider

/-- If two potentials have equal saddle jets through order `2 * n + 2`, then their
capacity coefficients of order `n` agree for any saddle corrector sequences. -/
theorem capCoeff_jetDependence {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjet : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef)),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        capCoeff (saddleCorrectorData V hS) p hp n =
          capCoeff (saddleCorrectorData V' hS') p' hp' n :=
  saddleCapCoeff_eq_of_jet_eq n V V' hjet

end EyringKramer.Provider

end
