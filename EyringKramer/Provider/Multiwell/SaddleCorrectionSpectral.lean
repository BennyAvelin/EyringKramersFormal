/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
import EyringKramer.Multiwell.LocalSaddle.SpectralCorrection

/-!
# Provider for `EyringKramer.Multiwell.saddleCorrection_eq_spectral`

The theorem `EyringKramer.Provider.Multiwell.saddleCorrection_eq_spectral` proves the statement
of `EyringKramer/Frozen/Thm/Multiwell/SaddleCorrectionSpectral.lean` exactly.
-/

public section

namespace EyringKramer.Provider.Multiwell

open EyringKramer.Multiwell Matrix

/-- The spectral expression for the first saddle correction in every precision eigenbasis. -/
theorem saddleCorrection_eq_spectral {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    ∃ F : SaddleFrame z,
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        ∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p),
        ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          (∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          saddleCorrection F p hp =
            s₀ ^ 2 / z.lam + (∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (z.lam + 2 * ν i))) +
              ∑ i, ∑ j, if i < j then
                4 * M i j ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) else 0 :=
  EyringKramer.Multiwell.LocalSaddle.saddle_correction_spectral z

end EyringKramer.Provider.Multiwell
