/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.DerivTensor

import EyringKramer.Provider.Multiwell.SaddleCorrectionSpectral
/-!
# `EyringKramer.Multiwell.saddleCorrection_eq_spectral`

The spectral expression for the first saddle correction, in every orthonormal eigenbasis
of the positive precision.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The spectral expression for the first saddle correction, in every orthonormal eigenbasis
of the positive precision. -/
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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.saddleCorrection_eq_spectral z
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
