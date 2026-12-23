/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData

import EyringKramer.Provider.Multiwell.Hierarchy.SaddleBoxRealization
/-! # Realization at a common saddle height -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- At each separating saddle height there is a modified potential with the same critical points
and critical Hessians. It agrees with the original near the closed boxes at that height and
outside a compact set. Each box has a realization at the common height preserving its geometry,
profile, energy for every noise and vector field, and set of attainable conductances. -/
theorem saddleBoxRealization {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  ∃ (V : MorsePotential d) (L : CommonHeight V) (A' : MinimumBalls L)
    (W K : Set (EuclideanSpace ℝ (Fin d))),
    L.H = H.val ∧ IsOpen W ∧ EqOn V.U U.U W ∧ IsCompact K ∧ EqOn V.U U.U Kᶜ ∧
    (∀ x, fderiv ℝ V.U x = 0 ↔ fderiv ℝ U.U x = 0) ∧
    (∀ x, fderiv ℝ U.U x = 0 → hessianMatrix V.U V.smooth x = hessianMatrix U.U U.smooth x) ∧
    (∀ m : ↥A'.minima, V.U m.val ≠ L.H) ∧
    ∀ z : Saddle, U.U z.val = H.val →
      let N := B.boxes z
      let g := saddleGeometry (separatingSaddlePoint z)
      closure N.domain ⊆ W ∧
      (∀ m : ↥A'.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A'.radius m))) ∧
      ∃ (a : HeightSaddle L) (N' : SaddleBox a) (F : SaddleFrame a),
        a.val = z.val ∧ a.axis = g.1 ∧ a.lam = g.2.1 ∧ a.precision = g.2.2 ∧
        F.data.P = jet U.U U.smooth z.val ∧ N'.r = N.r ∧ N'.p = N.p ∧ N'.domain = N.domain ∧
        (∀ x, saddleQuadratics a x = localSaddleQuadratics (separatingSaddlePoint z) x) ∧
        (∀ x, N'.p (⟪x - a.val, a.axis⟫) = N.p (⟪x - z.val, g.1⟫)) ∧
        (∀ (ε : Ioc (0 : ℝ) 1) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          (ε : ℝ) * (∫ x in N'.domain,
            ‖gradient (fun y => N'.p (⟪y - a.val, a.axis⟫)) x + f x‖ ^ 2 *
              Real.exp (-V.U x / ε)) =
          (ε : ℝ) * (∫ x in N.domain,
            ‖gradient (fun y => N.p (⟪y - z.val, g.1⟫)) x + f x‖ ^ 2 *
              Real.exp (-U.U x / ε))) ∧
        ∀ ε κ, (∃ q, IsLocalSaddleConductance N ε q κ) ↔ IsSaddleConductance N' ε κ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.saddleBoxRealization B H
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
