/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SeparatingSaddlePoint
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily

/-! # `EyringKramer.Multiwell.Hierarchy.SaddleBoxFamily` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Simultaneous fixed boxes and internal sublevels at the original separating heights. -/
structure SaddleBoxFamily {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) where
  boxes : ∀ z : {x : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U x},
    LocalSaddleBox (separatingSaddlePoint z)
  t : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H} → ℝ
  below_height : ∀ H, t H < H.val
  above_critical : ∀ H x, fderiv ℝ U.U x = 0 → U.U x < H.val → U.U x < t H
  above_balls : ∀ H, ∀ m : ↥(minima U), U.U m.val < H.val →
    Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < t H}
  above_level : ∀ H z, U.U z.val = H.val →
    closure (boxes z).domain ⊆ {x | t H < U.U x}
  disjoint : Pairwise fun z w => Disjoint (closure (boxes z).domain)
    (closure (boxes w).domain)
  avoids_balls : ∀ z, ∀ m : ↥(minima U),
    Disjoint (closure (boxes z).domain) (Metric.closedBall m.val (A.radius m))
  avoids_critical : ∀ z x, x ∈ closure (boxes z).domain →
    fderiv ℝ U.U x = 0 → x = z.val
  outward : ∀ z x, x ∈ closure (boxes z).domain →
    let a := separatingSaddlePoint z
    let (e, lam, _) := saddleGeometry a
    let u : ℝ := ⟪x - z.val, e⟫
    let gj := localSaddleQuadratics a x
    gj.2 ≤ 9 * gj.1 / 7 → u ≠ 0 →
    SignType.sign u * fderiv ℝ U.U x e ≤ -(7 / 8) * lam * |u|

end EyringKramer.Multiwell.Hierarchy

end
