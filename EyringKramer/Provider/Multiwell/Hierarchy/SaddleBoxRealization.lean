/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData

import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ModifiedPotential
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Realization
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.RealizedFrame

/-!
# Realization at a common saddle height

A modified potential agrees with the original near the saddle boxes and outside a
compact set, so that box geometry, energies and conductances are preserved.
-/

set_option autoImplicit false

public section

open MeasureTheory Set EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy
open scoped RealInnerProductSpace

namespace EyringKramer.Provider.Multiwell.Hierarchy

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
        ∀ ε κ, (∃ q, IsLocalSaddleConductance N ε q κ) ↔ IsSaddleConductance N' ε κ := by
  obtain ⟨V, L, W, K, hH, hW, hboxes, hagree, hK, hoff, hcrit, hhess⟩ :=
    exists_modified_common_height B H
  obtain ⟨A', _, hmin, havoid⟩ :=
    exists_fresh_minimum_balls_avoiding_boxes B H L hH hcrit hhess
  refine ⟨V, L, A', W, K, hH, hW, hagree, hK, hoff, hcrit, hhess, hmin, ?_⟩
  intro z hz
  dsimp only
  let N := B.boxes z
  have hsub : closure N.domain ⊆ W := fun _ hx =>
    hboxes (mem_iUnion_of_mem ⟨z, hz⟩ hx)
  have hheight : L.H = U.U (separatingSaddlePoint z).val := hH.trans hz.symm
  obtain ⟨a, F, hpos, he, hlam, hprecision, hjet, _⟩ :=
    exists_realized_saddle_frame N L hheight W hW hsub hagree
  obtain ⟨N', hr, hp, hd, _, hquad, hlift, hlocal, _⟩ :=
    exists_realized_saddle_box_same_coordinates N a hpos he hlam hprecision hheight W hW
      hsub hagree
  have hprofile (x : EuclideanSpace ℝ (Fin d)) :
      N'.p (⟪x - a.val, a.axis⟫) =
        N.p (⟪x - z.val, (saddleGeometry (separatingSaddlePoint z)).1⟫) :=
    (LocalSaddle.lifting_apply N' x).symm.trans (hlift x)
  refine ⟨hsub, havoid ⟨z, hz⟩, a, N', F, hpos, he, hlam, hprecision, hjet, hr, hp, hd,
    hquad, hprofile, ?_, realized_saddle_box_attainment_iff N a N' hd (funext hlift) hlocal⟩
  intro ε f
  rw [funext hprofile]
  let g := fun x =>
    gradient (fun y => N.p (⟪y - z.val, (saddleGeometry (separatingSaddlePoint z)).1⟫)) x + f x
  have hpair := (realized_saddle_box_functional_eq N a N' hd (funext hlift) hlocal ε).2.2 g g
  simp only [real_inner_self_eq_norm_sq] at hpair
  exact congrArg ((ε : ℝ) * ·) hpair

end EyringKramer.Provider.Multiwell.Hierarchy

end
