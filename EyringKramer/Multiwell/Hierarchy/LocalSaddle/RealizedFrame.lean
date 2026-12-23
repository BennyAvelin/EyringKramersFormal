/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddlePrecision
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData

import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox

/-! # Agreement of the canonical saddle data under local potential agreement -/

public section

open Set Matrix
open scoped RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Hierarchy

/-- Open agreement of potentials preserves the entire canonical signed saddle geometry. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_saddle_axis_definition_agrees
    {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) {V : MorsePotential d}
    {L : CommonHeight V} (a : HeightSaddle L) (hpos : a.val = z.val)
    (W : Set (Spectral.Point d)) (hW : IsOpen W) (hz : z.val ∈ W)
    (hUV : EqOn V.U U.U W) :
    hessianMatrix V.U V.smooth a.val = hessianMatrix U.U U.smooth z.val ∧
      a.proj = cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0)
        (hessianMatrix U.U U.smooth z.val) ∧
      a.axis = (saddleGeometry z).1 ∧ a.lam = (saddleGeometry z).2.1 ∧
      a.precision = (saddleGeometry z).2.2 := by
  classical
  have hH : hessianMatrix V.U V.smooth a.val =
      hessianMatrix U.U U.smooth z.val := by
    rw [hpos]
    have hEq := hUV.eventuallyEq_of_mem (hW.mem_nhds hz)
    have hD := (hEq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    ext i j
    exact congrArg (fun D => D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hD
  have hP : a.proj = cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0)
      (hessianMatrix U.U U.smooth z.val) := by
    unfold HeightSaddle.proj
    rw [hH]
  have he : a.axis = (saddleGeometry z).1 := by
    simp only [HeightSaddle.axis, hP, saddleGeometry]
  have hl : a.lam = (saddleGeometry z).2.1 := by
    unfold HeightSaddle.lam
    rw [hH, he]
    rfl
  refine ⟨hH, hP, he, hl, ?_⟩
  unfold HeightSaddle.precision
  rw [hH, he, hl]
  rfl

/-- A modified potential agreeing near the box realizes the original saddle frame and jets. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_realized_saddle_frame
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} (L : CommonHeight V) (hH : L.H = U.U z.val)
    (W : Set (Spectral.Point d)) (hW : IsOpen W) (hsub : closure N.domain ⊆ W)
    (hagree : EqOn V.U U.U W) :
    ∃ (a : HeightSaddle L) (F : SaddleFrame a),
      a.val = z.val ∧ a.axis = (saddleGeometry z).1 ∧ a.lam = (saddleGeometry z).2.1 ∧
      a.precision = (saddleGeometry z).2.2 ∧ F.data.P = jet U.U U.smooth z.val ∧
      (a.precision = cfc (fun t : ℝ => |t|) (hessianMatrix U.U U.smooth z.val)) := by
  have hz : z.val ∈ W := hsub (subset_closure N.center_mem_domain)
  have hEq := hagree.eventuallyEq_of_mem (hW.mem_nhds hz)
  have hcrit : fderiv ℝ V.U z.val = 0 := (hEq.fderiv_eq (𝕜 := ℝ)).trans z.property.1
  let a : HeightSaddle L := ⟨z.val, hcrit, (hagree hz).trans hH.symm⟩
  have ha : a.val = z.val := rfl
  obtain ⟨_, _, he, hl, hprecision⟩ :=
    realized_saddle_axis_definition_agrees z a ha W hW hz hagree
  obtain ⟨hlpos, henorm, _, _, _, _, hposDef, _⟩ := a.axis_spec
  let F : SaddleFrame a := ⟨hlpos, henorm, hposDef⟩
  refine ⟨a, F, ha, he, hl, hprecision, ?_, ?_⟩
  · change jet V.U V.smooth a.val = jet U.U U.smooth z.val
    rw [ha]
    funext j
    simp only [jet, (hEq.iteratedFDeriv ℝ j).eq_of_nhds]
  · obtain ⟨_, _, _, _, _, _, habs⟩ := saddle_geometry_spec z
    exact hprecision.trans habs

end EyringKramer.Multiwell.Hierarchy
