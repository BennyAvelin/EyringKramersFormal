/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Spectral.Local.Sobolev
import TauCeti.Analysis.InnerProductSpace.HalfSpace

/-! # Boundary and zero-boundary identities for the local box end traces -/

public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Distributions

namespace EyringKramer.Multiwell.Hierarchy

/-- Each axial endpoint is outside the open box and lies on the profile's plateau. -/
theorem local_box_end_face_boundary {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z)
    (I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d)
    (hI : Set.range I = {y | (⟪y, (saddleGeometry z).1⟫ : ℝ) = 0})
    {b : ℝ}
    (hb : b = -Real.sqrt (8 * N.r / (saddleGeometry z).2.1) ∨
      b = Real.sqrt (8 * N.r / (saddleGeometry z).2.1))
    (y : Spectral.Point (d - 1)) :
    z.val + b • (saddleGeometry z).1 + I y ∉ N.domain ∧
      N.p (⟪z.val + b • (saddleGeometry z).1 + I y - z.val,
        (saddleGeometry z).1⟫) = if 0 < b then 1 else 0 := by
  obtain ⟨he, hlam, _, _, _, _, _⟩ := saddle_geometry_spec z
  have hIy : (⟪I y, (saddleGeometry z).1⟫ : ℝ) = 0 := by
    have hm : I y ∈ Set.range I := mem_range_self y
    rwa [hI] at hm
  have hcoord : (⟪z.val + b • (saddleGeometry z).1 + I y - z.val,
      (saddleGeometry z).1⟫ : ℝ) = b := by
    rw [add_assoc, add_sub_cancel_left, add_comm (b • (saddleGeometry z).1) (I y),
      TauCeti.real_inner_add_smul_self_of_norm_eq_one he, hIy, zero_add]
  have hbq : (saddleGeometry z).2.1 * b ^ 2 / 2 = 4 * N.r := by
    have hs : Real.sqrt (8 * N.r / (saddleGeometry z).2.1) ^ 2 =
        8 * N.r / (saddleGeometry z).2.1 :=
      Real.sq_sqrt (div_pos (mul_pos (by norm_num) N.radius_pos) hlam).le
    have hb2 : b ^ 2 = 8 * N.r / (saddleGeometry z).2.1 := by
      rcases hb with rfl | rfl
      · rwa [neg_sq]
      · exact hs
    rw [hb2]
    field_simp [ne_of_gt hlam]
    ring
  constructor
  · intro hx
    have hx' : (saddleGeometry z).2.1 * b ^ 2 / 2 < 4 * N.r := by
      simpa only [localSaddleQuadratics, hcoord] using hx.1
    exact (lt_irrefl (4 * N.r)) (hbq ▸ hx')
  · rw [hcoord, N.step]
    rw [hbq]
    linarith only [N.radius_pos]

/-- A continuous end trace agreeing with smooth evaluation annihilates zero-boundary data. -/
theorem local_box_end_trace_eq_zero {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain)
    (I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d)
    (hI : Set.range I = {y | (⟪y, (saddleGeometry z).1⟫ : ℝ) = 0})
    {b : ℝ}
    (hb : b = -Real.sqrt (8 * N.r / (saddleGeometry z).2.1) ∨
      b = Real.sqrt (8 * N.r / (saddleGeometry z).2.1))
    (Y : Set (Spectral.Point (d - 1)))
    (T : TauCeti.W1p volume ⟨N.domain, hN⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict Y))
    (hT : ∀ (u : TauCeti.W1p volume ⟨N.domain, hN⟩ 2) (f : Spectral.Point d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → TauCeti.W1p.value u =ᵐ[volume.restrict N.domain] f →
      (T u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y]
        fun y => f (z.val + b • (saddleGeometry z).1 + I y))
    (w : TauCeti.W1p0 volume ⟨N.domain, hN⟩ 2) :
    T (w : TauCeti.W1p volume ⟨N.domain, hN⟩ 2) = 0 := by
  obtain ⟨φ, hφ⟩ := Spectral.h1zero_smooth_density ⟨N.domain, hN⟩ w w.property
  have hzero (n : ℕ) : T (TauCeti.W1p.ofTestFunctionₗ volume ⟨N.domain, hN⟩ 2 (φ n)) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.2
    exact (hT _ _ (φ n).contDiff (TauCeti.W1p.value_ofTestFunctionₗ_ae _)).trans
      (ae_of_all _ fun y => (φ n).zero_on_compl (local_box_end_face_boundary N I hI hb y).1)
  exact tendsto_nhds_unique (T.continuous.tendsto _ |>.comp hφ)
    (by simpa only [Function.comp_def, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (volume.restrict Y)))
        atTop (𝓝 0)))

end EyringKramer.Multiwell.Hierarchy
