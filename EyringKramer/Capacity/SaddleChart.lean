/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.SaddleCoordinates
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-! # Oriented saddle coordinates and volume

The oriented saddle chart identifies longitudinal and transverse coordinates with points in the
ambient space. For a unit saddle axis and orientation `ς = ±1`, it preserves volume.
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/--
For a unit saddle axis, the isometry from the `L²` product of the longitudinal coordinate and
transverse space to the ambient space. The longitudinal coordinate is unchanged when `ς = 1` and
negated otherwise.
-/
noncomputable def saddleDisplacementIso (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) (ς : ℝ) :
    WithLp 2 (ℝ × (ℝ ∙ saddleAxis V)ᗮ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearIsometryEquiv.withLpProdCongr 2
    (if ς = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ _)).trans (TauCeti.lineOrthogonalIsometry (saddleAxis V) he)

/--
The continuous linear equivalence underlying `saddleDisplacementIso`, with the ordinary product
topology on the longitudinal and transverse coordinates.
-/
noncomputable def saddleDisplacement (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) (ς : ℝ) :
    (ℝ × (ℝ ∙ saddleAxis V)ᗮ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (ℝ ∙ saddleAxis V)ᗮ).symm.trans
    (saddleDisplacementIso V he ς).toContinuousLinearEquiv

/--
For a unit saddle axis and `ς = ±1`, the saddle displacement adds the oriented axial component
to the transverse component.
-/
theorem saddleDisplacement_apply (V : EKPotential d) (he : ‖saddleAxis V‖ = 1)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    saddleDisplacement V he ς q =
      (q.1 * ς) • saddleAxis V + (q.2 : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨s, y⟩ := q
  rcases hς with rfl | rfl
  · simp [saddleDisplacement, saddleDisplacementIso]
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [saddleDisplacement, saddleDisplacementIso, hne]

/--
For a unit saddle axis and `ς = ±1`, the saddle chart translates the saddle displacement by the
saddle point `V.z`.
-/
theorem saddleChart_eq_add_displacement (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    saddleChart V ς q = V.z + saddleDisplacement V he ς q := by
  rw [saddleDisplacement_apply V he hς, saddleChart, add_assoc]

/-- For a unit saddle axis and `ς = ±1`, the oriented saddle chart preserves volume. -/
theorem measurePreserving_saddleChart (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    MeasurePreserving (saddleChart V ς) volume volume := by
  have hchart : saddleChart V ς =
      (fun x : EuclideanSpace ℝ (Fin d) => V.z + x) ∘
        saddleDisplacementIso V he ς ∘ WithLp.toLp 2 :=
    funext (saddleChart_eq_add_displacement V he hς)
  rw [hchart]
  exact (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) V.z).comp
    ((saddleDisplacementIso V he ς).measurePreserving.comp
      (WithLp.volume_preserving_toLp ℝ (ℝ ∙ saddleAxis V)ᗮ))

/--
For a unit saddle axis and `ς = ±1`, the saddle chart recovers the oriented longitudinal
coordinate, its quadratic phase, and the transverse component, including its orthogonal
projection.
-/
theorem saddleChart_oriented_coordinates (V : EKPotential d)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (he : ‖saddleAxis V‖ = 1)
    (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    ς * saddleS V (saddleChart V ς q) = q.1 ∧
      saddleLongQuad V (saddleS V (saddleChart V ς q)) = saddleLongQuad V q.1 ∧
      saddleY V (saddleChart V ς q) = (q.2 : EuclideanSpace ℝ (Fin d)) ∧
      (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (saddleChart V ς q - V.z) = q.2 := by
  have hsub : saddleChart V ς q - V.z =
      (q.1 * ς) • saddleAxis V + (q.2 : EuclideanSpace ℝ (Fin d)) := by
    rw [saddleChart, add_assoc, add_sub_cancel_left]
  have hs : saddleS V (saddleChart V ς q) = q.1 * ς := by
    rw [saddleS, hsub, add_comm]
    exact TauCeti.inner_add_smul _ he q.2 (q.1 * ς)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs]
    rcases hς with rfl | rfl <;> ring
  · rw [hs, saddleLongQuad, saddleLongQuad]
    rcases hς with rfl | rfl <;> ring
  · rw [saddleY, hs, hsub, add_sub_cancel_left]
  · rw [hsub, map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
      zero_add]

end EyringKramer

end
