/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Frozen.Defs.Multiwell.EdgeDifference

/-! # Grounded extension and its Euclidean norm

These adapters identify the existing grounded extension with free-vertex coordinate sums
and Mathlib's extension-by-zero isometry. They are shared by trial and pairing estimates.
-/

public noncomputable section

open Set

namespace EyringKramer.Multiwell.Spectral

/-- Zero extension agrees with the coordinate sum over the free vertices. -/
theorem extendGrounded_coordinate {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (a : FreeVertex G D → ℝ) (v : ↥G.V) :
    (∑ j : FreeVertex G D, if j.val.val = v.val then a j else 0) =
      EyringKramer.Multiwell.Comparison.extendGrounded G D a v := by
  classical
  by_cases hv : v.val ∉ D
  · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_left hv]
    have hkey (j : FreeVertex G D) : j.val.val = v.val ↔ j = ⟨v, hv⟩ :=
      ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun j => j.val.val) h⟩
    simp only [hkey, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_right hv]
    exact Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun (h : j.val.val = v.val) => hv (h ▸ j.property)

/-- Grounded edge differences agree with the differences of the zero-extended vector. -/
theorem clusterDifference_extendGrounded {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (a : FreeVertex G D → ℝ) (e : ↥G.E) :
    EyringKramer.Multiwell.Comparison.clusterDifference G
        (EyringKramer.Multiwell.Comparison.extendGrounded G D a) e.val =
      edgeDifference G D e a := by
  classical
  obtain ⟨ht, hh⟩ := G.endpoints_mem e.val e.property
  rw [edgeDifference, extendGrounded_coordinate G D a ⟨G.head e.val, hh⟩,
    extendGrounded_coordinate G D a ⟨G.tail e.val, ht⟩]
  simp only [EyringKramer.Multiwell.Comparison.clusterDifference,
    EyringKramer.Multiwell.Comparison.clusterValue, dite_eq_left hh, dite_eq_left ht]

/-- Extending a free vector by zero preserves its Euclidean norm. -/
theorem extendGrounded_norm {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (Point d))) (c : FreeVector G D) :
    ‖(WithLp.toLp 2 (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v)) :
      EuclideanSpace ℝ ↥G.V)‖ = ‖c‖ := by
  classical
  let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v)
  let i : FreeVertex G D ↪ ↥G.V := ⟨Subtype.val, Subtype.val_injective⟩
  let E := LinearIsometry.piLpExtendByZero 2 ℝ ℝ i
  suffices he : (WithLp.toLp 2 cb : EuclideanSpace ℝ ↥G.V) = E c by
    rw [he, E.norm_map]
  ext v
  change EyringKramer.Multiwell.Comparison.extendGrounded G D (fun j => c j) v =
    Function.extend i (fun j => c j) 0 v
  by_cases hv : v.val ∉ D
  · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_left hv]
    exact (i.injective.extend_apply _ _ ⟨v, hv⟩).symm
  · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_right hv,
      Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; exact hv j.property)]
    rfl

end EyringKramer.Multiwell.Spectral
