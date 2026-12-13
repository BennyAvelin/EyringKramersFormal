/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian

/-! # Transport of grounded Laplacians along physical graph equivalences -/

public noncomputable section

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- Transport the grounded Laplacian with arbitrary signed coefficient weights. -/
theorem groundedLaplacian_transport {d : ℕ} {U Uh : MorsePotential d}
    {L : CommonHeight U} {Lh : CommonHeight Uh}
    (G : ClusterGraph L) (Gh : ClusterGraph Lh) (D : Finset (Set (Point d)))
    (eI : FreeVertex G D ≃ FreeVertex Gh D) (eE : ↥G.E ≃ ↥Gh.E)
    (hI : ∀ v, (eI v).val.val = v.val.val)
    (ht : ∀ e, Gh.tail (eE e).val = G.tail e.val)
    (hh : ∀ e, Gh.head (eE e).val = G.head e.val)
    (w : ↥G.E → ℝ) (wh : ↥Gh.E → ℝ) (hw : ∀ e, wh (eE e) = w e) :
    (groundedLaplacian Gh D wh).submatrix eI eI = groundedLaplacian G D w := by
  classical
  have hedge (e : ↥G.E) (v : FreeVertex G D) :
      edgeDifference Gh D (eE e) (fun x => if x = eI v then 1 else 0) =
        edgeDifference G D e (fun x => if x = v then 1 else 0) := by
    unfold edgeDifference
    rw [← eI.sum_comp (fun x =>
      if x.val.val = Gh.head (eE e).val then (if x = eI v then 1 else 0) else 0),
      ← eI.sum_comp (fun x =>
      if x.val.val = Gh.tail (eE e).val then (if x = eI v then 1 else 0) else 0)]
    simp only [hI, ht, hh, Equiv.apply_eq_iff_eq]
  ext v u
  simp only [Matrix.submatrix_apply, groundedLaplacian, Matrix.of_apply]
  rw [← eE.sum_comp]
  simp only [hw, hedge]

end EyringKramer.Multiwell.Spectral.Normalization

end
