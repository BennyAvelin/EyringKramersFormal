/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive grounded network forms

The signed edge pairing is the matrix pairing of the grounded Laplacian. For positive
weights, zero energy forces every edge difference to vanish. Connectivity propagates this value
to a grounded vertex, proving positive definiteness, including when there are no free vertices.
-/

public noncomputable section

open Set Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

private theorem edgeDifference_eq_sum_coordinates (G : ClusterGraph L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (z : ↥G.E)
    (f : {v : ↥G.V // v.val ∉ D} → ℝ) :
    edgeDifference G D z f =
      ∑ v, edgeDifference G D z (fun a => if a = v then 1 else 0) * f v := by
  classical
  have h (x : Set (EuclideanSpace ℝ (Fin d))) (v : {v : ↥G.V // v.val ∉ D}) :
      (∑ a : {v : ↥G.V // v.val ∉ D},
        if a.val.val = x then (if a = v then (1 : ℝ) else 0) else 0) =
          if v.val.val = x then 1 else 0 := by
    rw [Finset.sum_eq_single v]
    · simp only [ite_true]
    · intro b _ hb
      simp only [ite_eq_right hb, ite_self]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  simp only [edgeDifference, h, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]

/-- The edge pairing agrees with matrix action, also for signed edge weights. -/
theorem groundedEdgeForm_eq_dotProduct_mulVec (G : ClusterGraph L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (g : ↥G.E → ℝ)
    (f k : {v : ↥G.V // v.val ∉ D} → ℝ) :
    groundedEdgeForm G D g f k = dotProduct f (groundedLaplacian G D g *ᵥ k) := by
  classical
  unfold groundedEdgeForm
  conv_lhs =>
    enter [2, z]
    rw [edgeDifference_eq_sum_coordinates G D z f,
      edgeDifference_eq_sum_coordinates G D z k]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mulVec, dotProduct]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, w]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [← groundedEdgeForm_coordinate G D g v w]
  simp only [groundedEdgeForm, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

namespace Network

/-- At fixed noise, the exact network energy is the sum of conductance-weighted edge squares. -/
theorem exact_network_energy_eq_sum {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (ε : Ioc (0 : ℝ) 1) (κ : ↥G.E → ℝ)
    (_hκ : ∀ z, IsSaddleConductance (N.box z.val) ε (κ z))
    (c : {v : ↥G.V // v.val ∉ D} → ℝ) :
    networkEnergy G D κ c = ∑ z, κ z * edgeDifference G D z c ^ 2 :=
  networkEnergy_eq_sum G D κ c

private theorem grounded_laplacian_isHermitian (G : ClusterGraph L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (g : ↥G.E → ℝ) :
    (groundedLaplacian G D g).IsHermitian := by
  classical
  rw [Matrix.isHermitian_iff_isSymm]
  ext v w
  simp only [Matrix.transpose_apply, groundedLaplacian, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  ring

private theorem eq_zero_of_edgeDifference_eq_zero (G : ClusterGraph L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hDV : D ⊆ G.V) (hD : D.Nonempty)
    (c : {v : ↥G.V // v.val ∉ D} → ℝ) (hc : ∀ z, edgeDifference G D z c = 0) :
    c = 0 := by
  classical
  let F (a : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
    ∑ v : {v : ↥G.V // v.val ∉ D}, if v.val.val = a then c v else 0
  have hedge (z : ↥G.E) : F (G.head z.val) = F (G.tail z.val) :=
    sub_eq_zero.mp (hc z)
  obtain ⟨w, hw⟩ := hD
  have hwzero : F w = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hv : v.val.val ≠ w := fun h => v.property (h ▸ hw)
    exact ite_eq_right hv
  funext v
  have hpath := G.connected v.val.val v.val.property w (hDV hw)
  have hconst : F v.val.val = F w := by
    have hlift : Relation.ReflTransGen Eq (F v.val.val) (F w) := by
      refine hpath.lift (p := Eq) F ?_
      intro a b hab
      obtain ⟨z, hz, hab | hab⟩ := hab
      · rcases hab with ⟨rfl, rfl⟩
        exact (hedge ⟨z, hz⟩).symm
      · rcases hab with ⟨rfl, rfl⟩
        exact hedge ⟨z, hz⟩
    simpa only [Relation.reflTransGen_eq_self] using hlift
  have hv : F v.val.val = c v := by
    dsimp [F]
    rw [Finset.sum_eq_single v]
    · exact ite_eq_left rfl
    · intro b _ hb
      have hne : b.val.val ≠ v.val.val :=
        fun h => hb (Subtype.ext (Subtype.ext h))
      exact ite_eq_right hne
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  exact hv.symm.trans (hconst.trans hwzero)

/-- Positive weights and a nonempty grounding make the connected network form positive definite. -/
theorem grounded_laplacian_posDef {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (_hDV : D ⊆ G.V) (_hD : D.Nonempty) (g : ↥G.E → ℝ) (_hg : ∀ z, 0 < g z) :
    (∀ c : {v : ↥G.V // v.val ∉ D} → ℝ, networkEnergy G D g c = 0 → c = 0) ∧
      (groundedLaplacian G D g).PosDef ∧ IsUnit (groundedLaplacian G D g).det := by
  classical
  have hnonneg (c : {v : ↥G.V // v.val ∉ D} → ℝ) : 0 ≤ networkEnergy G D g c := by
    rw [networkEnergy_eq_sum]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (_hg z).le (sq_nonneg _)
  have hzero (c : {v : ↥G.V // v.val ∉ D} → ℝ)
      (hc : networkEnergy G D g c = 0) : c = 0 := by
    apply eq_zero_of_edgeDifference_eq_zero G D _hDV _hD c
    intro z
    rw [networkEnergy_eq_sum] at hc
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (_hg z).le (sq_nonneg (edgeDifference G D z c)))).mp hc
    exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp (hz z (Finset.mem_univ z))).resolve_left
      (_hg z).ne')
  have hpos : (groundedLaplacian G D g).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (grounded_laplacian_isHermitian G D g)
    intro c hc
    rw [star_trivial, ← groundedEdgeForm_eq_dotProduct_mulVec]
    exact lt_of_le_of_ne (hnonneg c) (fun h => hc (hzero c h.symm))
  exact ⟨hzero, hpos, (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit⟩

end Network
end EyringKramer.Multiwell

end
