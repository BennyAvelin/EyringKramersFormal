/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers

/-! # The slow and relay partition of the free vertices

Coordinate restrictions and Euclidean reindexing use the same subtype inclusions.
-/

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
variable (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)

/-- A free vertex is a relay exactly when it is outside the slow set. -/
theorem mem_relayVertices_iff (v : FreeVertex G D) :
    v ∈ relayVertices G A D h ↔ v ∉ slowVertices G A D h := by
  classical
  simp only [relayVertices, Finset.mem_sdiff, Finset.mem_univ, true_and]

open Classical in
/-- Identify each free vertex with its copy in the disjoint sum of slow and relay vertices. -/
def freeSplit : FreeVertex G D ≃ Sum (SlowVertex G A D h) (RelayVertex G A D h) where
  toFun v := if hv : v ∈ slowVertices G A D h then Sum.inl ⟨v, hv⟩
    else Sum.inr ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by
    dsimp only
    split <;> rfl
  right_inv v := by
    rcases v with v | v
    · exact dite_eq_left v.property
    · exact dite_eq_right ((mem_relayVertices_iff G A D h v.val).mp v.property)

/-- The inverse partition map sends a slow vertex to its underlying free vertex. -/
@[simp] theorem freeSplit_symm_inl (v : SlowVertex G A D h) :
    (freeSplit G A D h).symm (Sum.inl v) = v.val := rfl

/-- The inverse partition map sends a relay vertex to its underlying free vertex. -/
@[simp] theorem freeSplit_symm_inr (v : RelayVertex G A D h) :
    (freeSplit G A D h).symm (Sum.inr v) = v.val := rfl

/-- The partition map puts a slow vertex in the left summand. -/
@[simp] theorem freeSplit_apply_slow (v : SlowVertex G A D h) :
    freeSplit G A D h v.val = Sum.inl v :=
  (freeSplit G A D h).apply_symm_apply (Sum.inl v)

/-- The partition map puts a relay vertex in the right summand. -/
@[simp] theorem freeSplit_apply_relay (v : RelayVertex G A D h) :
    freeSplit G A D h v.val = Sum.inr v :=
  (freeSplit G A D h).apply_symm_apply (Sum.inr v)

/-- Linear restriction to the slow coordinates. -/
def restrictSlow : FreeVector G D →ₗ[ℝ] SlowVector G A D h where
  toFun f := WithLp.toLp 2 fun v => f v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear restriction to the relay coordinates. -/
def restrictRelay : FreeVector G D →ₗ[ℝ] RelayVector G A D h where
  toFun f := WithLp.toLp 2 fun v => f v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Slow restriction reads the corresponding free coordinate. -/
@[simp] theorem restrictSlow_apply (f : FreeVector G D) (v : SlowVertex G A D h) :
    restrictSlow G A D h f v = f v.val := rfl

/-- Relay restriction reads the corresponding free coordinate. -/
@[simp] theorem restrictRelay_apply (f : FreeVector G D) (v : RelayVertex G A D h) :
    restrictRelay G A D h f v = f v.val := rfl

/-- Reindexing by the partition preserves the Euclidean norm. -/
def freeSplitIsometry : FreeVector G D ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Sum (SlowVertex G A D h) (RelayVertex G A D h)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (freeSplit G A D h)

/-- The isometry evaluates on the slow summand by slow restriction. -/
@[simp] theorem freeSplitIsometry_inl (f : FreeVector G D) (v : SlowVertex G A D h) :
    freeSplitIsometry G A D h f (Sum.inl v) = restrictSlow G A D h f v := rfl

/-- The isometry evaluates on the relay summand by relay restriction. -/
@[simp] theorem freeSplitIsometry_inr (f : FreeVector G D) (v : RelayVertex G A D h) :
    freeSplitIsometry G A D h f (Sum.inr v) = restrictRelay G A D h f v := rfl

end EyringKramer.Multiwell.Spectral

end
