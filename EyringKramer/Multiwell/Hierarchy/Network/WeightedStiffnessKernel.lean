module

public import EyringKramer.Multiwell.Hierarchy.Network.WeightedRelayReduction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Function.Const
import Mathlib.Logic.Relation

/-! # Weighted stiffness and its kernel on finite networks -/

public section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

/-- The incidence pairing counts each edge separately and allows signed weights. -/
theorem weighted_stiffness_form {I E : Type*} [Fintype I] [Fintype E]
    (tail head : E → I) (w : E → ℝ) (x y : I → ℝ) :
    dotProduct x (weightedStiffness tail head w *ᵥ y) =
      ∑ e, w e * edgeDifference tail head x e * edgeDifference tail head y e := by
  classical
  have inc (a : I → ℝ) (e : E) :
      (edgeIncidence tail head *ᵥ a) e = edgeDifference tail head a e := by
    have row : edgeIncidence tail head e = Pi.single (head e) 1 - Pi.single (tail e) 1 := by
      funext i
      simp only [edgeIncidence, of_apply, Pi.sub_apply, Pi.single_apply, eq_comm]
    change dotProduct (edgeIncidence tail head e) a = _
    rw [row, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
    rfl
  rw [weightedStiffness, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun e _ => by rw [mulVec_diagonal, inc, inc, mul_right_comm]

open Classical in
/-- On a connected network the zero-energy vectors are constant. Grounding even one
vertex makes the kernel trivial on the remaining coordinates. -/
theorem weighted_stiffness_connected_kernel {I E : Type*} [Fintype I] [Fintype E]
    (tail head : E → I) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (hwalk : ∀ u v, Relation.ReflTransGen (edgeAdjacent tail head) u v) :
    let C := weightedStiffness tail head w
    C.PosSemidef ∧
      (∀ x : I → ℝ, dotProduct x (C *ᵥ x) = 0 ↔ ∃ t : ℝ, ∀ v, x v = t) ∧
      ∀ (G : Finset I), G.Nonempty →
        let F := (Finset.univ : Finset I) \ G
        ∀ x : ↥F → ℝ,
          dotProduct (extendVertices F x) (C *ᵥ extendVertices F x) = 0 ↔ x = 0 := by
  intro C
  have kernel (x : I → ℝ) : dotProduct x (C *ᵥ x) = 0 ↔ ∃ t : ℝ, ∀ v, x v = t := by
    unfold C
    rw [weighted_stiffness_form]
    simp only [mul_assoc, ← sq]
    constructor
    · intro hx
      have hedge (e : E) : x (head e) = x (tail e) := by
        have he := (Finset.sum_eq_zero_iff_of_nonneg
          (fun e _ => mul_nonneg (hw e).le (sq_nonneg _))).mp hx e (Finset.mem_univ e)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hw e).ne'))
      apply Function.isConst_iff_exists_forall_eq.mp
      intro u v
      have path : Relation.ReflTransGen Eq (x u) (x v) := by
        refine (hwalk u v).lift x ?_
        rintro _ _ ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hedge e).symm
        · exact hedge e
      simpa only [Relation.reflTransGen_eq_self] using path
    · rintro ⟨t, ht⟩
      simp only [edgeDifference, ht, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
        Finset.sum_const_zero]
  refine ⟨?_, kernel, ?_⟩
  · have hd : (diagonal w).PosSemidef := posSemidef_diagonal_iff.mpr fun e => (hw e).le
    simpa only [C, weightedStiffness, conjTranspose_eq_transpose_of_trivial] using
      hd.conjTranspose_mul_mul_same (edgeIncidence tail head)
  · intro G hG F x
    rw [kernel]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨g, hg⟩ := hG
      have hgzero : extendVertices F x g = 0 := by
        change Function.extend Subtype.val x 0 g = 0
        apply Function.extend_apply'
        rintro ⟨v, rfl⟩
        exact (Finset.mem_sdiff.mp v.property).2 hg
      funext v
      have hv : extendVertices F x v.val = x v := Subtype.val_injective.extend_apply x 0 v
      exact hv.symm.trans ((ht v.val).trans ((ht g).symm.trans hgzero))
    · rintro rfl
      exact ⟨0, fun v => by rw [map_zero]; rfl⟩

end EyringKramer.Multiwell.Hierarchy

end
