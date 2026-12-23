module

public import EyringKramer.Multiwell.Hierarchy.Foundations.Coordinates
public import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLaplacian
public import EyringKramer.Multiwell.Hierarchy.Network.WeightedRelayReduction
import EyringKramer.Multiwell.Hierarchy.Network.WeightedStiffnessKernel

/-! # Oriented endpoints and weighted forms on merger children -/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

open Matrix

variable {d : ℕ} {U : MorsePotential d}

/-- The tail and head in the canonical orientation of each original saddle edge. -/
structure MergerEndpoints (P : Merger U) where
  tail : MergerEdge P → Child P
  head : MergerEdge P → Child P
  edge : ∀ z, SeparatingEdge U z.val.val (tail z).val (head z).val

/-- The chosen endpoints agree with any oriented separating edge at that saddle. -/
theorem MergerEndpoints.eq_pair_of_edge {P : Merger U} (ends : MergerEndpoints P)
    {z : MergerEdge P} {v w : Child P} (h : SeparatingEdge U z.val.val v.val w.val) :
    (ends.tail z, ends.head z) = (v, w) := by
  have ne {a b : Child P} (h' : SeparatingEdge U z.val.val a.val b.val) : a ≠ b :=
    fun heq => h'.choose_spec.2.1 (congrArg Subtype.val heq)
  exact ((mergerEdge_endpoints_and_walks P).2.2.1 z).unique
    ⟨ne (ends.edge z), ends.edge z⟩ ⟨ne h, h⟩

open Classical in
/-- Exact edge conductances divided by the common scale at this merger. -/
def normalizedMergerStiffness (P : Merger U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ) : Matrix (Child P) (Child P) ℝ :=
  mergerLaplacian P (fun z => normalizedEdgeWeight d P.val.1 ε (κ z.val))

private theorem mergerLaplacian_eq_weightedStiffness (P : Merger U) (ends : MergerEndpoints P)
    (w : MergerEdge P → ℝ) :
    mergerLaplacian P w = weightedStiffness ends.tail ends.head w := by
  classical
  ext i j
  rw [mergerLaplacian, weightedStiffness, Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro z _
  have hz : U.U z.val.val = P.val.1 := height_eq_of_mem_merger_edges z.property
  have endpoint (v : Child P) :
      (∃ b, SeparatingEdge U z.val.val v.val b ∨ SeparatingEdge U z.val.val b v.val) ↔
        v = ends.tail z ∨ v = ends.head z := by
    constructor
    · rintro ⟨b, hb⟩
      let u : Child P := ⟨b, (mem_merger_children_iff_reachable P v b).mpr
        (.single ⟨z.val.val, hz, hb⟩)⟩
      rcases hb with hab | hba
      · have heq := ends.eq_pair_of_edge (v := v) (w := u) hab
        exact Or.inl (congrArg Prod.fst heq.symm)
      · have heq := ends.eq_pair_of_edge (v := u) (w := v) hba
        exact Or.inr (congrArg Prod.snd heq.symm)
    · rintro (rfl | rfl)
      · exact ⟨(ends.head z).val, Or.inl (ends.edge z)⟩
      · exact ⟨(ends.tail z).val, Or.inr (ends.edge z)⟩
  simp only [endpoint, edgeIncidence, Matrix.of_apply]
  have hth : ends.tail z ≠ ends.head z :=
    fun heq => (ends.edge z).choose_spec.2.1 (congrArg Subtype.val heq)
  rcases eq_or_ne i (ends.tail z) with rfl | hi
  · rcases eq_or_ne j (ends.tail z) with rfl | hj
    · simp [hth.symm]
    · rcases eq_or_ne j (ends.head z) with rfl | hj'
      · simp [hth, hth.symm]
      · simp [hj, hj.symm, hj', hj'.symm]
  · rcases eq_or_ne i (ends.head z) with rfl | hi'
    · rcases eq_or_ne j (ends.tail z) with rfl | hj
      · simp [hth, hth.symm]
      · rcases eq_or_ne j (ends.head z) with rfl | hj'
        · simp [hth]
        · simp [hj, hj.symm, hj', hj'.symm]
    · simp [hi, hi.symm, hi', hi'.symm]

open Classical in
/-- The merger Laplacian pairs oriented differences, also after grounding any children. -/
theorem merger_stiffness_form {d : ℕ} {U : MorsePotential d} (P : Merger U)
    (ends : MergerEndpoints P) (w : MergerEdge P → ℝ) :
    let L := mergerLaplacian P w
    let form := fun (x y : Child P → ℝ) =>
      ∑ z : MergerEdge P,
        w z * edgeDifference ends.tail ends.head x z * edgeDifference ends.tail ends.head y z
    L.IsSymm ∧ (∀ x y, dotProduct x (L *ᵥ y) = form x y) ∧
      ∀ (G : Finset (Child P)) (x y : ↥(Finset.univ \ G) → ℝ),
        let F : Finset (Child P) := Finset.univ \ G
        dotProduct x ((L.submatrix (Subtype.val : ↥F → Child P) Subtype.val) *ᵥ y) =
          form (extendVertices F x) (extendVertices F y) := by
  dsimp only
  have hform (x y : Child P → ℝ) :
      dotProduct x (mergerLaplacian P w *ᵥ y) =
        ∑ z : MergerEdge P,
          w z * edgeDifference ends.tail ends.head x z *
            edgeDifference ends.tail ends.head y z := by
    rw [mergerLaplacian_eq_weightedStiffness P ends w, weighted_stiffness_form]
  refine ⟨?_, hform, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    simp only [mergerLaplacian, Matrix.of_apply, and_comm, eq_comm]
  · intro G x y
    let F : Finset (Child P) := Finset.univ \ G
    let ι : ↥F → Child P := Subtype.val
    calc
      _ = dotProduct (extendVertices F x) (mergerLaplacian P w *ᵥ extendVertices F y) := by
        change _ = dotProduct (ι.extend x 0) (mergerLaplacian P w *ᵥ ι.extend y 0)
        rw [extend_zero_dotProduct Subtype.val_injective, Matrix.mulVec_extend_zero
          Subtype.val_injective]
        rfl
      _ = _ := hform _ _

end EyringKramer.Multiwell.Hierarchy

end
