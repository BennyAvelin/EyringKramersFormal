module

public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
public import EyringKramer.Multiwell.Hierarchy.Network.WeightedRelayReduction
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Network.WeightedStiffnessKernel

/-! # The finite forms on the original minimum leaves -/

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- Coherent leaf representatives, with a choice inherited from a child at each merger. -/
structure TreeRepresentatives (U : MorsePotential d) where
  root : Minimum U
  merger : Merger U → Minimum U
  child : (P : Merger U) → Child P → Minimum U
  child_mem : ∀ P v, child P v ∈ childMinima P v
  inherits : ∀ P, ∃ v, merger P = child P v
  agrees : ∀ P v Q, mergerLeaves Q = (↑(childMinima P v) : Set (Minimum U)) →
    child P v = merger Q
  root_eq : ∀ P, mergerLeaves P = Set.univ → root = merger P

open Classical in
/-- Each merger can take its representative from one of its children, coherently across the tree. -/
theorem exists_tree_representatives {d : ℕ} {U : MorsePotential d} :
    Nonempty (TreeRepresentatives U) := by
  obtain ⟨hfinite, ⟨m, hm⟩, _, _, _, _, hlower, _⟩ := mergerTree U
  let : Finite (Merger U) := hfinite
  have hwf := Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) (fun P : Merger U => P.val.1))
  -- Fix one order on all leaves so equal leaf sets give the same representative.
  let rank := Fintype.equivFin (Minimum U)
  have sameRepresentative {s : Set (Minimum U)} {a b : Minimum U}
      (ha : MinimalFor (· ∈ s) rank a) (hb : MinimalFor (· ∈ s) rank b) : a = b :=
    rank.injective (le_antisymm (ha.le hb.prop) (hb.le ha.prop))
  have childLeast (P : Merger U) (v : Child P)
      (lower : ∀ Q : Merger U, Q.val.1 < P.val.1 →
        ∃ a, MinimalFor (· ∈ mergerLeaves Q) rank a) :
      ∃ a, MinimalFor (· ∈ clusterLeaves U v.val) rank a := by
    rcases hlower P v with ⟨a, ha⟩ | ⟨Q, ⟨hQP, hQ⟩, _⟩
    · have hsingleton : clusterLeaves U v.val = {a} := ha
      rw [hsingleton]
      refine ⟨a, Set.mem_singleton a, ?_⟩
      intro b hb _
      rw [Set.mem_singleton_iff.mp hb]
    · have hleaves : mergerLeaves Q = clusterLeaves U v.val := hQ
      rw [← hleaves]
      exact lower Q hQP
  have mergerLeast : ∀ P : Merger U, ∃ a, MinimalFor (· ∈ mergerLeaves P) rank a := by
    intro P
    induction P using hwf.induction with
    | h P lower =>
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        ((by decide : 0 < 2).trans_le (mergerEdge_endpoints_and_walks P).2.1)
      choose child hchild using fun w => childLeast P w lower
      obtain ⟨w, _, hw⟩ := Set.exists_min_image Set.univ (fun w => rank (child w)) Set.finite_univ
        ⟨⟨v, hv⟩, Set.mem_univ _⟩
      refine ⟨child w, ⟨w.val, w.property, (hchild w).prop⟩, ?_⟩
      rintro a ⟨C, hC, ha⟩ _
      exact (hw ⟨C, hC⟩ (Set.mem_univ _)).trans ((hchild ⟨C, hC⟩).le ha)
  choose child hchild using fun P v => childLeast P v (fun Q _ => mergerLeast Q)
  choose merger hmerger using mergerLeast
  let : Nonempty (Minimum U) := ⟨⟨m, hm⟩⟩
  let root := Function.argmin rank
  have hroot : MinimalFor (· ∈ (Set.univ : Set (Minimum U))) rank root :=
    Function.minimalFor_argmin rank
  refine ⟨⟨root, merger, child, ?_, ?_, ?_, ?_⟩⟩
  · intro P v
    exact mem_childMinima.mpr (hchild P v).prop
  · intro P
    obtain ⟨C, hC, hmC⟩ := (hmerger P).prop
    let v : Child P := ⟨C, hC⟩
    exact ⟨v, sameRepresentative ((hmerger P).anti (fun _ ha => ⟨C, hC, ha⟩) hmC)
      (hchild P v)⟩
  · intro P v Q hQ
    have hleaves : mergerLeaves Q = clusterLeaves U v.val :=
      hQ.trans (Set.ext fun _ => mem_childMinima)
    exact sameRepresentative (hchild P v) (hleaves ▸ hmerger Q)
  · intro P hP
    exact sameRepresentative hroot (hP ▸ hmerger P)

/-- A saddle occurrence in the supplied finite merger family. -/
abbrev LeafEdge (ps : Finset (Merger U)) := Σ P : ↥ps, MergerEdge P.val

/-- Tail of a leaf-graph edge. -/
def leafTail {ps : Finset (Merger U)} (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (z : LeafEdge ps) : Minimum U :=
  ρ.child z.1.val ((ends z.1.val).tail z.2)

/-- Head of a leaf-graph edge. -/
def leafHead {ps : Finset (Merger U)} (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (z : LeafEdge ps) : Minimum U :=
  ρ.child z.1.val ((ends z.1.val).head z.2)

/-- The subspace of leaf values vanishing on all pinned leaves. -/
def pinnedLeafSpace (D : Pins U) : Submodule ℝ (Minimum U → ℝ) :=
  (LinearMap.pi fun m : ↥D => LinearMap.proj m.val).ker

/-- The exact Gibbs-mass pairing on leaf values. -/
def leafMassPair (A : MinimumBallFamily U) (ε : Spectral.Noise)
    (a a' : Minimum U → ℝ) : ℝ :=
  ∑ m, minimumBallMass A m ε * a m * a' m

open Classical in
/-- The exact mass of a leaf vector extended by zero sums over the free minima. -/
theorem leafMassPair_extendFreeMinimum {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (D : Pins U) (ε : Spectral.Noise) (x : FreeMinimum D → ℝ) :
    leafMassPair A ε (extendFreeMinimum D x) (extendFreeMinimum D x) =
      ∑ v : FreeMinimum D, minimumBallMass A v.val ε * x v ^ 2 := by
  simp only [leafMassPair, pow_two, mul_assoc]
  let a (v : Minimum U) := minimumBallMass A v ε *
    (extendFreeMinimum D x v * extendFreeMinimum D x v)
  have hfree (v : FreeMinimum D) :
      a v.val = minimumBallMass A v.val ε * (x v * x v) := by
    dsimp only [a]
    rw [extendFreeMinimum_apply_of_not_mem x v.property]
  simp_rw [← hfree]
  change (∑ v, a v) = ∑ v : FreeMinimum D, a v.val
  symm
  calc
    _ = ∑ v ∈ Finset.univ.filter (fun v => v ∉ D), a v :=
      (Finset.sum_subtype _ (fun v => by simp) a).symm
    _ = _ := Finset.sum_filter_of_ne fun v _ hv hvD =>
      hv (by simp only [a, extendFreeMinimum_apply_of_mem x hvD, mul_zero])

private theorem childMinima_pairwiseDisjoint (P : Merger U) (s : Set (Child P)) :
    s.PairwiseDisjoint (childMinima P) := by
  intro v _ w _ hne
  apply Finset.disjoint_left.mpr
  intro m hv hw
  exact hne (Subtype.ext ((child_eq_connectedComponentIn v (mem_childMinima.mp hv)).trans
    (child_eq_connectedComponentIn w (mem_childMinima.mp hw)).symm))

open Classical in
/-- Sum leaf masses times a value that is constant within each selected child. -/
theorem sum_minimumBallMass_mul_biUnion_childMinima (A : MinimumBallFamily U)
    (P : Merger U) (ε : Spectral.Noise) (s : Finset (Child P))
    (f : Minimum U → ℝ) (x : s → ℝ)
    (h : ∀ v : s, ∀ m ∈ childMinima P v, f m = x v) :
    (∑ m ∈ s.biUnion (childMinima P), minimumBallMass A m ε * f m) =
      ∑ v : s, childMass A P v ε * x v := by
  rw [Finset.sum_biUnion (childMinima_pairwiseDisjoint P _),
    ← Finset.sum_coe_sort s (fun v => ∑ m ∈ childMinima P v, minimumBallMass A m ε * f m)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [childMass_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m hm => by rw [h v m hm]

open Classical in
/-- When `f` and `g` are constant on each child's leaves and their product vanishes outside
the merger, the leaf mass pairing is the sum of the child masses times the products of the
two child values. -/
theorem leafMassPair_eq_sum_childMass (A : MinimumBallFamily U) (P : Merger U)
    (ε : Spectral.Noise) (f g : Minimum U → ℝ) (x y : Child P → ℝ)
    (hf : ∀ v, ∀ m ∈ childMinima P v, f m = x v)
    (hg : ∀ v, ∀ m ∈ childMinima P v, g m = y v)
    (hzero : ∀ m ∉ mergerLeaves P, f m * g m = 0) :
    leafMassPair A ε f g = ∑ v, childMass A P v ε * x v * y v := by
  simp only [leafMassPair, mul_assoc]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion (childMinima P)))]
  · rw [← Finset.sum_coe_sort Finset.univ (fun v => childMass A P v ε * (x v * y v))]
    exact sum_minimumBallMass_mul_biUnion_childMinima A P ε Finset.univ
      (fun m => f m * g m) (fun v => x v * y v) fun v m hm => by rw [hf v m hm, hg v m hm]
  · intro m _ hm
    have hnot : m ∉ mergerLeaves P := by
      rintro ⟨v, hv, hmv⟩
      exact hm (Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, mem_childMinima.mpr hmv⟩)
    rw [hzero m hnot, mul_zero]

/-- Bound a finite weighted pairing by pointwise bounds on its weighted squares. -/
theorem abs_sum_mul_mul_le_card_mul_sqrt {I : Type*} (s : Finset I)
    (w x y : I → ℝ) {a b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, x i ≠ 0 → y i ≠ 0 → w i * x i ^ 2 ≤ a ∧ w i * y i ^ 2 ≤ b) :
    |∑ i ∈ s, w i * x i * y i| ≤ (s.card : ℝ) * Real.sqrt (a * b) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  by_cases hx : x i = 0
  · simpa only [hx, mul_zero, zero_mul, abs_zero] using Real.sqrt_nonneg (a * b)
  by_cases hy : y i = 0
  · simpa only [hy, mul_zero, abs_zero] using Real.sqrt_nonneg (a * b)
  obtain ⟨ha, hb⟩ := h i hi hx hy
  apply Real.abs_le_sqrt
  calc
    _ = (w i * x i ^ 2) * (w i * y i ^ 2) := by ring
    _ ≤ _ := mul_le_mul ha hb
      (mul_nonneg (hw i hi) (sq_nonneg _)) ((mul_nonneg (hw i hi) (sq_nonneg _)).trans ha)

/-- The contribution to the leaf energy from the edges of one merger. -/
def mergerLeafEnergy (ρ : TreeRepresentatives U) (P : Merger U) (ends : MergerEndpoints P)
    (κ : SeparatingSaddle U → ℝ) (a : Minimum U → ℝ) : ℝ :=
  ∑ z : MergerEdge P, κ z.val *
    edgeDifference (fun e => ρ.child P (ends.tail e))
      (fun e => ρ.child P (ends.head e)) a z ^ 2

/-- The leaf energy, summing once for every saddle at every merger. -/
def leafEnergy (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (κ : SeparatingSaddle U → ℝ)
    (a : Minimum U → ℝ) : ℝ :=
  ∑ P ∈ ps, mergerLeafEnergy ρ P (ends P) κ a

/-- The ungrounded exact leaf stiffness. -/
def leafStiffness (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (κ : SeparatingSaddle U → ℝ) :
    Matrix (Minimum U) (Minimum U) ℝ :=
  weightedStiffness (leafTail (ps := ps) ρ ends) (leafHead (ps := ps) ρ ends)
    (fun z => κ z.2.val)

open Classical in
/-- Ordered roots of the grounded leaf pencil with masses restricted to free leaves. -/
def leafSpectrum (A : MinimumBallFamily U) (ps : Finset (Merger U))
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (κ : SeparatingSaddle U → ℝ) (D : Pins U) (ε : Spectral.Noise) : List ℝ :=
  (Spectral.pencilPolynomial
    ((leafStiffness ps ρ ends κ).submatrix
      (Subtype.val : FreeMinimum D → Minimum U) Subtype.val)
    (fun m => minimumBallMass A m.val ε)).roots.sort

open Classical in
/-- The leaf forms are the exact mass sum and edge sum, with principal grounding. -/
theorem leaf_forms_eq {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (κ : SeparatingSaddle U → ℝ)
    (D : Pins U) (ε : Spectral.Noise) (a : Minimum U → ℝ) (x : FreeMinimum D → ℝ) :
    leafMassPair A ε a a = ∑ m, minimumBallMass A m ε * a m ^ 2 ∧
      leafEnergy ps ρ ends κ a = ∑ P ∈ ps, ∑ z : MergerEdge P, κ z.val *
        (a (ρ.child P ((ends P).head z)) - a (ρ.child P ((ends P).tail z))) ^ 2 ∧
      leafEnergy ps ρ ends κ (extendFreeMinimum D x) =
        dotProduct x (((leafStiffness ps ρ ends κ).submatrix
          (Subtype.val : FreeMinimum D → Minimum U) Subtype.val) *ᵥ x) ∧
      leafSpectrum A ps ρ ends κ D ε = (Spectral.pencilPolynomial
        ((leafStiffness ps ρ ends κ).submatrix
          (Subtype.val : FreeMinimum D → Minimum U) Subtype.val)
        (fun m => minimumBallMass A m.val ε)).roots.sort := by
  have energy_form (b : Minimum U → ℝ) :
      leafEnergy ps ρ ends κ b = dotProduct b (leafStiffness ps ρ ends κ *ᵥ b) := by
    rw [leafStiffness, weighted_stiffness_form]
    simp only [LeafEdge, Fintype.sum_sigma, mul_assoc, ← sq]
    change leafEnergy ps ρ ends κ b =
      ∑ P : ↥ps, mergerLeafEnergy ρ P.val (ends P.val) κ b
    exact (Finset.sum_coe_sort ps (fun P => mergerLeafEnergy ρ P (ends P) κ b)).symm
  refine ⟨?_, rfl, ?_, rfl⟩
  · simp only [leafMassPair, pow_two, mul_assoc]
  · rw [energy_form]
    change dotProduct ((Subtype.val : FreeMinimum D → Minimum U).extend x 0)
      (leafStiffness ps ρ ends κ *ᵥ
        (Subtype.val : FreeMinimum D → Minimum U).extend x 0) = _
    rw [extend_zero_dotProduct Subtype.val_injective,
      Matrix.mulVec_extend_zero Subtype.val_injective]
    rfl

open Classical in
/-- The leaf graph is connected both below each merger and on all minima. -/
theorem leaf_graph_connected {d : ℕ} {U : MorsePotential d} (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    let tail := leafTail (ps := ps) ρ ends
    let head := leafHead (ps := ps) ρ ends
    (∀ P (m n : Minimum U), m ∈ mergerLeaves P → n ∈ mergerLeaves P →
      Relation.ReflTransGen
        (fun v w => v ∈ mergerLeaves P ∧ w ∈ mergerLeaves P ∧ edgeAdjacent tail head v w) m n) ∧
      ∀ m n, Relation.ReflTransGen (edgeAdjacent tail head) m n := by
  let adj := edgeAdjacent (leafTail (ps := ps) ρ ends) (leafHead (ps := ps) ρ ends)
  let below (P : Merger U) (v w : Minimum U) := v ∈ mergerLeaves P ∧ w ∈ mergerLeaves P ∧ adj v w
  obtain ⟨hfinite, _, _, _, _, _, hlower, _, hroot, _⟩ := mergerTree U
  let : Finite (Merger U) := hfinite
  have hwf := Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) (fun P : Merger U => P.val.1))
  have childSubset (P : Merger U) (v : Child P) : clusterLeaves U v.val ⊆ mergerLeaves P :=
    fun _ hm => ⟨v.val, v.property, hm⟩
  have repMem (P : Merger U) (v : Child P) : ρ.child P v ∈ clusterLeaves U v.val :=
    mem_childMinima.mp (ρ.child_mem P v)
  have connected : ∀ (P : Merger U) (m n : Minimum U),
      m ∈ mergerLeaves P → n ∈ mergerLeaves P → Relation.ReflTransGen (below P) m n := by
    intro P
    induction P using hwf.induction with
    | h P lower =>
      have childWalk (v : Child P) (m n : Minimum U)
          (hm : m ∈ clusterLeaves U v.val) (hn : n ∈ clusterLeaves U v.val) :
          Relation.ReflTransGen (below P) m n := by
        rcases hlower P v with ⟨a, ha⟩ | ⟨Q, ⟨hQP, hQ⟩, _⟩
        · have hs : clusterLeaves U v.val = {a} := ha
          rw [hs, Set.mem_singleton_iff] at hm hn
          subst m
          subst n
          exact .refl
        · have hs : mergerLeaves Q = clusterLeaves U v.val := hQ
          have hsub : mergerLeaves Q ⊆ mergerLeaves P := hs.symm ▸ childSubset P v
          exact Relation.ReflTransGen.mono
            (fun _ _ h => ⟨hsub h.1, hsub h.2.1, h.2.2⟩) m n
            (lower Q hQP m n (hs.symm ▸ hm) (hs.symm ▸ hn))
      have hwalk := (mergerEdge_endpoints_and_walks P).2.2.2
      have liftEndpoints {z : MergerEdge P} {v w : Child P}
          (h : SeparatingEdge U z.val.val v.val w.val) :
          leafTail ρ ends (⟨⟨P, complete P⟩, z⟩ : LeafEdge ps) = ρ.child P v ∧
            leafHead ρ ends (⟨⟨P, complete P⟩, z⟩ : LeafEdge ps) = ρ.child P w := by
        have heq := (ends P).eq_pair_of_edge h
        exact ⟨congrArg (ρ.child P) (congrArg Prod.fst heq),
          congrArg (ρ.child P) (congrArg Prod.snd heq)⟩
      have repWalk (v w : Child P) :
          Relation.ReflTransGen (below P) (ρ.child P v) (ρ.child P w) := by
        refine Relation.ReflTransGen.lift (ρ.child P) ?_ v w (hwalk v w)
        rintro a b ⟨z, hab⟩
        refine ⟨childSubset P a (repMem P a), childSubset P b (repMem P b),
          ⟨⟨⟨P, complete P⟩, z⟩, ?_⟩⟩
        exact hab.elim (fun h => Or.inl (liftEndpoints h)) (fun h => Or.inr (liftEndpoints h).symm)
      rintro m n ⟨C, hC, hm⟩ ⟨D, hD, hn⟩
      let v : Child P := ⟨C, hC⟩
      let w : Child P := ⟨D, hD⟩
      exact (childWalk v m _ hm (repMem P v)).trans
        ((repWalk v w).trans (childWalk w _ n (repMem P w) hn))
  refine ⟨connected, ?_⟩
  intro m n
  by_cases hcard : 2 ≤ (minima U).card
  · obtain ⟨P, hP, _⟩ := hroot hcard
    have hs : mergerLeaves P = Set.univ := hP
    exact Relation.ReflTransGen.mono (fun _ _ h => h.2.2) m n
      (connected P m n (hs.symm ▸ Set.mem_univ m) (hs.symm ▸ Set.mem_univ n))
  · have hsmall : (minima U).card ≤ 1 := by omega
    have : Subsingleton (Minimum U) := Finset.card_le_one_iff_subsingleton_coe.mp hsmall
    have hmn : m = n := Subsingleton.elim m n
    subst n
    exact .refl

/-- A child's representative value minus its parent merger's representative value. -/
def leafChildDifference (ρ : TreeRepresentatives U) (P : Merger U)
    (a : Minimum U → ℝ) (v : Child P) : ℝ :=
  a (ρ.child P v) - a (ρ.merger P)

end EyringKramer.Multiwell.Hierarchy

end
