module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.HarmonicExtension
public import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
public import EyringKramer.Multiwell.Hierarchy.Network.WeightedRelayReduction
import EyringKramer.Multiwell.Hierarchy.Network.WeightedStiffnessKernel
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints

/-! # Grounds and coordinate spaces of a merger bottom group -/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

open Classical in
/-- Children meeting a pin and children strictly below the current available bottom. -/
def groundChildren (D : Pins U) (P : Merger U) (b : Bottom D P) : Finset (Child P) :=
  Finset.univ.filter fun v => (∃ m ∈ D, m.val ∈ v.val) ∨ childBottom P v < b.val

open Classical in
/-- The active, relay and ground children partition a merger at an available bottom. -/
theorem available_children_partition {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P) :
    let A := activeChildren D P b
    let R := relayChildren D P b
    let G := groundChildren D P b
    A.Nonempty ∧ Disjoint A R ∧ Disjoint A G ∧ Disjoint R G ∧
      A ∪ R ∪ G = Finset.univ ∧
      (G = ∅ ↔ Disjoint (↑D : Set (Minimum U)) (mergerLeaves P) ∧
        ∀ v : Child P, b.val ≤ childBottom P v) ∧
      ∀ v : Child P, v ∈ G ↔ v ∉ A ∧ v ∉ R := by
  intro A R G
  have memA (v : Child P) :
      v ∈ A ↔ childBottom P v = b.val ∧ ∀ m ∈ D, m.val ∉ v.val := by
    simp only [A, activeChildren, Finset.mem_filter, Finset.mem_univ, true_and]
  have memR (v : Child P) :
      v ∈ R ↔ b.val < childBottom P v ∧ ∀ m ∈ D, m.val ∉ v.val := by
    simp only [R, relayChildren, Finset.mem_filter, Finset.mem_univ, true_and]
  have memG (v : Child P) :
      v ∈ G ↔ (∃ m ∈ D, m.val ∈ v.val) ∨ childBottom P v < b.val := by
    simp only [G, groundChildren, Finset.mem_filter, Finset.mem_univ, true_and]
  have hA : A.Nonempty := by
    have hb := b.val_mem_availableBottoms
    simp only [availableBottoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hb
    obtain ⟨v, hfree, heq⟩ := hb
    exact ⟨v, (memA v).2 ⟨heq, hfree⟩⟩
  have hAR : Disjoint A R := Finset.disjoint_left.2 fun {v} ha hr =>
    (ne_of_gt ((memR v).1 hr).1) ((memA v).1 ha).1
  have hG (v : Child P) : v ∈ G ↔ v ∉ A ∧ v ∉ R := by
    rw [memG, memA, memR]
    constructor
    · rintro (⟨m, hm, hv⟩ | hlt)
      · exact ⟨fun ha => ha.2 m hm hv, fun hr => hr.2 m hm hv⟩
      · exact ⟨fun ha => (ne_of_lt hlt) ha.1, fun hr => (lt_asymm hlt) hr.1⟩
    · rintro ⟨ha, hr⟩
      by_cases hp : ∃ m ∈ D, m.val ∈ v.val
      · exact Or.inl hp
      · have hfree (m : Minimum U) (hm : m ∈ D) (hv : m.val ∈ v.val) : False :=
          hp ⟨m, hm, hv⟩
        rcases lt_trichotomy (childBottom P v) b.val with hlt | heq | hgt
        · exact Or.inr hlt
        · exact (ha ⟨heq, hfree⟩).elim
        · exact (hr ⟨hgt, hfree⟩).elim
  refine ⟨hA, hAR, Finset.disjoint_left.2 (fun {v} ha hg => ((hG v).1 hg).1 ha),
    Finset.disjoint_left.2 (fun {v} hr hg => ((hG v).1 hg).2 hr), ?_, ?_, hG⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, hG, ← not_or, or_not]
  · rw [Finset.eq_empty_iff_forall_notMem, Set.disjoint_left]
    constructor
    · intro hg
      refine ⟨?_, fun v => le_of_not_gt (fun hlt => hg v ((memG v).2 (Or.inr hlt)))⟩
      rintro m hm ⟨v, hv, hmv⟩
      exact hg ⟨v, hv⟩ ((memG ⟨v, hv⟩).2 (Or.inl ⟨m, Finset.mem_coe.1 hm, hmv⟩))
    · rintro ⟨hp, hb⟩ v hv
      rcases (memG v).1 hv with ⟨m, hm, hmv⟩ | hlt
      · exact hp (Finset.mem_coe.2 hm) ⟨v.val, v.val_mem_children, hmv⟩
      · exact (not_lt_of_ge (hb v)) hlt

/-- The diagonal-mass mean functional on active values. -/
def activeMassMean {D : Pins U} {P : Merger U} {b : Bottom D P}
    (m : ActiveChild D P b → ℝ) : (ActiveChild D P b → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v, m v • LinearMap.proj v

open Classical in
/-- All active coordinates when grounded and the mass-mean-zero subspace otherwise. -/
def groupSpace (D : Pins U) (P : Merger U) (b : Bottom D P)
    (m : ActiveChild D P b → ℝ) : Submodule ℝ (ActiveChild D P b → ℝ) :=
  if groundChildren D P b = ∅ then (activeMassMean m).ker else ⊤

open Classical Matrix in
/-- Positive merger conductances have constant kernel, and trivial kernel after grounding. -/
theorem merger_stiffness_kernel {d : ℕ} {U : MorsePotential d} (P : Merger U)
    (ends : MergerEndpoints P) (w : MergerEdge P → ℝ) (hw : ∀ z, 0 < w z) :
    let C := mergerLaplacian P w
    C.PosSemidef ∧ (∀ x, dotProduct x (C *ᵥ x) = 0 ↔ ∃ t : ℝ, ∀ v, x v = t) ∧
      ∀ (G : Finset (Child P)), G.Nonempty →
        let F : Finset (Child P) := Finset.univ \ G
        ∀ x : ↥F → ℝ,
          dotProduct (extendVertices F x) (C *ᵥ extendVertices F x) = 0 ↔ x = 0 := by
  have hpaths := (mergerEdge_endpoints_and_walks P).2.2.2
  have hwalk : ∀ a b, Relation.ReflTransGen (edgeAdjacent ends.tail ends.head) a b := by
    intro a b
    refine Relation.ReflTransGen.mono ?_ a b (hpaths a b)
    rintro u v ⟨z, h | h⟩
    · exact ⟨z, Or.inl (Prod.mk.inj (ends.eq_pair_of_edge h))⟩
    · have heq := ends.eq_pair_of_edge h
      exact ⟨z, Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩⟩
  obtain ⟨hsymm, hpair, _⟩ := merger_stiffness_form P ends w
  have hform (x : Child P → ℝ) :
      dotProduct x (mergerLaplacian P w *ᵥ x) =
        dotProduct x (weightedStiffness ends.tail ends.head w *ᵥ x) := by
    rw [hpair, weighted_stiffness_form]
  have hk := weighted_stiffness_connected_kernel ends.tail ends.head w hw hwalk
  -- The generic complement uses classical equality, while children inherit subtype equality.
  have hdec : (fun a b : Child P => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Child P)) := Subsingleton.elim _ _
  rw [hdec] at hk
  dsimp only at hk ⊢
  refine ⟨?_, fun x => ?_, fun G hG x => ?_⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    intro x
    rw [star_trivial, hform]
    simpa only [star_trivial] using hk.1.dotProduct_mulVec_nonneg x
  · rw [hform]
    exact hk.2.1 x
  · rw [hform]
    exact hk.2.2 G hG x

open Classical in
/-- The relay block is positive definite because the zero extension vanishes on active children. -/
theorem relay_block_posDef {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P) (w : MergerEdge P → ℝ)
    (hw : ∀ z, 0 < w z) :
    ((mergerLaplacian P w).submatrix (Subtype.val : RelayChild D P b → Child P)
      Subtype.val).PosDef := by
  let ends := MergerEndpoints.canonical P
  obtain ⟨hpos, hkernel, _⟩ := merger_stiffness_kernel P ends w hw
  obtain ⟨⟨a, ha⟩, hAR, _⟩ := available_children_partition D P b
  have haR : a ∉ relayChildren D P b := fun hr => Finset.disjoint_left.mp hAR ha hr
  let ι : RelayChild D P b → Child P := Subtype.val
  have hι : Function.Injective ι := Subtype.val_injective
  have hblock := hpos.submatrix ι
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hblock.isHermitian
  intro x hx
  refine lt_of_le_of_ne (hblock.dotProduct_mulVec_nonneg x) (fun hzero => hx ?_)
  have hform : dotProduct (ι.extend x 0) ((mergerLaplacian P w).mulVec (ι.extend x 0)) = 0 := by
    calc
      _ = dotProduct x (((mergerLaplacian P w).submatrix ι ι).mulVec x) := by
        rw [extend_zero_dotProduct hι, Matrix.mulVec_extend_zero hι]
        rfl
      _ = 0 := by simpa only [star_trivial] using hzero.symm
  obtain ⟨t, ht⟩ := (hkernel _).mp hform
  have hta : (ι.extend x 0) a = 0 :=
    Function.extend_apply' (f := ι) x 0 a (fun ⟨v, hv⟩ => haR (hv ▸ v.property))
  funext v
  rw [← hι.extend_apply x 0 v, ht, ← ht a, hta]
  rfl

open Classical Matrix in
private theorem harmonicExtension_mulVec_eq_lift
    (D : Pins U) (P : Merger U) (b : Bottom D P) (C : Matrix (Child P) (Child P) ℝ)
    (hR : IsUnit (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : ActiveChild D P b → ℝ) :
    let a : ActiveChild D P b → Child P := Subtype.val
    let r : RelayChild D P b → Child P := Subtype.val
    let R := C.submatrix r r
    let Cra := C.submatrix r a
    harmonicExtension D P b C hR *ᵥ x = a.extend x 0 + r.extend (-((R⁻¹ * Cra) *ᵥ x)) 0 := by
  intro a r R Cra
  let T := harmonicExtension D P b C hR
  let z := -((R⁻¹ * Cra) *ᵥ x)
  have ha : Function.Injective a := Subtype.val_injective
  have hr : Function.Injective r := Subtype.val_injective
  have hAR := Finset.disjoint_left.mp (available_children_partition D P b).2.1
  have hnot {s : Finset (Child P)} {v : Child P} (hv : v ∉ s) :
      ¬∃ w : ↥s, w.val = v := by
    rintro ⟨w, rfl⟩
    exact hv w.property
  funext v
  change dotProduct (T v) x = a.extend x 0 v + r.extend z 0 v
  by_cases hvA : v ∈ activeChildren D P b
  · let w : ActiveChild D P b := ⟨v, hvA⟩
    have hvR := hAR hvA
    have hrow : T v = Pi.single w 1 := by
      funext q
      have heq : v = q.val ↔ q = w :=
        ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
      simp only [T, harmonicExtension, of_apply, heq, dite_eq_right hvR, Pi.single_apply]
    rw [hrow, single_one_dotProduct, Function.extend_apply' _ _ _ (hnot hvR),
      Pi.zero_apply, add_zero]
    exact (ha.extend_apply x 0 w).symm
  · have hne (q : ActiveChild D P b) : v ≠ q.val := fun h => hvA (h ▸ q.property)
    rw [Function.extend_apply' _ _ _ (hnot hvA), Pi.zero_apply, zero_add]
    by_cases hvR : v ∈ relayChildren D P b
    · let w : RelayChild D P b := ⟨v, hvR⟩
      have hrow : T v = -(R⁻¹ * Cra) w := by
        funext q
        simp only [T, harmonicExtension, of_apply, ite_eq_right (hne q), dite_eq_left hvR]
        rfl
      rw [hrow, neg_dotProduct]
      exact (hr.extend_apply z 0 w).symm
    · have hrow : T v = 0 := by
        funext q
        simp only [T, harmonicExtension, of_apply, ite_eq_right (hne q), dite_eq_right hvR,
          Pi.zero_apply]
      rw [hrow, zero_dotProduct, Function.extend_apply' _ _ _ (hnot hvR)]
      rfl

-- Only the relay inclusion is needed to evaluate the stationarity condition.
set_option linter.unusedVariables false in
open Matrix in
open Classical in
/-- The grounded energy splits into the Schur energy and the relay error energy. -/
theorem relay_block_completion {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P) (C : Matrix (Child P) (Child P) ℝ)
    (hC : C.IsSymm)
    (hpos : (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).PosDef) :
    let a : ActiveChild D P b → Child P := Subtype.val
    let r : RelayChild D P b → Child P := Subtype.val
    let R := C.submatrix r r
    ∃ hR : IsUnit R.det, ∀ (x : ActiveChild D P b → ℝ) (y : RelayChild D P b → ℝ),
      let T := harmonicExtension D P b C hR
      let lift := (extendVertices (activeChildren D P b) x) + extendVertices (relayChildren D P b) y
      let ystar := fun v => (T *ᵥ x) (r v)
      dotProduct lift (C *ᵥ lift) = dotProduct x (reducedStiffness D P b C hR *ᵥ x) +
        dotProduct (y - ystar) (R *ᵥ (y - ystar)) ∧
        (∀ v : RelayChild D P b, (C *ᵥ (T *ᵥ x)) (r v) = 0) := by
  intro a r R
  have hR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hpos.isUnit
  refine ⟨hR, ?_⟩
  intro x y T lift ystar
  let A := C.submatrix a a
  let B := C.submatrix a r
  let Cra := C.submatrix r a
  let z := -((R⁻¹ * Cra) *ᵥ x)
  have ha : Function.Injective a := Subtype.val_injective
  have hr : Function.Injective r := Subtype.val_injective
  have hAR := Finset.disjoint_left.mp (available_children_partition D P b).2.1
  have hT : T *ᵥ x = a.extend x 0 + r.extend z 0 :=
    harmonicExtension_mulVec_eq_lift D P b C hR x
  have hnot {s : Finset (Child P)} {v : Child P} (hv : v ∉ s) :
      ¬∃ w : ↥s, w.val = v := by
    rintro ⟨w, rfl⟩
    exact hv w.property
  have hz : ystar = z := by
    funext v
    change (T *ᵥ x) (r v) = z v
    rw [hT, Pi.add_apply, hr.extend_apply,
      Function.extend_apply' _ _ _ (hnot fun hv => hAR hv v.property), Pi.zero_apply, zero_add]
  have hrows {J : Type} (i : J → Child P) (w : RelayChild D P b → ℝ) :
      (C *ᵥ (a.extend x 0 + r.extend w 0)) ∘ i =
        C.submatrix i a *ᵥ x + C.submatrix i r *ᵥ w := by
    change C.submatrix i id *ᵥ (a.extend x 0 + r.extend w 0) = _
    rw [mulVec_add, mulVec_extend_zero ha, mulVec_extend_zero hr]
    rfl
  have hstationary : (C *ᵥ (T *ᵥ x)) ∘ r = 0 := by
    rw [hT, hrows]
    change Cra *ᵥ x + R *ᵥ (-((R⁻¹ * Cra) *ᵥ x)) = 0
    rw [mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv R hR, Matrix.one_mul,
      add_neg_cancel]
  refine ⟨?_, fun v => congrFun hstationary v⟩
  have hcross : Bᴴ = Cra := by
    ext i j
    simpa only [B, Cra, conjTranspose_apply, star_trivial, submatrix_apply] using
      hC.apply (r i) (a j)
  let : Invertible R := invertibleOfIsUnitDet R hR
  have hschur := schur_complement_eq₂₂ A B x y hpos.isHermitian
  rw [hcross] at hschur
  simp only [star_trivial, ← dotProduct_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sumElim_dotProduct_sumElim] at hschur
  have herror : (R⁻¹ * Cra) *ᵥ x + y = y - z := by
    dsimp only [z]
    rw [sub_neg_eq_add, add_comm]
  rw [herror] at hschur
  change dotProduct (a.extend x 0 + r.extend y 0)
    (C *ᵥ (a.extend x 0 + r.extend y 0)) = _
  rw [add_dotProduct, extend_zero_dotProduct ha, extend_zero_dotProduct hr, hrows, hrows, hz]
  exact hschur.trans (add_comm _ _)

open Matrix in
open Classical in
/-- The harmonic extension uniquely minimizes the energy at fixed active and ground values. -/
theorem harmonic_extension_minimizes {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P) (C : Matrix (Child P) (Child P) ℝ)
    (hC : C.IsSymm)
    (hpos : (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).PosDef) :
    ∃ hR : IsUnit (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det,
      ∀ x : ActiveChild D P b → ℝ,
        let T := harmonicExtension D P b C hR
        let S := reducedStiffness D P b C hR
        let y := T *ᵥ x
        (∀ v : ActiveChild D P b, y v.val = x v) ∧
        (fun v : RelayChild D P b => y v.val) =
          -((C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val)⁻¹ *ᵥ
            (C.submatrix (Subtype.val : RelayChild D P b → Child P)
              (Subtype.val : ActiveChild D P b → Child P) *ᵥ x)) ∧
        (∀ v ∈ groundChildren D P b, y v = 0) ∧
        dotProduct y (C *ᵥ y) = dotProduct x (S *ᵥ x) ∧
        ∀ z : Child P → ℝ, (∀ v : ActiveChild D P b, z v.val = x v) →
          (∀ v ∈ groundChildren D P b, z v = 0) →
          dotProduct x (S *ᵥ x) ≤ dotProduct z (C *ᵥ z) ∧
            (dotProduct z (C *ᵥ z) = dotProduct x (S *ᵥ x) ↔ z = y) := by
  obtain ⟨hR, hcompletion⟩ := relay_block_completion D P b C hC hpos
  refine ⟨hR, ?_⟩
  intro x T S y
  let a : ActiveChild D P b → Child P := Subtype.val
  let r : RelayChild D P b → Child P := Subtype.val
  let R := C.submatrix r r
  let restrictRelay (z : Child P → ℝ) : RelayChild D P b → ℝ := z ∘ r
  let lift (w : RelayChild D P b → ℝ) : Child P → ℝ := a.extend x 0 + r.extend w 0
  let wstar := -(R⁻¹ *ᵥ (C.submatrix r a *ᵥ x))
  have ha : Function.Injective a := Subtype.val_injective
  have hr : Function.Injective r := Subtype.val_injective
  obtain ⟨_, hAR, _, _, _, _, hG⟩ := available_children_partition D P b
  have hzero {s : Finset (Child P)} (f : ↥s → ℝ) {v : Child P} (hv : v ∉ s) :
      (Subtype.val : ↥s → Child P).extend f 0 v = 0 :=
    Function.extend_apply' (f := (Subtype.val : ↥s → Child P)) f 0 v
      fun ⟨q, hq⟩ => hv (hq ▸ q.property)
  have hliftA (w : RelayChild D P b → ℝ) (v : ActiveChild D P b) :
      lift w v.val = x v := by
    change (a.extend x 0 + r.extend w 0) (a v) = x v
    rw [Pi.add_apply, ha.extend_apply,
      hzero w (fun hv => Finset.disjoint_left.mp hAR v.property hv),
      add_zero]
  have hliftR (w : RelayChild D P b → ℝ) (v : RelayChild D P b) :
      lift w v.val = w v := by
    change (a.extend x 0 + r.extend w 0) (r v) = w v
    rw [Pi.add_apply, hr.extend_apply,
      hzero x (fun hv => Finset.disjoint_left.mp hAR hv v.property),
      zero_add]
  have hliftG (w : RelayChild D P b → ℝ) (v : Child P) (hv : v ∈ groundChildren D P b) :
      lift w v = 0 := by
    obtain ⟨hna, hnr⟩ := (hG v).mp hv
    change (a.extend x 0 + r.extend w 0) v = 0
    rw [Pi.add_apply, hzero x hna, hzero w hnr, add_zero]
  have hlift (z : Child P → ℝ) (hzA : ∀ v : ActiveChild D P b, z v.val = x v)
      (hzG : ∀ v ∈ groundChildren D P b, z v = 0) : z = lift (restrictRelay z) := by
    funext v
    by_cases hvA : v ∈ activeChildren D P b
    · exact (hzA ⟨v, hvA⟩).trans (hliftA _ ⟨v, hvA⟩).symm
    by_cases hvR : v ∈ relayChildren D P b
    · exact (hliftR (restrictRelay z) ⟨v, hvR⟩).symm
    have hvG := (hG v).mpr ⟨hvA, hvR⟩
    exact (hzG v hvG).trans (hliftG _ v hvG).symm
  have hy : y = lift wstar := by
    have h := harmonicExtension_mulVec_eq_lift D P b C hR x
    dsimp only at h
    rw [← mulVec_mulVec] at h
    exact h
  have hyA (v : ActiveChild D P b) : y v.val = x v :=
    (congrFun hy v.val).trans (hliftA wstar v)
  have hyR : restrictRelay y = wstar := funext fun v =>
    (congrFun hy v.val).trans (hliftR wstar v)
  have hyG (v : Child P) (hv : v ∈ groundChildren D P b) : y v = 0 :=
    (congrFun hy v).trans (hliftG wstar v hv)
  -- The only change in energy is the quadratic form of the relay error.
  have henergy (z : Child P → ℝ) (hzA : ∀ v : ActiveChild D P b, z v.val = x v)
      (hzG : ∀ v ∈ groundChildren D P b, z v = 0) :
      let e := restrictRelay z - restrictRelay y
      dotProduct z (C *ᵥ z) = dotProduct x (S *ᵥ x) + dotProduct e (R *ᵥ e) := by
    have h : dotProduct (lift (restrictRelay z)) (C *ᵥ lift (restrictRelay z)) =
        dotProduct x (S *ᵥ x) + dotProduct (restrictRelay z - restrictRelay y)
          (R *ᵥ (restrictRelay z - restrictRelay y)) := (hcompletion x (restrictRelay z)).1
    rwa [← hlift z hzA hzG] at h
  have hyEnergy : dotProduct y (C *ᵥ y) = dotProduct x (S *ᵥ x) := by
    simpa only [sub_self, zero_dotProduct, add_zero] using henergy y hyA hyG
  refine ⟨hyA, hyR, hyG, hyEnergy, ?_⟩
  intro z hzA hzG
  let e := restrictRelay z - restrictRelay y
  have h := henergy z hzA hzG
  change dotProduct z (C *ᵥ z) = dotProduct x (S *ᵥ x) + dotProduct e (R *ᵥ e) at h
  constructor
  · rw [h]
    apply le_add_of_nonneg_right
    simpa only [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg e
  · refine ⟨fun hz => ?_, fun hz => hz ▸ hyEnergy⟩
    have he : e = 0 := by
      by_contra hne
      have hstrict : 0 < dotProduct e (R *ᵥ e) := by
        simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hne
      rw [hz] at h
      exact (lt_add_of_pos_right _ hstrict).ne h
    have hrEq : restrictRelay z = restrictRelay y := sub_eq_zero.mp he
    exact (hlift z hzA hzG).trans ((congrArg lift hrEq).trans (hlift y hyA hyG).symm)

open Matrix in
open Classical in
/-- The reduced merger stiffness is positive semidefinite, with constant modes only when
there is no grounded child. -/
theorem reduced_stiffness_kernel {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P) (w : MergerEdge P → ℝ)
    (hw : ∀ z, 0 < w z)
    (hR : IsUnit ((mergerLaplacian P w).submatrix (Subtype.val : RelayChild D P b → Child P)
      Subtype.val).det) :
    let S := reducedStiffness D P b (mergerLaplacian P w) hR
    S.PosSemidef ∧ (∀ x, S *ᵥ x = 0 ↔
      if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0) := by
  intro S
  let C := mergerLaplacian P w
  let ends := MergerEndpoints.canonical P
  obtain ⟨hC, hkernel, _⟩ := merger_stiffness_kernel P ends w hw
  have hrelay := relay_block_posDef D P b w hw
  obtain ⟨_, hminimum⟩ := harmonic_extension_minimizes D P b C
    (isHermitian_iff_isSymm.mp hC.isHermitian) hrelay
  have hS : S.PosSemidef := by
    let a : ActiveChild D P b → Child P := Subtype.val
    let r : RelayChild D P b → Child P := Subtype.val
    let i := Sum.elim a r
    let B := C.submatrix a r
    have hcross : Bᴴ = C.submatrix r a := by
      ext v u
      exact hC.isHermitian.apply _ _
    have hblocks : fromBlocks (C.submatrix a a) B Bᴴ (C.submatrix r r) = C.submatrix i i := by
      rw [hcross]
      exact fromBlocks_toBlocks (C.submatrix i i)
    let : Invertible (C.submatrix r r) := invertibleOfIsUnitDet _ hR
    have hblock := hC.submatrix i
    rw [← hblocks] at hblock
    change (C.submatrix a a - B * (C.submatrix r r)⁻¹ * C.submatrix r a).PosSemidef
    simpa only [hcross] using (PosDef.fromBlocks₂₂ (C.submatrix a a) B hrelay).mp hblock
  refine ⟨hS, fun x => ?_⟩
  obtain ⟨hactive, _, hground, henergy, hmin⟩ := hminimum x
  rw [← hS.dotProduct_mulVec_zero_iff, star_trivial]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := (hkernel _).mp (henergy.trans hx)
    have hxconst (v : ActiveChild D P b) : x v = t := (hactive v).symm.trans (ht v.val)
    split_ifs with hG
    · exact ⟨t, hxconst⟩
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hG
      have htzero := (ht v).symm.trans (hground v hv)
      exact funext fun v => (hxconst v).trans htzero
  · split_ifs with hG
    · rintro ⟨t, ht⟩
      have hzero := (hkernel (fun _ => t)).mpr ⟨t, fun _ => rfl⟩
      have hle := (hmin (fun _ => t) (fun v => (ht v).symm) (by
        intro v hv
        rw [hG] at hv
        exact (Finset.notMem_empty v hv).elim)).1
      have hnonneg : 0 ≤ dotProduct x (S *ᵥ x) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
      exact le_antisymm (hle.trans_eq hzero) hnonneg
    · rintro rfl
      exact zero_dotProduct _

end EyringKramer.Multiwell.Hierarchy

end
