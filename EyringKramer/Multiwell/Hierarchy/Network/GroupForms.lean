module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
public import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Network.ScalarMassScale
import EyringKramer.Multiwell.Spectral.Local.Objects
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Bottom-group forms and their extensions to the leaf coordinates -/

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- A merger and an available bottom in that merger. -/
abbrev GroupIndex (D : Pins U) (ps : Finset (Merger U)) :=
  Σ P : ↥ps, Bottom D P.val

/-- The subspace of active coordinates equipped with the exact diagonal mass. -/
abbrev ExactGroupSpace (A : MinimumBallFamily U) (D : Pins U) (P : Merger U)
    (b : Bottom D P) (ε : Spectral.Noise) :=
  groupSpace D P b (fun v => normalizedChildMass A P b v.val ε)

/-- The finite direct sum of exact group spaces, with one constant coordinate if the pin set
is empty. -/
abbrev GroupSum (A : MinimumBallFamily U) (D : Pins U) (ps : Finset (Merger U))
    (ε : Spectral.Noise) :=
  ((i : GroupIndex D ps) → ExactGroupSpace A D i.1.val i.2 ε) × (Fin (zeroSlot D) → ℝ)

/-- The physical active mass of a bottom-group coordinate. -/
def groupMass (A : MinimumBallFamily U) (D : Pins U) (P : Merger U)
    (b : Bottom D P) (ε : Spectral.Noise) (x : ActiveChild D P b → ℝ) : ℝ :=
  thermalScale d b.val ε * ∑ v, normalizedChildMass A P b v.val ε * x v ^ 2

/-- The physical energy of a bottom group, obtained from its normalized Schur complement. -/
def groupEnergy (D : Pins U) (P : Merger U) (b : Bottom D P) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ)
    (hR : IsUnit ((normalizedMergerStiffness P ε κ).submatrix
      (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : ActiveChild D P b → ℝ) : ℝ :=
  thermalScale d P.val.1 ε *
    dotProduct x (reducedStiffness D P b (normalizedMergerStiffness P ε κ) hR *ᵥ x)

open Classical in
/-- The exact group space and its mass and energy forms at their respective thermal scales. -/
theorem exact_group_space_forms {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (D : Pins U) (P : Merger U) (b : Bottom D P)
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    let m := (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)
    let S := reducedStiffness D P b (normalizedMergerStiffness P ε κ) (hR P b)
    (∀ x : ActiveChild D P b → ℝ,
      x ∈ ExactGroupSpace A D P b ε ↔
        (groundChildren D P b = ∅ → (∑ v, m v * x v) = 0)) ∧
      ∀ x : ExactGroupSpace A D P b ε,
        groupMass A D P b ε x.val =
          thermalScale d b.val ε * (∑ v, m v * x.val v ^ 2) ∧
        groupEnergy D P b ε κ (hR P b) x.val =
          thermalScale d P.val.1 ε * dotProduct x.val (S *ᵥ x.val) := by
  intro m S
  constructor
  · intro x
    change x ∈ groupSpace D P b m ↔
      (groundChildren D P b = ∅ → (∑ v, m v * x v) = 0)
    by_cases hG : groundChildren D P b = ∅
    · rw [groupSpace, ite_eq_left hG, LinearMap.mem_ker]
      simp only [activeMassMean, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      exact ⟨fun hx _ => hx, fun hx => hx hG⟩
    · rw [groupSpace, ite_eq_right hG]
      exact ⟨fun _ h => (hG h).elim, fun _ => Submodule.mem_top⟩
  · intro x
    exact ⟨rfl, rfl⟩

open Classical in
/-- A child vector lifted to leaves by assigning its value on each child and zero outside. -/
def extendChildValues (P : Merger U) : (Child P → ℝ) →ₗ[ℝ] (Minimum U → ℝ) :=
  LinearMap.pi fun m => ∑ v : Child P,
    if m.val ∈ v.val then LinearMap.proj v else 0

/-- Extend active values harmonically to the children and then constantly to their leaves. -/
def groupLeafLift (D : Pins U) (P : Merger U) (b : Bottom D P)
    (C : Matrix (Child P) (Child P) ℝ)
    (hR : IsUnit (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    (ActiveChild D P b → ℝ) →ₗ[ℝ] (Minimum U → ℝ) :=
  (extendChildValues P).comp (harmonicExtension D P b C hR).mulVecLin

open Classical in
/-- The group lift is constant on each child and vanishes on ground children and pins. -/
theorem group_leaf_lift_values {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (D : Pins U) (P : Merger U) (b : Bottom D P)
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : ExactGroupSpace A D P b ε) :
    let T := harmonicExtension D P b (normalizedMergerStiffness P ε κ) (hR P b)
    let f := groupLeafLift D P b (normalizedMergerStiffness P ε κ) (hR P b) x.val
    (∀ v : Child P, ∀ m ∈ childMinima P v, f m = (T *ᵥ x.val) v) ∧
      (∀ m ∉ mergerLeaves P, f m = 0) ∧
      (∀ v ∈ groundChildren D P b, ∀ m ∈ childMinima P v, f m = 0) ∧
      (∀ m ∈ D, f m = 0) ∧
      ∀ v : Child P, (T *ᵥ x.val) v ≠ 0 →
        (v ∈ activeChildren D P b ∨ v ∈ relayChildren D P b) ∧
          Disjoint D (childMinima P v) ∧ b.val ≤ childBottom P v := by
  intro T f
  have component (v : Child P) {m : Minimum U} (hm : m.val ∈ v.val) :
      v.val = connectedComponentIn {y | (U.U y : WithTop ℝ) < P.val.1} m.val := by
    simpa only [WithTop.coe_lt_coe] using (child_eq_connectedComponentIn v hm)
  have hsum (m : Minimum U) :
      f m = ∑ v : Child P, if m.val ∈ v.val then (T *ᵥ x.val) v else 0 := by
    change (extendChildValues P) (T.mulVecLin x.val) m = _
    simp only [extendChildValues, LinearMap.pi_apply, LinearMap.sum_apply, Matrix.mulVecLin_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hm : m.val ∈ v.val
    · rw [ite_eq_left hm, ite_eq_left hm, LinearMap.proj_apply]
    · rw [ite_eq_right hm, ite_eq_right hm, LinearMap.zero_apply]
  have hchild (v : Child P) (m : Minimum U) (hm : m ∈ childMinima P v) :
      f m = (T *ᵥ x.val) v := by
    have hmv := mem_childMinima.mp hm
    rw [hsum, Finset.sum_eq_single_of_mem v (Finset.mem_univ v), ite_eq_left hmv]
    intro w _ hw
    exact ite_eq_right fun hmw =>
      hw (Subtype.ext ((component w hmw).trans (component v hmv).symm))
  have houtside (m : Minimum U) (hm : m ∉ mergerLeaves P) : f m = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero fun v _ =>
      ite_eq_right fun hmv => hm ⟨v.val, v.val_mem_children, hmv⟩
  obtain ⟨_, _, _, _, _, _, hpartition⟩ := available_children_partition D P b
  have hground (v : Child P) (hv : v ∈ groundChildren D P b) : (T *ᵥ x.val) v = 0 := by
    obtain ⟨hna, hnr⟩ := (hpartition v).mp hv
    have hrow : T v = 0 := by
      funext w
      have hne : v ≠ w.val := fun h => hna (h ▸ w.property)
      simp only [T, harmonicExtension, Matrix.of_apply, ite_eq_right hne, dite_eq_right hnr,
        Pi.zero_apply]
    change dotProduct (T v) x.val = 0
    rw [hrow, zero_dotProduct]
  have memGround (v : Child P) : v ∈ groundChildren D P b ↔
      (∃ m ∈ D, m.val ∈ v.val) ∨ childBottom P v < b.val := by
    simp only [groundChildren, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hchild, houtside, fun v hv m hm => (hchild v m hm).trans (hground v hv), ?_, ?_⟩
  · intro m hm
    by_cases h : m ∈ mergerLeaves P
    · obtain ⟨w, hw, hmw⟩ := h
      let v : Child P := ⟨w, hw⟩
      exact (hchild v m (mem_childMinima.mpr hmw)).trans
        (hground v ((memGround v).mpr (Or.inl ⟨m, hm, hmw⟩)))
    · exact houtside m h
  · intro v hv
    have hng : v ∉ groundChildren D P b := fun hg => hv (hground v hg)
    refine ⟨?_, Finset.disjoint_left.mpr ?_, le_of_not_gt fun hlt => ?_⟩
    · by_contra hn
      exact hng ((hpartition v).mpr (not_or.mp hn))
    · intro m hm hmv
      exact hng ((memGround v).mpr (Or.inl ⟨m, hm, mem_childMinima.mp hmv⟩))
    · exact hng ((memGround v).mpr (Or.inr hlt))

/-- The lift of a scalar to the constant of that value on all leaves. -/
def scalarLeafLift (t : ℝ) : Minimum U → ℝ := fun _ => t

/-- The mass of a constant on the original minimum leaves. -/
def scalarLeafMass (A : MinimumBallFamily U) (ε : Spectral.Noise) (t : ℝ) : ℝ :=
  t ^ 2 * ∑ m, minimumBallMass A m ε

open Classical in
/-- The scalar lift is constant and has zero leaf energy. Its mass is the total minimum-ball
mass times the square of the scalar. -/
theorem scalar_leaf_lift_forms {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ) (t : ℝ) :
    (∀ m : Minimum U, scalarLeafLift t m = t) ∧
      leafEnergy ps ρ ends κ (scalarLeafLift t) = 0 ∧
      leafMassPair A ε (scalarLeafLift t) (scalarLeafLift t) =
        t ^ 2 * ∑ m, minimumBallMass A m ε := by
  obtain ⟨hmass, henergy, _, _⟩ :=
    leaf_forms_eq A ps ρ ends κ ∅ ε (scalarLeafLift t) 0
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rw [henergy]
    simp only [scalarLeafLift, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      Finset.sum_const_zero]
  · rw [hmass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => mul_comm (minimumBallMass A m ε) (t ^ 2)

open Classical in
/-- For a fixed ball family, the total minimum-ball mass is bounded above and below by positive
multiples of `ε^(d / 2) * exp(-b / ε)`, with `b` the global bottom. On the same small-noise
window the scalar mass satisfies those bounds multiplied by the scalar squared, for every
scalar. -/
theorem scalar_leaf_mass_scale {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) :
    let b := sInf (Set.range U.U)
    ∃ l C δ : ℝ, 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        l * thermalScale d b ε ≤ (∑ m : Minimum U, minimumBallMass A m ε) ∧
        (∑ m : Minimum U, minimumBallMass A m ε) ≤ C * thermalScale d b ε ∧
        ∀ t : ℝ, l * thermalScale d b ε * t ^ 2 ≤ scalarLeafMass A ε t ∧
          scalarLeafMass A ε t ≤ C * thermalScale d b ε * t ^ 2 := by
  obtain ⟨l, C, δ, hl, hC, hδ, hδ₁, hbound⟩ := total_minimum_ball_mass_scale A
  refine ⟨l, C, δ, hl, hC, hδ, hδ₁, fun ε hε => ?_⟩
  obtain ⟨hlower, hupper⟩ := hbound ε hε
  refine ⟨hlower, hupper, fun t => ?_⟩
  rw [scalarLeafMass, mul_comm (t ^ 2)]
  exact ⟨mul_le_mul_of_nonneg_right hlower (sq_nonneg t),
    mul_le_mul_of_nonneg_right hupper (sq_nonneg t)⟩

/-- Sum of the group lifts and the possible constant lift on the unpinned leaf coordinates. -/
def sumLeafLift (A : MinimumBallFamily U) (D : Pins U) (ps : Finset (Merger U))
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    GroupSum A D ps ε →ₗ[ℝ] (FreeMinimum D → ℝ) :=
  LinearMap.pi fun m =>
    (∑ i : GroupIndex D ps,
      (LinearMap.proj m.val).comp ((groupLeafLift D i.1.val i.2
        (normalizedMergerStiffness i.1.val ε κ) (hR i.1.val i.2)).comp
        ((ExactGroupSpace A D i.1.val i.2 ε).subtype.comp
          ((LinearMap.proj i).comp (LinearMap.fst ℝ _ _))))) +
      ∑ j : Fin (zeroSlot D), (LinearMap.proj j).comp (LinearMap.snd ℝ _ _)

/-- The direct-sum mass including the possible constant coordinate. -/
def sumGroupMass (A : MinimumBallFamily U) (D : Pins U) (ps : Finset (Merger U))
    (ε : Spectral.Noise) (x : GroupSum A D ps ε) : ℝ :=
  (∑ i : GroupIndex D ps, groupMass A D i.1.val i.2 ε (x.1 i).val) +
    ∑ j : Fin (zeroSlot D), scalarLeafMass A ε (x.2 j)

/-- The direct-sum energy, with zero energy on the constant coordinate. -/
def sumGroupEnergy (A : MinimumBallFamily U) (D : Pins U) (ps : Finset (Merger U))
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : GroupSum A D ps ε) : ℝ :=
  ∑ i : GroupIndex D ps, groupEnergy D i.1.val i.2 ε κ (hR i.1.val i.2) (x.1 i).val

open Classical in
private theorem exactGroupSpace_finrank_add (A : MinimumBallFamily U) (D : Pins U)
    (P : Merger U) (b : Bottom D P) (ε : Spectral.Noise) :
    Module.finrank ℝ (ExactGroupSpace A D P b ε) +
      (if groundChildren D P b = ∅ then 1 else 0) = Fintype.card (ActiveChild D P b) := by
  let m (v : ActiveChild D P b) := normalizedChildMass A P b v.val ε
  change Module.finrank ℝ ↥(groupSpace D P b m) + _ = _
  rw [groupSpace]
  by_cases hg : groundChildren D P b = ∅
  · obtain ⟨v, hv⟩ := (available_children_partition D P b).1
    have hpos : 0 < activeMassMean m (fun _ => 1) := by
      simp only [activeMassMean, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, mul_one]
      exact Finset.sum_pos (fun i _ => ((positive_exact_group_masses A P).2 D b i ε).2)
        ⟨⟨v, hv⟩, Finset.mem_univ _⟩
    have hm : activeMassMean m ≠ 0 := fun h => hpos.ne' (by rw [h]; rfl)
    rw [ite_eq_left hg, ite_eq_left hg, Module.Dual.finrank_ker_add_one_of_ne_zero hm,
      Module.finrank_pi]
  · rw [ite_eq_right hg, ite_eq_right hg, add_zero, finrank_top, Module.finrank_pi]

open Classical in
/-- The sum of the exact bottom-group dimensions, plus one if the merger has no pinned leaf,
equals the number of children whose leaf sets contain no pinned minimum. The constant
contributes zero dimensions when the merger has a pinned leaf. -/
theorem group_finrank_node_add (A : MinimumBallFamily U) (D : Pins U)
    (P : Merger U) (ε : Spectral.Noise) :
    let u := fun s : Set (Minimum U) => if Disjoint (↑D : Set (Minimum U)) s then (1 : ℕ) else 0
    (∑ b : Bottom D P, Module.finrank ℝ (ExactGroupSpace A D P b ε)) + u (mergerLeaves P) =
      ∑ v : Child P, u (clusterLeaves U v.val) := by
  intro u
  let free := (Finset.univ : Finset (Child P)).filter fun v => ∀ m ∈ D, m.val ∉ v.val
  have hfree (v : Child P) : v ∈ free ↔ Disjoint (↑D : Set (Minimum U))
      (clusterLeaves U v.val) := by
    simp only [free, Finset.mem_filter, Finset.mem_univ, true_and, Set.disjoint_left,
      Finset.mem_coe]
    rfl
  have hcount : (∑ b : Bottom D P, Fintype.card (ActiveChild D P b)) = free.card := by
    calc
      _ = ∑ b : Bottom D P, (free.filter (fun v => childBottom P v = b.val)).card := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Fintype.card_coe]
        congr 1
        ext v
        simp only [activeChildren, Finset.mem_filter, free, Finset.mem_univ, true_and, and_comm]
      _ = _ := by
        change (∑ b : ↥(free.image (childBottom P)), _) = _
        exact (Finset.sum_coe_sort (free.image (childBottom P))
          (fun b => (free.filter (fun v => childBottom P v = b)).card)).trans
            (Finset.card_eq_sum_card_image (childBottom P) free).symm
  have hgrounds : (∑ b : Bottom D P, if groundChildren D P b = ∅ then (1 : ℕ) else 0) =
      u (mergerLeaves P) := by
    by_cases h : Disjoint (↑D : Set (Minimum U)) (mergerLeaves P)
    · have hne : (Finset.univ : Finset (Child P)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe]
        exact (Nat.zero_lt_of_lt (mergerEdge_endpoints_and_walks P).2.1)
      obtain ⟨v₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (childBottom P) hne
      let b₀ : Bottom D P :=
        ⟨childBottom P v₀, by
          change childBottom P v₀ ∈ free.image (childBottom P)
          have hsub : clusterLeaves U v₀.val ⊆ mergerLeaves P :=
            fun _ hm => ⟨v₀.val, v₀.property, hm⟩
          exact Finset.mem_image_of_mem _ ((hfree v₀).mpr (h.mono_right hsub))⟩
      have hground (b : Bottom D P) : groundChildren D P b = ∅ ↔ b = b₀ := by
        rw [(available_children_partition D P b).2.2.2.2.2.1]
        constructor
        · rintro ⟨_, hb⟩
          obtain ⟨v, hv⟩ := (available_children_partition D P b).1
          apply Subtype.ext
          exact (hb v₀).antisymm ((hmin v (Finset.mem_univ v)).trans_eq
            (Finset.mem_filter.mp hv).2.1)
        · rintro rfl
          exact ⟨h, fun v => hmin v (Finset.mem_univ v)⟩
      simp only [u, ite_eq_left h, hground, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hg (b : Bottom D P) : groundChildren D P b ≠ ∅ :=
        fun e => h (((available_children_partition D P b).2.2.2.2.2.1.mp e).1)
      rw [show u (mergerLeaves P) = 0 from ite_eq_right h]
      exact Finset.sum_eq_zero fun b _ => ite_eq_right (hg b)
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun b _ => exactGroupSpace_finrank_add A D P b ε)
  rw [Finset.sum_add_distrib, hgrounds, hcount] at hsum
  rw [hsum]
  simp only [u, ← hfree, Finset.sum_boole]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Bottom-group dimensions telescope over every merger subtree and the full leaf space. -/
theorem group_dimension_telescope {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (D : Pins U) (ε : Spectral.Noise) :
    let u := fun s : Set (Minimum U) => if Disjoint (↑D : Set (Minimum U)) s then (1 : ℕ) else 0
    let q := fun P : Merger U => ∑ b : Bottom D P, Module.finrank ℝ (ExactGroupSpace A D P b ε)
    (∀ P : Merger U, q P = (∑ v : Child P, u (clusterLeaves U v.val)) - u (mergerLeaves P)) ∧
    (∀ P : Merger U, (∑ Q ∈ ps.filter (fun Q => mergerLeaves Q ⊆ mergerLeaves P), q Q) +
      u (mergerLeaves P) =
        (Finset.univ.filter (fun m => m ∈ mergerLeaves P ∧ m ∉ D)).card) ∧
    Module.finrank ℝ (GroupSum A D ps ε) = (minima U).card - D.card := by
  intro u q
  let below (s : Set (Minimum U)) := ps.filter (fun Q => mergerLeaves Q ⊆ s)
  let freeLeaves (s : Set (Minimum U)) := Finset.univ.filter (fun m => m ∈ s ∧ m ∉ D)
  obtain ⟨hfinite, hminima, _, _, hcluster, _, hslots, hparent, hroot, hsingle⟩ := mergerTree U
  let : Finite (Merger U) := hfinite
  have hwf := Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) (fun P : Merger U => P.val.1))
  have hnode (P : Merger U) :
      q P + u (mergerLeaves P) = ∑ v : Child P, u (clusterLeaves U v.val) :=
    group_finrank_node_add A D P ε
  have childSubset (P : Merger U) (v : Child P) : clusterLeaves U v.val ⊆ mergerLeaves P :=
    fun _ hm => ⟨v.val, v.property, hm⟩
  have childUnique (P : Merger U) (v w : Child P) {m : Minimum U}
      (hv : m ∈ clusterLeaves U v.val) (hw : m ∈ clusterLeaves U w.val) : v = w := by
    obtain ⟨x, _, hx⟩ := hcluster P v
    obtain ⟨y, _, hy⟩ := hcluster P w
    exact Subtype.ext ((hx.trans (connectedComponentIn_eq (hx ▸ hv))).trans
      (hy.trans (connectedComponentIn_eq (hy ▸ hw))).symm)
  have leafOf (P : Merger U) (v : Child P) : (clusterLeaves U v.val).Nonempty := by
    obtain ⟨m, hm, _, _⟩ := exists_childBottom_minimum P v
    exact ⟨m, mem_childMinima.mp hm⟩
  have otherLeaf (P : Merger U) (v : Child P) :
      ∃ m ∈ mergerLeaves P, m ∉ clusterLeaves U v.val := by
    obtain ⟨w, hw, hne⟩ := P.children.exists_mem_ne
      (mergerEdge_endpoints_and_walks P).2.1 v.val
    obtain ⟨m, hm⟩ := leafOf P ⟨w, hw⟩
    exact ⟨m, childSubset P ⟨w, hw⟩ hm, fun hv =>
      hne (congrArg Subtype.val (childUnique P ⟨w, hw⟩ v hm hv))⟩
  have mergerLeaf (P : Merger U) : (mergerLeaves P).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (Nat.zero_lt_of_lt (mergerEdge_endpoints_and_walks P).2.1)
    exact (leafOf P ⟨v, hv⟩).mono (childSubset P ⟨v, hv⟩)
  have nonsingle (P : Merger U) (m : Minimum U) : ¬ mergerLeaves P ⊆ {m} := by
    intro h
    obtain ⟨a, v, hv, hav⟩ := mergerLeaf P
    obtain ⟨b, hb, hbv⟩ := otherLeaf P ⟨v, hv⟩
    have ha := Set.mem_singleton_iff.mp (h ⟨v, hv, hav⟩)
    have he := Set.mem_singleton_iff.mp (h hb)
    exact hbv ((he.trans ha.symm) ▸ hav)
  let total (s : Set (Minimum U)) := ∑ Q ∈ below s, q Q
  let splitSum (P : Merger U) := (∑ v : Child P, total (clusterLeaves U v.val)) + q P
  -- The child sums count disjoint subsets of the proper descendants.
  have hle (P : Merger U) : splitSum P ≤ total (mergerLeaves P) := by
    let parts (v : Child P) := below (clusterLeaves U v.val)
    have hdis : (↑(Finset.univ : Finset (Child P)) : Set (Child P)).PairwiseDisjoint parts := by
      intro v _ w _ hne
      refine Finset.disjoint_left.mpr fun {Q} hv hw => ?_
      obtain ⟨m, hm⟩ := mergerLeaf Q
      exact hne (childUnique P v w ((Finset.mem_filter.mp hv).2 hm)
        ((Finset.mem_filter.mp hw).2 hm))
    have hsub : Finset.univ.biUnion parts ⊆ (below (mergerLeaves P)).erase P := by
      intro Q hQ
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hQ
      obtain ⟨hmem, hbelow⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
        ⟨hmem, hbelow.trans (childSubset P v)⟩⟩
      rintro rfl
      obtain ⟨m, hm, hmv⟩ := otherLeaf Q v
      exact hmv (hbelow hm)
    have hP : P ∈ below (mergerLeaves P) :=
      Finset.mem_filter.mpr ⟨complete P, Set.Subset.rfl⟩
    change (∑ v, ∑ Q ∈ parts v, q Q) + q P ≤ ∑ Q ∈ below (mergerLeaves P), q Q
    rw [← Finset.sum_biUnion hdis, ← Finset.sum_erase_add _ _ hP]
    exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) _
  -- Every nonroot total occurs at a parent slot. The root total counts all merger weights.
  -- Thus the sum of the inequalities is an equality, forcing equality at each merger.
  have hsplit (P : Merger U) : splitSum P = total (mergerLeaves P) := by
    have hn : 2 ≤ (minima U).card := by
      have hpos := Finset.card_pos.mpr hminima
      have hne : (minima U).card ≠ 1 := fun h => (hsingle h).false P
      omega
    obtain ⟨root, htop, hunique⟩ := hroot hn
    change mergerLeaves root = Set.univ at htop
    let nonroot := ps.erase root
    have incoming (Q : ↥nonroot) : ∃ pv : (R : Merger U) × Child R,
        Q.val.val.1 < pv.1.val.1 ∧ mergerLeaves Q.val = clusterLeaves U pv.2.val := by
      exact ((hparent Q.val).resolve_left fun h =>
        (Finset.mem_erase.mp Q.property).1 (hunique Q.val h)).exists
    choose slot hslot using incoming
    have hinj : Function.Injective slot := by
      intro Q R heq
      have hR := hslot R
      rw [← heq] at hR
      rcases hslots (slot Q).1 (slot Q).2 with ⟨m, hm⟩ | hlow
      · exact (nonsingle Q.val m ((hslot Q).2.trans hm).subset).elim
      · exact Subtype.ext (hlow.unique (hslot Q) hR)
    have hsum : (∑ Q ∈ nonroot, total (mergerLeaves Q)) ≤
        ∑ R ∈ ps, ∑ v : Child R, total (clusterLeaves U v.val) := by
      rw [← Finset.sum_coe_sort nonroot (fun Q => total (mergerLeaves Q))]
      conv_rhs => rw [Finset.sum_sigma']
      refine Finset.sum_le_sum_of_injOn slot hinj.injOn ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · exact Finset.image_subset_iff.mpr fun Q _ =>
          Finset.mem_sigma.mpr ⟨complete _, Finset.mem_univ _⟩
      · intro Q _
        exact le_of_eq (congrArg total (hslot Q).2)
    have htopSum : total (mergerLeaves root) = ∑ Q ∈ ps, q Q := by
      have hall : below Set.univ = ps := Finset.filter_true_of_mem fun _ _ => Set.subset_univ _
      unfold total
      rw [htop, hall]
    have hpoint : ∀ R ∈ ps, splitSum R ≤ total (mergerLeaves R) := fun R _ => hle R
    refine (Finset.sum_eq_sum_iff_of_le hpoint).mp
      (le_antisymm (Finset.sum_le_sum hpoint) ?_) P (complete P)
    unfold splitSum
    rw [Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ (complete root), htopSum]
    exact Nat.add_le_add_right hsum _
  have hsubtree (P : Merger U) :
      (∑ Q ∈ below (mergerLeaves P), q Q) + u (mergerLeaves P) =
        (freeLeaves (mergerLeaves P)).card := by
    induction P using hwf.induction with
    | h P ih =>
      let child (v : Child P) := clusterLeaves U v.val
      have hleaves : freeLeaves (mergerLeaves P) =
          Finset.univ.biUnion (fun v => freeLeaves (child v)) := by
        ext m
        simp only [freeLeaves, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨v, hv, hm⟩, hD⟩ => ⟨⟨v, hv⟩, hm, hD⟩,
          fun ⟨v, hm, hD⟩ => ⟨childSubset P v hm, hD⟩⟩
      have hleafDis : (↑(Finset.univ : Finset (Child P)) : Set (Child P)).PairwiseDisjoint
          (fun v => freeLeaves (child v)) := by
        intro v _ w _ hne
        exact Finset.disjoint_left.mpr fun {m} hv hw =>
          hne (childUnique P v w (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hw).2.1)
      have hchild (v : Child P) :
          (∑ Q ∈ below (child v), q Q) + u (child v) = (freeLeaves (child v)).card := by
        rcases hslots P v with ⟨m, hm⟩ | ⟨Q, ⟨hlt, heq⟩, _⟩
        · change child v = {m} at hm
          have hempty : below ({m} : Set (Minimum U)) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ =>
              nonsingle Q m (Finset.mem_filter.mp hQ).2
          have hfilter : freeLeaves {m} = ({m} : Finset _).filter (· ∉ D) := by
            ext n
            simp only [freeLeaves, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_singleton_iff, Finset.mem_singleton]
          rw [hm, hempty, Finset.sum_empty, zero_add, hfilter, Finset.filter_singleton]
          simp only [u, Set.disjoint_singleton_right, Finset.mem_coe]
          split <;> simp only [Finset.card_singleton, Finset.card_empty]
        · change mergerLeaves Q = child v at heq
          rw [← heq]
          exact ih Q hlt
      change total (mergerLeaves P) + u (mergerLeaves P) = _
      rw [← hsplit P]
      unfold splitSum
      rw [add_assoc, hnode, ← Finset.sum_add_distrib, hleaves,
        Finset.card_biUnion hleafDis]
      exact Finset.sum_congr rfl (fun v _ => hchild v)
  refine ⟨fun P => Nat.eq_sub_of_add_eq (hnode P), hsubtree, ?_⟩
  have hscalar : zeroSlot D = u Set.univ := by
    simp [zeroSlot, u, Finset.coe_eq_empty]
  have hdim : Module.finrank ℝ (GroupSum A D ps ε) = (∑ P ∈ ps, q P) + u Set.univ := by
    unfold GroupSum GroupIndex
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi,
      Fintype.card_fin, Fintype.sum_sigma, hscalar]
    congr 1
    exact Finset.sum_coe_sort ps q
  have hcard : (freeLeaves Set.univ).card = (minima U).card - D.card := by
    have heq : freeLeaves Set.univ = Finset.univ \ D := by
      ext m
      simp only [freeLeaves, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        Set.mem_univ, true_and]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_coe]
  rw [hdim, ← hcard]
  by_cases hn : 2 ≤ (minima U).card
  · obtain ⟨P, hP, _⟩ := hroot hn
    change mergerLeaves P = Set.univ at hP
    have hbelow : below Set.univ = ps := Finset.filter_true_of_mem fun _ _ => Set.subset_univ _
    simpa only [hP, hbelow] using hsubtree P
  · have hone : (minima U).card = 1 := by
      have := Finset.card_pos.mpr hminima
      omega
    let : IsEmpty (Merger U) := hsingle hone
    have hempty : ps = ∅ := Finset.eq_empty_iff_forall_notMem.mpr isEmptyElim
    rw [hempty, Finset.sum_empty, zero_add, hcard, hone, ← hscalar, zeroSlot]
    have hle : D.card ≤ 1 := by
      simpa only [Fintype.card_coe, hone] using D.card_le_univ
    by_cases hD : D = ∅
    · simp [hD]
    · rw [ite_eq_right hD]
      have hpos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hD)
      omega

-- Keep the multiplicity of each traversed step in the telescoping sum.
private theorem merger_walk_steps (P : Merger U) (v v' : Child P) :
    ∃ s : Multiset (Child P × Child P), (∀ ab ∈ s, mergerEdgeJoins P ab.1 ab.2) ∧
      ∀ x : Child P → ℝ, (s.map (fun ab => x ab.1 - x ab.2)).sum = x v - x v' := by
  induction (mergerEdge_endpoints_and_walks P).2.2.2 v v' with
  | refl => exact ⟨0, by simp, fun x => by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨s, hs, hsum⟩ := ih
    refine ⟨(a, b) ::ₘ s, ?_, fun x => ?_⟩
    · intro ab habs
      rcases Multiset.mem_cons.mp habs with rfl | hs'
      · exact hab
      · exact hs ab hs'
    · rw [Multiset.map_cons, Multiset.sum_cons, hsum x]
      exact (add_comm _ _).trans (sub_add_sub_cancel _ _ _)

open Classical in
private theorem merger_walk_energy_bound (P : Merger U) (ends : MergerEndpoints P)
    (l : ℝ) (hl : 0 < l) (w : MergerEdge P → ℝ) (hw : ∀ z, l ≤ w z)
    (x : Child P → ℝ) (v v' : Child P) (s : Multiset (Child P × Child P))
    (hs : ∀ ab ∈ s, mergerEdgeJoins P ab.1 ab.2)
    (htel : (s.map (fun ab => x ab.1 - x ab.2)).sum = x v - x v') :
    0 ≤ dotProduct x (mergerLaplacian P w *ᵥ x) ∧
      (x v - x v') ^ 2 ≤ (s.card : ℝ) ^ 2 / l * dotProduct x (mergerLaplacian P w *ᵥ x) := by
  let steps := s.toEnumFinset
  let diff (ab : Child P × Child P) := x ab.1 - x ab.2
  have htelescope : ∑ p ∈ steps, diff p.1 = x v - x v' :=
    (s.sum_map_eq_sum_toEnumFinset diff).symm.trans htel
  let energy (z : MergerEdge P) := w z * edgeDifference ends.tail ends.head x z ^ 2
  have henergy : dotProduct x (mergerLaplacian P w *ᵥ x) = ∑ z, energy z := by
    simpa only [energy, pow_two, mul_assoc] using (merger_stiffness_form P ends w).2.1 x x
  have hnonneg (z : MergerEdge P) : 0 ≤ energy z :=
    mul_nonneg (hl.le.trans (hw z)) (sq_nonneg _)
  have orient {z : MergerEdge P} {a b : Child P}
      (h : SeparatingEdge U z.val.val a.val b.val) :
      (ends.tail z, ends.head z) = (a, b) := by
    have distinct {a b : Child P} (he : SeparatingEdge U z.val.val a.val b.val) : a ≠ b :=
      fun hEq => he.choose_spec.2.1 (congrArg Subtype.val hEq)
    exact ((mergerEdge_endpoints_and_walks P).2.2.1 z).unique
      ⟨distinct (ends.edge z), ends.edge z⟩ ⟨distinct h, h⟩
  have hstep {a b : Child P} (hab : mergerEdgeJoins P a b) :
      (x a - x b) ^ 2 ≤ (∑ z, energy z) / l := by
    obtain ⟨z, hz⟩ := hab
    have hd : (x a - x b) ^ 2 = edgeDifference ends.tail ends.head x z ^ 2 := by
      rcases hz with h | h
      · obtain ⟨ha, hb⟩ := Prod.mk.inj (orient h)
        rw [edgeDifference, ha, hb, sub_sq_comm]
      · obtain ⟨hb, ha⟩ := Prod.mk.inj (orient h)
        rw [edgeDifference, ha, hb]
    apply (le_div_iff₀ hl).mpr
    rw [mul_comm _ l, hd]
    exact (mul_le_mul_of_nonneg_right (hw z) (sq_nonneg _)).trans
      (Finset.single_le_sum (f := energy) (fun u _ => hnonneg u) (Finset.mem_univ z))
  have hsum : ∑ p ∈ steps, diff p.1 ^ 2 ≤ (steps.card : ℝ) * ((∑ z, energy z) / l) := by
    calc
      _ ≤ ∑ _p ∈ steps, (∑ z, energy z) / l := by
        exact Finset.sum_le_sum fun p hp => hstep
          (hs p.1 (Multiset.mem_of_mem_toEnumFinset hp))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [henergy]
  refine ⟨Finset.sum_nonneg fun z _ => hnonneg z, ?_⟩
  calc
    (x v - x v') ^ 2 ≤ (steps.card : ℝ) * ∑ p ∈ steps, diff p.1 ^ 2 := by
      rw [← htelescope]
      exact sq_sum_le_card_mul_sum_sq
    _ ≤ (steps.card : ℝ) * ((steps.card : ℝ) * ((∑ z, energy z) / l)) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (steps.card : ℝ) ^ 2 * ((∑ z, energy z) / l) := by rw [pow_two, mul_assoc]
    _ = _ := by
      rw [show steps.card = s.card from s.card_toEnumFinset, div_mul_eq_mul_div, mul_div_assoc]

open Classical in
/-- A common lower edge weight gives uniform energy control of child differences. -/
theorem merger_path_energy_bound {d : ℕ} {U : MorsePotential d}
    (ends : ∀ P : Merger U, MergerEndpoints P) (l : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Merger U) (w : MergerEdge P → ℝ), (∀ z, l ≤ w z) →
      ∀ (x : Child P → ℝ) (v v' : Child P),
        (x v - x v') ^ 2 ≤ C * dotProduct x (mergerLaplacian P w *ᵥ x) := by
  let Pair := Σ P : Merger U, Child P × Child P
  let walk (p : Pair) := (merger_walk_steps p.1 p.2.1 p.2.2).choose
  let : Finite (Merger U) := (finite_separatingLevels_edges_mergers U).2.2.1
  let : Fintype (Merger U) := Fintype.ofFinite _
  let N := ((Finset.univ : Finset Pair).sup (fun p => (walk p).card)).succ
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨(N : ℝ) ^ 2 / l, div_pos (pow_pos hN _) hl, ?_⟩
  intro P w hw x v v'
  let p : Pair := ⟨P, v, v'⟩
  have hcard : ((walk p).card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr ((Finset.le_sup (f := fun q : Pair => (walk q).card)
      (Finset.mem_univ p)).trans (Nat.le_succ _))
  obtain ⟨hs, htel⟩ := (merger_walk_steps P v v').choose_spec
  obtain ⟨hnonneg, hbound⟩ := merger_walk_energy_bound P (ends P) l hl w hw x v v'
    (walk p) hs (htel x)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hl.le) hnonneg)

open Classical in
/-- A lower edge weight gives uniform coercivity and inverse bounds on the relay blocks. -/
theorem merger_relay_uniform_coercivity {d : ℕ} {U : MorsePotential d}
    (ends : ∀ P : Merger U, MergerEndpoints P) (l : ℝ) (hl : 0 < l) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ (P : Merger U) (w : MergerEdge P → ℝ),
      (∀ z, l ≤ w z) → ∀ (D : Pins U) (b : Bottom D P),
      let R := (mergerLaplacian P w).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val
      (∀ x : RelayChild D P b → ℝ, a * (∑ v, x v ^ 2) ≤ dotProduct x (R *ᵥ x)) ∧
        Spectral.matrixL2Norm (R⁻¹) ≤ K := by
  obtain ⟨C, hC, hpath⟩ := merger_path_energy_bound ends l hl
  let : Finite (Merger U) := (finite_separatingLevels_edges_mergers U).2.2.1
  let : Fintype (Merger U) := Fintype.ofFinite _
  let N := (Finset.univ.sup fun P : Merger U => Fintype.card (Child P)).succ
  let K := (N : ℝ) * C
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hC
  let a : NNReal := ⟨K⁻¹, (inv_pos.mpr hK).le⟩
  have ha : 0 < (a : ℝ) := inv_pos.mpr hK
  refine ⟨a, K, ha, hK, fun P w hw D b => ?_⟩
  let ι : RelayChild D P b → Child P := Subtype.val
  have hι : Function.Injective ι := Subtype.val_injective
  let L := mergerLaplacian P w
  let R := L.submatrix ι ι
  change (∀ x : RelayChild D P b → ℝ,
      (a : ℝ) * (∑ v, x v ^ 2) ≤ dotProduct x (R *ᵥ x)) ∧
    Spectral.matrixL2Norm (R⁻¹) ≤ K
  have hpos : R.PosDef := relay_block_posDef D P b w fun z => hl.trans_le (hw z)
  have hcard : Fintype.card (RelayChild D P b) ≤ N :=
    (Fintype.card_le_of_injective ι hι).trans
      ((Finset.le_sup (f := fun Q : Merger U => Fintype.card (Child Q))
        (Finset.mem_univ P)).trans (Nat.le_succ _))
  obtain ⟨⟨v₀, hv₀⟩, hAR, _⟩ := available_children_partition D P b
  have hv₀R : v₀ ∉ relayChildren D P b := fun hv => Finset.disjoint_left.mp hAR hv₀ hv
  have hlower (x : RelayChild D P b → ℝ) :
      (a : ℝ) * (∑ v, x v ^ 2) ≤ dotProduct x (R *ᵥ x) := by
    let y := ι.extend x 0
    have hy₀ : y v₀ = 0 :=
      Function.extend_apply' (f := ι) x 0 v₀ (fun ⟨v, hv⟩ => hv₀R (hv ▸ v.property))
    have hform : dotProduct y (L *ᵥ y) = dotProduct x (R *ᵥ x) := by
      dsimp only [y]
      rw [extend_zero_dotProduct hι, Matrix.mulVec_extend_zero hι]
      rfl
    have hcoord (v : RelayChild D P b) : x v ^ 2 ≤ C * dotProduct x (R *ᵥ x) := by
      have hyv : y (ι v) = x v := hι.extend_apply x 0 v
      have h := hpath P w hw y (ι v) v₀
      change (y (ι v) - y v₀) ^ 2 ≤ C * dotProduct y (L *ᵥ y) at h
      simpa only [hyv, hy₀, sub_zero, hform] using h
    have hnonneg : 0 ≤ dotProduct x (R *ᵥ x) := by
      simpa only [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg x
    change K⁻¹ * (∑ v, x v ^ 2) ≤ _
    rw [inv_mul_eq_div, div_le_iff₀ hK, mul_comm _ K]
    calc
      ∑ v, x v ^ 2 ≤ ∑ _v : RelayChild D P b, C * dotProduct x (R *ᵥ x) :=
        Finset.sum_le_sum fun v _ => hcoord v
      _ = (Fintype.card (RelayChild D P b) : ℝ) * (C * dotProduct x (R *ᵥ x)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ K * dotProduct x (R *ᵥ x) := by
        rw [show K = (N : ℝ) * C from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hC.le hnonneg)
  refine ⟨hlower, ?_⟩
  let f := R.toEuclideanLin.toContinuousLinearMap
  have hanti : AntilipschitzWith a⁻¹ f := by
    apply ContinuousLinearMap.antilipschitz_of_forall_le_inner_map f (NNReal.coe_pos.mp ha)
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, mul_comm, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    exact (hlower (WithLp.ofLp x)).trans (le_abs_self _)
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hpos.isUnit
  have hinv : (↑a⁻¹ : ℝ) = K := by
    rw [NNReal.coe_inv]
    exact inv_inv K
  unfold Spectral.matrixL2Norm
  apply ContinuousLinearMap.opNorm_le_bound _ hK.le
  intro x
  let y : EuclideanSpace ℝ (RelayChild D P b) := WithLp.toLp 2 (R⁻¹ *ᵥ WithLp.ofLp x)
  change ‖y‖ ≤ K * ‖x‖
  have hsolve : f y = x := by
    apply WithLp.ofLp_injective
    change R *ᵥ (R⁻¹ *ᵥ WithLp.ofLp x) = WithLp.ofLp x
    rw [mulVec_mulVec, mul_nonsing_inv R hdet, one_mulVec]
  simpa only [map_zero, hsolve, dist_zero_right, hinv] using hanti.le_mul_dist y 0

open Classical in
private theorem exact_group_coefficient_bounds (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ a K δ : ℝ, 0 < a ∧ 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ → ∀ P : Merger U,
        (∀ z : MergerEdge P, normalizedEdgeWeight d P.val.1 ε (κ ε z.val) ∈ Set.Icc a K) ∧
        ∀ (D : Pins U) (b : Bottom D P) (v : ActiveChild D P b),
          normalizedChildMass A P b v.val ε ∈ Set.Icc a K := by
  obtain ⟨_, Q, F, _, hF, ⟨p, hp⟩, _, hchild, hlocal⟩ := exists_local_library_inputs B
  obtain ⟨M, η, hM, hη, hη₁, hrem⟩ := local_series B κ hκ Q F hF p hp 0
  have hcap := (hlocal p hp).1
  let : Finite (Merger U) := (finite_separatingLevels_edges_mergers U).2.2.1
  let I := Option (Σ P : Merger U, MergerEdge P ⊕ Child P)
  let : Fintype I := Fintype.ofFinite I
  let c : I → ℝ
    | none => 1
    | some ⟨_, .inl z⟩ =>
        (2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry (separatingSaddlePoint z.val)).2.1 /
          (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val.val).det|)
    | some ⟨P, .inr v⟩ => childMassCoeff P v Q 0
  have hc : ∀ i : I, 0 < c i := by
    rintro (_ | ⟨P, z | v⟩)
    · exact zero_lt_one
    · have hrate := (saddle_geometry_spec (separatingSaddlePoint z.val)).2.1
      have hdet := U.morse z.val.val (separatingSaddlePoint z.val).property.1
      have hpi : 0 < 2 * Real.pi := by positivity
      exact div_pos (mul_pos (Real.rpow_pos_of_pos hpi _) hrate)
        (mul_pos hpi (Real.sqrt_pos.mpr (abs_pos.mpr hdet)))
    · exact hchild P v
  let a := (Finset.univ.inf' Finset.univ_nonempty c) / 2
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le c
  have ha : 0 < a :=
    half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hc i)
  have hal (i : I) : a ≤ c i / 2 :=
    div_le_div_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ i)) (by norm_num)
  refine ⟨a, K₀ + a, min η (a / M), ha, add_pos ((hc none).trans_le (hK₀ none)) ha,
    lt_min hη (div_pos ha hM), (min_le_left _ _).trans hη₁, fun ε hε P => ?_⟩
  have hsmall : M * (ε : ℝ) ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (hε.trans (min_le_right _ _))
  have interval (i : I) (t : ℝ) (ht : |t - c i| ≤ M * (ε : ℝ)) :
      t ∈ Set.Icc a (K₀ + a) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (ht.trans hsmall)
    exact ⟨by linarith only [hl, hal i], by linarith only [hu, hK₀ i]⟩
  have hεη := hrem ε (hε.trans (min_le_left _ _))
  constructor
  · intro z
    have hh : U.U z.val.val = P.val.1 := height_eq_of_mem_merger_edges z.val_mem_edges
    apply interval (some ⟨P, .inl z⟩)
    rw [← hh]
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul, hcap,
      mul_one, c, separatingSaddlePoint] using hεη.1 z.val
  · intro D b v
    have hb : childBottom P v.val = b.val := by
      have hv := v.property
      simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv.1
    apply interval (some ⟨P, .inr v.val⟩)
    rw [normalizedChildMass_eq_div, ← hb]
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul, c]
      using hεη.2.2 P v.val

open Classical in
private theorem group_child_sq_le_of_mass_mean_zero
    (D : Pins U) (P : Merger U) (b : Bottom D P)
    (m : ActiveChild D P b → ℝ) (hm : ∀ v, 0 < m v)
    (y : Child P → ℝ) (hmean : ∑ v, m v * y v.val = 0)
    (K : ℝ) (hpath : ∀ v w, (y v - y w) ^ 2 ≤ K) (v : Child P) : y v ^ 2 ≤ K := by
  obtain ⟨⟨v₀, hv₀⟩, _⟩ := available_children_partition D P b
  let M := ∑ w, m w
  have hM : 0 < M :=
    Finset.sum_pos (fun w _ => hm w) ⟨⟨v₀, hv₀⟩, Finset.mem_univ _⟩
  let w (a : ActiveChild D P b) := m a / M
  have hw (a : ActiveChild D P b) : 0 ≤ w a := div_nonneg (hm a).le hM.le
  have hsum : ∑ a, w a = 1 := by
    simp only [w, ← Finset.sum_div, div_self (ne_of_gt hM), M]
  -- The weighted average of the differences is the original child value.
  have hdiff : ∑ a, w a * (y v - y a.val) = y v := by
    simp only [w, div_mul_eq_mul_div, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hmean, zero_div, sub_zero]
    change M * y v / M = y v
    rw [mul_comm M, mul_div_cancel_right₀ _ (ne_of_gt hM)]
  have hJensen := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le
    (t := Finset.univ) (w := w) (p := fun a => y v - y a.val)
    (fun a _ => hw a) hsum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, hdiff] at hJensen
  calc
    y v ^ 2 ≤ ∑ a, w a * (y v - y a.val) ^ 2 := hJensen
    _ ≤ ∑ a, w a * K :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpath v a.val) (hw a)
    _ = K := by rw [← Finset.sum_mul, hsum, one_mul]

open Classical in
/-- Uniform extension, mass and energy bounds on the exact bottom-group spaces. -/
theorem exact_group_form_bounds {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ l C δ : ℝ, 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        ∀ (P : Merger U) (b : Bottom D P),
          let T := harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b)
          ∀ x : ExactGroupSpace A D P b ε,
            let n := ∑ v, x.val v ^ 2
            (∑ v : Child P, (T *ᵥ x.val) v ^ 2) ≤ C ^ 2 * n ∧
              l * thermalScale d b.val ε * n ≤ groupMass A D P b ε x.val ∧
              groupMass A D P b ε x.val ≤ C * thermalScale d b.val ε * n ∧
              l * thermalScale d P.val.1 ε * n ≤
                groupEnergy D P b ε (κ ε) (hR ε D P b) x.val ∧
              groupEnergy D P b ε (κ ε) (hR ε D P b) x.val ≤
                C * thermalScale d P.val.1 ε * n := by
  obtain ⟨a, K, δ, ha, hK, hδ, hδ₁, hcoeff⟩ :=
    exact_group_coefficient_bounds A B κ fun ε z => (hκ ε z).1
  obtain ⟨J, hJ, hpath⟩ := merger_path_energy_bound ends a ha
  obtain ⟨r, _, hr, _, hrelay⟩ := merger_relay_uniform_coercivity ends a ha
  let : Finite (Merger U) := (finite_separatingLevels_edges_mergers U).2.2.1
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le fun P : Merger U =>
    max (Fintype.card (Child P) : ℝ) (Fintype.card (MergerEdge P) : ℝ)
  let N := max N₀ 1
  have hN : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  have hNc (P : Merger U) : (Fintype.card (Child P) : ℝ) ≤ N :=
    (le_max_left _ _).trans ((hN₀ P).trans (le_max_left _ _))
  have hNe (P : Merger U) : (Fintype.card (MergerEdge P) : ℝ) ≤ N :=
    (le_max_right _ _).trans ((hN₀ P).trans (le_max_left _ _))
  let H := N * (K * 4)
  have hH : 0 < H := by positivity
  let l := min a (N * J)⁻¹
  let C := max K (max H (1 + r⁻¹ * H))
  have hC₁ : 1 + r⁻¹ * H ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCH : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := (le_add_of_nonneg_right (by positivity)).trans hC₁
  refine ⟨l, C, δ, lt_min ha (inv_pos.mpr (mul_pos hN hJ)), zero_lt_one.trans_le hC,
    hδ, hδ₁, ?_⟩
  intro D ε hεδ P b T x n
  let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ ε z.val)
  let L := normalizedMergerStiffness P ε (κ ε)
  let S := reducedStiffness D P b L (hR ε D P b)
  let y := T *ᵥ x.val
  let E := dotProduct x.val (S *ᵥ x.val)
  let m (v : ActiveChild D P b) := normalizedChildMass A P b v.val ε
  obtain ⟨hw, hm⟩ := hcoeff ε hεδ P
  have hw₀ (z : MergerEdge P) : a ≤ w z := (hw z).1
  obtain ⟨hSymm, hform, _⟩ := merger_stiffness_form P (ends P) w
  have hpos := relay_block_posDef D P b w fun z => ha.trans_le (hw₀ z)
  obtain ⟨_, hmin⟩ := harmonic_extension_minimizes D P b L hSymm hpos
  obtain ⟨hyA, _, hyG, hyE, hyMin⟩ := hmin x.val
  change dotProduct y (L *ᵥ y) = E at hyE
  change ∀ v : ActiveChild D P b, y v.val = x.val v at hyA
  change ∀ v ∈ groundChildren D P b, y v = 0 at hyG
  obtain ⟨hspace, hforms⟩ := exact_group_space_forms A D P b ε (κ ε) (hR ε D)
  obtain ⟨hpEq, heEq⟩ := hforms x
  change groupMass A D P b ε x.val = thermalScale d b.val ε * ∑ v, m v * x.val v ^ 2
    at hpEq
  change groupEnergy D P b ε (κ ε) (hR ε D P b) x.val = thermalScale d P.val.1 ε * E
    at heEq
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmassL : a * n ≤ ∑ v, m v * x.val v ^ 2 := by
    change a * (∑ v, x.val v ^ 2) ≤ _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hm D b v).1 (sq_nonneg _)
  have hmassU : (∑ v, m v * x.val v ^ 2) ≤ K * n := by
    change _ ≤ K * (∑ v, x.val v ^ 2)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hm D b v).2 (sq_nonneg _)
  have hdiff (v v' : Child P) : (y v - y v') ^ 2 ≤ J * E := by
    rw [← hyE]
    exact hpath P w hw₀ y v v'
  have hySq (v : Child P) : y v ^ 2 ≤ J * E := by
    by_cases hG : (groundChildren D P b).Nonempty
    · obtain ⟨v', hv'⟩ := hG
      simpa only [hyG v' hv', sub_zero] using hdiff v v'
    · have hG₀ := Finset.not_nonempty_iff_eq_empty.mp hG
      have hmean : ∑ v : ActiveChild D P b, m v * y v.val = 0 := by
        simp only [hyA]
        exact (hspace x.val).mp x.property hG₀
      exact group_child_sq_le_of_mass_mean_zero D P b m (fun v => ha.trans_le (hm D b v).1)
        y hmean (J * E) hdiff v
  obtain ⟨⟨v₀, hv₀⟩, hAR, hAG, hRG, hpartition, _, hground⟩ :=
    available_children_partition D P b
  have hJE : 0 ≤ J * E := (sq_nonneg _).trans (hySq v₀)
  have hEnonneg : 0 ≤ E := nonneg_of_mul_nonneg_right hJE hJ
  have henergyL : (N * J)⁻¹ * n ≤ E := by
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hN hJ), mul_comm _ (N * J), mul_assoc]
    calc
      n ≤ ∑ _v : ActiveChild D P b, J * E :=
        Finset.sum_le_sum fun v _ => by rw [← hyA v]; exact hySq v.val
      _ = (Fintype.card (ActiveChild D P b) : ℝ) * (J * E) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ N * (J * E) := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans
          (hNc P)) hJE
  -- Test the harmonic minimum with the active vector extended by zero.
  let Z := extendVertices (activeChildren D P b) x.val
  let aι : ActiveChild D P b → Child P := Subtype.val
  have hZA (v : ActiveChild D P b) : Z v.val = x.val v :=
    (show Function.Injective aι from Subtype.val_injective).extend_apply x.val 0 v
  have hZzero (v : Child P) (hv : v ∉ activeChildren D P b) : Z v = 0 :=
    Function.extend_apply' (f := aι) x.val 0 v fun ⟨u, hu⟩ => hv (hu ▸ u.property)
  have hZSq (v : Child P) : Z v ^ 2 ≤ n := by
    by_cases hv : v ∈ activeChildren D P b
    · rw [show Z v = x.val ⟨v, hv⟩ from hZA ⟨v, hv⟩]
      exact Finset.single_le_sum (f := fun u : ActiveChild D P b => x.val u ^ 2)
        (fun u _ => sq_nonneg (x.val u)) (Finset.mem_univ (⟨v, hv⟩ : ActiveChild D P b))
    · simp only [hZzero v hv, zero_pow (by decide : 2 ≠ 0)]
      exact hn
  have hZE : dotProduct Z (L *ᵥ Z) ≤ H * n := by
    change dotProduct Z (mergerLaplacian P w *ᵥ Z) ≤ _
    rw [hform]
    calc
      _ ≤ ∑ _z : MergerEdge P, K * (4 * n) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_assoc (w z), ← pow_two]
        refine mul_le_mul (hw z).2 ?_ (sq_nonneg _) hK.le
        dsimp only [edgeDifference]
        nlinarith only [hZSq ((ends P).head z), hZSq ((ends P).tail z),
          sq_nonneg (Z ((ends P).head z) + Z ((ends P).tail z))]
      _ = (Fintype.card (MergerEdge P) : ℝ) * (K * (4 * n)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ H * n := by
        rw [show H * n = N * (K * (4 * n)) by dsimp only [H]; ring]
        exact mul_le_mul_of_nonneg_right (hNe P) (by positivity)
  have henergyU : E ≤ H * n :=
    (hyMin Z hZA (fun v hv => hZzero v ((hground v).mp hv).1)).1.trans hZE
  let t (v : RelayChild D P b) := y v.val
  have hnorm : (∑ v : Child P, y v ^ 2) = n + ∑ v, t v ^ 2 := by
    have hgSum : (∑ v ∈ groundChildren D P b, y v ^ 2) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [hyG v hv]; norm_num
    rw [← hpartition, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAG, hRG⟩),
      Finset.sum_union hAR, ← Finset.sum_coe_sort (s := activeChildren D P b),
      ← Finset.sum_coe_sort (s := relayChildren D P b), hgSum, add_zero]
    simp only [hyA, n, t]
  have hT : (∑ v : Child P, y v ^ 2) ≤ (1 + r⁻¹ * H) * n := by
    rw [hnorm]
    rcases isEmpty_or_nonempty (RelayChild D P b) with hEmpty | _
    · let := hEmpty
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_mul, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · let R : Matrix (RelayChild D P b) (RelayChild D P b) ℝ :=
        L.submatrix Subtype.val Subtype.val
      -- The energy lost from the zero-relay test controls the squared relay norm.
      obtain ⟨_, hcomplete⟩ := relay_block_completion D P b L hSymm hpos
      have hzero : extendVertices (relayChildren D P b) 0 = 0 := map_zero _
      have hcompare := (hcomplete x.val 0).1
      change dotProduct (Z + extendVertices (relayChildren D P b) 0)
        (L *ᵥ (Z + extendVertices (relayChildren D P b) 0)) =
          E + dotProduct (0 - t) (R *ᵥ (0 - t)) at hcompare
      rw [hzero, add_zero, zero_sub, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
        at hcompare
      have hrnorm : r * (∑ v, t v ^ 2) ≤ H * n :=
        ((hrelay P w hw₀ D b).1 t).trans
          ((le_add_of_nonneg_left hEnonneg).trans (hcompare.symm.trans_le hZE))
      rw [add_mul, one_mul]
      apply add_le_add_right
      rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hr, mul_comm _ r]
      exact hrnorm
  have hscale (s : ℝ) : 0 ≤ thermalScale d s ε :=
    (Spectral.energy_scale_pos d s ε).le
  have scale_le (s u v : ℝ) (h : u ≤ v) :
      u * thermalScale d s ε * n ≤ v * thermalScale d s ε * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hscale s)) hn
  have hCsq : 1 + r⁻¹ * H ≤ C ^ 2 :=
    hC₁.trans (by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hC (le_trans zero_le_one hC))
  refine ⟨hT.trans (mul_le_mul_of_nonneg_right hCsq hn), ?_, ?_, ?_, ?_⟩
  · rw [hpEq]
    exact (scale_le b.val l a (min_le_left _ _)).trans
      (by rw [mul_comm a, mul_assoc]; exact mul_le_mul_of_nonneg_left hmassL (hscale b.val))
  · rw [hpEq]
    exact (by rw [mul_comm K, mul_assoc]; exact mul_le_mul_of_nonneg_left hmassU (hscale b.val)
      : _ ≤ K * thermalScale d b.val ε * n).trans (scale_le b.val K C (le_max_left _ _))
  · rw [heEq]
    exact (scale_le P.val.1 l (N * J)⁻¹ (min_le_right _ _)).trans
      (by rw [mul_comm ((N * J)⁻¹), mul_assoc]
          exact mul_le_mul_of_nonneg_left henergyL (hscale P.val.1))
  · rw [heEq]
    exact (by rw [mul_comm H, mul_assoc]
              exact mul_le_mul_of_nonneg_left henergyU (hscale P.val.1)
      : _ ≤ H * thermalScale d P.val.1 ε * n).trans (scale_le P.val.1 H C hCH)

end EyringKramer.Multiwell.Hierarchy

end
