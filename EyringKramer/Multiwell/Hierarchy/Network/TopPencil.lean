module

public import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Network.GroupPencils
import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.Mass.Expansion
import EyringKramer.Multiwell.Hierarchy.Network.OwnMergerPairing
import EyringKramer.Multiwell.Hierarchy.Network.RelativeMass
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import EyringKramer.Multiwell.Spectral.Local.Objects
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-! # The unpinned pencil on the children of a single merger -/

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- The direct sum of the unpinned bottom-group spaces and a scalar for the constant mode. -/
abbrev ChildGroupSum (A : MinimumBallFamily U) (P : Merger U) (ε : Spectral.Noise) :=
  ((b : Bottom ∅ P) → ExactGroupSpace A ∅ P b ε) × ℝ

/-- The sum of the harmonic group extensions and the common constant on the children. -/
def sumChildLift (A : MinimumBallFamily U) (P : Merger U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ b : Bottom ∅ P, IsUnit ((normalizedMergerStiffness P ε κ).submatrix
      (Subtype.val : RelayChild ∅ P b → Child P) Subtype.val).det) :
    ChildGroupSum A P ε →ₗ[ℝ] (Child P → ℝ) :=
  LinearMap.pi fun v =>
    (∑ b : Bottom ∅ P,
      (LinearMap.proj v).comp ((harmonicExtension ∅ P b (normalizedMergerStiffness P ε κ)
        (hR b)).mulVecLin.comp ((ExactGroupSpace A ∅ P b ε).subtype.comp
          ((LinearMap.proj b).comp (LinearMap.fst ℝ _ _))))) +
      LinearMap.snd ℝ _ _

/-- The sum of the bottom-group mass forms plus the scalar squared times the total child mass. -/
def sumChildMass (A : MinimumBallFamily U) (P : Merger U) (ε : Spectral.Noise)
    (x : ChildGroupSum A P ε) : ℝ :=
  (∑ b : Bottom ∅ P, groupMass A ∅ P b ε (x.1 b).val) +
    x.2 ^ 2 * ∑ v : Child P, childMass A P v ε

/-- The sorted roots of the ungrounded pencil with the physical conductances and all child masses.
-/
def fullChildSpectrum (A : MinimumBallFamily U) (P : Merger U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ) : List ℝ :=
  (Spectral.pencilPolynomial (mergerLaplacian P fun z => κ z.val)
    (fun v => childMass A P v ε)).roots.sort

open Classical in
/-- The unpinned groups omit one constant at the lowest bottom. The scalar restores it. -/
private theorem childGroupSum_finrank (A : MinimumBallFamily U) (P : Merger U)
    (ε : Spectral.Noise) :
    Module.finrank ℝ (ChildGroupSum A P ε) = P.children.card := by
  have hdim := group_finrank_node_add A (∅ : Pins U) P ε
  simp only [Finset.coe_empty, Set.empty_disjoint, ite_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] at hdim
  unfold ChildGroupSum
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype, hdim]

-- The lift uses the relay blocks, and the zero-stiffness proof uses conductance positivity.
-- The minimum-count hypothesis `hn` and the top-merger hypothesis `htop` are unused.
set_option linter.unusedVariables false in
open Classical in
/-- The lift adds the harmonic extensions of the unpinned bottom groups and the scalar
coordinate. Its domain has dimension equal to the number of children. A pure scalar lifts
to the constant of that value, has zero stiffness for the physical conductances, and has
mass equal to the scalar squared times the total child mass. -/
theorem child_group_lift_forms {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (P : Merger U) (hn : 2 ≤ (minima U).card) (htop : mergerLeaves P = Set.univ)
    (ε : Spectral.Noise) :
    let F := sumChildLift A P ε (κ ε) (hR ε ∅ P)
    (∀ (x : ChildGroupSum A P ε) v, F x v = (∑ b : Bottom ∅ P,
      (harmonicExtension ∅ P b (normalizedMergerStiffness P ε (κ ε)) (hR ε ∅ P b) *ᵥ
        (x.1 b).val) v) + x.2) ∧
      Module.finrank ℝ (ChildGroupSum A P ε) = P.children.card ∧
      ∀ t : ℝ, (∀ v, F (0, t) v = t) ∧
        dotProduct (F (0, t)) (mergerLaplacian P (fun z => κ ε z.val) *ᵥ F (0, t)) = 0 ∧
        sumChildMass A P ε (0, t) = t ^ 2 * ∑ v : Child P, childMass A P v ε := by
  intro F
  have lift (x : ChildGroupSum A P ε) (v : Child P) : F x v = (∑ b : Bottom ∅ P,
      (harmonicExtension ∅ P b (normalizedMergerStiffness P ε (κ ε)) (hR ε ∅ P b) *ᵥ
        (x.1 b).val) v) + x.2 := by
    simp only [F, sumChildLift, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Submodule.subtype_apply, mulVecLin_apply]
  refine ⟨lift, childGroupSum_finrank A P ε, ?_⟩
  intro t
  have hconst (v : Child P) : F (0, t) v = t := by
    rw [lift]
    simp
  refine ⟨hconst, ?_, ?_⟩
  · exact ((merger_stiffness_kernel P (MergerEndpoints.canonical P) (fun z => κ ε z.val)
      (fun z => (hκ ε z.val).2)).2.1 _).mpr ⟨t, hconst⟩
  · simp [sumChildMass, groupMass]

open Classical in
/-- The physical stiffness on the top children is the orthogonal sum of group energies. -/
theorem child_group_energy_eq {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (P : Merger U) (hn : 2 ≤ (minima U).card) (htop : mergerLeaves P = Set.univ)
    (ε : Spectral.Noise) :
    let C := mergerLaplacian P (fun z => κ ε z.val)
    let T := fun b : Bottom ∅ P =>
      harmonicExtension ∅ P b (normalizedMergerStiffness P ε (κ ε)) (hR ε ∅ P b)
    (∀ (b b' : Bottom ∅ P), b ≠ b' →
      ∀ (x : ExactGroupSpace A ∅ P b ε) (y : ExactGroupSpace A ∅ P b' ε),
        dotProduct (T b *ᵥ x.val) (C *ᵥ (T b' *ᵥ y.val)) = 0) ∧
    ∀ x : ChildGroupSum A P ε,
      let a := sumChildLift A P ε (κ ε) (hR ε ∅ P) x
      dotProduct a (C *ᵥ a) =
        ∑ b : Bottom ∅ P, groupEnergy ∅ P b ε (κ ε) (hR ε ∅ P b) (x.1 b).val := by
  intro C T
  let ends := MergerEndpoints.canonical P
  let L := normalizedMergerStiffness P ε (κ ε)
  obtain ⟨hsymm, hform, _⟩ := merger_stiffness_form P ends (fun z => κ ε z.val)
  have hscale : C = thermalScale d P.val.1 ε • L := by
    have hne : thermalScale d P.val.1 ε ≠ 0 := (Spectral.energy_scale_pos d P.val.1 ε).ne'
    ext i j
    simp only [C, L, normalizedMergerStiffness, mergerLaplacian, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, normalizedEdgeWeight_eq_div,
      ← mul_assoc, mul_div_cancel₀ _ hne]
  have forms (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) :=
    own_merger_harmonic_forms ∅ P b ends ε (κ ε) (fun z => (hκ ε z).2) (hR ε ∅ P b) x.val
  -- The higher lift is supported on relay rows of the lower problem.
  have ordered (b b' : Bottom ∅ P) (hlt : b.val < b'.val)
      (x : ExactGroupSpace A ∅ P b ε) (y : ExactGroupSpace A ∅ P b' ε) :
      dotProduct (T b' *ᵥ y.val) (C *ᵥ (T b *ᵥ x.val)) = 0 := by
    rw [hscale, smul_mulVec, dotProduct_smul]
    apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : (T b' *ᵥ y.val) v = 0
    · rw [hv, zero_mul]
    obtain ⟨_, _, hbottom⟩ :=
      (group_leaf_lift_values A ∅ P b' ε (κ ε) (hR ε ∅) y).2.2.2.2 v hv
    have hr : v ∈ relayChildren ∅ P b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans_le hbottom, by simp⟩
    exact mul_eq_zero_of_right _ ((forms b x).2 ⟨v, hr⟩)
  have hcross (b b' : Bottom ∅ P) (hne : b ≠ b')
      (x : ExactGroupSpace A ∅ P b ε) (y : ExactGroupSpace A ∅ P b' ε) :
      dotProduct (T b *ᵥ x.val) (C *ᵥ (T b' *ᵥ y.val)) = 0 := by
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with hlt | hgt
    · rw [hsymm.dotProduct_mulVec_comm]
      exact ordered b b' hlt x y
    · exact ordered b' b hgt y x
  have hdiag (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) :
      dotProduct (T b *ᵥ x.val) (C *ᵥ (T b *ᵥ x.val)) =
        groupEnergy ∅ P b ε (κ ε) (hR ε ∅ P b) x.val := by
    rw [hscale, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact congrArg (thermalScale d P.val.1 ε * ·) (forms b x).1
  refine ⟨hcross, ?_⟩
  intro x a
  let u (b : Bottom ∅ P) := T b *ᵥ (x.1 b).val
  have ha : a = (∑ b, u b) + fun _ => x.2 := by
    funext v
    simpa only [Pi.add_apply, Finset.sum_apply] using
      (child_group_lift_forms A B κ hκ hR P hn htop ε).1 x v
  -- Adding the common scalar leaves every edge difference unchanged.
  calc
    _ = dotProduct (∑ b, u b) (C *ᵥ (∑ b, u b)) := by
      simp only [C, hform, ha, edgeDifference, Pi.add_apply, add_sub_add_right_eq_sub]
    _ = ∑ b, dotProduct (u b) (C *ᵥ u b) := by
      rw [mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      intro b' _ hne
      exact hcross b b' hne.symm (x.1 b) (x.1 b')
    _ = _ := Finset.sum_congr rfl fun b _ => hdiag b (x.1 b)

open Classical in
/-- Uniform two-sided bounds at the individual bottoms of the top children. -/
private theorem top_child_mass_scales (A : MinimumBallFamily U) (P : Merger U)
    (hs : (Finset.univ : Finset (Child P)).Nonempty) :
    ∃ a K δ : ℝ, 0 < a ∧ 0 < K ∧ 0 < δ ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ → ∀ v : Child P,
        a * thermalScale d (childBottom P v) ε ≤ childMass A P v ε ∧
        childMass A P v ε ≤ K * thermalScale d (childBottom P v) ε := by
  let Q := fun m : Minimum U => (minimum_curvature_and_local_bound m).1
  let q (v : Child P) := childMassCoeff P v Q 0
  have hq (v : Child P) : 0 < q v := (child_mass_expansion_at_own_bottom A P v Q).1
  choose M η hM hη _ hrem using fun v : Child P =>
    (child_mass_expansion_at_own_bottom A P v Q).2.2 0
  let a := Finset.univ.inf' hs q / 2
  have ha : 0 < a := half_pos ((Finset.lt_inf'_iff hs).mpr fun v _ => hq v)
  let δ (v : Child P) := min (η v) (a / M v)
  refine ⟨a, Finset.univ.sup' hs q + a, Finset.univ.inf' hs δ, ha, ?_,
    (Finset.lt_inf'_iff hs).mpr (fun v _ => lt_min (hη v) (div_pos ha (hM v))), ?_⟩
  · obtain ⟨v, hv⟩ := hs
    exact add_pos ((hq v).trans_le (Finset.le_sup' q hv)) ha
  intro ε hε v
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (hε.trans (Finset.inf'_le δ (Finset.mem_univ v)))
  have he := (hrem v ε h₁).1
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one] at he
  have hsmall : M v * (ε : ℝ) ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ (hM v)).mp h₂
  have hscale : 0 < thermalScale d (childBottom P v) ε :=
    Spectral.energy_scale_pos d _ ε
  obtain ⟨hl, hu⟩ := abs_le.mp (he.trans hsmall)
  have hlo : a ≤ q v / 2 :=
    div_le_div_of_nonneg_right (Finset.inf'_le q (Finset.mem_univ v)) (by norm_num)
  have hup := Finset.le_sup' (s := Finset.univ) q (Finset.mem_univ v)
  dsimp only [q] at hlo hup ⊢
  exact ⟨(le_div_iff₀ hscale).mp (by linarith only [hl, hlo]),
    (div_le_iff₀ hscale).mp (by linarith only [hu, hup])⟩

open Classical in
/-- Sum the errors of the child pairings, counting the scalar as one more group. -/
private theorem top_mass_sum {I V : Type*} [Fintype I] [Fintype V]
    (m : V → ℝ) (u : I → V → ℝ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i j, |(∑ v, m v * u i v * u j v) - (if i = j then p i else 0)| ≤
      r * Real.sqrt (p i * p j)) :
    |(∑ v, m v * (∑ i, u i v) * (∑ i, u i v)) - ∑ i, p i| ≤
      Fintype.card I * r * ∑ i, p i := by
  let G (i j : I) := ∑ v, m v * u i v * u j v
  have hexpand : (∑ v, m v * (∑ i, u i v) * (∑ i, u i v)) = ∑ i, ∑ j, G i j := by
    simp only [G, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := G)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have heq : (∑ i, ∑ j, G i j) - ∑ i, p i =
      ∑ i, ∑ j, (G i j - (if i = j then p i else 0)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hexpand, heq]
  calc
    _ ≤ ∑ i, ∑ j, r * Real.sqrt (p i * p j) := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j))
    _ = r * (∑ i, Real.sqrt (p i)) ^ 2 := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul, Real.sqrt_mul (hp _)]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [mul_comm (Fintype.card I : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hr
      simpa only [Finset.card_univ, Real.sq_sqrt (hp _)] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.sqrt (p i)))

open Classical in
/-- On the overlap one factor lies strictly above its bottom. Taking the square root
of its mass loss gives the rate for the mixed pairings. -/
private theorem top_child_pair_bound (A : MinimumBallFamily U) (P : Merger U)
    (ε : Spectral.Noise) {K H c : ℝ} (hK : 0 < K) (hH : 0 < H)
    (hm : ∀ v, childMass A P v ε ≤ K * thermalScale d (childBottom P v) ε)
    (s : Finset (Child P)) (x y : Child P → ℝ) (b b' p q : ℝ)
    (hx : ∀ v, thermalScale d b ε * x v ^ 2 ≤ H * p)
    (hy : ∀ v, thermalScale d b' ε * y v ^ 2 ≤ H * q)
    (hs : ∀ v ∈ s, x v ≠ 0 → y v ≠ 0 →
      b + 2 * c ≤ childBottom P v ∧ b' ≤ childBottom P v) :
    |∑ v ∈ s, childMass A P v ε * x v * y v| ≤
      (Fintype.card (Child P) * (K * H)) * Real.exp (-c / ε) * Real.sqrt (p * q) := by
  let E := Real.exp (-c / ε)
  have bounds (v : Child P) (hv : v ∈ s) (h₁ : x v ≠ 0) (h₂ : y v ≠ 0) :
      childMass A P v ε * x v ^ 2 ≤ K * E ^ 2 * (H * p) ∧
        childMass A P v ε * y v ^ 2 ≤ K * 1 * (H * q) := by
    obtain ⟨hl, hu⟩ := hs v hv h₁ h₂
    have hscale : thermalScale d (childBottom P v) ε ≤ E ^ 2 * thermalScale d b ε := by
      unfold thermalScale E
      rw [mul_left_comm, pow_two, ← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith only [hl]) ε.property.1.le))
          (Real.rpow_nonneg ε.property.1.le _)
    have hscale' : thermalScale d (childBottom P v) ε ≤ thermalScale d b' ε :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg hu) ε.property.1.le))
          (Real.rpow_nonneg ε.property.1.le _)
    have bound (z t L a : ℝ) (hL : 0 ≤ L)
        (ht : thermalScale d (childBottom P v) ε ≤ L * thermalScale d t ε)
        (hz : thermalScale d t ε * z ^ 2 ≤ H * a) :
        childMass A P v ε * z ^ 2 ≤ K * L * (H * a) := by
      calc
        _ ≤ K * (L * thermalScale d t ε) * z ^ 2 :=
          mul_le_mul_of_nonneg_right ((hm v).trans
            (mul_le_mul_of_nonneg_left ht hK.le)) (sq_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc K, mul_assoc (K * L)]
          exact mul_le_mul_of_nonneg_left hz (mul_nonneg hK.le hL)
    exact ⟨bound (x v) b (E ^ 2) p (sq_nonneg _) hscale (hx v),
      bound (y v) b' 1 q zero_le_one (by rwa [one_mul]) (hy v)⟩
  have hw (v : Child P) (_ : v ∈ s) : 0 ≤ childMass A P v ε :=
    ((positive_exact_group_masses A P).1 v ε).le
  refine (abs_sum_mul_mul_le_card_mul_sqrt s _ x y hw bounds).trans ?_
  rw [show (K * E ^ 2 * (H * p)) * (K * 1 * (H * q)) = (K * H * E) ^ 2 * (p * q)
        by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ K * H * E)]
  calc
    _ ≤ (Fintype.card (Child P) : ℝ) * (K * H * E * Real.sqrt (p * q)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ s)) (by positivity)
    _ = _ := by unfold E; ring

open Classical in
/-- Include the constant mode in the sum of child pairings. -/
private theorem top_mass_with_scalar (P : Merger U) (m : Child P → ℝ)
    (u : Bottom ∅ P → Child P → ℝ) (p : Bottom ∅ P → ℝ) (t r : ℝ)
    (hm : ∀ v, 0 ≤ m v) (hp : ∀ b, 0 ≤ p b) (hr : 0 ≤ r)
    (hd : ∀ b, |(∑ v, m v * u b v * u b v) - p b| ≤ r * p b)
    (hc : ∀ b b' : Bottom ∅ P, b.val < b'.val →
      |∑ v, m v * u b v * u b' v| ≤ r * Real.sqrt (p b * p b'))
    (ht : ∀ b, |∑ v, m v * u b v * t| ≤ r * Real.sqrt (p b * (t ^ 2 * ∑ v, m v))) :
    let a := fun v => (∑ b, u b v) + t
    let q := (∑ b, p b) + t ^ 2 * ∑ v, m v
    |(∑ v, m v * a v * a v) - q| ≤ Fintype.card (Option (Bottom ∅ P)) * r * q := by
  intro a q
  let f : Option (Bottom ∅ P) → Child P → ℝ
    | none => fun _ => t
    | some b => u b
  let w : Option (Bottom ∅ P) → ℝ
    | none => t ^ 2 * ∑ v, m v
    | some b => p b
  have hw : ∀ i, 0 ≤ w i
    | none => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun v _ => hm v)
    | some b => hp b
  have ha (v : Child P) : a v = ∑ i, f i v := by rw [Fintype.sum_option, add_comm]
  have hq : q = ∑ i, w i := by rw [Fintype.sum_option, add_comm]
  simp_rw [ha, hq]
  apply top_mass_sum m f w hw r hr
  have symm (i j : Option (Bottom ∅ P)) :
      (∑ v, m v * f i v * f j v) = ∑ v, m v * f j v * f i v :=
    Finset.sum_congr rfl fun v _ => mul_right_comm _ _ _
  rintro (_ | b) (_ | b')
  · have he : (∑ v, m v * f none v * f none v) = w none := by
      change (∑ v, m v * t * t) = t ^ 2 * ∑ v, m v
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc, ← pow_two, mul_comm]
    rw [ite_eq_left rfl, he, sub_self, abs_zero]
    exact mul_nonneg hr (Real.sqrt_nonneg _)
  · rw [ite_eq_right (by simp), sub_zero, symm none (some b'), mul_comm (w none)]
    exact ht b'
  · rw [ite_eq_right (by simp), sub_zero]
    exact ht b
  · rcases lt_trichotomy b.val b'.val with h | h | h
    · rw [ite_eq_right (fun e => h.ne (congrArg Subtype.val (Option.some.inj e))), sub_zero]
      exact hc b b' h
    · obtain rfl := Subtype.ext h
      rw [ite_eq_left rfl, Real.sqrt_mul_self (hw (some b))]
      exact hd b
    · rw [ite_eq_right (fun e => h.ne' (congrArg Subtype.val (Option.some.inj e))), sub_zero,
        symm (some b) (some b'), mul_comm (w (some b))]
      exact hc b' b h

open Classical in
/-- Regroup the leaf pairing over the disjoint child minimum sets of the top merger. -/
private theorem top_leaf_pair_eq_child_pair (A : MinimumBallFamily U) (P : Merger U)
    (htop : mergerLeaves P = Set.univ) (ε : Spectral.Noise)
    (f g : Minimum U → ℝ) (x y : Child P → ℝ)
    (hf : ∀ v, ∀ m ∈ childMinima P v, f m = x v)
    (hg : ∀ v, ∀ m ∈ childMinima P v, g m = y v) :
    leafMassPair A ε f g = ∑ v, childMass A P v ε * x v * y v := by
  exact leafMassPair_eq_sum_childMass A P ε f g x y hf hg
    (fun m hm => (hm (htop.symm ▸ Set.mem_univ m)).elim)

open Classical in
/-- The top harmonic lifts preserve child mass up to an exponentially small relative
error, including all cross terms with the common constant. -/
theorem child_group_mass_comparison {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (P : Merger U) (hn : 2 ≤ (minima U).card) (htop : mergerLeaves P = Set.univ) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        let F := sumChildLift A P ε (κ ε) (hR ε ∅ P)
        let T := fun b : Bottom ∅ P =>
          harmonicExtension ∅ P b (normalizedMergerStiffness P ε (κ ε)) (hR ε ∅ P b)
        let M := fun (x y : Child P → ℝ) => ∑ v, childMass A P v ε * x v * y v
        let p := fun (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) =>
          groupMass A ∅ P b ε x.val
        (∀ (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε),
          |M (T b *ᵥ x.val) (T b *ᵥ x.val) - p b x| ≤ C * Real.exp (-c / ε) * p b x) ∧
        (∀ (b b' : Bottom ∅ P), b.val < b'.val →
          ∀ (x : ExactGroupSpace A ∅ P b ε) (y : ExactGroupSpace A ∅ P b' ε),
            |M (T b *ᵥ x.val) (T b' *ᵥ y.val)| ≤
              C * Real.exp (-c / ε) * Real.sqrt (p b x * p b' y)) ∧
        (∀ (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε),
          (∀ v : Child P, b.val ≤ childBottom P v) →
            (∑ w : ActiveChild ∅ P b, childMass A P w.val ε * x.val w) = 0) ∧
        (∀ (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) (t : ℝ),
          |M (T b *ᵥ x.val) (fun _ => t)| ≤ C * Real.exp (-c / ε) *
            Real.sqrt (p b x * (t ^ 2 * ∑ v : Child P, childMass A P v ε))) ∧
        ∀ x : ChildGroupSum A P ε,
          let a := F x
          let p := sumChildMass A P ε x
          |M a a - p| ≤ C * Real.exp (-c / ε) * p := by
  have hs : (Finset.univ : Finset (Child P)).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (zero_lt_two.trans_le (mergerEdge_endpoints_and_walks P).2.1)
    exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (childBottom P) hs
  let b₀ : Bottom ∅ P := ⟨childBottom P v₀, Finset.mem_image.mpr ⟨v₀, by simp, rfl⟩⟩
  have hlow (v : Child P) : b₀.val ≤ childBottom P v := hmin v (Finset.mem_univ _)
  -- The fallback covers the case of only one bottom.
  let gap (i : Bottom ∅ P × Child P) :=
    if i.1.val < childBottom P i.2 then childBottom P i.2 - i.1.val else 1
  have hi : (Finset.univ : Finset (Bottom ∅ P × Child P)).Nonempty :=
    ⟨(b₀, v₀), Finset.mem_univ _⟩
  obtain ⟨Cd, cd, δd, hCd, hcd, hδd, hδone, hdiag⟩ :=
    group_leaf_mass_diagonal A B κ hκ hR
  obtain ⟨Cs, δs, _, hδs, _, hsepAll⟩ := group_leaf_mass_separation A B κ hκ hR
  let c := min (Finset.univ.inf' hi gap / 2) cd
  have hc : 0 < c := by
    refine lt_min ?_ hcd
    apply half_pos
    refine (Finset.lt_inf'_iff hi).mpr fun i _ => ?_
    unfold gap
    split
    · exact sub_pos.mpr ‹_›
    · exact one_pos
  have hgap (b : Bottom ∅ P) (v : Child P) (hlt : b.val < childBottom P v) :
      b.val + 2 * c ≤ childBottom P v := by
    have hg : Finset.univ.inf' hi gap ≤ gap (b, v) := Finset.inf'_le gap (Finset.mem_univ _)
    simp only [gap, ite_eq_left hlt] at hg
    have hhalf : c ≤ Finset.univ.inf' hi gap / 2 := min_le_left _ _
    unfold gap at hhalf
    linarith only [hg, hhalf]
  let ends := MergerEndpoints.canonical (U := U)
  obtain ⟨l, L, δ₁, hl, _, hδ₁, _, hforms⟩ := exact_group_form_bounds A B κ hκ hR ends
  obtain ⟨a, K, δ₂, ha, hK, hδ₂, hmass⟩ := top_child_mass_scales A P hs
  let H := max (L ^ 2 / l) a⁻¹
  have hH : 0 < H := lt_max_of_lt_right (inv_pos.mpr ha)
  let Cm := (Fintype.card (Child P) : ℝ) * (K * H)
  let C := max (max Cm Cs) Cd
  let N := (Fintype.card (Option (Bottom ∅ P)) : ℝ)
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card (Option (Bottom ∅ P)) from Fintype.card_pos)
  have hC : 0 < C := lt_max_of_lt_right hCd
  refine ⟨N * C, c, min δd (min δs (min δ₁ δ₂)), mul_pos (zero_lt_one.trans_le hN) hC, hc,
    lt_min hδd (lt_min hδs (lt_min hδ₁ hδ₂)), (min_le_left _ _).trans hδone, ?_⟩
  intro ε hε F T M p
  obtain ⟨hεδd, hε'⟩ := le_min_iff.mp hε
  obtain ⟨hεδs, hεm⟩ := le_min_iff.mp hε'
  have hsep := hsepAll ∅ ε hεδs
  let r := C * Real.exp (-c / ε)
  have hr : 0 ≤ r := mul_nonneg hC.le (Real.exp_pos _).le
  have mixed (z : ℝ) : Cm * Real.exp (-c / ε) * Real.sqrt z ≤ r * Real.sqrt z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hm := hmass ε (hεm.trans (min_le_right _ _))
  have hu (v : Child P) := (hm v).2
  have hpos (v : Child P) := ((positive_exact_group_masses A P).1 v ε).le
  let Y (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) := T b *ᵥ x.val
  have forms := hforms ∅ ε (hεm.trans (min_le_left _ _)) P
  have hp (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) : 0 ≤ p b x :=
    (mul_nonneg (mul_nonneg hl.le (Spectral.energy_scale_pos d b.val ε).le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (forms b x).2.1
  have coord (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) (v : Child P) :
      thermalScale d b.val ε * Y b x v ^ 2 ≤ H * p b x := by
    let n := ∑ w, x.val w ^ 2
    have hv : Y b x v ^ 2 ≤ L ^ 2 * n :=
      (Finset.single_le_sum (f := fun w => Y b x w ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ v)).trans (forms b x).1
    calc
      _ ≤ thermalScale d b.val ε * (L ^ 2 * n) :=
        mul_le_mul_of_nonneg_left hv (Spectral.energy_scale_pos d b.val ε).le
      _ = L ^ 2 / l * (l * thermalScale d b.val ε * n) := by field_simp
      _ ≤ L ^ 2 / l * p b x :=
        mul_le_mul_of_nonneg_left (forms b x).2.1 (div_nonneg (sq_nonneg _) hl.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hp b x)
  -- A single lowest child already gives the required lower bound on the scalar mass.
  have scalar (t : ℝ) (_v : Child P) :
      thermalScale d b₀.val ε * t ^ 2 ≤ H * (t ^ 2 * ∑ v, childMass A P v ε) := by
    have htotal : a * thermalScale d b₀.val ε ≤ ∑ v, childMass A P v ε :=
      (hm v₀).1.trans (Finset.single_le_sum (fun v _ => hpos v) (Finset.mem_univ v₀))
    calc
      _ = a⁻¹ * (t ^ 2 * (a * thermalScale d b₀.val ε)) := by field_simp
      _ ≤ H * (t ^ 2 * ∑ v, childMass A P v ε) :=
        mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left htotal (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (mul_nonneg ha.le
            (Spectral.energy_scale_pos d b₀.val ε).le)) hH.le
  let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ ε z.val)
  have active (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε)
      (v : ActiveChild ∅ P b) : Y b x v.val = x.val v := by
    obtain ⟨_, hext⟩ :=
      harmonic_extension_minimizes ∅ P b (normalizedMergerStiffness P ε (κ ε))
        (merger_stiffness_form P (ends P) w).1
        (exact_relay_certificate A B κ hκ ε ∅ P b).1
    exact (hext x.val).1 v
  have support (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε)
      (v : Child P) (hv : Y b x v ≠ 0) :=
    (group_leaf_lift_values A ∅ P b ε (κ ε) (hR ε ∅) x).2.2.2.2 v hv
  have relay (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε)
      (v : Child P) (hv : v ∈ (activeChildren ∅ P b)ᶜ) (hx : Y b x v ≠ 0) :
      b.val + 2 * c ≤ childBottom P v := by
    have hrel := (support b x v hx).1.resolve_left (Finset.mem_compl.mp hv)
    exact hgap b v (Finset.mem_filter.mp hrel).2.1
  have hscale (b : Bottom ∅ P) : thermalScale d b.val ε ≠ 0 :=
    (Spectral.energy_scale_pos d b.val ε).ne'
  have mean (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε)
      (hb : ∀ v, b.val ≤ childBottom P v) :
      (∑ v : ActiveChild ∅ P b, childMass A P v.val ε * x.val v) = 0 := by
    have hg := (available_children_partition ∅ P b).2.2.2.2.2.1.mpr ⟨by simp, hb⟩
    have hz := ((exact_group_space_forms A ∅ P b ε (κ ε) (hR ε ∅)).1 x.val).mp x.property hg
    have he := congrArg (thermalScale d b.val ε * ·) hz
    simpa only [Finset.mul_sum, normalizedChildMass_eq_div, ← mul_assoc,
      mul_div_cancel₀ _ (hscale b), mul_zero] using he
  have diag (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) :
      |M (Y b x) (Y b x) - p b x| ≤ r * p b x := by
    have hconst := (group_leaf_lift_values A ∅ P b ε (κ ε) (hR ε ∅) x).1
    have hleaf := top_leaf_pair_eq_child_pair A P htop ε _ _ (Y b x) (Y b x) hconst hconst
    have hbdiag := (hdiag ∅ ε hεδd P b x).2
    rw [hleaf] at hbdiag
    have hrate : Real.exp (-cd / ε) ≤ Real.exp (-c / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (min_le_right _ _)) ε.property.1.le)
    exact hbdiag.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hrate (Real.exp_pos _).le hC.le) (hp b x))
  have bottomGap (b b' : Bottom ∅ P) (hlt : b.val < b'.val) :
      b.val + 2 * c ≤ b'.val := by
    obtain ⟨v, hv⟩ := (available_children_partition ∅ P b').1
    have he : childBottom P v = b'.val := (Finset.mem_filter.mp hv).2.1
    exact (hgap b v (hlt.trans_eq he.symm)).trans_eq he
  have separated (u v : ℝ) (h : u + 2 * c ≤ v) :
      Cs * Real.exp (-(v - u) / (2 * ε)) ≤ r := by
    apply mul_le_mul (show Cs ≤ C from (le_max_right _ _).trans (le_max_left _ _))
      _ (Real.exp_pos _).le hC.le
    rw [Real.exp_le_exp, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) ε.property.1.le
  have cross (b b' : Bottom ∅ P) (hlt : b.val < b'.val)
      (x : ExactGroupSpace A ∅ P b ε) (y : ExactGroupSpace A ∅ P b' ε) :
      |M (Y b x) (Y b' y)| ≤ r * Real.sqrt (p b x * p b' y) := by
    have hleaf := top_leaf_pair_eq_child_pair A P htop ε _ _ (Y b x) (Y b' y)
      (group_leaf_lift_values A ∅ P b ε (κ ε) (hR ε ∅) x).1
      (group_leaf_lift_values A ∅ P b' ε (κ ε) (hR ε ∅) y).1
    have hxy := (hsep.1 P P b b' x y).2 hlt (Or.inl rfl)
    rw [hleaf] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_right
      (separated _ _ (bottomGap b b' hlt)) (Real.sqrt_nonneg _))
  have hconstant (b : Bottom ∅ P) (x : ExactGroupSpace A ∅ P b ε) (t : ℝ) :
      |M (Y b x) (fun _ => t)| ≤ r * Real.sqrt (p b x * (t ^ 2 * ∑ v, childMass A P v ε)) := by
    -- At the lowest bottom only the relay pairing survives the exact cancellation.
    by_cases hb : ∀ v, b.val ≤ childBottom P v
    · have hzero : (∑ v ∈ activeChildren ∅ P b, childMass A P v ε * Y b x v * t) = 0 := by
        rw [← Finset.sum_mul, ← Finset.sum_coe_sort]
        simp only [active, mean b x hb, zero_mul]
      unfold M
      rw [← Finset.sum_add_sum_compl (activeChildren ∅ P b), hzero, zero_add]
      refine le_trans ?_ (mixed _)
      exact top_child_pair_bound A P ε (c := c) hK hH hu (activeChildren ∅ P b)ᶜ
        (Y b x) (fun _ => t) _ _ _ _ (coord b x) (scalar t)
        fun v hv hx _ => ⟨relay b x v hv hx, hlow v⟩
    · obtain ⟨u, hu'⟩ := not_forall.mp hb
      have hlt : b₀.val < b.val := (hlow u).trans_lt (lt_of_not_ge hu')
      have hglobal : sInf (Set.range U.U) ≤ b₀.val := by
        obtain ⟨m, _, hm, _⟩ := exists_childBottom_minimum P v₀
        obtain ⟨m₀, h₀⟩ := exists_global_minimum U
        exact csInf_le ⟨U.U m₀.val, Set.forall_mem_range.mpr h₀⟩ ⟨m.val, hm⟩
      have hgap' := (add_le_add hglobal (le_refl (2 * c))).trans (bottomGap b₀ b hlt)
      have htotal : (∑ m, minimumBallMass A m ε) = ∑ v, childMass A P v ε := by
        simpa only [leafMassPair, mul_one] using
          top_leaf_pair_eq_child_pair A P htop ε (fun _ => 1) (fun _ => 1)
            (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      have hleaf := top_leaf_pair_eq_child_pair A P htop ε (scalarLeafLift t) _
        (fun _ => t) (Y b x) (fun _ _ _ => rfl)
        (group_leaf_lift_values A ∅ P b ε (κ ε) (hR ε ∅) x).1
      have ht := hsep.2 rfl P b x t (hglobal.trans_lt hlt)
      rw [hleaf, scalarLeafMass, htotal] at ht
      rw [show M (Y b x) (fun _ => t) = M (fun _ => t) (Y b x) from
        Finset.sum_congr rfl fun v _ => mul_right_comm _ _ _, mul_comm (p b x)]
      exact ht.trans (mul_le_mul_of_nonneg_right (separated _ _ hgap') (Real.sqrt_nonneg _))
  have enlarge (z : ℝ) (hz : 0 ≤ z) : r * z ≤ N * C * Real.exp (-c / ε) * z := by
    rw [mul_assoc N C]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr hN) hz
  refine ⟨fun b x => (diag b x).trans (enlarge _ (hp b x)),
    fun b b' h x y => (cross b b' h x y).trans (enlarge _ (Real.sqrt_nonneg _)), mean,
    fun b x t => (hconstant b x t).trans (enlarge _ (Real.sqrt_nonneg _)), ?_⟩
  intro x a' q
  have hlift : a' = fun v => (∑ b, Y b (x.1 b) v) + x.2 :=
    funext ((child_group_lift_forms A B κ hκ hR P hn htop ε).1 x)
  rw [hlift, mul_assoc N C]
  exact top_mass_with_scalar P (fun v => childMass A P v ε) (fun b => Y b (x.1 b))
    (fun b => p b (x.1 b)) x.2 r hpos (fun b => hp b (x.1 b)) hr
    (fun b => diag b (x.1 b)) (fun b b' h => cross b b' h (x.1 b) (x.1 b'))
    (fun b => hconstant b (x.1 b) x.2)

open Classical in
/-- Identify the group coordinates of a singleton merger family with its child groups. -/
private theorem child_group_sum_coordinates (A : MinimumBallFamily U) (P : Merger U)
    (htop : mergerLeaves P = Set.univ) (ε : Spectral.Noise) :
    ∃ e : GroupSum A ∅ {P} ε ≃ₗ[ℝ] ChildGroupSum A P ε,
      (∀ x, sumChildMass A P ε (e x) = sumGroupMass A ∅ {P} ε x) ∧
      ∀ κ : SeparatingSaddle U → ℝ,
        ∀ hR : ∀ (Q : Merger U) (b : Bottom ∅ Q),
          IsUnit ((normalizedMergerStiffness Q ε κ).submatrix
            (Subtype.val : RelayChild ∅ Q b → Child Q) Subtype.val).det,
        ∀ x, (∑ b : Bottom ∅ P, groupEnergy ∅ P b ε κ (hR P b) ((e x).1 b).val) =
          sumGroupEnergy A ∅ {P} ε κ hR x := by
  let j : ↥({P} : Finset (Merger U)) := ⟨P, Finset.mem_singleton_self P⟩
  let g : Bottom ∅ P ≃ GroupIndex ∅ {P} := Equiv.ofBijective (fun b => ⟨j, b⟩) (by
    constructor
    · intro a b h
      cases h
      rfl
    · rintro ⟨⟨Q, hQ⟩, b⟩
      obtain rfl := Finset.mem_singleton.mp hQ
      exact ⟨b, rfl⟩)
  let : Unique (Fin (zeroSlot (∅ : Pins U))) := by
    rw [zeroSlot_empty]
    infer_instance
  let e : GroupSum A ∅ {P} ε ≃ₗ[ℝ] ChildGroupSum A P ε :=
    (LinearEquiv.piCongrLeft ℝ (fun i => ExactGroupSpace A ∅ i.1.val i.2 ε) g).symm.prodCongr
      (LinearEquiv.funUnique _ ℝ ℝ)
  have he (x : GroupSum A ∅ {P} ε) (b : Bottom ∅ P) : (e x).1 b = x.1 (g b) := rfl
  have htotal : (∑ m, minimumBallMass A m ε) = ∑ v, childMass A P v ε := by
    simpa only [leafMassPair, mul_one] using
      top_leaf_pair_eq_child_pair A P htop ε (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨e, fun x => ?_, fun κ hR x => ?_⟩
  · have hscalar : (∑ j, scalarLeafMass A ε (x.2 j)) = scalarLeafMass A ε (x.2 default) :=
      Fintype.sum_unique _
    rw [sumChildMass, sumGroupMass, hscalar, scalarLeafMass, htotal]
    congr 1
    exact Fintype.sum_equiv g _ _
      (fun b => congrArg (fun y => groupMass A ∅ P b ε y.val) (he x b))
  · exact Fintype.sum_equiv g _ _ (fun b => congrArg
      (fun y => groupEnergy ∅ P b ε κ (hR P b) y.val) (he x b))

/-- Transport the two variational sets through a change of child-pencil coordinates. -/
private theorem child_minmax_equiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W)
    (q : W → ℝ) (k : ℕ) :
    sInf ((fun S : Submodule ℝ V => sSup ((q ∘ e) '' {x | x ∈ S ∧ x ≠ 0})) ''
      {S | Module.finrank ℝ S = k}) =
    sInf ((fun S : Submodule ℝ W => sSup (q '' {x | x ∈ S ∧ x ≠ 0})) ''
      {S | Module.finrank ℝ S = k}) := by
  have hs (S : Submodule ℝ V) :
      (q ∘ e) '' {x | x ∈ S ∧ x ≠ 0} =
        q '' {y | y ∈ S.map e.toLinearMap ∧ y ≠ 0} := by
    ext a
    constructor
    · rintro ⟨x, ⟨hx, hx₀⟩, rfl⟩
      refine ⟨e x, ⟨Submodule.mem_map_of_mem hx, ?_⟩, rfl⟩
      exact fun h => hx₀ (e.map_eq_zero_iff.mp h)
    · rintro ⟨y, ⟨hy, hy₀⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨x, ⟨hx, fun h => hy₀ (by simp [h])⟩, rfl⟩
  congr 1
  ext a
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.map e.toLinearMap, (e.finrank_map_eq S).trans hS, congrArg sSup (hs S).symm⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.symm.toLinearMap, (e.symm.finrank_map_eq S).trans hS, ?_⟩
    dsimp only
    rw [hs, ← Submodule.comap_equiv_eq_map_symm,
      Submodule.map_comap_eq_of_surjective e.surjective]

/-- Pointwise comparison of nonnegative Rayleigh quotients on the same child-group carrier. -/
private theorem child_minmax_le_mul (A : MinimumBallFamily U) (P : Merger U)
    (ε : Spectral.Noise) (f g : ChildGroupSum A P ε → ℝ) (k : ℕ) (hk : 0 < k)
    (hne : ({S : Submodule ℝ (ChildGroupSum A P ε) | Module.finrank ℝ S = k} :
      Set (Submodule ℝ (ChildGroupSum A P ε))).Nonempty)
    {a : ℝ} (ha : 0 < a) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfB : BddAbove (Set.range f)) (hgB : BddAbove (Set.range g))
    (hfg : ∀ x ≠ 0, f x ≤ a * g x) :
    sInf ((fun S : Submodule ℝ (ChildGroupSum A P ε) => sSup (f '' {x | x ∈ S ∧ x ≠ 0})) ''
      {S | Module.finrank ℝ S = k}) ≤
    a * sInf ((fun S : Submodule ℝ (ChildGroupSum A P ε) =>
      sSup (g '' {x | x ∈ S ∧ x ≠ 0})) '' {S | Module.finrank ℝ S = k}) := by
  let admissible : Set (Submodule ℝ (ChildGroupSum A P ε)) := {S | Module.finrank ℝ S = k}
  let vectors (S : Submodule ℝ (ChildGroupSum A P ε)) := {x | x ∈ S ∧ x ≠ 0}
  let Φ (q : ChildGroupSum A P ε → ℝ) (S : Submodule ℝ (ChildGroupSum A P ε)) :=
    sSup (q '' vectors S)
  have hvec (S : Submodule ℝ (ChildGroupSum A P ε)) (hS : S ∈ admissible) :
      (vectors S).Nonempty := by
    have hr : Module.finrank ℝ S = k := hS
    have hn : S ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hr
      exact hk.ne' hr.symm
    obtain ⟨x, hx, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨x, hx, h₀⟩
  have hlower (q : ChildGroupSum A P ε → ℝ) (hq : ∀ x, 0 ≤ q x)
      (hB : BddAbove (Set.range q)) : BddBelow (Φ q '' admissible) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨x, hx⟩ := hvec S hS
    exact (hq x).trans (le_csSup (hB.mono (Set.image_subset_range _ _)) ⟨x, hx, rfl⟩)
  change sInf (Φ f '' admissible) ≤ a * sInf (Φ g '' admissible)
  let scale := OrderIso.mulLeft₀ a ha
  change _ ≤ scale (sInf (Φ g '' admissible))
  rw [scale.map_csInf' (hne.image _) (hlower g hg hgB)]
  apply le_csInf ((hne.image (Φ g)).image scale)
  rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  refine (csInf_le (hlower f hf hfB) ⟨S, hS, rfl⟩).trans ?_
  apply csSup_le ((hvec S hS).image f)
  rintro _ ⟨x, hx, rfl⟩
  exact (hfg x hx.2).trans (mul_le_mul_of_nonneg_left
    (le_csSup (hgB.mono (Set.image_subset_range _ _)) ⟨x, hx, rfl⟩) ha.le)

open Classical in
open scoped Topology in
/-- The ordered group min–max slots approximate the full top-child pencil with relative error. -/
theorem child_group_quotients {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (P : Merger U) (hn : 2 ≤ (minima U).card) (htop : mergerLeaves P = Set.univ) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        let F := sumChildLift A P ε (κ ε) (hR ε ∅ P)
        let L := 0 :: ((taggedPositiveRoots A ∅ ε (κ ε) {P} (hR ε ∅)).map
          (fun p => Real.exp (-p.1 / ε) * p.2)).sort
        let full := fullChildSpectrum A P ε (κ ε)
        let R := fun x : ChildGroupSum A P ε =>
          (∑ b : Bottom ∅ P, groupEnergy ∅ P b ε (κ ε) (hR ε ∅ P b) (x.1 b).val) /
            sumChildMass A P ε x
        let quotient := fun k : ℕ => sInf ((fun W : Submodule ℝ (ChildGroupSum A P ε) =>
          sSup (R '' {x | x ∈ W ∧ x ≠ 0})) '' {W | Module.finrank ℝ W = k})
        (∃ e : ChildGroupSum A P ε ≃ₗ[ℝ] (Child P → ℝ), e.toLinearMap = F) ∧
          ∃ h : L.length = full.length, L.length = P.children.card ∧
            ∀ k : Fin L.length, quotient (k.val + 1) = L.get k ∧
              |full.get ⟨k.val, h ▸ k.isLt⟩ - L.get k| ≤
                C * Real.exp (-c / ε) * L.get k := by
  obtain ⟨C, c, δ, hC, hc, hδ, hδ₁, hmass⟩ :=
    child_group_mass_comparison A B κ hκ hR P hn htop
  have hdecay : Filter.Tendsto (fun r : ℝ => C * Real.exp (-c / r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)).const_mul C
  obtain ⟨δ', hδ', hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨2 * C, c, min δ δ', mul_pos two_pos hC, hc, lt_min hδ hδ',
    (min_le_left _ _).trans hδ₁, ?_⟩
  intro ε hε F L full R quotient
  let r := C * Real.exp (-c / ε)
  have hr : 0 ≤ r := mul_nonneg hC.le (Real.exp_pos _).le
  have hrhalf : r < 1 / 2 := hsmall ⟨ε.property.1, hε.trans (min_le_right _ _)⟩
  have hr₁ : 0 < 1 - r := by linarith only [hrhalf]
  have hr₂ : 0 < 1 + r := add_pos_of_pos_of_nonneg zero_lt_one hr
  let K := mergerLaplacian P (fun z => κ ε z.val)
  let m (v : Child P) := childMass A P v ε
  let E (y : Child P → ℝ) := dotProduct y (K *ᵥ y)
  let M (y : Child P → ℝ) := ∑ v, m v * y v ^ 2
  let p := sumChildMass A P ε
  have hm (v : Child P) : 0 < m v := (positive_exact_group_masses A P).1 v ε
  have hmpos (y : Child P → ℝ) (hy : y ≠ 0) : 0 < M y := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hm w).le (sq_nonneg _))
      ⟨v, Finset.mem_univ _, mul_pos (hm v) (sq_pos_of_ne_zero hv)⟩
  have hKpos : K.PosSemidef := (merger_stiffness_kernel P (MergerEndpoints.canonical P)
    (fun z => κ ε z.val) (fun z => (hκ ε z.val).2)).1
  have hK : K.IsSymm := isHermitian_iff_isSymm.mp hKpos.isHermitian
  have hE (y : Child P → ℝ) : 0 ≤ E y := by
    simpa only [star_trivial] using hKpos.dotProduct_mulVec_nonneg y
  have henergy (x : ChildGroupSum A P ε) : E (F x) =
      ∑ b : Bottom ∅ P, groupEnergy ∅ P b ε (κ ε) (hR ε ∅ P b) (x.1 b).val :=
    (child_group_energy_eq A B κ hκ hR P hn htop ε).2 x
  have hmass' (x : ChildGroupSum A P ε) : |M (F x) - p x| ≤ r * p x := by
    simpa only [M, pow_two, ← mul_assoc] using
      (hmass ε (hε.trans (min_le_left _ _))).2.2.2.2 x
  have hlow (x : ChildGroupSum A P ε) : (1 - r) * p x ≤ M (F x) := by
    linarith only [(abs_le.mp (hmass' x)).1]
  have hhigh (x : ChildGroupSum A P ε) : M (F x) ≤ (1 + r) * p x := by
    linarith only [(abs_le.mp (hmass' x)).2]
  obtain ⟨eGroup, hpGroup, heGroup⟩ := child_group_sum_coordinates A P htop ε
  let I := (Σ i : GroupIndex ∅ {P}, Fin (Module.finrank ℝ
    (ExactGroupSpace A ∅ i.1.val i.2 ε))) ⊕ Fin (zeroSlot (∅ : Pins U))
  let m₀ : I → ℝ := Sum.elim (fun i => thermalScale d i.1.2.val ε)
    (fun _ => ∑ v : Minimum U, minimumBallMass A v ε)
  obtain ⟨e₀, K₀, _, hm₀, _, _, hp₀, he₀, _, hlen, hslots⟩ :=
    group_sum_pencil_coordinates A B κ hκ hR {P} ∅ ε
  have hlist : List.replicate (zeroSlot (∅ : Pins U)) (0 : ℝ) ++
      ((taggedPositiveRoots A ∅ ε (κ ε) {P} (hR ε ∅)).map
        (fun p => Real.exp (-p.1 / ε) * p.2)).sort = L := by
    rw [zeroSlot_empty]
    rfl
  rw [hlist] at hlen hslots
  let eG : (I → ℝ) ≃ₗ[ℝ] ChildGroupSum A P ε := e₀.trans eGroup
  have hp (y : I → ℝ) : p (eG y) = ∑ i, m₀ i * y i ^ 2 :=
    (hpGroup (e₀ y)).trans (hp₀ y)
  have hpPos (x : ChildGroupSum A P ε) (hx : x ≠ 0) : 0 < p x := by
    obtain ⟨y, rfl⟩ := eG.surjective x
    have hy : y ≠ 0 := fun h => hx (by simp [h])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [hp]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hm₀ j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hm₀ i) (sq_pos_of_ne_zero hi)⟩
  have hRcoord : R ∘ eG = Spectral.pencilRayleigh K₀ m₀ := by
    funext y
    change (∑ b : Bottom ∅ P, groupEnergy ∅ P b ε (κ ε) (hR ε ∅ P b) ((eG y).1 b).val) /
      p (eG y) = _
    rw [hp]
    dsimp only [eG, LinearEquiv.trans_apply]
    rw [heGroup (κ ε) (hR ε ∅) (e₀ y), he₀ y]
    rfl
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun x hx => by
    by_contra h
    have hpos := (mul_pos hr₁ (hpPos x h)).trans_le (hlow x)
    exact (lt_irrefl (0 : ℝ)) (by
      simpa only [hx, M, Pi.zero_apply, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero]
        using hpos)
  have hdim := (child_group_lift_forms A B κ hκ hR P hn htop ε).2.1
  let eF : ChildGroupSum A P ε ≃ₗ[ℝ] (Child P → ℝ) :=
    LinearEquiv.ofInjectiveOfFinrankEq F hinj (by
      rw [hdim, Module.finrank_pi, Fintype.card_coe])
  refine ⟨⟨eF, rfl⟩, ?_⟩
  have hL : L.length = P.children.card := by
    rw [hlen, ← Module.finrank_pi (R := ℝ) (ι := I), eG.finrank_eq, hdim]
  obtain ⟨hroots, hfullslot⟩ := Spectral.courant_fischer_minmax K m hK hm
  have hfull : full.length = Fintype.card (Child P) := by
    dsimp only [full, fullChildSpectrum]
    rw [Multiset.length_sort]
    exact hroots
  have h : L.length = full.length := hL.trans ((Fintype.card_coe _).symm.trans hfull.symm)
  refine ⟨h, hL, fun k => ?_⟩
  have hquot : quotient (k.val + 1) = L.get k := by
    have htransport := child_minmax_equiv eG R (k.val + 1)
    rw [hRcoord] at htransport
    exact htransport.symm.trans (hslots k)
  refine ⟨hquot, ?_⟩
  let Q : ChildGroupSum A P ε → ℝ := Spectral.pencilRayleigh K m ∘ eF
  let fullQuotient := fun j : ℕ => sInf ((fun W : Submodule ℝ (ChildGroupSum A P ε) =>
    sSup (Q '' {x | x ∈ W ∧ x ≠ 0})) '' {W | Module.finrank ℝ W = j})
  have hfullquot : fullQuotient (k.val + 1) = full.get ⟨k.val, h ▸ k.isLt⟩ :=
    (child_minmax_equiv eF (Spectral.pencilRayleigh K m) (k.val + 1)).trans
      (hfullslot ⟨k.val, hfull ▸ h ▸ k.isLt⟩).symm
  have hQ (x : ChildGroupSum A P ε) : Q x = E (F x) / M (F x) := rfl
  have hRx (x : ChildGroupSum A P ε) : R x = E (F x) / p x := by
    dsimp only [R]
    rw [henergy]
  have hQnonneg (x : ChildGroupSum A P ε) : 0 ≤ Q x := by
    rw [hQ]
    exact div_nonneg (hE _) (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
  have hRnonneg (x : ChildGroupSum A P ε) : 0 ≤ R x := by
    by_cases hx : x = 0
    · simp [hx, hRx, E]
    · rw [hRx]
      exact div_nonneg (hE _) (hpPos _ hx).le
  have hpoint (x : ChildGroupSum A P ε) (hx : x ≠ 0) :
      (1 - r) * Q x ≤ R x ∧ R x ≤ (1 + r) * Q x := by
    have hp₁ := hpPos x hx
    have hp₂ := hmpos (F x) (fun h => hx (hinj (h.trans F.map_zero.symm)))
    rw [hRx, hQ, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hp₂ hp₁,
      div_le_div_iff₀ hp₁ hp₂]
    constructor
    · rw [mul_right_comm (1 - r), mul_comm ((1 - r) * p x)]
      exact mul_le_mul_of_nonneg_left (hlow x) (hE _)
    · rw [mul_right_comm (1 + r), mul_comm ((1 + r) * p x)]
      exact mul_le_mul_of_nonneg_left (hhigh x) (hE _)
  obtain ⟨ν, basis, _, _, _, hforms⟩ := Spectral.generalized_spectral_basis K m hK hm
  let bound := ∑ j, |ν j|
  have hbound (j : Fin (Fintype.card (Child P))) : ν j ≤ bound :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (ν i))
      (Finset.mem_univ _))
  have hQbound (x : ChildGroupSum A P ε) : Q x ≤ bound := by
    by_cases hx : x = 0
    · rw [hx, hQ, map_zero]
      simp only [E, zero_dotProduct, zero_div]
      exact Finset.sum_nonneg fun i _ => abs_nonneg (ν i)
    let z := basis.equivFun (F x)
    have hz : basis.equivFun.symm z = F x := basis.equivFun.symm_apply_apply _
    obtain ⟨hzM, hzE⟩ := hforms z
    rw [hz] at hzM hzE
    rw [hQ, div_le_iff₀ (hmpos _ (fun h => hx (hinj (h.trans F.map_zero.symm))))]
    change E (F x) ≤ bound * M (F x)
    rw [show E (F x) = _ from hzE, show M (F x) = _ from hzM, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)
  have hQB : BddAbove (Set.range Q) := ⟨bound, by rintro _ ⟨x, rfl⟩; exact hQbound x⟩
  have hRB : BddAbove (Set.range R) := by
    refine ⟨(1 + r) * bound, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · simp only [hx, hRx, map_zero, E, zero_dotProduct, zero_div]
      exact mul_nonneg hr₂.le (Finset.sum_nonneg fun i _ => abs_nonneg (ν i))
    · exact (hpoint x hx).2.trans (mul_le_mul_of_nonneg_left (hQbound x) hr₂.le)
  let j : Fin (Fintype.card (Child P)) := ⟨k.val, hfull ▸ h ▸ k.isLt⟩
  let W := Submodule.span ℝ (basis '' Set.Iic j)
  have hW : Module.finrank ℝ W = k.val + 1 := by
    change Module.finrank ℝ (Submodule.span ℝ (basis '' Set.Iic j)) = _
    rw [basis.linearIndependent.finrank_span_image]
    simpa only [← Finset.coe_Iic, Set.ncard_coe_finset] using Fin.card_Iic j
  have hne : ({S : Submodule ℝ (ChildGroupSum A P ε) |
      Module.finrank ℝ S = k.val + 1} : Set _).Nonempty :=
    ⟨W.map eF.symm.toLinearMap, (eF.symm.finrank_map_eq W).trans hW⟩
  have hu : fullQuotient (k.val + 1) ≤ (1 - r)⁻¹ * quotient (k.val + 1) :=
    child_minmax_le_mul A P ε Q R _ (Nat.succ_pos _) hne (inv_pos.mpr hr₁)
      hQnonneg hRnonneg hQB hRB (fun x hx => by
        rw [← div_eq_inv_mul, le_div_iff₀ hr₁, mul_comm]
        exact (hpoint x hx).1)
  have hl : quotient (k.val + 1) ≤ (1 + r) * fullQuotient (k.val + 1) :=
    child_minmax_le_mul A P ε R Q _ (Nat.succ_pos _) hne hr₂ hRnonneg hQnonneg hRB hQB
      (fun x hx => (hpoint x hx).2)
  have hnonneg : 0 ≤ full.get ⟨k.val, h ▸ k.isLt⟩ := by
    rw [← hfullquot]
    exact Real.sInf_nonneg (by
      rintro _ ⟨S, _, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact hQnonneg x))
  rw [hquot, hfullquot, ← div_eq_inv_mul, le_div_iff₀ hr₁] at hu
  rw [hquot, hfullquot] at hl
  have ht : full.get ⟨k.val, h ▸ k.isLt⟩ ≤ 2 * L.get k := by
    nlinarith only [hu, mul_nonneg (show 0 ≤ 1 / 2 - r by linarith only [hrhalf]) hnonneg]
  calc
    _ ≤ r * full.get ⟨k.val, h ▸ k.isLt⟩ := by
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
    _ ≤ r * (2 * L.get k) := mul_le_mul_of_nonneg_left ht hr
    _ = _ := by dsimp only [r]; ring

open Classical in
/-- Scale each positive group root at depth `s` by `exp(-s / ε)`, sort the resulting values,
and prepend one zero. When at least two minima exist and the merger covers all of them, its
full ungrounded pencil has the same number of slots as this list. On a common small-noise
window, the slotwise absolute error is at most `C * exp(-c / ε)` times the corresponding
entry in the list, for positive constants `C` and `c`. -/
theorem top_child_spectrum_relative_to_groups {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ → ∀ P : Merger U,
        2 ≤ (minima U).card → mergerLeaves P = Set.univ →
        let L := 0 :: ((taggedPositiveRoots A ∅ ε (κ ε) {P} (hR ε ∅)).map
          (fun p => Real.exp (-p.1 / ε) * p.2)).sort
        let full := fullChildSpectrum A P ε (κ ε)
        ∃ h : L.length = full.length, ∀ k : Fin L.length,
          |full.get ⟨k.val, h ▸ k.isLt⟩ - L.get k| ≤ C * Real.exp (-c / ε) * L.get k := by
  by_cases hn : 2 ≤ (minima U).card
  · obtain ⟨top, htop, hunique⟩ := ((topMerger_and_singleLeaf U).1 hn).1
    obtain ⟨C, c, δ, hC, hc, hδ, hδ₁, hquot⟩ := child_group_quotients A B κ hκ hR top hn htop
    refine ⟨C, c, δ, hC, hc, hδ, hδ₁, ?_⟩
    intro ε hε P _ hP
    have hEq : P = top := hunique P hP
    subst P
    obtain ⟨_, hlen, _, hslots⟩ := hquot ε hε
    exact ⟨hlen, fun k => (hslots k).2⟩
  · exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
      fun _ _ _ hcard _ => (hn hcard).elim⟩

end EyringKramer.Multiwell.Hierarchy

end
