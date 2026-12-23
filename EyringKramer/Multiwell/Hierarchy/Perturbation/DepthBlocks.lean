/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Perturbation.FirstSplitting
public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
public import Mathlib.Data.Matrix.Block
public import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrderedPencils
import TauCeti.Data.Fin.Tuple.Basic

/-! # Roots, zero slots, and ordered expansions of common-depth direct sums -/

set_option autoImplicit false

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

open Classical in
/-- Zero slot count of the full direct sum at a fixed depth, prior to removing local zeros. -/
def depthZeroCount (D : Pins U) (ps : Finset (Merger U)) (s : ℝ) : ℕ :=
  (depthGroups D ps s |>.filter fun g =>
    groundChildren D g.1.val g.2 = ∅).card

open Classical in
/-- Pooling at one depth agrees with filtering and projecting the tagged pool. -/
theorem bind_depthGroups_eq_filter_map {α : Type*} (D : Pins U) (ps : Finset (Merger U)) (s : ℝ)
    (r : ∀ (P : Merger U), Bottom D P → Multiset α) :
    (depthGroups D ps s).attach.val.bind (fun g => r g.val.1.val g.val.2) =
      (((ps.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
        (r P b).map fun x => (P.val.1 - b.val, x)).filter
          (fun x => x.1 = s)).map Prod.snd) := by
  erw [Finset.attach_val, Multiset.attach_bind_coe _
    (fun g : Σ P : ↥ps, Bottom D P.val => r g.1.val g.2)]
  simp only [depthGroups, Finset.filter_val, Finset.attach_val,
    Finset.sigma, Multiset.sigma, Multiset.bind_filter, Multiset.bind_assoc,
    Multiset.bind_map, Multiset.filter_bind, Multiset.map_bind]
  erw [Multiset.attach_bind_coe _ (fun P : Merger U =>
    (availableBottoms D P).val.attach.bind fun b =>
      (if P.val.1 - b.val = s then r P b else 0))]
  apply Multiset.bind_congr
  intro P _
  apply Multiset.bind_congr
  intro b _
  by_cases h : P.val.1 - b.val = s <;>
    simp [h, Multiset.filter_map, Multiset.map_map]

private theorem depth_positive_card (r : Multiset ℝ) (hn : ∀ x ∈ r, 0 ≤ x) :
    (r.filter (0 < ·)).card = r.card - r.count 0 := by
  have hf : r.filter (0 < ·) = r.filter (fun x => ¬x = 0) :=
    Multiset.filter_congr fun x hx =>
      ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hn x hx) (Ne.symm h)⟩
  rw [hf, ← Multiset.sub_filter_eq_filter_not, Multiset.card_sub (Multiset.filter_le _ _),
    Multiset.filter_eq', Multiset.card_replicate]

open Classical in
/-- The positive and zero counts exhaust each group. Prepend its pooled zeros in sorted order. -/
private theorem depth_pool_sort (D : Pins U) (ps : Finset (Merger U)) (s : ℝ)
    (r : ↥(depthGroups D ps s) → Multiset ℝ)
    (hz : ∀ g, (r g).count 0 = if groundChildren D g.val.1.val g.val.2 = ∅ then 1 else 0)
    (hp : ∀ g, ((r g).filter (0 < ·)).card = (r g).card - (r g).count 0) :
    let R := (depthGroups D ps s).attach.val.bind r
    R.sort = List.replicate (depthZeroCount D ps s) 0 ++ (R.filter (0 < ·)).sort := by
  intro R
  have hzero : R.count 0 = depthZeroCount D ps s := by
    simp only [R, Multiset.count_bind, hz]
    change (∑ g ∈ (depthGroups D ps s).attach,
      if groundChildren D g.val.1.val g.val.2 = ∅ then 1 else 0) = _
    rw [Finset.sum_attach _ (fun g : Σ P : ↥ps, Bottom D P.val =>
      if groundChildren D g.1.val g.2 = ∅ then 1 else 0), ← Finset.card_filter]
    rfl
  have hrest : R.filter (0 < ·) = R.filter (fun x => ¬x = 0) := by
    unfold R
    rw [Multiset.filter_bind, Multiset.filter_bind]
    apply Multiset.bind_congr
    intro g _
    refine Multiset.eq_of_le_of_card_le
      (Multiset.monotone_filter_right _ fun _ h => h.ne') ?_
    rw [hp, ← Multiset.sub_filter_eq_filter_not, Multiset.card_sub (Multiset.filter_le _ _),
      Multiset.filter_eq', Multiset.card_replicate]
  have hn : ∀ x ∈ R, 0 ≤ x := by
    intro x hx
    by_contra! hneg
    have hmem : x ∈ R.filter (fun y => ¬y = 0) :=
      Multiset.mem_filter.mpr ⟨hx, hneg.ne⟩
    rw [← hrest] at hmem
    exact (not_lt_of_ge hneg.le) (Multiset.mem_filter.mp hmem).2
  rw [sort_eq_replicate_zero_append_of_nonneg R hn, hzero]

open Classical in
/-- The full common-depth pencil retains its local zeros before the positive pool. -/
theorem full_depth_block_pencil_roots {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) :
    let C := fun (ε : Spectral.Noise) (P : Merger U) =>
      normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
      ∀ (D : Pins U) (ps : Finset (Merger U)) (s : ℝ) (ε : Spectral.Noise),
    let S := fun (ε : Spectral.Noise) (g : ↥(depthGroups D ps s)) =>
      reducedStiffness D g.val.1.val g.val.2 (C ε g.val.1.val)
        (hR ε D g.val.1.val g.val.2)
    let m := fun (ε : Spectral.Noise) (i : DepthCoordinate D ps s) =>
      normalizedChildMass A i.1.val.1.val i.1.val.2 i.2.val ε
    let R := fun ε => (Spectral.pencilPolynomial (blockDiagonal' (S ε)) (m ε)).roots
    R ε = (depthGroups D ps s).attach.val.bind
        (fun g => exactReducedRoots A D ε (κ ε) g.val.1.val g.val.2 (hR ε D)) ∧
      (R ε).sort = List.replicate (depthZeroCount D ps s) 0 ++
        positiveDepthBlock A D ε (κ ε) ps (hR ε D) s := by
  intro C hR D ps s ε S m R
  dsimp only [C, normalizedMergerStiffness] at hR
  have hc (g : ↥(depthGroups D ps s)) :=
    exact_reduced_root_count A B κ hκ hR ε D g.val.1.val g.val.2
  have hroots : R ε = (depthGroups D ps s).attach.val.bind
      (fun g => exactReducedRoots A D ε (κ ε) g.val.1.val g.val.2 (hR ε D)) := by
    have hd := direct_sum_pencil_roots
      (fun g : ↥(depthGroups D ps s) => ActiveChild D g.val.1.val g.val.2)
      (S ε) (fun g i => normalizedChildMass A g.val.1.val g.val.2 i.val ε)
      (fun g => Matrix.isHermitian_iff_isSymm.mp (hc g).2.1.isHermitian)
      (fun g i => ((positive_exact_group_masses A g.val.1.val).2 D g.val.2 i ε).2)
    simpa only [Finset.univ_eq_attach, exactReducedRoots, S, C, R, m,
      normalizedMergerStiffness] using hd.2.2
  refine ⟨hroots, ?_⟩
  have hpositive : ((R ε).filter (0 < ·)).sort =
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s := by
    erw [hroots, positiveDepthBlock_eq_sort, taggedPositiveRoots_eq_bind]
    simpa only [Multiset.filter_bind, positiveReducedRoots_eq_filter] using
      congrArg (fun t : Multiset ℝ => t.sort)
        (bind_depthGroups_eq_filter_map D ps s
          (fun P b => positiveReducedRoots A D ε (κ ε) P b (hR ε D)))
  rw [← hpositive, hroots]
  exact depth_pool_sort D ps s _ (fun g => (hc g).2.2.2.2.1)
    (fun g => depth_positive_card _ (hc g).2.2.2.1)

open Classical in
/-- The full depth spectrum has exactly its known zero prefix and a positive remainder. -/
theorem full_depth_persistent_zero_slots {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) :
    let C := fun (ε : Spectral.Noise) (P : Merger U) =>
      normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
      ∀ (D : Pins U) (ps : Finset (Merger U)) (s : ℝ) (ε : Spectral.Noise),
    let S := fun (ε : Spectral.Noise) (g : ↥(depthGroups D ps s)) =>
      reducedStiffness D g.val.1.val g.val.2 (C ε g.val.1.val)
        (hR ε D g.val.1.val g.val.2)
    let m := fun (ε : Spectral.Noise) (i : DepthCoordinate D ps s) =>
      normalizedChildMass A i.1.val.1.val i.1.val.2 i.2.val ε
    let R := fun ε => (Spectral.pencilPolynomial (blockDiagonal' (S ε)) (m ε)).roots
    (R ε).count 0 = depthZeroCount D ps s ∧
      ((R ε).sort.take (depthZeroCount D ps s)) =
        List.replicate (depthZeroCount D ps s) 0 ∧
      ((R ε).sort.drop (depthZeroCount D ps s)) =
        positiveDepthBlock A D ε (κ ε) ps (hR ε D) s ∧
      (∀ ν ∈ ((R ε).sort.drop (depthZeroCount D ps s)), 0 < ν) := by
  intro C hR D ps s ε S m R
  obtain ⟨_, hsort⟩ := full_depth_block_pencil_roots A B κ hκ hR D ps s ε
  have hpos : ∀ ν ∈ positiveDepthBlock A D ε (κ ε) ps (hR ε D) s, 0 < ν := by
    intro ν hν
    erw [positiveDepthBlock_eq_sort] at hν
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort (· ≤ ·)).mp hν)
    exact snd_pos_of_mem_taggedPositiveRoots A D ε (κ ε) ps (hR ε D) (Multiset.mem_filter.mp hx).1
  have hzero : (R ε).count 0 = depthZeroCount D ps s := by
    have hnot : 0 ∉ positiveDepthBlock A D ε (κ ε) ps (hR ε D) s :=
      fun h => (lt_irrefl (0 : ℝ)) (hpos 0 h)
    calc
      _ = (R ε).sort.count 0 := by rw [← Multiset.coe_count, Multiset.sort_eq]
      _ = depthZeroCount D ps s := by
        rw [hsort, List.count_append, List.count_replicate_self,
          List.count_eq_zero_of_not_mem hnot, Nat.add_zero]
  have htake : (R ε).sort.take (depthZeroCount D ps s) =
      List.replicate (depthZeroCount D ps s) 0 := by
    rw [hsort]
    exact List.take_left' (List.length_replicate ..)
  have hdrop : (R ε).sort.drop (depthZeroCount D ps s) =
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s := by
    rw [hsort]
    exact List.drop_left' (List.length_replicate ..)
  exact ⟨hzero, htake, hdrop, fun ν hν => hpos ν (hdrop ▸ hν)⟩

open scoped Matrix.Norms.L2Operator

open Classical in
-- The basis and window hypotheses give the setting for the multiplicity and expansion results.
set_option linter.unusedVariables false in
/-- The exact roots and splitting triples have the same multiplicities at every depth. -/
theorem exact_depth_multiplicities {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (V : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
      (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
      Matrix (ActiveChild D P b) (Fin ((leadingReducedRoots D P b β Q
        (hR₀ D P b)).count μ.val)) ℝ)
      (hV : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
        (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
        IsPencilEigenbasis (reducedStiffness D P b (mergerStiffnessCoeff P β 0)
          (hR₀ D P b)) (fun v => childMassCoeff P v.val Q 0) μ.val (V D P b μ))
      (ps : Finset (Merger U)) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
      (D : Pins U) (ε : Spectral.Noise), ε.val ≤ ε₀ →
      (taggedPositiveRoots A D ε (κ ε) ps (hR ε D)).map Prod.fst =
        (depthSplittingTriples D ps β Q (hR₀ D) (V D)).map Prod.fst ∧
      ∀ (P : Merger U) (b : Bottom D P),
        let lead : Multiset ℝ := leadingReducedRoots D P b β Q (hR₀ D P b)
        let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
        let count := Fintype.card (ActiveChild D P b) -
          (if groundChildren D P b = ∅ then 1 else 0)
        (positiveReducedRoots A D ε (κ ε) P b (hR ε D)).card = count ∧
          (lead.toFinset.attach.val.bind fun μ => (Spectral.pencilPolynomial
            (firstSplitting T₀ (mergerStiffnessCoeff P β 1)
              (fun v => childMassCoeff P v.val Q 1) μ.val (V D P b μ))
            (fun _ => 1)).roots).card = count := by
  intro β C hR hR₀ V _hV ps ε₀ _hε₀ _hε₁ D ε _hε
  dsimp only [C, normalizedMergerStiffness] at hR
  obtain ⟨_, _, _, hgroups⟩ := leading_positive_group_pencils A B κ hκ Q F hF p hp hR hR₀
  let splitRoots (P : Merger U) (b : Bottom D P)
      (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset) : Multiset ℝ :=
    let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    (Spectral.pencilPolynomial (firstSplitting T₀ (mergerStiffnessCoeff P β 1)
      (fun v => childMassCoeff P v.val Q 1) μ.val (V D P b μ)) (fun _ => 1)).roots
  have hcounts (P : Merger U) (b : Bottom D P) :
      let lead := leadingReducedRoots D P b β Q (hR₀ D P b)
      let count := Fintype.card (ActiveChild D P b) -
        (if groundChildren D P b = ∅ then 1 else 0)
      (positiveReducedRoots A D ε (κ ε) P b (hR ε D)).card = count ∧
        (lead.toFinset.attach.val.bind (splitRoots P b)).card = count := by
    intro lead count
    constructor
    · obtain ⟨_, _, hc, hn, hz, _⟩ := exact_reduced_root_count A B κ hκ hR ε D P b
      rw [positiveReducedRoots_eq_filter, depth_positive_card _ hn, hc, hz]
    · obtain ⟨_, _, hlist, _, _⟩ := hgroups D P b
      have hlead : lead.card = count := by
        simpa only [List.length_ofFn, Multiset.length_sort] using (congrArg List.length hlist).symm
      have hC₁ : (mergerStiffnessCoeff P β 1).IsSymm :=
        (merger_stiffness_form P (MergerEndpoints.canonical P)
          (fun z => leadingEdgeWeight z.val * β z.val 1)).1
      have hsplit (μ : ↥lead.toFinset) : (splitRoots P b μ).card = lead.count μ.val := by
        let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
        let m₁ (v : ActiveChild D P b) := childMassCoeff P v.val Q 1
        let S₁ := firstSplitting T₀ (mergerStiffnessCoeff P β 1) m₁ μ.val (V D P b μ)
        have hS₁ : S₁.IsSymm := by
          simp only [S₁, firstSplitting, IsSymm, transpose_sub, transpose_smul,
            transpose_mul, transpose_transpose, hC₁.eq, diagonal_transpose, Matrix.mul_assoc]
        have hs := (symmetric_pencil_roots S₁ (fun _ => 1) hS₁ (fun _ => one_pos)).2.1
        exact hs.trans (Fintype.card_fin _)
      rw [← hlead, Multiset.card_bind]
      calc
        _ = ∑ μ ∈ lead.toFinset.attach, lead.count μ.val :=
          Finset.sum_congr rfl fun μ _ => hsplit μ
        _ = lead.card := by
          rw [Finset.sum_attach _ (fun x => lead.count x), Multiset.toFinset_sum_count_eq]
  refine ⟨?_, hcounts⟩
  simp only [taggedPositiveRoots_eq_bind, depthSplittingTriples, Multiset.map_bind,
    Multiset.map_map, Function.comp_apply]
  apply Multiset.bind_congr
  intro P _
  apply Multiset.bind_congr
  intro b _
  change ((positiveReducedRoots A D ε (κ ε) P b (hR ε D)).map
    (fun _ => P.val.1 - b.val)) = _
  rw [← Multiset.map_bind, Multiset.map_const', Multiset.map_const']
  exact congrArg (fun n => Multiset.replicate n (P.val.1 - b.val))
    ((hcounts P b).1.trans (hcounts P b).2.symm)

open Filter Asymptotics
open scoped Topology

/-- Assemble the fixed common-depth coordinates before ordering their roots. -/
private theorem depth_order_block_expansion {G : Type} [Fintype G] [DecidableEq G]
    {I : G → Type} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (f : Spectral.Noise → ∀ g, Matrix (I g) (I g) ℝ)
    (a : ℕ → ∀ g, Matrix (I g) (I g) ℝ) (N : ℕ)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (h : ∀ (t : Spectral.Noise), t.val ≤ δ → ∀ g,
      ‖f t g - ∑ j ∈ Finset.range (N + 1), t.val ^ j • a j g‖ ≤ K * t.val ^ (N + 1)) :
    HasNoiseExpansion (fun t => blockDiagonal' (f t))
      (fun j => blockDiagonal' (a j)) N := by
  let L₀ : (∀ g, Matrix (I g) (I g) ℝ) →ₗ[ℝ]
      Matrix (Σ g, I g) (Σ g, I g) ℝ :=
    { toFun := blockDiagonal'
      map_add' := blockDiagonal'_add
      map_smul' := blockDiagonal'_smul }
  let L := L₀.toContinuousLinearMap
  let e (t : Spectral.Noise) := f t - ∑ j ∈ Finset.range (N + 1), t.val ^ j • a j
  have he : e =O[atBot] (fun t => t.val ^ (N + 1)) := by
    apply IsBigO.of_bound K
    filter_upwards [eventually_le_atBot (⟨δ, hδ, hδ₁⟩ : Spectral.Noise)] with t ht
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (norm_nonneg _))).mpr
    intro g
    simpa only [e, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      Real.norm_of_nonneg (pow_nonneg t.property.1.le _)] using h t ht g
  obtain ⟨C, hC, hb⟩ := ((L.isBigO_comp e atBot).trans he).exists_pos
  obtain ⟨ρ, hρ⟩ := eventually_atBot.mp hb.bound
  refine hasNoiseExpansion_of_window hC ρ.property.1 ρ.property.2 fun t hxρ => ?_
  simpa only [e, map_sub, map_sum, map_smul,
    Real.norm_of_nonneg (pow_nonneg t.property.1.le _)] using! hρ t hxρ

/-- The ordered theorem is applied to the full direct sum, with a single jet at every order. -/
private theorem depth_order_full_pencils {G : Type} [Fintype G] [DecidableEq G]
    {I : G → Type} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (S : Spectral.Noise → ∀ g, Matrix (I g) (I g) ℝ)
    (m : Spectral.Noise → ∀ g, I g → ℝ)
    (a : ℕ → ∀ g, Matrix (I g) (I g) ℝ) (b : ℕ → ∀ g, I g → ℝ)
    (hS : ∀ t g, (S t g).IsSymm) (hm : ∀ t g i, 0 < m t g i)
    (hb : ∀ g i, 0 < b 0 g i)
    (he : ∀ N, HasNoiseExpansion (fun t => blockDiagonal' (S t))
        (fun j => blockDiagonal' (a j)) N ∧
      HasNoiseExpansion (fun t => diagonal (fun i : Σ g, I g => m t i.1 i.2))
        (fun j => diagonal (fun i : Σ g, I g => b j i.1 i.2)) N) :
    let A := fun t => blockDiagonal' (S t)
    let M := fun t (i : Σ g, I g) => m t i.1 i.2
    let a' := fun j => blockDiagonal' (a j)
    let b' := fun j (i : Σ g, I g) => b j i.1 i.2
    let lead := (Spectral.pencilPolynomial (a' 0) (b' 0)).roots
    ∃ (r : Spectral.Noise → Fin (Fintype.card (Σ g, I g)) → ℝ)
      (v : Fin (Fintype.card (Σ g, I g)) → ℕ → ℝ),
      (∀ t, List.ofFn (r t) = (Spectral.pencilPolynomial (A t) (M t)).roots.sort) ∧
      List.ofFn (fun k => v k 0) = lead.sort ∧
      (∀ k N, HasNoiseExpansion (fun t => r t k) (v k) N) ∧
      ∀ (μ : ℝ), μ ∈ lead → ∀ (J : Type) [Fintype J] [DecidableEq J]
        (V : Matrix (Σ g, I g) J ℝ), IsPencilEigenbasis (a' 0) (b' 0) μ V →
        (((List.ofFn (fun k => (v k 0, v k 1))).filter fun x => x.1 = μ).map Prod.snd) =
          (Spectral.pencilPolynomial (Vᵀ * (a' 1 - μ • diagonal (b' 1)) * V)
            (fun _ => 1)).roots.sort := by
  intro A M a' b' lead
  have hA (t : Spectral.Noise) : (A t).IsSymm := by
    change (blockDiagonal' (S t))ᵀ = blockDiagonal' (S t)
    rw [blockDiagonal'_transpose]
    exact congrArg blockDiagonal' (funext fun g => (hS t g).eq)
  obtain ⟨r, v, hr, hv, _, hfirst, hcons⟩ :=
    ordered_symmetric_pencils A M a' b' hA (fun t i => hm t i.1 i.2)
      (fun i => hb i.1 i.2) 1 (he 1).1 (he 1).2
  obtain ⟨w, hw, hwe⟩ := hcons he
  refine ⟨r, w, hr, ?_, hwe, ?_⟩
  · simpa only [hw _ 0 (by decide)] using hv
  · intro μ hμ J _ _ V hV
    have hp := hfirst (by decide) μ hμ J V hV
    simpa only [List.ofFn_eq_map, List.filter_map, List.map_map, Function.comp_def,
      hw _ 0 (by decide), hw _ 1 (by decide)] using hp

open Classical in
/-- The full compression identifies each tie fiber; sorting those fibers fixes the lex slots. -/
private theorem depth_order_pairs_eq_sort (l : List (ℝ × ℝ)) (T : Multiset (ℝ × ℝ))
    (hzero : (l.map Prod.fst).Pairwise (· ≤ ·))
    (hf : ∀ μ : ℝ, ((l.filter fun x => x.1 = μ).map Prod.snd : Multiset ℝ) =
      (T.filter fun x => x.1 = μ).map Prod.snd)
    (hs : ∀ μ : ℝ, ((l.filter fun x => x.1 = μ).map Prod.snd).Pairwise (· ≤ ·)) :
    l.map toLex = (T.map toLex).sort := by
  have hcount (t : Multiset (ℝ × ℝ)) (μ τ : ℝ) :
      ((t.filter fun x => x.1 = μ).map Prod.snd).count τ = t.count (μ, τ) := by
    rw [Multiset.count_map, Multiset.count_eq_card_filter_eq, Multiset.filter_filter]
    congr 1
    apply Multiset.filter_congr
    intro x _
    simp only [Prod.ext_iff, and_comm, eq_comm]
  have heq : (l : Multiset (ℝ × ℝ)) = T := by
    apply Multiset.ext.mpr
    intro ⟨μ, τ⟩
    rw [← hcount _ μ τ, ← hcount _ μ τ, ← hf μ]
    rfl
  have hlex : (l.map toLex).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, List.pairwise_iff_get]
    intro i j hij
    have hle := List.pairwise_iff_get.mp (List.pairwise_map.mp hzero) i j hij
    apply Prod.lex_iff.mpr
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hp := List.pairwise_filter.mp (List.pairwise_map.mp (hs (l.get i).1))
      exact List.pairwise_iff_get.mp hp i j hij (by simp only [decide_true])
        (by simp only [heq, decide_true])
  rw [← heq, Multiset.map_coe, Multiset.coe_sort, List.mergeSort_eq_self _ hlex]

open Classical in
private theorem depth_order_split_fiber (lead : Multiset ℝ)
    (r : ↥lead.toFinset → Multiset ℝ) (μ : ℝ) :
    (((lead.toFinset.attach.val.bind fun ξ => (r ξ).map fun τ => (ξ.val, τ)).filter
        (fun x => x.1 = μ)).map Prod.snd) =
      if h : μ ∈ lead then r ⟨μ, Multiset.mem_toFinset.mpr h⟩ else 0 := by
  simp only [Multiset.filter_bind, Multiset.map_bind, Multiset.filter_map,
    Multiset.map_map, Function.comp_apply]
  have he (ξ : ↥lead.toFinset) :
      ((r ξ).filter fun _ => ξ.val = μ).map (fun x => x) =
        if ξ.val = μ then r ξ else 0 := by
    by_cases h : ξ.val = μ <;> simp only [h, Multiset.filter_true, Multiset.filter_false,
      Multiset.map_id', ite_true, ite_false, Multiset.map_zero]
  simp_rw [he]
  change (∑ ξ ∈ lead.toFinset.attach, if ξ.val = μ then r ξ else 0) = _
  split_ifs with h
  · let ξ : ↥lead.toFinset := ⟨μ, Multiset.mem_toFinset.mpr h⟩
    rw [Finset.sum_eq_single ξ]
    · exact ite_eq_left rfl
    · intro ν _ hν
      exact ite_eq_right (fun heq => hν (Subtype.ext heq))
    · intro hn
      exact (hn (Finset.mem_attach _ ξ)).elim
  · apply Finset.sum_eq_zero
    intro ξ _
    exact ite_eq_right (fun heq : ξ.val = μ =>
      h (heq ▸ Multiset.mem_toFinset.mp ξ.property))

open Classical in
/-- The full common-depth pencil has ordered expansions to every order, with first
coefficients from the compression to the leading eigenspaces. -/
private theorem depth_order_full_data {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (ps : Finset (Merger U)) (D : Pins U) (s : ℝ),
    let S := fun ε (g : ↥(depthGroups D ps s)) =>
      reducedStiffness D g.val.1.val g.val.2 (C ε g.val.1.val)
        (hR ε D g.val.1.val g.val.2)
    let m := fun ε (i : DepthCoordinate D ps s) =>
      normalizedChildMass A i.1.val.1.val i.1.val.2 i.2.val ε
    let S₀ := fun g : ↥(depthGroups D ps s) => reducedStiffness D g.val.1.val g.val.2
      (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2)
    let mCoeff := fun j (i : DepthCoordinate D ps s) => childMassCoeff i.1.val.1.val i.2.val Q j
    let T₀ := fun g : ↥(depthGroups D ps s) => harmonicExtension D g.val.1.val g.val.2
      (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2)
    let S₁ := blockDiagonal' fun g : ↥(depthGroups D ps s) =>
      (T₀ g)ᵀ * mergerStiffnessCoeff g.val.1.val β 1 * T₀ g
    let lead := (Spectral.pencilPolynomial (blockDiagonal' S₀) (mCoeff 0)).roots
    ∃ (r : Spectral.Noise → Fin (Fintype.card (DepthCoordinate D ps s)) → ℝ)
      (v : Fin (Fintype.card (DepthCoordinate D ps s)) → ℕ → ℝ),
      (∀ ε, List.ofFn (r ε) =
        (Spectral.pencilPolynomial (blockDiagonal' (S ε)) (m ε)).roots.sort) ∧
      List.ofFn (fun k => v k 0) = lead.sort ∧
      (∀ k N, HasNoiseExpansion (fun ε => r ε k) (v k) N) ∧
      ∀ (μ : ℝ), μ ∈ lead → ∀ (J : Type) [Fintype J] [DecidableEq J]
        (W : Matrix (DepthCoordinate D ps s) J ℝ),
        IsPencilEigenbasis (blockDiagonal' S₀) (mCoeff 0) μ W →
        (((List.ofFn (fun k => (v k 0, v k 1))).filter fun x => x.1 = μ).map Prod.snd) =
          (Spectral.pencilPolynomial (Wᵀ * (S₁ - μ • diagonal (mCoeff 1)) * W)
            (fun _ => 1)).roots.sort := by
  intro β C hR hR₀ ps D s S m S₀ mCoeff T₀ S₁ lead
  obtain ⟨a, _, hdata, hrem⟩ := reduced_pencil_expansions A B κ hκ Q F hF p hp hR hR₀
  let G := ↥(depthGroups D ps s)
  let I (g : G) := ActiveChild D g.val.1.val g.val.2
  let ac (j : ℕ) (g : G) := a D g.val.1.val g.val.2 j
  let bc (j : ℕ) (g : G) (i : I g) := childMassCoeff g.val.1.val i.val Q j
  have he (N : ℕ) :
      HasNoiseExpansion (fun t => blockDiagonal' (S t)) (fun j => blockDiagonal' (ac j)) N ∧
      HasNoiseExpansion (fun t => diagonal (m t)) (fun j => diagonal (mCoeff j)) N := by
    obtain ⟨K, δ, hK, hδ, hδ₁, hb⟩ := hrem N
    refine ⟨depth_order_block_expansion S ac N hK hδ hδ₁
      (fun t ht g => (hb D g.val.1.val g.val.2 t ht).1), ?_⟩
    simpa only [blockDiagonal'_diagonal] using!
      depth_order_block_expansion (fun t (g : G) => diagonal (fun i : I g => m t ⟨g, i⟩))
        (fun j g => diagonal (bc j g)) N hK hδ hδ₁
        (fun t ht g => (hb D g.val.1.val g.val.2 t ht).2.2)
  have hac₀ : ac 0 = S₀ := funext fun g => (hdata D g.val.1.val g.val.2).1
  have hac₁ : ac 1 = fun g => (T₀ g)ᵀ * mergerStiffnessCoeff g.val.1.val β 1 * T₀ g := by
    -- Subtract the two first-order formulas at the common leading matrix.
    -- After division by the noise the norm of the slope difference tends to zero.
    funext g
    obtain ⟨K, δ, _, hδ, hδ₁, hb⟩ := hrem 1
    obtain ⟨hzero, _, _, _, _, _, H, hH, L, ρ, _, hρ, _, hfirst⟩ :=
      reduced_stiffness_first_coefficients A B κ hκ Q F hF p hp hR hR₀ D g.val.1.val g.val.2
    let B₁ := (T₀ g)ᵀ * mergerStiffnessCoeff g.val.1.val β 1 * T₀ g
    have hlim : Tendsto (fun x : ℝ => (K + L) * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto (0 : ℝ)) (s := Set.Ioi 0)).const_mul (K + L)
    refine eq_of_norm_sub_le_zero (ge_of_tendsto hlim ?_)
    filter_upwards [Ioc_mem_nhdsGT (lt_min hδ hρ)] with x hx
    obtain ⟨hx, hxδ, hxρ⟩ := And.imp_right le_min_iff.mp hx
    let t : Spectral.Noise := ⟨x, hx, hxδ.trans hδ₁⟩
    have h₁ : ‖S t g - (ac 0 g + x • ac 1 g)‖ ≤ K * x ^ 2 := by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        one_smul, pow_one] using! (hb D g.val.1.val g.val.2 t hxδ).1
    have h₂ : ‖S t g - (ac 0 g + x • B₁)‖ ≤ L * x ^ 2 := by
      rw [hac₀, show S₀ g = _ from hzero]
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        one_smul, pow_one, ite_eq_left rfl, ite_eq_right one_ne_zero, show H x = _ from hH t] using!
        hfirst x hx hxρ
    have h := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
    rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hx.le] at h
    apply (mul_le_mul_iff_right₀ hx).mp
    exact h.trans_eq (by ring)
  obtain ⟨r, v, hr, hv, he, hfirst⟩ := depth_order_full_pencils S
    (fun t g i => m t ⟨g, i⟩) ac bc
      (fun t g => ((hdata D g.val.1.val g.val.2).2.2.2.2 t).1)
      (fun t g => ((hdata D g.val.1.val g.val.2).2.2.2.2 t).2)
      (fun g => (hdata D g.val.1.val g.val.2).2.2.2.1) he
  change List.ofFn (fun k => v k 0) =
    (Spectral.pencilPolynomial (blockDiagonal' (ac 0)) (mCoeff 0)).roots.sort at hv
  rw [hac₀] at hv
  refine ⟨r, v, hr, hv, he, ?_⟩
  intro μ hμ J _ _ W hW
  have hμ' : μ ∈ (Spectral.pencilPolynomial (blockDiagonal' (ac 0)) (mCoeff 0)).roots := by
    rw [hac₀]
    exact hμ
  have hW' : IsPencilEigenbasis (blockDiagonal' (ac 0)) (mCoeff 0) μ W := by
    rw [hac₀]
    exact hW
  have hf := hfirst μ hμ' J W hW'
  change _ = (Spectral.pencilPolynomial
    (Wᵀ * (blockDiagonal' (ac 1) - μ • diagonal (mCoeff 1)) * W) (fun _ => 1)).roots.sort
      at hf
  rw [hac₁] at hf
  exact hf

open Classical in
/-- Remove exactly the persistent zeros and match the common-depth first splitting. -/
private theorem depth_order_local {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (V : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
      (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
      Matrix (ActiveChild D P b) (Fin ((leadingReducedRoots D P b β Q
        (hR₀ D P b)).count μ.val)) ℝ)
      (hV : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
        (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
        IsPencilEigenbasis (reducedStiffness D P b (mergerStiffnessCoeff P β 0)
          (hR₀ D P b)) (fun v => childMassCoeff P v.val Q 0) μ.val (V D P b μ))
      (ps : Finset (Merger U)) (D : Pins U) (s : ℝ),
    let n := Fintype.card (DepthCoordinate D ps s) - depthZeroCount D ps s
    let ordered := (((depthSplittingTriples D ps β Q (hR₀ D) (V D)).filter
      fun x => x.1 = s).map fun x => toLex x.2).sort
    ∃ (r : Spectral.Noise → Fin n → ℝ) (v : Fin n → ℕ → ℝ),
      (∀ ε, List.ofFn (r ε) = positiveDepthBlock A D ε (κ ε) ps (hR ε D) s) ∧
      (∀ i, 0 < v i 0) ∧ List.ofFn (fun i => toLex (v i 0, v i 1)) = ordered ∧
      ∀ i N, HasNoiseExpansion (fun ε => r ε i) (v i) N := by
  intro β C hR hR₀ V hV ps D s n ordered
  let G := ↥(depthGroups D ps s)
  let S₀ (g : G) := reducedStiffness D g.val.1.val g.val.2
    (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2)
  let m₀ (g : G) (v : ActiveChild D g.val.1.val g.val.2) :=
    childMassCoeff g.val.1.val v.val Q 0
  let lead (g : G) := leadingReducedRoots D g.val.1.val g.val.2 β Q
    (hR₀ D g.val.1.val g.val.2)
  let R₀ := (Spectral.pencilPolynomial (blockDiagonal' S₀) (fun i => m₀ i.1 i.2)).roots
  have hβ (P : Merger U) (z : MergerEdge P) : 0 < leadingEdgeWeight z.val * β z.val 0 :=
    ((merger_leading_edge_weights_pos P z).2 F hF p hp).2
  have hc (g : G) := leading_reduced_pencil_kernel Q β hβ hR₀ D g.val.1.val g.val.2
  have hroots₀ : R₀ = (depthGroups D ps s).attach.val.bind fun g =>
      (Spectral.pencilPolynomial (S₀ g) (m₀ g)).roots := by
    simpa only [G, Finset.univ_eq_attach] using
      (direct_sum_pencil_roots (fun g : G => ActiveChild D g.val.1.val g.val.2) S₀ m₀
        (fun g => isHermitian_iff_isSymm.mp (hc g).1.isHermitian)
        (fun g => (hc g).2.2.2.1)).2.2
  obtain ⟨_, _, _, hgroups⟩ := leading_positive_group_pencils A B κ hκ Q F hF p hp hR hR₀
  obtain ⟨r, v, hr, hv, he, hfirst⟩ :=
    depth_order_full_data A B κ hκ Q F hF p hp hR hR₀ ps D s
  change List.ofFn (fun k => v k 0) = R₀.sort at hv
  let z := depthZeroCount D ps s
  let idx (i : Fin n) : Fin (Fintype.card (DepthCoordinate D ps s)) :=
    ⟨z + i.val, by have hi := i.isLt; change i.val < _ - z at hi; omega⟩
  have hprefix₀ : R₀.sort = List.replicate z 0 ++ (R₀.filter (0 < ·)).sort := by
    rw [hroots₀]
    apply depth_pool_sort
    · intro g
      simpa only [ne_eq, ite_not] using (hc g).2.2.2.2
    · intro g
      obtain ⟨_, _, hlist, _, _⟩ := hgroups D g.val.1.val g.val.2
      have hcard := (symmetric_pencil_roots (S₀ g) (m₀ g)
        (isHermitian_iff_isSymm.mp (hc g).1.isHermitian) (hc g).2.2.2.1).2.1
      rw [hcard, (hc g).2.2.2.2]
      simpa only [List.length_ofFn, Multiset.length_sort, ne_eq, ite_not] using!
        (congrArg List.length hlist).symm
  have htail₀ : List.ofFn (fun i : Fin n => v (idx i) 0) = (R₀.filter (0 < ·)).sort := by
    rw [Fin.ofFn_drop_eq_drop_ofFn z (fun k => v k 0), hv, hprefix₀]
    exact List.drop_left' (List.length_replicate ..)
  have hpos (i : Fin n) : 0 < v (idx i) 0 := by
    have hi := htail₀ ▸ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hi)).2
  have hrtail (ε : Spectral.Noise) : List.ofFn (fun i : Fin n => r ε (idx i)) =
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s := by
    rw [Fin.ofFn_drop_eq_drop_ofFn z (r ε), hr]
    exact (full_depth_persistent_zero_slots A B κ hκ hR D ps s ε).2.2.1
  refine ⟨fun ε i => r ε (idx i), fun i => v (idx i), hrtail, hpos, ?_,
    fun i N => he (idx i) N⟩
  let pool (P : Merger U) (b : Bottom D P) : Multiset (ℝ × ℝ) :=
    (leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset.attach.val.bind fun ξ =>
      (Spectral.pencilPolynomial
        (firstSplitting (harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b))
          (mergerStiffnessCoeff P β 1) (fun v => childMassCoeff P v.val Q 1) ξ.val
          (V D P b ξ)) (fun _ => 1)).roots.map fun τ => (ξ.val, τ)
  let T := (depthGroups D ps s).attach.val.bind fun g => pool g.val.1.val g.val.2
  let l := List.ofFn (fun i : Fin n => (v (idx i) 0, v (idx i) 1))
  let L := List.ofFn (fun i => (v i 0, v i 1))
  have hpool : T = ((depthSplittingTriples D ps β Q (hR₀ D) (V D)).filter
      fun x => x.1 = s).map Prod.snd := by
    dsimp only [T]
    rw [bind_depthGroups_eq_filter_map D ps s pool]
    simp only [pool, depthSplittingTriples, Multiset.map_bind, Multiset.map_map,
      Function.comp_def]
  have hTlead (x : ℝ × ℝ) (hx : x ∈ T) : 0 < x.1 ∧ x.1 ∈ R₀ := by
    obtain ⟨g, hg, hx⟩ := Multiset.mem_bind.mp hx
    obtain ⟨ξ, _, hx⟩ := Multiset.mem_bind.mp hx
    obtain ⟨τ, _, rfl⟩ := Multiset.mem_map.mp hx
    have hξ := Multiset.mem_toFinset.mp ξ.property
    refine ⟨(Multiset.mem_filter.mp hξ).2, ?_⟩
    rw [hroots₀]
    exact Multiset.mem_bind.mpr ⟨g, hg, (Multiset.mem_filter.mp hξ).1⟩
  have hllead (x : ℝ × ℝ) (hx : x ∈ l) : 0 < x.1 ∧ x.1 ∈ R₀ := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hi := htail₀ ▸ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact ⟨hpos i, (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hi)).1⟩
  have hfib (μ : ℝ) :
      ((l.filter fun x => x.1 = μ).map Prod.snd : Multiset ℝ) =
        (T.filter fun x => x.1 = μ).map Prod.snd ∧
      ((l.filter fun x => x.1 = μ).map Prod.snd).Pairwise (· ≤ ·) := by
    by_cases hμ : 0 < μ ∧ μ ∈ R₀
    · obtain ⟨W₀, hW₀, hcompression⟩ :=
        common_depth_first_compression Q β hβ hR₀ D ps s μ hμ.1
      let W (g : G) : Matrix (ActiveChild D g.val.1.val g.val.2)
          (Fin ((lead g).count μ)) ℝ :=
        if h : μ ∈ lead g then
          V D g.val.1.val g.val.2 ⟨μ, Multiset.mem_toFinset.mpr h⟩ else W₀ g
      have hW (g : G) : IsPencilEigenbasis (S₀ g) (m₀ g) μ (W g) := by
        dsimp only [W]
        split_ifs with h
        · exact hV D g.val.1.val g.val.2 ⟨μ, Multiset.mem_toFinset.mpr h⟩
        · exact hW₀ g
      obtain ⟨hbase, _, _, hsplit⟩ := hcompression W hW
      have hm₁ : blockDiagonal' (fun g : G => activeMassCoeff D g.val.1.val g.val.2 Q 1) =
          diagonal (fun i : DepthCoordinate D ps s => childMassCoeff i.1.val.1.val i.2.val Q 1) :=
        blockDiagonal'_diagonal _
      rw [hm₁] at hsplit
      have htfiber : (T.filter fun x => x.1 = μ).map Prod.snd =
          (Spectral.pencilPolynomial
            ((blockDiagonal' W)ᵀ *
              (blockDiagonal' (fun g : G =>
                (harmonicExtension D g.val.1.val g.val.2
                  (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2))ᵀ *
                mergerStiffnessCoeff g.val.1.val β 1 *
                  harmonicExtension D g.val.1.val g.val.2
                    (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2)) -
                μ • diagonal (fun i : DepthCoordinate D ps s =>
                  childMassCoeff i.1.val.1.val i.2.val Q 1)) * blockDiagonal' W)
            (fun _ => 1)).roots := by
        rw [hsplit]
        dsimp only [T]
        rw [Multiset.filter_bind, Multiset.map_bind]
        dsimp only [pool]
        simp_rw [depth_order_split_fiber]
        apply Multiset.bind_congr
        intro g _
        by_cases h : μ ∈ lead g
        · dsimp only [lead] at h
          simp only [W, lead, h, dite_true]
        · have hz : (lead g).count μ = 0 := Multiset.count_eq_zero_of_notMem h
          have : IsEmpty (Fin ((lead g).count μ)) := by rw [hz]; infer_instance
          dsimp only [lead] at h
          simp only [h, dite_false]
          simp only [Spectral.pencilPolynomial, det_isEmpty, Polynomial.roots_one]
          rfl
      have hremoved : (L.take z).filter (fun x => x.1 = μ) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx heq
        have hx₀ := List.mem_map_of_mem (f := Prod.fst) hx
        rw [List.map_take, List.map_ofFn, Function.comp_def, hv, hprefix₀,
          List.take_left' (List.length_replicate ..)] at hx₀
        have hxzero := List.eq_of_mem_replicate hx₀
        exact hμ.1.ne' ((of_decide_eq_true heq).symm.trans hxzero)
      have hkeep : l.filter (fun x => x.1 = μ) = L.filter (fun x => x.1 = μ) := by
        change (List.ofFn (fun i : Fin n => (v (idx i) 0, v (idx i) 1))).filter _ = _
        rw [Fin.ofFn_drop_eq_drop_ofFn z (fun k => (v k 0, v k 1))]
        change (L.drop z).filter _ = _
        conv_rhs => rw [← List.take_append_drop z L]
        rw [List.filter_append, hremoved, List.nil_append]
      have hfs := hfirst μ hμ.2 (Σ g : G, Fin ((lead g).count μ)) (blockDiagonal' W) hbase
      rw [← hkeep] at hfs
      have hsort : ((l.filter fun x => x.1 = μ).map Prod.snd) =
          ((T.filter fun x => x.1 = μ).map Prod.snd).sort := by
        rw [htfiber]
        exact hfs
      refine ⟨?_, ?_⟩
      · rw [hsort, Multiset.sort_eq]
      · rw [hsort]
        exact Multiset.pairwise_sort _ _
    · have hleft : l.filter (fun x => x.1 = μ) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx heq
        exact hμ (of_decide_eq_true heq ▸ hllead x hx)
      have hright : T.filter (fun x => x.1 = μ) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro x hx heq
        exact hμ (heq ▸ hTlead x hx)
      simp only [hleft, hright, List.map_nil, Multiset.coe_nil, Multiset.map_zero,
        List.Pairwise.nil, and_self]
  have hzero : (l.map Prod.fst).Pairwise (· ≤ ·) := by
    have hs : (R₀.sort.drop z).Pairwise (· ≤ ·) :=
      (Multiset.pairwise_sort R₀ (· ≤ ·)).drop
    rw [← hv, ← Fin.ofFn_drop_eq_drop_ofFn z (fun k => v k 0)] at hs
    simpa only [l, List.map_ofFn, Function.comp_def] using hs
  have hlex := depth_order_pairs_eq_sort l T hzero (fun μ => (hfib μ).1)
    (fun μ => (hfib μ).2)
  simpa only [l, List.map_ofFn, Function.comp_def, hpool, Multiset.map_map] using hlex

open Classical in
/-- Ordered positive depth roots have uniform all-order expansions, including all merger ties. -/
theorem ordered_positive_depth_expansions {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (V : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
      (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
      Matrix (ActiveChild D P b) (Fin ((leadingReducedRoots D P b β Q
        (hR₀ D P b)).count μ.val)) ℝ)
      (hV : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
        (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
        IsPencilEigenbasis (reducedStiffness D P b (mergerStiffnessCoeff P β 0)
          (hR₀ D P b)) (fun v => childMassCoeff P v.val Q 0) μ.val (V D P b μ))
      (ps : Finset (Merger U)),
    let ordered := fun (D : Pins U) (s : ℝ) =>
      (((depthSplittingTriples D ps β Q (hR₀ D) (V D)).filter fun x => x.1 = s).map
        fun x => toLex x.2).sort
    ∃ (r : (D : Pins U) → (s : ℝ) → Spectral.Noise → Fin (ordered D s).length → ℝ)
      (ν : (D : Pins U) → (s : ℝ) → Fin (ordered D s).length → ℕ → ℝ),
      (∀ D s ε, List.ofFn (r D s ε) = positiveDepthBlock A D ε (κ ε) ps (hR ε D) s) ∧
      (∀ D s i, let t := ofLex ((ordered D s).get i)
        0 < ν D s i 0 ∧ ν D s i 0 = t.1 ∧ ν D s i 1 = t.2) ∧
      ∀ N : ℕ, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
        ∀ D s (i : Fin (ordered D s).length) (ε : Spectral.Noise), ε.val ≤ δ →
          |r D s ε i - ∑ j ∈ Finset.range (N + 1), ν D s i j * ε.val ^ j| ≤
            K * ε.val ^ (N + 1) := by
  intro β C hR hR₀ V hV ps ordered
  choose r v hr hpos hpairs he using
    fun D s => depth_order_local A B κ hκ Q F hF p hp hR hR₀ V hV ps D s
  let n (D : Pins U) (s : ℝ) :=
    Fintype.card (DepthCoordinate D ps s) - depthZeroCount D ps s
  have hlen (D : Pins U) (s : ℝ) : n D s = (ordered D s).length := by
    simpa only [List.length_ofFn] using congrArg List.length (hpairs D s)
  let r' (D : Pins U) (s : ℝ) (ε : Spectral.Noise) (i : Fin (ordered D s).length) :=
    r D s ε (Fin.cast (hlen D s).symm i)
  let ν (D : Pins U) (s : ℝ) (i : Fin (ordered D s).length) :=
    v D s (Fin.cast (hlen D s).symm i)
  refine ⟨r', ν, ?_, ?_, ?_⟩
  · intro D s ε
    change List.ofFn (fun i => r D s ε (Fin.cast (hlen D s).symm i)) = _
    rw [← List.ofFn_congr (hlen D s)]
    exact hr D s ε
  · intro D s i
    have hl : List.ofFn (fun k => toLex (ν D s k 0, ν D s k 1)) = ordered D s := by
      change List.ofFn (fun k => toLex
        (v D s (Fin.cast (hlen D s).symm k) 0, v D s (Fin.cast (hlen D s).symm k) 1)) = _
      exact (List.ofFn_congr (hlen D s)
        (fun i => toLex (v D s i 0, v D s i 1))).symm.trans (hpairs D s)
    have hfun : (fun k => toLex (ν D s k 0, ν D s k 1)) = (ordered D s).get :=
      List.ofFn_injective (hl.trans (List.ofFn_get _).symm)
    have hcoord : (ν D s i 0, ν D s i 1) = ofLex ((ordered D s).get i) :=
      congrArg ofLex (congrFun hfun i)
    exact ⟨hpos D s (Fin.cast (hlen D s).symm i),
      congrArg Prod.fst hcoord, congrArg Prod.snd hcoord⟩
  · intro N
    let depths (D : Pins U) :=
      ((depthSplittingTriples D ps β Q (hR₀ D) (V D)).map Prod.fst).toFinset
    have hdepth (D : Pins U) (s : ℝ) (i : Fin (ordered D s).length) : s ∈ depths D := by
      have hi := (ordered D s).get_mem i
      change (ordered D s).get i ∈ (Multiset.map (fun x => toLex x.2)
        ((depthSplittingTriples D ps β Q (hR₀ D) (V D)).filter fun x => x.1 = s)).sort at hi
      obtain ⟨x, hx, _⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hi)
      exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
        ⟨x, (Multiset.mem_filter.mp hx).1, (Multiset.mem_filter.mp hx).2⟩)
    let I := Σ D : Pins U, Σ s : ↥(depths D), Fin (ordered D s.val).length
    let errors (ε : Spectral.Noise) (k : I) :=
      r' k.1 k.2.1.val ε k.2.2 -
        ∑ j ∈ Finset.range (N + 1), ν k.1 k.2.1.val k.2.2 j * ε.val ^ j
    have hb : errors =O[atBot] (fun ε => ε.val ^ (N + 1)) := by
      apply isBigO_pi.mpr
      intro k
      obtain ⟨F, hF, K, δ, hK, hδ, hδ₁, hb⟩ :=
        he k.1 k.2.1.val (Fin.cast (hlen k.1 k.2.1.val).symm k.2.2) N
      apply IsBigO.of_bound K
      filter_upwards [eventually_le_atBot (⟨δ, hδ, hδ₁⟩ : Spectral.Noise)] with ε hε
      rw [Real.norm_of_nonneg (pow_nonneg ε.property.1.le _)]
      have hb' := hb ε.val ε.property.1 hε
      rw [hF] at hb'
      have hsum : (∑ j ∈ Finset.range (N + 1), ε.val ^ j •
          v k.1 k.2.1.val (Fin.cast (hlen k.1 k.2.1.val).symm k.2.2) j) =
          ∑ j ∈ Finset.range (N + 1), ν k.1 k.2.1.val k.2.2 j * ε.val ^ j := by
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      rw [hsum] at hb'
      exact hb'
    obtain ⟨K, hK, hb⟩ := hb.exists_pos
    obtain ⟨δ, hδ⟩ := eventually_atBot.mp hb.bound
    refine ⟨K, δ.val, hK, δ.property.1, δ.property.2, ?_⟩
    intro D s i ε hε
    have hb := (norm_le_pi_norm (errors ε) (⟨D, ⟨s, hdepth D s i⟩, i⟩ : I)).trans (hδ ε hε)
    simpa only [errors, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ε.property.1.le _)] using hb

end EyringKramer.Multiwell.Hierarchy

end
