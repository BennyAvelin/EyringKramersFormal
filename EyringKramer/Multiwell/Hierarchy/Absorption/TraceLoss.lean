/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerTie
public import EyringKramer.Multiwell.Hierarchy.Absorption.Pinning
public import EyringKramer.Multiwell.Hierarchy.Perturbation.JetCalculus
public import EyringKramer.Multiwell.Hierarchy.Perturbation.ReducedExpansion
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerLabelling
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import TauCeti.Analysis.Matrix.L2OpNorm

/-! # Principal deletion and trace loss at a tied lowest group -/

public section

namespace EyringKramer.Multiwell.Hierarchy

-- The matrix identity uses relay invertibility. The statement also assumes conductance attainment.
set_option linter.unusedVariables false in
open Classical in
/-- At a tied bottom, deeper pins delete the inherited coordinate of the whitened pencil. -/
theorem tied_pencil_principal_deletion {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (M : MergerLabelling U) (s : ℝ) (P : Merger U) (htie : MergerTie M s P) :
    let D := deeperMinima M s
    let C := fun ε => normalizedMergerStiffness P ε (κ ε)
    let W := fun (ε : Spectral.Noise) (D : Pins U) (b : Bottom D P) =>
      let W := diagonalMassInvSqrt (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)
      W * reducedStiffness D P b (C ε) (hR ε D P b) * W
    ∃ (b : Bottom ∅ P) (bD : Bottom D P) (i : ActiveChild ∅ P b)
        (ι : ActiveChild D P bD ↪ ActiveChild ∅ P b),
      b.val = U.U (M.val.inherited P).val ∧ bD.val = b.val ∧ P.val.1 - b.val = s ∧
        (M.val.inherited P).val ∈ i.val.val ∧ (∀ j, (ι j).val = j.val) ∧
        Set.range ι = {j | j ≠ i} ∧ ∀ ε : Spectral.Noise, W ε D bD = (W ε ∅ b).submatrix ι ι := by
  intro D C W
  obtain ⟨v, hne, hdepth, htied⟩ := htie
  obtain ⟨_, ps, hnodup, hdesc, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, hinherited, hchild, _⟩ :=
    mergerLabelling_descending_invariant M ps ⟨hnodup, hdesc, hcomplete⟩
  obtain ⟨c, hc, hmem⟩ := ((hinherited P (M.val.inherited P)).mpr rfl).2
  let v₀ : Child P := ⟨c, hc⟩
  have hrep := ((hchild P v₀).2.2.2 hmem).1
  let b : Bottom ∅ P := ⟨childBottom P v₀, Finset.mem_image.mpr ⟨v₀, by simp, rfl⟩⟩
  have hb : b.val = U.U (M.val.inherited P).val :=
    (hchild P v₀).2.1.symm.trans (congrArg (fun m : Minimum U => U.U m.val) hrep)
  have hvb : childBottom P v = b.val := (hchild P v).2.1.symm.trans (htied.trans hb.symm)
  have hnoninherited : (M.val.inherited P).val ∉ v.val :=
    fun hv => hne (((hchild P v).2.2.2 hv).1)
  have hs : P.val.1 - b.val = s := by
    obtain ⟨_, hle, hlt⟩ := depth_in_mergerChild M P v
    have he := le_antisymm hle (le_of_not_gt (fun h => hnoninherited (hlt.mp h)))
    simpa only [hvb] using WithTop.coe_injective (he.trans hdepth)
  have hpin : M.val.inherited P ∈ D := by
    have hlt := (depth_in_mergerChild M P v₀).2.2.mpr hmem
    rw [hrep] at hlt
    change (↑(P.val.1 - b.val) : WithTop ℝ) < _ at hlt
    change M.val.inherited P ∈ deeperMinima M s
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hlt⟩
  have hactive (w : Child P) : w ∈ activeChildren ∅ P b ↔ childBottom P w = b.val := by
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_implies, implies_true, and_true]
  let i : ActiveChild ∅ P b := ⟨v₀, (hactive v₀).mpr rfl⟩
  let deleted := (activeChildren ∅ P b).filter (fun w => M.val.inherited P ∈ D ∧
    (M.val.inherited P).val ∈ w.val)
  let keep := activeChildren ∅ P b \ deleted
  obtain ⟨_, hcard, hbottom, hindices⟩ := bottom_pinning U M s
    ⟨M.val.representative P v, hdepth⟩ D (fun _ hm => hm) P b hs.le
  have hi : v₀ ∈ deleted := Finset.mem_filter.mpr ⟨i.property, hpin, hmem⟩
  have hkeep (w : Child P) : w ∈ keep ↔ w ∈ activeChildren ∅ P b ∧ w ≠ v₀ := by
    rw [Finset.mem_sdiff]
    exact ⟨fun ⟨hw, hd⟩ => ⟨hw, fun he => hd (he.symm ▸ hi)⟩,
      fun ⟨hw, hn⟩ => ⟨hw, fun hd => hn (Finset.card_le_one.mp hcard w hd v₀ hi)⟩⟩
  have hv₀ : v ≠ v₀ := fun he => hnoninherited (he.symm ▸ hmem)
  let bD : Bottom D P := ⟨b.val, hbottom.mpr
    ⟨v, (hkeep v).mpr ⟨(hactive v).mpr hvb, hv₀⟩⟩⟩
  obtain ⟨ha, hr⟩ := hindices bD rfl
  have hretained (w : Child P) :
      w ∈ activeChildren D P bD ↔ w ∈ activeChildren ∅ P b ∧ w ≠ v₀ :=
    ha ▸ hkeep w
  let ι : ActiveChild D P bD ↪ ActiveChild ∅ P b :=
    ⟨fun j => ⟨j.val, ((hretained j.val).mp j.property).1⟩,
      fun _ _ he => Subtype.ext (congrArg (fun j : ActiveChild ∅ P b => j.val) he)⟩
  refine ⟨b, bD, i, ι, hb, rfl, hs, hmem, fun _ => rfl, ?_, ?_⟩
  · ext j
    change (∃ k, ι k = j) ↔ j ≠ i
    constructor
    · rintro ⟨k, rfl⟩ he
      exact ((hretained k.val).mp k.property).2 (congrArg Subtype.val he)
    · intro hj
      refine ⟨⟨j.val, (hretained j.val).mpr ⟨j.property, fun he => hj (Subtype.ext he)⟩⟩, rfl⟩
  · intro ε
    let a : ActiveChild ∅ P b → Child P := Subtype.val
    let r : RelayChild ∅ P b → Child P := Subtype.val
    let e : RelayChild D P bD ≃ RelayChild ∅ P b :=
      Equiv.subtypeEquivRight (fun v => show v ∈ relayChildren D P bD ↔
        v ∈ relayChildren ∅ P b by rw [hr])
    -- Both Schur corrections sum over the same relay children.
    have hS : reducedStiffness D P bD (C ε) (hR ε D P bD) =
        (reducedStiffness ∅ P b (C ε) (hR ε ∅ P b)).submatrix ι ι := by
      change (C ε).submatrix (a ∘ ι) (a ∘ ι) -
        (C ε).submatrix (a ∘ ι) (r ∘ e) * ((C ε).submatrix (r ∘ e) (r ∘ e))⁻¹ *
          (C ε).submatrix (r ∘ e) (a ∘ ι) =
        (C ε).submatrix (a ∘ ι) (a ∘ ι) -
          ((C ε).submatrix a r * ((C ε).submatrix r r)⁻¹ *
            (C ε).submatrix r a).submatrix ι ι
      simp only [← Matrix.submatrix_submatrix, Matrix.inv_submatrix_equiv,
        Matrix.submatrix_mul_equiv]
    -- The diagonal factors act entrywise at the retained coordinates.
    apply Matrix.ext
    intro j k
    have hentry := congrArg (fun S : Matrix (ActiveChild D P bD) (ActiveChild D P bD) ℝ =>
      S j k) hS
    simp only [Matrix.submatrix_apply] at hentry
    simp only [W, Matrix.submatrix_apply, diagonalMassInvSqrt, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hentry, normalizedChildMass_eq_div]
    rfl

open Filter Matrix
open scoped Matrix.Norms.L2Operator

open Classical in
/-- The inherited diagonal lost at a tie tends to its strictly positive leading value. -/
theorem positive_limit_deleted_diagonal {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (M : MergerLabelling U) (s : ℝ) (P : Merger U) (htie : MergerTie M s P) :
    let C0 := mergerLaplacian P (fun z => leadingEdgeWeight z.val)
    let C := fun ε => normalizedMergerStiffness P ε (κ ε)
    ∃ (b : Bottom ∅ P) (i : ActiveChild ∅ P b),
      b.val = U.U (M.val.inherited P).val ∧ P.val.1 - b.val = s ∧
      (M.val.inherited P).val ∈ i.val.val ∧
      ∃ hR₀ : IsUnit (C0.submatrix (Subtype.val : RelayChild ∅ P b → Child P) Subtype.val).det,
        let L := reducedStiffness ∅ P b C0 hR₀
        let e : ActiveChild ∅ P b → ℝ := Pi.single i 1
        let M0 := childMassCoeff P i.val Q 0
        let η := L i i / M0
        0 < dotProduct e (L *ᵥ e) ∧ 0 < M0 ∧ 0 < η ∧
        Filter.Tendsto (fun ε : Spectral.Noise =>
          reducedStiffness ∅ P b (C ε) (hR ε ∅ P b) i i / normalizedChildMass A P b i.val ε)
          (Filter.comap Subtype.val (nhdsWithin (0 : ℝ) (Set.Ioi 0))) (nhds η) := by
  intro C0 C
  obtain ⟨b, bD, i, ι, hb, _, hs, hi, hι, _, _⟩ :=
    tied_pencil_principal_deletion U A B κ hκ hR M s P htie
  refine ⟨b, i, hb, hs, hi, ?_⟩
  -- The inherited minimum is pinned, so a surviving active child must differ from i.
  obtain ⟨w, _, hdepth, _⟩ := htie
  have hpin := (tie_pin_choice U A B κ hκ hR M s
    ⟨M.val.representative P w, hdepth⟩ P b hb hs).1
  obtain ⟨v, hv⟩ := (available_children_partition (deeperMinima M s) P bD).1
  let j := ι ⟨v, hv⟩
  have hji : j ≠ i := by
    intro he
    have hvEq : v = i.val := (hι ⟨v, hv⟩).symm.trans (congrArg Subtype.val he)
    exact (Finset.mem_filter.mp hv).2.2 _ hpin (hvEq.symm ▸ hi)
  let F (z : SeparatingSaddle U) : CorrectorData d :=
    let g := saddleGeometry (separatingSaddlePoint z)
    have hg := saddle_geometry_spec (separatingSaddlePoint z)
    { lam := g.2.1, e := g.1, S := g.2.2, P := jet U.U U.smooth z.val
      lam_pos := hg.2.1, norm_e := hg.1, posDef := hg.2.2.2.2.2.1 }
  have hF (z : SeparatingSaddle U) : let g := saddleGeometry (separatingSaddlePoint z)
      (F z).e = g.1 ∧ (F z).lam = g.2.1 ∧ (F z).S = g.2.2 ∧
        (F z).P = jet U.U U.smooth z.val := ⟨rfl, rfl, rfl, rfl⟩
  choose p hrec using fun z => saddle_corrector_recursion (F z) 0
  have hp (z : SeparatingSaddle U) : IsCorrectorSeq (F z) (p z) := (hrec z).2.1
  let β := fun z k => capCoeff (F z) (p z) (hp z) k
  have hβ (P' : Merger U) (z : MergerEdge P') : 0 < leadingEdgeWeight z.val * β z.val 0 :=
    ((merger_leading_edge_weights_pos P' z).2 F hF p hp).2
  have hC : mergerStiffnessCoeff P β 0 = C0 := by
    apply congrArg (mergerLaplacian P)
    funext z
    have hz : β z.val 0 = 1 := ((merger_leading_edge_weights_pos P z).2 F hF p hp).1
    exact (congrArg (leadingEdgeWeight z.val * ·) hz).trans (mul_one _)
  let hR₀ := fun D P' b' => (leading_relay_block_posDef β hβ D P' b').2.1
  rw [← hC]
  refine ⟨hR₀ ∅ P b, ?_⟩
  intro L e M0 η
  obtain ⟨hL, _, hker, hm, _⟩ := leading_reduced_pencil_kernel Q β hβ hR₀ ∅ P b
  have hei : e i = 1 := Pi.single_eq_same i 1
  have hej : e j = 0 := Pi.single_eq_of_ne hji 1
  have hne : L *ᵥ e ≠ 0 := by
    intro he
    have h := (hker e).mp he
    split at h
    · exact one_ne_zero (hei.symm.trans (congrFun h i))
    · obtain ⟨r, hr⟩ := h
      exact one_ne_zero (hei.symm.trans ((hr i).trans ((hr j).symm.trans hej)))
  have henergy : 0 < dotProduct e (L *ᵥ e) := by
    change L.PosSemidef at hL
    rw [ne_eq, ← hL.dotProduct_mulVec_zero_iff, star_trivial] at hne
    exact lt_of_le_of_ne (by simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg e)
      (Ne.symm hne)
  have hdiag : 0 < L i i := by
    simpa only [e, single_dotProduct, one_mul, Matrix.mulVec_single_one,
      Matrix.col_apply] using henergy
  refine ⟨henergy, hm i, div_pos hdiag (hm i), ?_⟩
  -- Take the two order-zero remainders at the supplied conductances.
  let l := comap (Subtype.val : Spectral.Noise → ℝ) (nhdsWithin 0 (Set.Ioi 0))
  have ht : Tendsto (Subtype.val : Spectral.Noise → ℝ) l (nhds 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hscale (K : ℝ) : Tendsto (fun t : Spectral.Noise => K * t.val) l (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul K
  apply Tendsto.div _ _ (hm i).ne'
  · obtain ⟨a, _, hlead, hrem⟩ := reduced_pencil_expansions A B κ hκ Q F hF p hp hR hR₀
    obtain ⟨K, δ, _, hδ, _, hbound⟩ := hrem 0
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ (hscale K))
    filter_upwards [ht.eventually_le_const hδ] with t htδ
    have h := (hbound ∅ P b t htδ).1
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_smul, pow_one,
      (hlead ∅ P b).1] at h
    exact (Matrix.norm_apply_le_l2_opNorm _ i i).trans h
  · obtain ⟨K, δ, _, hδ, _, hrem⟩ :=
      local_series B κ (fun ε z => (hκ ε z).1) Q F hF p hp 0
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ (hscale K))
    filter_upwards [ht.eventually_le_const hδ] with t htδ
    have hbottom : childBottom P i.val = b.val := (Finset.mem_filter.mp i.property).2.1
    simpa only [M0, normalizedChildMass_eq_div, hbottom, zero_add, Finset.sum_range_one,
      pow_zero, one_mul, pow_one, Real.norm_eq_abs] using (hrem t htδ).2.2 P i.val

open Classical in
/-- The positive-root sum at a tied bottom loses exactly the inherited diagonal entry,
which tends to a strictly positive limit. -/
theorem tied_group_trace_loss {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (M : MergerLabelling U) (s : ℝ) (P : Merger U) (htie : MergerTie M s P) :
    let D := deeperMinima M s
    let C := fun ε => normalizedMergerStiffness P ε (κ ε)
    let W := fun (ε : Spectral.Noise) (D : Pins U) (b : Bottom D P) =>
      let W := diagonalMassInvSqrt (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)
      W * reducedStiffness D P b (C ε) (hR ε D P b) * W
    let roots := fun ε D b => positiveReducedRoots A D ε (κ ε) P b (hR ε D)
    ∃ (b : Bottom ∅ P) (bD : Bottom D P) (i : ActiveChild ∅ P b),
      b.val = U.U (M.val.inherited P).val ∧ bD.val = b.val ∧ P.val.1 - b.val = s ∧
        (M.val.inherited P).val ∈ i.val.val ∧
        (∀ ε : Spectral.Noise, (roots ε ∅ b).sum - (roots ε D bD).sum = W ε ∅ b i i) ∧
        ∃ η : ℝ, 0 < η ∧ Filter.Tendsto (fun ε : Spectral.Noise => W ε ∅ b i i)
          (Filter.comap Subtype.val (nhdsWithin (0 : ℝ) (Set.Ioi 0))) (nhds η) := by
  intro D C W roots
  obtain ⟨b, bD, i, ι, hb, hbD, hs, hi, _, hrange, hprincipal⟩ :=
    tied_pencil_principal_deletion U A B κ hκ hR M s P htie
  change ∀ ε : Spectral.Noise, W ε D bD = (W ε ∅ b).submatrix ι ι at hprincipal
  have Q (m : Minimum U) : (hessianMatrix U.U U.smooth m.val).PosDef :=
    (minimum_curvature_and_local_bound m).1
  obtain ⟨b', i', hb', _, hi', _, _, _, hη, hlim⟩ :=
    positive_limit_deleted_diagonal U A B κ hκ hR Q M s P htie
  have hbEq : b' = b := Subtype.ext (hb'.trans hb.symm)
  subst b'
  -- The original inherited minimum identifies the same strict component in both results.
  obtain ⟨x, _, hx⟩ := (mergerTree U).2.2.2.2.1 P i.val
  obtain ⟨y, _, hy⟩ := (mergerTree U).2.2.2.2.1 P i'.val
  have hiEq : i' = i := Subtype.ext (Subtype.ext
    ((hy.trans (connectedComponentIn_eq (hy ▸ hi'))).trans
      (hx.trans (connectedComponentIn_eq (hx ▸ hi))).symm))
  subst i'
  have hm (ε : Spectral.Noise) (E : Pins U) (c : Bottom E P) :
      ∀ v : ActiveChild E P c, 0 < normalizedChildMass A P c v.val ε :=
    Matrix.posDef_diagonal_iff.mp (exact_reduced_root_count A B κ hκ hR ε E P c).1
  have htrace (ε : Spectral.Noise) (E : Pins U) (c : Bottom E P) :
      (roots ε E c).sum = (W ε E c).trace := by
    let allRoots := exactReducedRoots A E ε (κ ε) P c (hR ε E)
    have hcount := exact_reduced_root_count A B κ hκ hR ε E P c
    obtain ⟨_, _, _, hsymm, hall, _⟩ :=
      symmetric_pencil_roots (reducedStiffness E P c (C ε) (hR ε E P c))
        (fun v => normalizedChildMass A P c v.val ε)
        (Matrix.isHermitian_iff_isSymm.mp hcount.2.1.isHermitian) (hm ε E c)
    have hW : (W ε E c).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
    have hWroots : (W ε E c).charpoly.roots = allRoots := hall
    have hzeros : (allRoots.filter (fun ν => ¬0 < ν)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro ν hν
      obtain ⟨hν, hnpos⟩ := Multiset.mem_filter.mp hν
      exact le_antisymm (le_of_not_gt hnpos) (hcount.2.2.2.1 ν hν)
    change (allRoots.filter (0 < ·)).sum = _
    calc
      _ = allRoots.sum := by
        simpa only [hzeros, add_zero] using
          (Multiset.sum_filter_add_sum_filter_not (s := allRoots) (0 < ·))
      _ = (W ε E c).trace := by
        rw [← hWroots, hW.roots_charpoly_eq_eigenvalues, hW.trace_eq_sum_eigenvalues]
        rfl
  have hmap : Finset.univ.map ι = Finset.univ.erase i := by
    ext j
    simpa only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      Set.mem_range, Set.mem_ofPred_eq] using (Set.ext_iff.mp hrange j)
  refine ⟨b, bD, i, hb, hbD, hs, hi, ?_, _, hη, ?_⟩
  · intro ε
    rw [htrace, htrace, hprincipal ε]
    let f := fun j => W ε ∅ b j j
    change (∑ j, f j) - ∑ j, f (ι j) = f i
    have hsum : (∑ j, f (ι j)) = ∑ j ∈ Finset.univ.erase i, f j :=
      (Finset.sum_map _ ι f).symm.trans (congrArg (fun t => ∑ j ∈ t, f j) hmap)
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
  · convert hlim using 1
    funext ε
    let m := normalizedChildMass A P b i.val ε
    let a := reducedStiffness ∅ P b (C ε) (hR ε ∅ P b) i i
    simp only [W, diagonalMassInvSqrt, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (Real.sqrt m)⁻¹ * a * (Real.sqrt m)⁻¹ = a / m
    rw [div_eq_mul_inv, show (Real.sqrt m)⁻¹ * a * (Real.sqrt m)⁻¹ =
      a * ((Real.sqrt m)⁻¹) ^ 2 by ring, inv_pow, Real.sq_sqrt (hm ε ∅ b i).le]

end EyringKramer.Multiwell.Hierarchy
