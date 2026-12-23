/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
import EyringKramer.Multiwell.Hierarchy.Network.ExactRootBlocks
import EyringKramer.Multiwell.Hierarchy.Network.GroupPencils
import EyringKramer.Multiwell.Hierarchy.Network.LeafPencils
import EyringKramer.Multiwell.Hierarchy.Network.RelativeMass
import EyringKramer.Multiwell.Hierarchy.Network.Simultaneous
import EyringKramer.Multiwell.Spectral.Network.PencilRoots
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-! # Ordered leaf and group quotients and their spectral comparison -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

-- The length equality identifies the index sets of the ordered quotients and pooled list.
set_option linter.unusedVariables false in
open Classical in
/-- The exact group quotients are the pooled list, and approximate every leaf pencil slot. -/
theorem leaf_and_group_quotient_lists {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        let M := (leafStiffness ps ρ ends (κ ε)).submatrix
          (Subtype.val : FreeMinimum D → Minimum U) Subtype.val
        let m := fun v : FreeMinimum D => minimumBallMass A v.val ε
        let L := pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)
        let R := fun x : GroupSum A D ps ε =>
          sumGroupEnergy A D ps ε (κ ε) (hR ε D) x / sumGroupMass A D ps ε x
        let quotient := fun k : ℕ => sInf ((fun W : Submodule ℝ (GroupSum A D ps ε) =>
          sSup (R '' {x | x ∈ W ∧ x ≠ 0})) '' {W | Module.finrank ℝ W = k})
        ∃ h : L.length = (minima U).card - D.card, ∀ k : Fin L.length,
          quotient (k.val + 1) = L.get k ∧
            |Spectral.pencilMinmax M m (k.val + 1) - L.get k| ≤
              C * Real.exp (-c / ε) * L.get k := by
  obtain ⟨_, _, δm, _, _, hδm, hδmone, hmass⟩ :=
    group_sum_leaf_mass_comparison A B κ hκ hR ps complete
  obtain ⟨C, c, δ, hC, hc, hδ, _, hsim⟩ :=
    group_sum_simultaneous_comparison A B κ hκ hR ps complete ρ ends
  -- The exponential bound follows from `t + 1 ≤ exp t` on this common window.
  let δ₀ := min δm (min δ (c / (2 * C)))
  refine ⟨12 * C, c, δ₀, mul_pos (by norm_num) hC, hc,
    lt_min hδm (lt_min hδ (div_pos hc (mul_pos (by norm_num) hC))),
    (min_le_left _ _).trans hδmone, ?_⟩
  intro D ε hε M m L R quotient
  have hεm : (ε : ℝ) ≤ δm := hε.trans (min_le_left _ _)
  have hεs : (ε : ℝ) ≤ δ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall : (ε : ℝ) ≤ c / (2 * C) :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  let r := C * Real.exp (-c / ε)
  have hr : 0 ≤ r := (mul_pos hC (Real.exp_pos _)).le
  have hrhalf : r ≤ 1 / 2 := by
    have hratio : 2 * C ≤ c / (ε : ℝ) :=
      (le_div_iff₀ ε.property.1).mpr
        (by simpa only [mul_comm] using
          (le_div_iff₀ (mul_pos (by norm_num) hC)).mp hεsmall)
    have hexp : 2 * C ≤ Real.exp (c / (ε : ℝ)) := by
      linarith only [hratio, Real.add_one_le_exp (c / (ε : ℝ))]
    dsimp only [r]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hexp]
  let a := 1 + 4 * r
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨eF, heF⟩ := (hmass D ε hεm).1
  have hF (x : GroupSum A D ps ε) :
      eF x = sumLeafLift A D ps ε (κ ε) (hR ε D) x :=
    congrArg (fun f => f x) heF
  let I := (Σ i : GroupIndex D ps, Fin (Module.finrank ℝ
    (ExactGroupSpace A D i.1.val i.2 ε))) ⊕ Fin (zeroSlot D)
  let m₀ : I → ℝ := Sum.elim (fun i => thermalScale d i.1.2.val ε)
    (fun _ => ∑ v : Minimum U, minimumBallMass A v ε)
  obtain ⟨e₀, K, hK, hm₀, _, _, hp₀, he₀, _, hlen, hslots⟩ :=
    group_sum_pencil_coordinates A B κ hκ hR ps D ε
  have hlist : List.replicate (zeroSlot D) (0 : ℝ) ++
      ((taggedPositiveRoots A D ε (κ ε) ps (hR ε D)).map
        (fun p => Real.exp (-p.1 / ε) * p.2)).sort = L :=
    (pooled_spectrum_eq_sorted_tagged B D ε (κ ε) (hκ ε) ps complete (hR ε D)).symm
  rw [hlist] at hlen hslots
  have hL : L.length = (minima U).card - D.card := by
    rw [hlen, ← Module.finrank_pi (R := ℝ) (ι := I), e₀.finrank_eq, eF.finrank_eq,
      Module.finrank_pi]
    simp only [FreeMinimum, Fintype.card_subtype_compl, Fintype.card_coe, Minimum]
  have hRcoord : R ∘ e₀ = Spectral.pencilRayleigh K m₀ := by
    funext y
    change sumGroupEnergy A D ps ε (κ ε) (hR ε D) (e₀ y) /
      sumGroupMass A D ps ε (e₀ y) = _
    rw [hp₀, he₀]
    rfl
  have hpPos (x : GroupSum A D ps ε) (hx : x ≠ 0) :
      0 < sumGroupMass A D ps ε x := by
    obtain ⟨y, rfl⟩ := e₀.surjective x
    have hy : y ≠ 0 := fun h => hx (h ▸ e₀.map_zero)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [hp₀]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hm₀ j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hm₀ i) (sq_pos_of_ne_zero hi)⟩
  let Q : GroupSum A D ps ε → ℝ := Spectral.pencilRayleigh M m ∘ eF
  let p := sumGroupMass A D ps ε
  let e := sumGroupEnergy A D ps ε (κ ε) (hR ε D)
  let pF := fun x => ∑ v, m v * eF x v ^ 2
  let eFq := fun x => dotProduct (eF x) (M *ᵥ eF x)
  have hleafmass (x : GroupSum A D ps ε) :
      leafMassPair A ε (extendFreeMinimum D (eF x)) (extendFreeMinimum D (eF x)) = pF x := by
    exact leafMassPair_extendFreeMinimum A D ε (eF x)
  have hforms (x : GroupSum A D ps ε) :
      |pF x - p x| ≤ r * p x ∧ |eFq x - e x| ≤ r * e x := by
    have hs := hsim D ε hεs x
    rw [← hF x] at hs
    dsimp only at hs
    rw [hleafmass,
      (leaf_forms_eq A ps ρ ends (κ ε) D ε 0 (eF x)).2.2.1] at hs
    exact hs
  have henergy (x : GroupSum A D ps ε) : 0 ≤ eFq x := by
    change 0 ≤ dotProduct (eF x) (((leafStiffness ps ρ ends (κ ε)).submatrix
      (Subtype.val : FreeMinimum D → Minimum U) Subtype.val) *ᵥ eF x)
    rw [← (leaf_forms_eq A ps ρ ends (κ ε) D ε 0 (eF x)).2.2.1,
      (leaf_forms_eq A ps ρ ends (κ ε) D ε
        (extendFreeMinimum D (eF x)) 0).2.1]
    exact Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hκ ε z.val).2.le (sq_nonneg _)
  have heNonneg (x : GroupSum A D ps ε) : 0 ≤ e x :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hforms x).2)
      (mul_pos hC (Real.exp_pos _))
  have hQnonneg (x : GroupSum A D ps ε) : 0 ≤ Q x :=
    div_nonneg (henergy x) (Finset.sum_nonneg fun v _ =>
      mul_nonneg (minimum_ball_volume_mass_pos A v.val ε).2.le (sq_nonneg _))
  have hRnonneg (x : GroupSum A D ps ε) : 0 ≤ R x := by
    apply div_nonneg (heNonneg x)
    obtain ⟨y, rfl⟩ := e₀.surjective x
    rw [hp₀]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hm₀ j).le (sq_nonneg _)
  have hpoint (x : GroupSum A D ps ε) (hx : x ≠ 0) :
      Q x ≤ a * R x ∧ R x ≤ a * Q x := by
    have hp := hpPos x hx
    have hpF : 0 < pF x := by
      have h := (abs_le.mp (hforms x).1).1
      have hl : 0 < (1 - r) * p x := mul_pos (by linarith only [hrhalf]) hp
      linarith only [h, hl]
    have hmlo := (abs_le.mp (hforms x).1).1
    have hmhi := (abs_le.mp (hforms x).1).2
    have helo := (abs_le.mp (hforms x).2).1
    have hehi := (abs_le.mp (hforms x).2).2
    have hcoef : 1 + r ≤ a * (1 - r) := by
      dsimp only [a]
      nlinarith only [mul_nonneg hr (show 0 ≤ 1 / 2 - r by linarith only [hrhalf])]
    change eFq x / pF x ≤ a * (e x / p x) ∧ e x / p x ≤ a * (eFq x / pF x)
    rw [← mul_div_assoc, div_le_div_iff₀ hpF hp,
      ← mul_div_assoc, div_le_div_iff₀ hp hpF]
    constructor
    · calc
        eFq x * p x ≤ ((1 + r) * e x) * p x :=
          mul_le_mul_of_nonneg_right (by linarith only [hehi]) hp.le
        _ ≤ (a * (1 - r) * e x) * p x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef (heNonneg x)) hp.le
        _ = (a * e x) * ((1 - r) * p x) := by ring
        _ ≤ (a * e x) * pF x := mul_le_mul_of_nonneg_left
          (by linarith only [hmlo]) (mul_nonneg ha.le (heNonneg x))
    · calc
        e x * pF x ≤ e x * ((1 + r) * p x) :=
          mul_le_mul_of_nonneg_left (by linarith only [hmhi]) (heNonneg x)
        _ ≤ e x * ((a * (1 - r)) * p x) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoef hp.le) (heNonneg x)
        _ = (a * ((1 - r) * e x)) * p x := by ring
        _ ≤ (a * eFq x) * p x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [helo]) ha.le) hp.le
  obtain ⟨_, _, _, hlenF, b, _, hopt⟩ := leaf_pencil_minmax A ps ρ ends (κ ε) D ε
  obtain ⟨ν, u, hν, heig, horth, _⟩ := Spectral.generalized_spectral_basis K m₀ hK hm₀
  obtain ⟨_, hread⟩ := Spectral.pencil_eigenvalue_eq_of_basis K m₀ hK hm₀ ν u hν heig
  obtain ⟨_, hmin⟩ := Spectral.courant_fischer_minmax K m₀ hK hm₀
  let W (i : Fin (Fintype.card I)) := Submodule.span ℝ (u '' Set.Iic i)
  have hspan (i : Fin (Fintype.card I)) (y : I → ℝ) (hy : y ∈ W i) (hy₀ : y ≠ 0) :
      R (e₀ y) ≤ ν i := by
    rw [show R (e₀ y) = _ from congrFun hRcoord y]
    have hp : 0 < ∑ j, m₀ j * y j ^ 2 := by
      rw [← hp₀]
      exact hpPos _ (fun h => hy₀ (e₀.map_eq_zero_iff.mp h))
    exact (div_le_iff₀ hp).mpr
      (Spectral.spectral_span_bound K m₀ hK hm₀ ν u hν heig horth i y hy)
  let Ψ (T : Submodule ℝ (GroupSum A D ps ε)) := sSup (R '' {x | x ∈ T ∧ x ≠ 0})
  refine ⟨hL, fun k => ?_⟩
  let n := k.val + 1
  let i := Fin.cast hlen k
  have hi : ν i = L.get k := (hread i).symm.trans ((hmin i).trans (hslots k))
  -- The whole coordinate span bounds the quotients on every nonzero vector.
  let : NeZero (Fintype.card I) := ⟨((Nat.zero_le i.val).trans_lt i.isLt).ne'⟩
  have hbound (x : GroupSum A D ps ε) (hx : x ≠ 0) : R x ≤ ν ⊤ := by
    obtain ⟨y, rfl⟩ := e₀.surjective x
    apply hspan _ y _ (fun h => hx (h ▸ e₀.map_zero))
    dsimp only [W]
    rw [Set.Iic_top, Set.image_univ, u.span_eq]
    exact Submodule.mem_top
  -- Each group trial space pulls back to a coordinate trial for the exact slot.
  have hlow (T : Submodule ℝ (GroupSum A D ps ε)) (ht : Module.finrank ℝ T = n) :
      L.get k ≤ Ψ T := by
    have ht' : Module.finrank ℝ (T.comap e₀.toLinearMap) = n := by
      rw [Submodule.comap_equiv_eq_map_symm, e₀.symm.finrank_map_eq, ht]
    have hb : BddBelow (Spectral.pencilSup K m₀ '' {V | Module.finrank ℝ V = n}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨V, _, rfl⟩
      apply Real.sSup_nonneg
      rintro _ ⟨y, _, rfl⟩
      rw [← hRcoord]
      exact hRnonneg (e₀ y)
    rw [← hslots k]
    refine (csInf_le hb ⟨T.comap e₀.toLinearMap, ht', rfl⟩).trans ?_
    apply Real.sSup_le
    · rintro _ ⟨y, ⟨hy, hy₀⟩, rfl⟩
      rw [← hRcoord]
      refine le_csSup ⟨ν ⊤, ?_⟩
        ⟨e₀ y, ⟨hy, fun h => hy₀ (e₀.map_eq_zero_iff.mp h)⟩, rfl⟩
      rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
      exact hbound x hx
    · exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact hRnonneg x)
  -- A single initial span gives trials for both the group and the leaf upper bounds.
  let T := (W i).map e₀.toLinearMap
  have ht : Module.finrank ℝ T = n := by
    dsimp only [T, W]
    rw [e₀.finrank_map_eq, u.linearIndependent.finrank_span_image,
      ← Finset.coe_Iic, Set.ncard_coe_finset, Fin.card_Iic]
    rfl
  have htrial (x : GroupSum A D ps ε) (hx : x ∈ T) (hx₀ : x ≠ 0) : R x ≤ L.get k := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact (hspan i y hy (fun h => hx₀ (h ▸ e₀.map_zero))).trans_eq hi
  have hnonneg : 0 ≤ L.get k := by
    have hmem : u i ∈ W i := u.self_mem_span_image.mpr (Set.mem_Iic.mpr le_rfl)
    exact (hRnonneg _).trans (htrial (e₀ (u i)) ⟨u i, hmem, rfl⟩
      (fun h => u.ne_zero i (e₀.map_eq_zero_iff.mp h)))
  have hquot : quotient n = L.get k := by
    change sInf (Ψ '' {V | Module.finrank ℝ V = n}) = _
    have hlower : L.get k ∈ lowerBounds (Ψ '' {V | Module.finrank ℝ V = n}) := by
      rintro _ ⟨V, hV, rfl⟩
      exact hlow V hV
    refine le_antisymm ?_ (le_csInf ⟨_, T, ht, rfl⟩ hlower)
    refine (csInf_le ⟨_, hlower⟩ ⟨T, ht, rfl⟩).trans (Real.sSup_le ?_ hnonneg)
    rintro _ ⟨x, ⟨hx, hx₀⟩, rfl⟩
    exact htrial x hx hx₀
  refine ⟨hquot, ?_⟩
  have hsup (V : Submodule ℝ (FreeMinimum D → ℝ)) : 0 ≤ Spectral.pencilSup M m V := by
    apply Real.sSup_nonneg
    rintro _ ⟨y, _, rfl⟩
    obtain ⟨x, rfl⟩ := eF.surjective y
    exact hQnonneg x
  have hu : Spectral.pencilMinmax M m (k.val + 1) ≤ a * L.get k := by
    have hb : BddBelow (Spectral.pencilSup M m '' {V | Module.finrank ℝ V = n}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨V, _, rfl⟩
      exact hsup V
    have hdim := (eF.finrank_map_eq T).trans ht
    refine (csInf_le hb ⟨T.map eF.toLinearMap, hdim, rfl⟩).trans ?_
    apply Real.sSup_le _ (mul_nonneg ha.le hnonneg)
    rintro _ ⟨y, ⟨hy, hy₀⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hx₀ : x ≠ 0 := fun h => hy₀ (h ▸ eF.map_zero)
    exact (hpoint x hx₀).1.trans (mul_le_mul_of_nonneg_left (htrial x hx hx₀) ha.le)
  -- In the other direction use the minimizing plane supplied by the leaf pencil.
  have hl : L.get k ≤ a * Spectral.pencilMinmax M m (k.val + 1) := by
    let j := Fin.cast (hL.trans hlenF.symm) k
    let V := Submodule.span ℝ (b '' {t | t.val ≤ j.val})
    have hV : Module.finrank ℝ V = n := (hopt j).2.1
    have hVmin : Spectral.pencilSup M m V = Spectral.pencilMinmax M m (k.val + 1) :=
      (hopt j).2.2.1.trans (hopt j).2.2.2.symm
    have hdim : Module.finrank ℝ (V.comap eF.toLinearMap) = n := by
      rw [Submodule.comap_equiv_eq_map_symm, eF.symm.finrank_map_eq, hV]
    rw [← hVmin]
    refine (hlow _ hdim).trans ?_
    apply Real.sSup_le
    · rintro _ ⟨x, ⟨hx, hx₀⟩, rfl⟩
      refine (hpoint x hx₀).2.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
      refine le_csSup ⟨a * ν ⊤, ?_⟩
        ⟨eF x, ⟨hx, fun h => hx₀ (eF.map_eq_zero_iff.mp h)⟩, rfl⟩
      rintro _ ⟨y, ⟨_, hy₀⟩, rfl⟩
      obtain ⟨z, rfl⟩ := eF.surjective y
      have hz : z ≠ 0 := fun h => hy₀ (h ▸ eF.map_zero)
      exact (hpoint z hz).1.trans (mul_le_mul_of_nonneg_left (hbound z hz) ha.le)
    · exact mul_nonneg ha.le (hsup V)
  have hthree : Spectral.pencilMinmax M m (k.val + 1) ≤ 3 * L.get k := by
    exact hu.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [a]; linarith only [hrhalf]) hnonneg)
  change |Spectral.pencilMinmax M m (k.val + 1) - L.get k| ≤
    (12 * C) * Real.exp (-c / ε) * L.get k
  have heq : (12 * C) * Real.exp (-c / ε) = 12 * r := by dsimp only [r]; ring
  rw [heq]
  apply abs_le.mpr
  constructor
  · have hscale := mul_le_mul_of_nonneg_left hthree (show 0 ≤ 4 * r by positivity)
    dsimp only [a] at hl
    nlinarith only [hl, hscale]
  · dsimp only [a] at hu
    nlinarith only [hu, mul_nonneg hr hnonneg]

open Classical in
/-- The leaf spectrum approximates the pooled spectrum slotwise, and every positive
normalized root lies in one fixed positive interval on the same small-noise window. -/
theorem leaf_spectrum_relative_to_pool {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ C c δ l u : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < l ∧ 0 < u ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        let graph := leafSpectrum A ps ρ ends (κ ε) D ε
        let L := pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)
        ∃ h : graph.length = L.length, L.length = (minima U).card - D.card ∧
          (∀ k : Fin L.length, |graph.get ⟨k.val, h.symm ▸ k.isLt⟩ - L.get k| ≤
            C * Real.exp (-c / ε) * L.get k) ∧
          ∀ p ∈ taggedPositiveRoots A D ε (κ ε) ps (hR ε D), l ≤ p.2 ∧ p.2 ≤ u := by
  obtain ⟨C, c, δq, hC, hc, hδq, hδqone, hquot⟩ :=
    leaf_and_group_quotient_lists A B κ hκ hR ps complete ρ ends
  obtain ⟨l, u, δr, hl, hu, hδr, _, hroots⟩ :=
    positive_group_spectrum_bounds A B κ hκ hR ends
  refine ⟨C, c, min δq δr, l, u, hC, hc, lt_min hδq hδr,
    (min_le_left _ _).trans hδqone, hl, hu, ?_⟩
  intro D ε hε graph L
  obtain ⟨hlenL, hcompare⟩ := hquot D ε (hε.trans (min_le_left _ _))
  obtain ⟨_, _, _, hlenG, _, _, hmin⟩ := leaf_pencil_minmax A ps ρ ends (κ ε) D ε
  let h : graph.length = L.length := hlenG.trans hlenL.symm
  refine ⟨h, hlenL, ?_, ?_⟩
  · intro k
    have hk := (hcompare k).2
    rw [(hmin ⟨k.val, h.symm ▸ k.isLt⟩).2.2.2] at hk
    exact hk
  · intro p hp
    erw [taggedPositiveRoots_eq_bind] at hp
    obtain ⟨P, _, hb⟩ := Multiset.mem_bind.mp hp
    obtain ⟨b, _, hν⟩ := Multiset.mem_bind.mp hb
    obtain ⟨ν, hmem, rfl⟩ := Multiset.mem_map.mp hν
    exact (hroots D ε (hε.trans (min_le_right _ _)) P b).2.1 ν hmem

end EyringKramer.Multiwell.Hierarchy

end
