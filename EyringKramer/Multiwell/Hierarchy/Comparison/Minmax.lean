/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Multiwell.Hierarchy.Analytic.MinimumAverages
public import EyringKramer.Multiwell.Hierarchy.Analytic.Minmax
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Multiwell.Hierarchy.Analytic.LowMass
import EyringKramer.Multiwell.Hierarchy.Comparison.Pairing
import EyringKramer.Multiwell.Hierarchy.Comparison.Trial
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Transport
import EyringKramer.Multiwell.Hierarchy.Network.LeafPencils
import EyringKramer.Multiwell.Spectral.Analytic.Minmax
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-! # Leaf graph scale and continuum min–max bounds -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Noise Point ScalarL2)

open Classical in
private theorem graph_local_scale_bounds {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ l K δ : ℝ, 0 < l ∧ 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ →
        (∀ z, κ ε z ≤ K * thermalScale d (U.U z.val) ε) ∧
        ∀ m, l * thermalScale d (U.U m.val) ε ≤ minimumBallMass A m ε := by
  obtain ⟨_, hfinite, _, _⟩ := finite_separatingLevels_edges_mergers U
  let := hfinite
  obtain ⟨_, Q, F, _, hF, ⟨p, hp⟩, hmass₀, _, hcoeff⟩ := exists_local_library_inputs B
  have hcap₀ := (hcoeff p hp).1
  obtain ⟨M, η, hM, hη, hη₁, hbound⟩ := local_series B κ hκ Q F hF p hp 0
  let leading (z : SeparatingSaddle U) :=
    (2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry (separatingSaddlePoint z)).2.1 /
      (2 * Real.pi * Real.sqrt
        |(hessianMatrix U.U U.smooth (separatingSaddlePoint z).val).det|)
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le leading
  let K := max K₀ 1 + M
  have hK : 0 < K := add_pos (zero_lt_one.trans_le (le_max_right _ _)) hM
  let b (m : Minimum U) :=
    (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det
  have hb (m : Minimum U) : 0 < b m :=
    div_pos (by positivity) (Real.sqrt_pos.mpr (Q m).det_pos)
  let lower : Option (Minimum U) → ℝ := fun m => m.elim 1 (fun m => b m / 2)
  let l := Finset.univ.inf' Finset.univ_nonempty lower
  have hl : 0 < l := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (by
    intro m _; cases m with
    | none => exact zero_lt_one
    | some m => exact half_pos (hb m))
  have hlm (m : Minimum U) : l ≤ b m / 2 :=
    Finset.inf'_le lower (Finset.mem_univ (some m))
  refine ⟨l, K, min η (l / M), hl, hK, lt_min hη (div_pos hl hM),
    (min_le_left _ _).trans hη₁, fun ε hε => ?_⟩
  have hs (t : ℝ) : 0 < thermalScale d t ε := Spectral.energy_scale_pos d t ε
  have hrem := hbound ε (hε.trans (min_le_left _ _))
  constructor
  · intro z
    have herr : |normalizedEdgeWeight d (U.U z.val) ε (κ ε z) - leading z| ≤
        M * (ε : ℝ) := by
      simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one,
        hcap₀ z, mul_one, leading] using hrem.1 z
    have hu := (abs_le.mp herr).2
    have hsmall := mul_le_mul_of_nonneg_left ε.property.2 hM.le
    apply (div_le_iff₀ (hs _)).mp
    change normalizedEdgeWeight d (U.U z.val) ε (κ ε z) ≤ K
    dsimp only [K]
    linarith only [hu, hsmall, hK₀ z, le_max_left K₀ 1]
  · intro m
    have herr : |minimumBallMass A m ε / thermalScale d (U.U m.val) ε - b m| ≤
        M * (ε : ℝ) := by
      simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one,
        hmass₀ m, mul_one, b] using hrem.2.1 m
    have hsmall : M * (ε : ℝ) ≤ l := by
      rw [mul_comm]
      exact (le_div_iff₀ hM).mp (hε.trans (min_le_right _ _))
    apply (le_div_iff₀ (hs _)).mp
    have hu := (abs_le.mp herr).1
    linarith only [hu, hsmall, hlm m]

-- The proof uses the conductance scale bound and the representative endpoint gaps for an
-- arbitrary finite merger family. It leaves the completeness hypothesis `complete` unused.
set_option linter.unusedVariables false in
open Classical in
/-- For the fixed balls, boxes, finite merger family, representatives, endpoints and attained
conductances, there are positive `C`, `α` and `δ ≤ 1` such that the leaf energy divided by
the leaf mass is at most `C * exp(-α / ε)` on `0 < ε ≤ δ`, uniformly over all pin sets and
nonzero vectors in their pinned leaf spaces. -/
theorem leaf_quotient_exponential_upper {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ C α δ : ℝ, 0 < C ∧ 0 < α ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ D : Pins U,
        ∀ a ∈ pinnedLeafSpace D, a ≠ 0 →
          leafEnergy ps ρ ends (κ ε) a / leafMassPair A ε a a ≤
            C * Real.exp (-α / ε) := by
  by_cases hempty : IsEmpty (LeafEdge ps)
  · have hzero (ε : Noise) (a : Minimum U → ℝ) : leafEnergy ps ρ ends (κ ε) a = 0 := by
      rw [(leaf_forms_eq A ps ρ ends (κ ε) ∅ ε a 0).2.1]
      apply Finset.sum_eq_zero
      intro P hP
      apply Finset.sum_eq_zero
      intro z _
      exact (hempty.false (⟨⟨P, hP⟩, z⟩ : LeafEdge ps)).elim
    refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
      fun ε _ D a _ _ => ?_⟩
    rw [hzero, zero_div, one_mul]
    exact (Real.exp_pos _).le
  obtain ⟨l, K, δ, hl, hK, hδ, hδ₁, hlocal⟩ := graph_local_scale_bounds B κ hκ
  obtain ⟨_, _, _, _, hcluster, _⟩ := mergerTree U
  have hbelow (P : Merger U) (v : Child P) : U.U (ρ.child P v).val < P.val.1 := by
    obtain ⟨x, _, hv⟩ := hcluster P v
    have hm := mem_childMinima.mp (ρ.child_mem P v)
    rw [hv] at hm
    exact WithTop.coe_lt_coe.mp (connectedComponentIn_subset _ _ hm)
  let endpoint (i : LeafEdge ps × Bool) : Minimum U :=
    if i.2 then leafHead ρ ends i.1 else leafTail ρ ends i.1
  let gap (i : LeafEdge ps × Bool) : ℝ := i.1.1.val.val.1 - U.U (endpoint i).val
  have hgap (i : LeafEdge ps × Bool) : 0 < gap i := by
    obtain ⟨i, b⟩ := i
    cases b <;> exact sub_pos.mpr (hbelow _ _)
  let : Nonempty (LeafEdge ps) := not_isEmpty_iff.mp hempty
  let α := Finset.univ.inf' Finset.univ_nonempty gap
  have hα : 0 < α :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hgap i)
  have hαgap (i : LeafEdge ps × Bool) : α ≤ gap i :=
    Finset.inf'_le gap (Finset.mem_univ i)
  let N : ℝ := ∑ P ∈ ps, (Fintype.card (MergerEdge P) : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let C := 4 * (K / l) * (N + 1)
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) (div_pos hK hl)) (by linarith)
  refine ⟨C, α, δ, hC, hα, hδ, hδ₁, fun ε hε D a _ ha => ?_⟩
  obtain ⟨hconduct, hmass⟩ := hlocal ε hε
  have hs (t : ℝ) : 0 < thermalScale d t ε := Spectral.energy_scale_pos d t ε
  have hmpos (m : Minimum U) : 0 < minimumBallMass A m ε :=
    (mul_pos hl (hs _)).trans_le (hmass m)
  have hforms := leaf_forms_eq A ps ρ ends (κ ε) D ε a 0
  have hterm (m : Minimum U) : minimumBallMass A m ε * a m ^ 2 ≤
      leafMassPair A ε a a := by
    rw [hforms.1]
    exact Finset.single_le_sum (fun n _ => mul_nonneg (hmpos n).le (sq_nonneg _))
      (Finset.mem_univ m)
  have hpositive : 0 < leafMassPair A ε a a := by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp ha
    exact (mul_pos (hmpos m) (sq_pos_of_ne_zero hm)).trans_le (hterm m)
  let E := Real.exp (-α / (ε : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have hendpoint (P : Merger U) (hP : P ∈ ps) (z : MergerEdge P) (b : Bool) :
      K * thermalScale d (U.U z.val.val) ε * a (endpoint (⟨⟨P, hP⟩, z⟩, b)) ^ 2 ≤
        (K / l) * E * leafMassPair A ε a a := by
    let m := endpoint (⟨⟨P, hP⟩, z⟩, b)
    have hz := height_eq_of_mem_merger_edges z.val_mem_edges
    have hratio : thermalScale d P.val.1 ε / thermalScale d (U.U m.val) ε =
        Real.exp (-(P.val.1 - U.U m.val) / (ε : ℝ)) := by
      dsimp only [thermalScale]
      rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne', ← Real.exp_sub]
      congr 1
      ring
    have hdecay : thermalScale d P.val.1 ε ≤ E * thermalScale d (U.U m.val) ε := by
      apply (div_le_iff₀ (hs _)).mp
      rw [hratio]
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (neg_le_neg (hαgap (⟨⟨P, hP⟩, z⟩, b))) ε.property.1.le
    rw [hz]
    calc
      _ ≤ K * (E * thermalScale d (U.U m.val) ε) * a m ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hK.le) (sq_nonneg _)
      _ = (K / l) * E * (l * thermalScale d (U.U m.val) ε * a m ^ 2) := by
        field_simp
      _ ≤ (K / l) * E * (minimumBallMass A m ε * a m ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hmass m) (sq_nonneg _)) (mul_pos (div_pos hK hl) hE).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hterm m) (mul_pos (div_pos hK hl) hE).le
  have hedge (P : Merger U) (hP : P ∈ ps) (z : MergerEdge P) :
      κ ε z.val * (a (ρ.child P ((ends P).head z)) -
        a (ρ.child P ((ends P).tail z))) ^ 2 ≤
        4 * (K / l) * E * leafMassPair A ε a a := by
    have hh := hendpoint P hP z true
    have ht := hendpoint P hP z false
    change K * thermalScale d (U.U z.val.val) ε * a (ρ.child P ((ends P).head z)) ^ 2 ≤
      (K / l) * E * leafMassPair A ε a a at hh
    change K * thermalScale d (U.U z.val.val) ε * a (ρ.child P ((ends P).tail z)) ^ 2 ≤
      (K / l) * E * leafMassPair A ε a a at ht
    have hsq : (a (ρ.child P ((ends P).head z)) -
        a (ρ.child P ((ends P).tail z))) ^ 2 ≤
        2 * a (ρ.child P ((ends P).head z)) ^ 2 +
          2 * a (ρ.child P ((ends P).tail z)) ^ 2 := by
      let x := a (ρ.child P ((ends P).head z))
      let y := a (ρ.child P ((ends P).tail z))
      simpa only [sub_eq_add_neg, neg_sq, mul_add] using (add_sq_le (a := x) (b := -y))
    calc
      _ ≤ K * thermalScale d (U.U z.val.val) ε *
          (a (ρ.child P ((ends P).head z)) - a (ρ.child P ((ends P).tail z))) ^ 2 :=
        mul_le_mul_of_nonneg_right (hconduct z.val) (sq_nonneg _)
      _ ≤ K * thermalScale d (U.U z.val.val) ε *
          (2 * a (ρ.child P ((ends P).head z)) ^ 2 +
            2 * a (ρ.child P ((ends P).tail z)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (mul_pos hK (hs _)).le
      _ ≤ _ := by linarith only [hh, ht]
  apply (div_le_iff₀ hpositive).mpr
  have hsum : leafEnergy ps ρ ends (κ ε) a ≤
      N * (4 * (K / l) * E * leafMassPair A ε a a) := by
    rw [hforms.2.1]
    dsimp only [N]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro P hP
    calc
      _ ≤ ∑ _z : MergerEdge P, 4 * (K / l) * E * leafMassPair A ε a a :=
        Finset.sum_le_sum fun z _ => hedge P hP z
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ N * (4 * (K / l) * E * leafMassPair A ε a a) := hsum
    _ ≤ C * E * leafMassPair A ε a a := by
      dsimp only [C]
      nlinarith only [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4)
        (div_pos hK hl)) hE) hpositive]

open Classical in
/-- For a fixed ball family, one averaging scale, one small-noise window and one positive
lower bound work for every pin set. At dimension one plus the number of free minima, each
admissible trial plane contains a nonzero vector with zero minimum averages, and the
continuum min–max value at that dimension satisfies the lower bound. -/
theorem hierarchy_first_missing_slot_gap {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    ∃ L : ℝ, ∃ hL : 0 < L, ∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ D : Pins U,
        (∀ W : Submodule ℝ (ScalarL2 U ε),
          Module.finrank ℝ W = (minima U).card - D.card + 1 →
          W ≤ pinnedFormDomain U ε (pinnedBalls A D) →
          ∃ f ∈ W, f ≠ 0 ∧ minimumAverages (U := U) L hL ε f = 0) ∧
        c₀ ≤ minmaxValue A D ε ⟨(minima U).card - D.card + 1, Nat.succ_pos _⟩ := by
  obtain ⟨L, hL, ⟨C, δg, hC, hδg, hδg₁, hgap⟩, _⟩ := minimum_average_gap_and_mass A
  obtain ⟨δa, hδa, _, havg⟩ := exists_minimum_average_linearMap A L hL
  refine ⟨L, hL, C⁻¹, min δg δa, inv_pos.mpr hC, lt_min hδg hδa,
    (min_le_left _ _).trans hδg₁, ?_⟩
  intro ε hε D
  obtain ⟨T, hT, hpin⟩ := havg ε (hε.trans (min_le_right _ _))
  let k : ℕ+ := ⟨(minima U).card - D.card + 1, Nat.succ_pos _⟩
  have hexists (W : Submodule ℝ (ScalarL2 U ε)) (hdim : Module.finrank ℝ W = (k : ℕ))
      (hW : W ≤ pinnedFormDomain U ε (pinnedBalls A D)) :
      ∃ f ∈ W, f ≠ 0 ∧ minimumAverages (U := U) L hL ε f = 0 := by
    have hW₀ : W ≤ pinnedFormDomain U ε ∅ := by
      intro f hf
      obtain ⟨g, hg⟩ := hW hf
      exact ⟨g, hg.1, Filter.Eventually.of_forall fun _ hx => hx.elim⟩
    let R : W →ₗ[ℝ] (FreeMinimum D → ℝ) :=
      (LinearMap.funLeft ℝ ℝ Subtype.val).comp (T.comp (Submodule.inclusion hW₀))
    have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (hdim.symm ▸ k.property)
    have hlt : Module.finrank ℝ (FreeMinimum D → ℝ) < Module.finrank ℝ W := by
      rw [Module.finrank_fintype_fun_eq_card, hdim]
      change Fintype.card (FreeMinimum D) < (minima U).card - D.card + 1
      simp only [FreeMinimum, Fintype.card_subtype_compl, Fintype.card_coe, Minimum]
      exact Nat.lt_succ_self _
    obtain ⟨f, hf, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := R) hlt)
    let f₀ := Submodule.inclusion hW₀ f
    refine ⟨f.val, f.property, fun h => hf₀ (Subtype.ext h), ?_⟩
    change minimumAverages (U := U) L hL ε f₀.val = 0
    rw [← hT f₀]
    funext m
    by_cases hm : m ∈ D
    · exact hpin D f₀ (hW f.property) m hm
    · exact congrFun (LinearMap.mem_ker.mp hf) (⟨m, hm⟩ : FreeMinimum D)
  refine ⟨hexists, ?_⟩
  change C⁻¹ ≤ minmaxValue A D ε k
  obtain ⟨hne, hquot, _, hinf⟩ := hierarchy_minmax_real_infimum A D ε k
  rw [hinf]
  apply le_csInf hne
  rintro r ⟨W, hdim, hW, rfl⟩
  obtain ⟨f, hf, hf₀, hzero⟩ := hexists W hdim hW
  obtain ⟨g, hg⟩ := hW hf
  have hrep := ((weighted_ae_and_pinned_representatives U ε (pinnedBalls A D)).2.1 f g).mp hg
  have hmass : 0 < Spectral.massSq U ε f := by
    rw [Spectral.massSq_eq_integral]
    exact Spectral.Analytic.integral_sq_pos _ f hf₀
  have hbound : Spectral.massSq U ε f ≤ C * Spectral.formEnergy U ε g := by
    rw [Spectral.massSq_eq_integral, Spectral.formEnergy_eq_gibbsEnergy]
    exact hgap ε (hε.trans (min_le_left _ _)) f g hrep.1 hzero
  have hRayleigh : C⁻¹ ≤ Spectral.rayleighValue U ε f g := by
    rw [Spectral.rayleighValue_eq, le_div_iff₀ hmass, inv_mul_le_iff₀ hC]
    exact hbound
  exact hRayleigh.trans (le_csSup (hquot W hdim hW).2.1 ⟨f, hf, hf₀, g, hg, rfl⟩)

open Classical in
/-- The first graph eigendirections yield a pinned continuum trial plane and an upper
bound for the corresponding continuum min–max slot. -/
theorem leaf_pencil_minmax_upper {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ D : Pins U,
        ∀ k : Fin (leafSpectrum A ps ρ ends (κ ε) D ε).length,
          (∃ W : Submodule ℝ (ScalarL2 U ε), Module.finrank ℝ W = k.val + 1 ∧
            W ≤ pinnedFormDomain U ε (pinnedBalls A D) ∧
            sSup (continuumQuotientSet A D ε W) ≤
              (1 + C * Real.exp (-c / ε)) * (leafSpectrum A ps ρ ends (κ ε) D ε).get k) ∧
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ ≤
            (1 + C * Real.exp (-c / ε)) * (leafSpectrum A ps ρ ends (κ ε) D ε).get k := by
  have hlabel (P : Merger U) : ∃ b, IsMergerLabelFamily B P b := by
    obtain ⟨b, _, _, hb, _⟩ := exists_compact_merger_labels B P
    exact ⟨b, hb⟩
  have hcut (z : SeparatingSaddle U) : ∃ χ : Point d → ℝ,
      IsHierarchyBoxCutoff (B.boxes z) χ := by
    obtain ⟨_, _, _, hboxes⟩ :=
      realized_local_box_coordinates B ⟨U.U z.val, z.val, z.property, rfl⟩
    obtain ⟨az, N, _, _, _, ⟨hr, hQ, hd, _⟩, _⟩ := hboxes z rfl
    obtain ⟨χ, hχ, _⟩ := exists_hierarchy_box_cutoff (B.boxes z) az N hr hd hQ
    exact ⟨χ, hχ⟩
  choose b hb using hlabel
  choose χ hχ using hcut
  obtain ⟨K, α, δg, _, _, hδg, _, hscale⟩ :=
    leaf_quotient_exponential_upper B ps complete ρ ends κ hκ
  choose q hq using hκ
  obtain ⟨C, c, δt, hC, hc, hδt, hδt₁, htrial⟩ :=
    leaf_trial_relative_energy B ps complete ρ ends b hb χ hχ q κ hq
  refine ⟨C, c, min δt δg, hC, hc, lt_min hδt hδg, (min_le_left _ _).trans hδt₁, ?_⟩
  intro ε hε D k
  obtain ⟨T, G, hT, hpin⟩ := htrial ε (hε.trans (min_le_left _ _))
  let S : Matrix (FreeMinimum D) (FreeMinimum D) ℝ :=
    (leafStiffness ps ρ ends (κ ε)).submatrix Subtype.val Subtype.val
  let m (v : FreeMinimum D) := minimumBallMass A v.val ε
  let L := leafSpectrum A ps ρ ends (κ ε) D ε
  obtain ⟨⟨E, hE⟩, _, hm, _, e, _, he⟩ := leaf_pencil_minmax A ps ρ ends (κ ε) D ε
  let V := Submodule.span ℝ (e '' {j : Fin L.length | j.val ≤ k.val})
  have hdimV : Module.finrank ℝ V = k.val + 1 := (he k).2.1
  have hsupV : Spectral.pencilSup S m V = L.get k := (he k).2.2.1
  let F := T.comp ((pinnedLeafSpace D).subtype.comp E.toLinearMap)
  let W := V.map F
  have hF (x : FreeMinimum D → ℝ) : F x = T (E x).val := rfl
  have hmass (x : FreeMinimum D → ℝ) :
      leafMassPair A ε (E x).val (E x).val = ∑ v, m v * x v ^ 2 := by
    rw [hE]
    exact leafMassPair_extendFreeMinimum A D ε x
  have hpos (x : FreeMinimum D → ℝ) (hx : x ≠ 0) :
      0 < leafMassPair A ε (E x).val (E x).val := by
    rw [hmass]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hm w).le (sq_nonneg _))
      ⟨v, Finset.mem_univ _, mul_pos (hm v) (sq_pos_of_ne_zero hv)⟩
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx₀
    have h := (hpos x hx₀).trans_le (hT (E x).val).2.2.2
    have hzero : Spectral.massSq U ε 0 = ‖(0 : ScalarL2 U ε)‖ ^ 2 :=
      (MeasureTheory.L2.norm_sq_eq_integral_sq_of_ae_eq (μ := gibbs U.U ε)
        (Filter.EventuallyEq.rfl (f := ⇑(0 : ScalarL2 U ε)))).symm
    rw [← hF, hx, hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (lt_irrefl 0) h
  have hgraph (x : FreeMinimum D → ℝ) :
      Spectral.pencilRayleigh S m x =
        leafEnergy ps ρ ends (κ ε) (E x).val / leafMassPair A ε (E x).val (E x).val := by
    rw [Spectral.pencilRayleigh, hmass, hE, (leaf_forms_eq A ps ρ ends (κ ε) D ε 0 x).2.2.1]
  have hbdd : BddAbove (Spectral.pencilRayleigh S m '' {x | x ∈ V ∧ x ≠ 0}) := by
    refine ⟨K * Real.exp (-α / ε), ?_⟩
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    rw [hgraph]
    apply hscale ε (hε.trans (min_le_right _ _)) D (E x).val (E x).property
    exact fun hz => hx (E.map_eq_zero_iff.mp (Subtype.ext hz))
  have hdim : Module.finrank ℝ W = k.val + 1 :=
    (Submodule.equivMapOfInjective F hinj V).finrank_eq.symm.trans hdimV
  have hW : W ≤ pinnedFormDomain U ε (pinnedBalls A D) := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨G (E x).val, hpin D _ (E x).property⟩
  let slot : ℕ+ := ⟨k.val + 1, Nat.succ_pos _⟩
  obtain ⟨_, hquot, hnonneg, hinf⟩ := hierarchy_minmax_real_infimum A D ε slot
  obtain ⟨_, ⟨hH, _⟩, _⟩ := pinnedFormDomain_gradient U ε (pinnedBalls A D)
  have hsup : sSup (continuumQuotientSet A D ε W) ≤ (1 + C * Real.exp (-c / ε)) * L.get k := by
    apply csSup_le (hquot W hdim hW).1
    rintro _ ⟨f, ⟨x, hx, rfl⟩, hf, g, hg, rfl⟩
    have hx₀ : x ≠ 0 := fun h => hf (h ▸ F.map_zero)
    have hg' := hpin D _ (E x).property
    let u : pinnedFormDomain U ε (pinnedBalls A D) := ⟨F x, G (E x).val, hg'⟩
    have hgT : g = G (E x).val := ((hH u g).mp hg).trans ((hH u _).mp hg').symm
    have hbound : Spectral.pencilRayleigh S m x ≤ L.get k :=
      (le_csSup hbdd ⟨x, ⟨hx, hx₀⟩, rfl⟩).trans_eq hsupV
    rw [hgraph] at hbound
    have henergy : 0 ≤ Spectral.formEnergy U ε (G (E x).val) := by
      rw [Spectral.formEnergy_eq_gibbsEnergy]
      exact Spectral.gibbsEnergy_self_nonneg U ε _
    have hfactor : 0 ≤ 1 + C * Real.exp (-c / ε) := by positivity
    rw [hgT, hF, Spectral.rayleighValue_eq]
    calc
      _ ≤ Spectral.formEnergy U ε (G (E x).val) / leafMassPair A ε (E x).val (E x).val :=
        div_le_div_of_nonneg_left henergy (hpos x hx₀) (hT (E x).val).2.2.2
      _ ≤ (1 + C * Real.exp (-c / ε)) *
          (leafEnergy ps ρ ends (κ ε) (E x).val / leafMassPair A ε (E x).val (E x).val) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hT (E x).val).2.2.1 (hpos x hx₀).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hfactor
  refine ⟨⟨W, hdim, hW, hsup⟩, ?_⟩
  change minmaxValue A D ε slot ≤ _
  rw [hinf]
  exact (csInf_le ⟨0, hnonneg⟩ ⟨W, hdim, hW, rfl⟩).trans hsup

open Classical in
/-- Near-minimizing continuum planes stay below one uniform exponential energy scale. -/
theorem exists_low_continuum_near_minimizer {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ A₀ α δ : ℝ, 0 < A₀ ∧ 0 < α ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ (D : Pins U) (k : ℕ+),
        (k : ℕ) ≤ (minima U).card - D.card →
        ∀ τ : ℝ, 0 < τ → τ ≤ A₀ / 2 * Real.exp (-α / ε) →
        ∃ W : Submodule ℝ (ScalarL2 U ε), Module.finrank ℝ W = (k : ℕ) ∧
          W ≤ pinnedFormDomain U ε (pinnedBalls A D) ∧
          sSup (continuumQuotientSet A D ε W) < minmaxValue A D ε k + τ ∧
          sSup (continuumQuotientSet A D ε W) ≤ A₀ * Real.exp (-α / ε) := by
  obtain ⟨C, c, δu, hC, hc, hδu, hδu₁, hupper⟩ :=
    leaf_pencil_minmax_upper B ps complete ρ ends κ hκ
  obtain ⟨K, α, δg, hK, hα, hδg, _, hscale⟩ :=
    leaf_quotient_exponential_upper B ps complete ρ ends κ hκ
  let M := (1 + C) * K
  have hM : 0 < M := mul_pos (add_pos zero_lt_one hC) hK
  refine ⟨2 * M, α, min δu δg, mul_pos (by norm_num) hM, hα,
    lt_min hδu hδg, (min_le_left _ _).trans hδu₁, ?_⟩
  intro ε hε D k hk τ hτ hτbound
  let m (v : FreeMinimum D) := minimumBallMass A v.val ε
  let L := leafSpectrum A ps ρ ends (κ ε) D ε
  obtain ⟨⟨E, hE⟩, _, _, hlen, e, horth, heig⟩ :=
    leaf_pencil_minmax A ps ρ ends (κ ε) D ε
  let j : Fin L.length := ⟨(k : ℕ) - 1, by
    rw [hlen]
    exact Nat.sub_one_lt_of_le k.property hk⟩
  have hj : j.val + 1 = (k : ℕ) := Nat.sub_add_cancel k.property
  let a := (E (e j)).val
  have ha : a ≠ 0 := fun h => e.ne_zero j (E.map_eq_zero_iff.mp (Subtype.ext h))
  have hunit : dotProduct (e j) (fun v => m v * e j v) = 1 := by
    calc
      _ = ∑ v, m v * e j v * e j v := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = 1 := by simpa only [ite_true] using horth j j
  have hmass : leafMassPair A ε a a = 1 := by
    rw [show a = extendFreeMinimum D (e j) from hE _, leafMassPair_extendFreeMinimum]
    simpa only [pow_two, ← mul_assoc, ite_true] using horth j j
  have henergy : leafEnergy ps ρ ends (κ ε) a = L.get j := by
    rw [show a = extendFreeMinimum D (e j) from hE _,
      (leaf_forms_eq A ps ρ ends (κ ε) D ε 0 (e j)).2.2.1, (heig j).1,
      dotProduct_smul]
    rw [hunit, smul_eq_mul, mul_one]
  have hgraph : L.get j ≤ K * Real.exp (-α / ε) := by
    have h := hscale ε (hε.trans (min_le_right _ _)) D a (E (e j)).property ha
    rwa [hmass, henergy, div_one] at h
  have hfactor : 1 + C * Real.exp (-c / (ε : ℝ)) ≤ 1 + C := by
    have hexp : Real.exp (-c / (ε : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ε.property.1.le)
    exact add_le_add (le_refl 1)
      ((mul_le_mul_of_nonneg_left hexp hC.le).trans_eq (mul_one C))
  have hbound : minmaxValue A D ε k ≤ M * Real.exp (-α / ε) := by
    have hu := (hupper ε (hε.trans (min_le_left _ _)) D j).2
    have hslot : (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+) = k := Subtype.ext hj
    rw [hslot] at hu
    calc
      _ ≤ (1 + C * Real.exp (-c / ε)) * L.get j := hu
      _ ≤ (1 + C * Real.exp (-c / ε)) * (K * Real.exp (-α / ε)) :=
        mul_le_mul_of_nonneg_left hgraph (by positivity)
      _ ≤ (1 + C) * (K * Real.exp (-α / ε)) :=
        mul_le_mul_of_nonneg_right hfactor (mul_pos hK (Real.exp_pos _)).le
      _ = M * Real.exp (-α / ε) := (mul_assoc _ _ _).symm
  obtain ⟨hne, _, _, hinf⟩ := hierarchy_minmax_real_infimum A D ε k
  obtain ⟨_, ⟨W, hdim, hW, rfl⟩, hsup⟩ := exists_lt_of_csInf_lt hne (by
    rw [← hinf]
    exact lt_add_of_pos_right _ hτ)
  refine ⟨W, hdim, hW, hsup, ?_⟩
  linarith only [hsup, hbound, hτbound]

open Classical in
/-- Averaging low-energy continuum planes gives the lower bound for each leaf pencil slot. -/
theorem leaf_pencil_minmax_lower {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ D : Pins U,
        ∀ k : Fin (leafSpectrum A ps ρ ends (κ ε) D ε).length,
          (1 - C * Real.exp (-c / ε)) * (leafSpectrum A ps ρ ends (κ ε) D ε).get k ≤
            minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ := by
  obtain ⟨A₀, α, δn, hA₀, hα, hδn, hδn₁, hnear⟩ :=
    exists_low_continuum_near_minimizer B ps complete ρ ends κ hκ
  obtain ⟨L, hL, _, hmass⟩ := minimum_average_gap_and_mass A
  obtain ⟨Cm, cm, δm, hCm, hcm, hδm, _, hmass⟩ := hmass A₀ α hA₀ hα
  obtain ⟨Ce, ce, δe, hCe, hce, hδe, _, henergy⟩ :=
    minimum_averages_relative_energy B ps complete ρ ends L hL κ hκ
  obtain ⟨δa, hδa, _, havg⟩ := exists_minimum_average_linearMap A L hL
  let c := min ce cm
  refine ⟨Ce + Cm, c, min δn (min δa (min δm δe)), add_pos hCe hCm, lt_min hce hcm,
    lt_min hδn (lt_min hδa (lt_min hδm hδe)), (min_le_left _ _).trans hδn₁, ?_⟩
  intro ε hε D k
  have hεn := hε.trans (min_le_left δn _)
  have hεa := (hε.trans (min_le_right δn _)).trans (min_le_left δa _)
  have hεme := (hε.trans (min_le_right δn _)).trans (min_le_right δa _)
  specialize hmass ε (hεme.trans (min_le_left δm δe))
  specialize henergy ε (hεme.trans (min_le_right δm δe))
  obtain ⟨T, hT, hpin⟩ := havg ε hεa
  let S : Matrix (FreeMinimum D) (FreeMinimum D) ℝ :=
    (leafStiffness ps ρ ends (κ ε)).submatrix Subtype.val Subtype.val
  let m (v : FreeMinimum D) := minimumBallMass A v.val ε
  let ν := (leafSpectrum A ps ρ ends (κ ε) D ε).get k
  let slot : ℕ+ := ⟨k.val + 1, Nat.succ_pos _⟩
  obtain ⟨⟨E, hE⟩, _, hm, hlen, _, _, heig⟩ := leaf_pencil_minmax A ps ρ ends (κ ε) D ε
  have hslot : (slot : ℕ) ≤ (minima U).card - D.card :=
    hlen ▸ Nat.succ_le_of_lt k.isLt
  have hminmax : Spectral.pencilMinmax S m (slot : ℕ) = ν := (heig k).2.2.2
  have hgraph (x : FreeMinimum D → ℝ) : Spectral.pencilRayleigh S m x =
      leafEnergy ps ρ ends (κ ε) (extendFreeMinimum D x) /
        leafMassPair A ε (extendFreeMinimum D x) (extendFreeMinimum D x) := by
    rw [Spectral.pencilRayleigh, leafMassPair_extendFreeMinimum,
      (leaf_forms_eq A ps ρ ends (κ ε) D ε 0 x).2.2.1]
  have hκpos (z : SeparatingSaddle U) : 0 < κ ε z := by
    obtain ⟨q, hq⟩ := hκ ε z
    obtain ⟨_, _, _, _, hpos, _, _, hunique⟩ :=
      localSaddleConductance_existsUnique (B.boxes z) ε
    exact (hunique q (κ ε z) hq).1.symm ▸ hpos
  have hpencil (V : Submodule ℝ (FreeMinimum D → ℝ)) : 0 ≤ Spectral.pencilSup S m V := by
    apply Real.sSup_nonneg
    rintro _ ⟨x, _, rfl⟩
    rw [hgraph, leafMassPair_extendFreeMinimum,
      (leaf_forms_eq A ps ρ ends (κ ε) D ε (extendFreeMinimum D x) x).2.1]
    exact div_nonneg (Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hκpos z.val).le (sq_nonneg _))
      (Finset.sum_nonneg fun v _ => mul_nonneg (hm v).le (sq_nonneg _))
  have hν : 0 ≤ ν := by
    rw [← hminmax]
    apply Real.sInf_nonneg
    rintro _ ⟨V, _, rfl⟩
    exact hpencil V
  let a := Ce * Real.exp (-ce / (ε : ℝ))
  let b := Cm * Real.exp (-cm / (ε : ℝ))
  have ha : 0 ≤ a := mul_nonneg hCe.le (Real.exp_pos _).le
  have hb : 0 ≤ b := mul_nonneg hCm.le (Real.exp_pos _).le
  let F := (1 + a) * (1 + b)
  have hF : 0 < F := mul_pos (add_pos_of_pos_of_nonneg one_pos ha)
    (add_pos_of_pos_of_nonneg one_pos hb)
  have hdecay (r : ℝ) (hr : c ≤ r) : Real.exp (-r / (ε : ℝ)) ≤ Real.exp (-c / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)
  have herr : a + b ≤ (Ce + Cm) * Real.exp (-c / (ε : ℝ)) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hdecay ce (min_le_left _ _)) hCe.le)
      (mul_le_mul_of_nonneg_left (hdecay cm (min_le_right _ _)) hCm.le)
  have hfactor : 1 - (Ce + Cm) * Real.exp (-c / (ε : ℝ)) ≤ 1 / F := by
    apply (le_div_iff₀ hF).mpr
    calc
      _ ≤ (1 - (a + b)) * F := mul_le_mul_of_nonneg_right (sub_le_sub_left herr 1) hF.le
      _ ≤ 1 := by
        dsimp only [F]
        nlinarith only [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb,
          mul_nonneg (add_nonneg ha hb) (mul_nonneg ha hb)]
  change (1 - (Ce + Cm) * Real.exp (-c / (ε : ℝ))) * ν ≤ minmaxValue A D ε slot
  apply le_of_forall_pos_le_add
  intro η hη
  let τ := min η (A₀ / 2 * Real.exp (-α / (ε : ℝ)))
  have hτ : 0 < τ := lt_min hη (mul_pos (half_pos hA₀) (Real.exp_pos _))
  obtain ⟨W, hdim, hW, hsup, hceiling⟩ := hnear ε hεn D slot hslot τ hτ (min_le_right _ _)
  obtain ⟨_, hquot, _, _⟩ := hierarchy_minmax_real_infimum A D ε slot
  have hquotient (f : W) (hf : f ≠ 0) (g : Spectral.VectorL2 U ε)
      (hg : Spectral.DirichletGradient U ε (pinnedBalls A D) f.val g) :
      Spectral.rayleighValue U ε f.val g ≤ sSup (continuumQuotientSet A D ε W) :=
    le_csSup (hquot W hdim hW).2.1
      ⟨f.val, f.property, fun h => hf (Subtype.ext h), g, hg, rfl⟩
  have hW₀ : W ≤ pinnedFormDomain U ε ∅ := by
    intro f hf
    obtain ⟨g, hg⟩ := hW hf
    exact ⟨g, hg.1, Filter.Eventually.of_forall fun _ hx => hx.elim⟩
  let T₀ := T.comp (Submodule.inclusion hW₀)
  let Tpin := T₀.codRestrict (pinnedLeafSpace D) fun f => by
    apply LinearMap.mem_ker.mpr
    funext j
    exact hpin D (Submodule.inclusion hW₀ f) (hW f.property) j.val j.property
  let R := E.symm.toLinearMap.comp Tpin
  have havg (f : W) : extendFreeMinimum D (R f) = minimumAverages (U := U) L hL ε f.val := by
    rw [← hE, show E (R f) = Tpin f from E.apply_symm_apply _]
    exact hT (Submodule.inclusion hW₀ f)
  have hmassPos (f : W) (hf : f ≠ 0) : 0 < Spectral.massSq U ε f.val := by
    rw [Spectral.massSq_eq_integral]
    exact Spectral.Analytic.integral_sq_pos _ _ (fun h => hf (Subtype.ext h))
  have hcontrol (f : W) (hf : f ≠ 0) (g : Spectral.VectorL2 U ε)
      (hg : Spectral.DirichletGradient U ε (pinnedBalls A D) f.val g) :
      Spectral.massSq U ε f.val ≤ (1 + b) *
        leafMassPair A ε (extendFreeMinimum D (R f)) (extendFreeMinimum D (R f)) := by
    have hq := hquotient f hf g hg
    rw [Spectral.rayleighValue_eq] at hq
    have hcone := (div_le_iff₀ (hmassPos f hf)).mp (hq.trans hceiling)
    rw [Spectral.formEnergy_eq_gibbsEnergy, Spectral.massSq_eq_integral] at hcone
    have hrep := ((weighted_ae_and_pinned_representatives U ε (pinnedBalls A D)).2.1 _ _).mp hg
    have h := (abs_le.mp (hmass f.val g hrep.1 hcone)).2
    rw [havg, Spectral.massSq_eq_integral, add_mul, one_mul]
    exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)
  have hinj : Function.Injective R := (injective_iff_map_eq_zero R).mpr fun f hz => by
    by_contra hf
    obtain ⟨g, hg⟩ := hW f.property
    have h := (hmassPos f hf).trans_le (hcontrol f hf g hg)
    simp only [hz, map_zero, leafMassPair, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    exact (lt_irrefl 0) h
  let V := R.range
  have hdimV : Module.finrank ℝ V = (slot : ℕ) :=
    (LinearMap.finrank_range_of_inj hinj).trans hdim
  have hdimVpos : 0 < Module.finrank ℝ V := hdimV.symm ▸ slot.property
  have hV : V ≠ ⊥ := mt Submodule.finrank_eq_zero.mpr hdimVpos.ne'
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hle : ν ≤ Spectral.pencilSup S m V := by
    rw [← hminmax]
    refine csInf_le ⟨0, ?_⟩ ⟨V, hdimV, rfl⟩
    rintro _ ⟨X, _, rfl⟩
    exact hpencil X
  have hsupV : Spectral.pencilSup S m V ≤ F * sSup (continuumQuotientSet A D ε W) := by
    unfold Spectral.pencilSup
    refine csSup_le ⟨Spectral.pencilRayleigh S m x, x, ⟨hx, hx₀⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨⟨f, rfl⟩, hf⟩, rfl⟩
    have hf₀ : f ≠ 0 := fun h => hf (h ▸ R.map_zero)
    obtain ⟨g, hg⟩ := hW f.property
    have hmass := hcontrol f hf₀ g hg
    let M := leafMassPair A ε (extendFreeMinimum D (R f)) (extendFreeMinimum D (R f))
    have hM : 0 < M := pos_of_mul_pos_right ((hmassPos f hf₀).trans_le hmass)
      (add_nonneg zero_le_one hb)
    have hg₀ : 0 ≤ Spectral.formEnergy U ε g := by
      rw [Spectral.formEnergy_eq_gibbsEnergy]
      exact Spectral.gibbsEnergy_self_nonneg U ε _
    have hrep := ((weighted_ae_and_pinned_representatives U ε (pinnedBalls A D)).2.1 _ _).mp hg
    have henergy := henergy f.val g hrep.1
    rw [← havg f, ← Spectral.formEnergy_eq_gibbsEnergy] at henergy
    rw [hgraph]
    calc
      _ ≤ ((1 + a) * Spectral.formEnergy U ε g) / M :=
        div_le_div_of_nonneg_right henergy hM.le
      _ ≤ F * Spectral.rayleighValue U ε f.val g := by
        rw [Spectral.rayleighValue_eq, ← mul_div_assoc]
        apply (div_le_div_iff₀ hM (hmassPos f hf₀)).mpr
        calc
          _ ≤ ((1 + a) * Spectral.formEnergy U ε g) * ((1 + b) * M) :=
            mul_le_mul_of_nonneg_left hmass (mul_nonneg (add_nonneg zero_le_one ha) hg₀)
          _ = _ := by dsimp only [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hquotient f hf₀ g hg) hF.le
  calc
    _ ≤ (1 / F) * ν := mul_le_mul_of_nonneg_right hfactor hν
    _ = ν / F := by rw [one_div, inv_mul_eq_div]
    _ ≤ sSup (continuumQuotientSet A D ε W) := (div_le_iff₀ hF).mpr
      ((hle.trans hsupV).trans_eq (mul_comm _ _))
    _ ≤ minmaxValue A D ε slot + η := hsup.le.trans (add_le_add_right (min_le_left _ _) _)

/-- The exact leaf pencil compares with all low continuum slots, uniformly in the pins,
with a positive gap at the first missing slot. -/
theorem continuum_leaf_pencil_comparison {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (ps : Finset (Merger U))
    (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ C c c₀ δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < c₀ ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ D : Pins U,
        (leafSpectrum A ps ρ ends (κ ε) D ε).length = (minima U).card - D.card ∧
        (∀ k : Fin (leafSpectrum A ps ρ ends (κ ε) D ε).length,
          (1 - C * Real.exp (-c / ε)) * (leafSpectrum A ps ρ ends (κ ε) D ε).get k ≤
            minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ ∧
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ ≤
            (1 + C * Real.exp (-c / ε)) * (leafSpectrum A ps ρ ends (κ ε) D ε).get k) ∧
        c₀ ≤ minmaxValue A D ε ⟨(minima U).card - D.card + 1, Nat.succ_pos _⟩ := by
  obtain ⟨Cu, cu, δu, hCu, hcu, hδu, hδu₁, hupper⟩ :=
    leaf_pencil_minmax_upper B ps complete ρ ends κ hκ
  obtain ⟨Cl, cl, δl, hCl, hcl, hδl, _, hlower⟩ :=
    leaf_pencil_minmax_lower B ps complete ρ ends κ hκ
  obtain ⟨_, _, c₀, δg, hc₀, hδg, _, hgap⟩ := hierarchy_first_missing_slot_gap A
  let C := Cu + Cl
  let c := min cu cl
  refine ⟨C, c, c₀, min δu (min δl δg), add_pos hCu hCl, lt_min hcu hcl, hc₀,
    lt_min hδu (lt_min hδl hδg), (min_le_left _ _).trans hδu₁, ?_⟩
  intro ε hε D
  have hεu := hε.trans (min_le_left δu _)
  have hεlg := hε.trans (min_le_right δu _)
  obtain ⟨_, _, _, hlen, _⟩ := leaf_pencil_minmax A ps ρ ends (κ ε) D ε
  refine ⟨hlen, ?_, (hgap ε (hεlg.trans (min_le_right δl δg)) D).2⟩
  have hdecay (r : ℝ) (hr : c ≤ r) :
      Real.exp (-r / (ε : ℝ)) ≤ Real.exp (-c / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)
  have hCuC : Cu ≤ C := le_add_of_nonneg_right hCl.le
  have hClC : Cl ≤ C := le_add_of_nonneg_left hCu.le
  have heu : Cu * Real.exp (-cu / (ε : ℝ)) ≤ C * Real.exp (-c / ε) :=
    mul_le_mul hCuC (hdecay cu (min_le_left _ _)) (Real.exp_pos _).le
      (add_pos hCu hCl).le
  have hel : Cl * Real.exp (-cl / (ε : ℝ)) ≤ C * Real.exp (-c / ε) :=
    mul_le_mul hClC (hdecay cl (min_le_right _ _)) (Real.exp_pos _).le
      (add_pos hCu hCl).le
  intro k
  have hu := (hupper ε hεu D k).2
  have hl := hlower ε (hεlg.trans (min_le_left δl δg)) D k
  have hnonneg : 0 ≤ (leafSpectrum A ps ρ ends (κ ε) D ε).get k := by
    apply nonneg_of_mul_nonneg_right
      (show 0 ≤ (Cl * Real.exp (-cl / (ε : ℝ)) + Cu * Real.exp (-cu / ε)) *
        (leafSpectrum A ps ρ ends (κ ε) D ε).get k from by linarith only [hl, hu])
      (add_pos (mul_pos hCl (Real.exp_pos _)) (mul_pos hCu (Real.exp_pos _)))
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hel 1) hnonneg).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (add_le_add_right heu 1) hnonneg)⟩

end EyringKramer.Multiwell.Hierarchy
