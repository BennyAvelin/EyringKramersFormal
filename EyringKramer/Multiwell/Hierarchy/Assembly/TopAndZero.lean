/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Analytic.PinnedEnergySpace
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
public import EyringKramer.Multiwell.Hierarchy.Network.TopPencil
import EyringKramer.Multiwell.Hierarchy.Assembly.OrderedComparison
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Comparison.Minmax
import EyringKramer.Multiwell.Hierarchy.Network.LeafPencils
import EyringKramer.Multiwell.Hierarchy.Network.ExactRootBlocks
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # The top pencil, the one-leaf spectrum and the unpinned Dirichlet kernel -/

public noncomputable section

open MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

private theorem top_merge_relative (a b rest : List ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hhalf : r ≤ 1 / 2)
    (hb : ∀ x ∈ b, 0 ≤ x) (hrest : ∀ x ∈ rest, 0 ≤ x)
    (hp : List.Forall₂ (fun x y => |x - y| ≤ r * y) a b) :
    ∃ h : ((a ++ rest).mergeSort (· ≤ ·)).length =
        ((b ++ rest).mergeSort (· ≤ ·)).length,
      ∀ k : Fin ((b ++ rest).mergeSort (· ≤ ·)).length,
        |((a ++ rest).mergeSort (· ≤ ·)).get ⟨k.val, h.symm ▸ k.isLt⟩ -
          ((b ++ rest).mergeSort (· ≤ ·)).get k| ≤
            r * ((b ++ rest).mergeSort (· ≤ ·)).get k := by
  have hsame : List.Forall₂ (fun x y => |x - y| ≤ r * y) rest rest :=
    List.forall₂_same.mpr fun x hx => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hr (hrest x hx)
  have hpair := List.rel_append hp hsame
  have hb' : ∀ x ∈ b ++ rest, 0 ≤ x := fun x hx =>
    (List.mem_append.mp hx).elim (hb x) (hrest x)
  have ha' : ∀ x ∈ a ++ rest, 0 ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjb : j < (b ++ rest).length := hpair.length_eq ▸ hj
    have hbound := (abs_le.mp (hpair.get hj hjb)).1
    have hpos := hb' _ (List.get_mem _ ⟨j, hjb⟩)
    have hmul := mul_nonneg (show 0 ≤ 1 - r by linarith only [hhalf]) hpos
    simp only [List.get_eq_getElem] at hbound hmul
    nlinarith only [hbound, hmul]
  obtain ⟨h, hs⟩ := sorted_multiplicative_bounds (a ++ rest) (b ++ rest)
    hpair.length_eq (1 - r) (1 + r) ha' hb' (fun k => by
      have hh := abs_le.mp (hpair.get (hpair.length_eq.symm ▸ k.isLt) k.isLt)
      constructor <;> linarith only [hh.1, hh.2])
  exact ⟨h, fun k => abs_le.mpr
    ⟨by linarith only [(hs k).1], by linarith only [(hs k).2]⟩⟩

open Classical in
private theorem top_tagged_physical_nonneg {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (D : Pins U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ) (ps : Finset (Merger U))
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∀ x ∈ (taggedPositiveRoots A D ε κ ps hR).map
      (fun p => Real.exp (-p.1 / ε) * p.2), 0 ≤ x := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨P, _, hp⟩ := Multiset.mem_bind.mp hp
  obtain ⟨b, _, hp⟩ := Multiset.mem_bind.mp hp
  obtain ⟨ν, hν, heq⟩ := Multiset.mem_map.mp hp
  subst p
  exact (mul_pos (Real.exp_pos _) (Multiset.mem_filter.mp hν).2).le

open Classical in
private theorem top_pool_split {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ε : Spectral.Noise) (P : Merger U) :
    let scaled := fun qs => (taggedPositiveRoots A ∅ ε (κ ε) qs (hR ε ∅)).map
      (fun p => Real.exp (-p.1 / ε) * p.2)
    pooledSpectrum B ∅ ε ps complete (κ ε) (hκ ε) (hR ε ∅) =
      ((0 :: (scaled {P}).sort) ++ (scaled (ps.erase P)).sort).mergeSort (· ≤ ·) := by
  intro scaled
  have hps := congrArg Finset.val (Finset.insert_erase (complete P)).symm
  rw [Finset.insert_val_of_notMem (Finset.notMem_erase P ps)] at hps
  have hsplit : scaled ps = scaled {P} + scaled (ps.erase P) := by
    dsimp only [scaled, taggedPositiveRoots]
    rw [hps, Multiset.cons_bind, Multiset.map_add]
    simp only [Finset.singleton_val, Multiset.singleton_bind]
  have hpool : pooledSpectrum B ∅ ε ps complete (κ ε) (hκ ε) (hR ε ∅) =
      0 :: (scaled ps).sort := by
    have h := pooled_spectrum_eq_sorted_tagged B ∅ ε (κ ε) (hκ ε) ps complete (hR ε ∅)
    rw [zeroSlot_empty] at h
    exact h
  have hsort : (0 ::ₘ scaled ps).sort = 0 :: (scaled ps).sort :=
    Multiset.sort_cons 0 (scaled ps) (· ≤ ·)
      (top_tagged_physical_nonneg A ∅ ε (κ ε) ps (hR ε ∅))
  rw [hpool, ← hsort, hsplit]
  change _ = (Multiset.sort (↑((0 :: (scaled {P}).sort) ++
    (scaled (ps.erase P)).sort) : Multiset ℝ))
  congr 1
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.sort_eq, Multiset.cons_add]

open Classical in
/-- The full top pencil may replace its grouped roots and the unique zero in the pool. -/
theorem top_pencil_comparison {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    let tagged := fun ps ε D => taggedPositiveRoots A D ε (κ ε) ps (hR ε D)
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ → ∀ P : Merger U,
        2 ≤ (minima U).card → (∀ m : Minimum U, ∃ v ∈ P.children, m.val ∈ v) →
        let f := (Spectral.pencilPolynomial (mergerLaplacian P (fun z => κ ε z.val))
          (fun v => childMass A P v ε)).roots
        let F := fullChildSpectrum A P ε (κ ε)
        let L := 0 :: ((tagged ({P} : Finset (Merger U)) ε ∅).map
          (fun (s, ν) => Real.exp (-s / ε) * ν)).sort
        (∃ h : L.length = F.length, ∀ k : Fin L.length,
          |F.get ⟨k.val, h ▸ k.isLt⟩ - L.get k| ≤
            Ccmp * Real.exp (-c / ε) * L.get k) ∧
        let rest := (tagged (ps.erase P) ε ∅).map
          (fun (s, ν) => Real.exp (-s / ε) * ν)
        let top := (f + rest).sort
        top.length = (minima U).card ∧ ∀ k : Fin top.length,
          |minmaxValue A ∅ ε ⟨k.val + 1, Nat.succ_pos _⟩ - top.get k| ≤
            Ccmp * Real.exp (-c / ε) * top.get k := by
  intro tagged
  obtain ⟨Ct, ct, δt, hCt, hct, hδt, hδt₁, htop⟩ :=
    top_child_spectrum_relative_to_groups A B κ hκ hR
  obtain ⟨_, δo, Co, co, _, hδo, _, hCo, hco, hordered⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  let Ccmp := 2 * (Co + Ct)
  let c := min ct co
  have hCcmp : 0 < Ccmp := mul_pos (by norm_num) (add_pos hCo hCt)
  have hCtC : Ct ≤ Ccmp := by dsimp only [Ccmp]; linarith only [hCo, hCt]
  refine ⟨min (min δt δo) (ct / (2 * Ct)), Ccmp, c,
    lt_min (lt_min hδt hδo) (div_pos hct (mul_pos (by norm_num) hCt)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδt₁),
    hCcmp, lt_min hct hco, ?_⟩
  intro ε hε P hn hcover f F L
  have hεt : (ε : ℝ) ≤ δt :=
    hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεo : (ε : ℝ) ≤ δo :=
    hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεsmall : (ε : ℝ) ≤ ct / (2 * Ct) := hε.trans (min_le_right _ _)
  have hcover' : mergerLeaves P = Set.univ := Set.eq_univ_of_forall hcover
  obtain ⟨hlocal, hslots⟩ := htop ε hεt P hn hcover'
  let r := Ct * Real.exp (-ct / (ε : ℝ))
  have hr : 0 ≤ r := (mul_pos hCt (Real.exp_pos _)).le
  have hhalf : r ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num) hCt)).mp hεsmall
    calc
      r ≤ Ct * ((ε : ℝ) / ct) := by
        simpa only [r, Nat.factorial_one, Nat.cast_one, pow_one, one_div_div, neg_div] using
          mul_le_mul_of_nonneg_left
            (TauCeti.exp_neg_le_factorial_div_pow (div_pos hct ε.property.1) 1) hCt.le
      _ = ((ε : ℝ) * Ct) / ct := by ring
      _ ≤ 1 / 2 := (div_le_iff₀ hct).mpr (by linarith only [hmul])
  have hL : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact top_tagged_physical_nonneg A ∅ ε (κ ε) {P} (hR ε ∅) x
        ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hrate {s : ℝ} (hs : c ≤ s) :
      Real.exp (-s / (ε : ℝ)) ≤ Real.exp (-c / (ε : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hs) ε.property.1.le)
  have hlocalrate : Ct * Real.exp (-ct / (ε : ℝ)) ≤
      Ccmp * Real.exp (-c / (ε : ℝ)) :=
    (mul_le_mul_of_nonneg_left (hrate (min_le_left _ _)) hCt.le).trans
      (mul_le_mul_of_nonneg_right hCtC (Real.exp_pos _).le)
  refine ⟨⟨hlocal, fun k => (hslots k).trans
    (mul_le_mul_of_nonneg_right hlocalrate (hL _ (List.get_mem _ k)))⟩, ?_⟩
  intro rest top
  let old := pooledSpectrum B ∅ ε ps complete (κ ε) (hκ ε) (hR ε ∅)
  have hrest : ∀ x ∈ rest.sort, 0 ≤ x := fun x hx =>
    top_tagged_physical_nonneg A ∅ ε (κ ε) (ps.erase P) (hR ε ∅) x
      ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hp : List.Forall₂ (fun x y => |x - y| ≤ r * y) F L := by
    apply List.forall₂_of_length_eq_of_get hlocal.symm
    intro j _ hj
    exact hslots ⟨j, hj⟩
  have hmerged := top_merge_relative F L rest.sort r hr hhalf hL hrest hp
  have hnew : (F ++ rest.sort).mergeSort (· ≤ ·) = top := by
    change (↑(F ++ rest.sort) : Multiset ℝ).sort = (f + rest).sort
    congr 1
    simp only [← Multiset.coe_add, F, fullChildSpectrum, Multiset.sort_eq, f]
  have hold : (L ++ rest.sort).mergeSort (· ≤ ·) = old :=
    (top_pool_split A B κ hκ hR ps complete ε P).symm
  rw [hnew, hold] at hmerged
  obtain ⟨hlen, hreplace⟩ := hmerged
  obtain ⟨_, holdlen, hcompare⟩ := hordered ∅ ε hεo
  refine ⟨hlen.trans (by simpa only [Finset.card_empty, Nat.sub_zero] using holdlen), ?_⟩
  intro k
  let j : Fin old.length := ⟨k.val, hlen ▸ k.isLt⟩
  have hrep : |top.get k - old.get j| ≤ r * old.get j := hreplace j
  have hcont := (hcompare j).1
  have hpos : 0 ≤ old.get j := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans hcont) (mul_pos hCo (Real.exp_pos _))
  have htwice : old.get j ≤ 2 * top.get k := by
    have hh := mul_le_mul_of_nonneg_right hhalf hpos
    linarith only [(abs_le.mp hrep).1, hh]
  calc
    _ ≤ |minmaxValue A ∅ ε ⟨k.val + 1, Nat.succ_pos _⟩ - old.get j| +
        |old.get j - top.get k| := abs_sub_le _ _ _
    _ ≤ Co * Real.exp (-co / ε) * old.get j +
        Ct * Real.exp (-ct / ε) * old.get j :=
      add_le_add hcont ((abs_sub_comm _ _).le.trans hrep)
    _ ≤ Co * Real.exp (-c / ε) * old.get j +
        Ct * Real.exp (-c / ε) * old.get j :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrate (min_le_right _ _)) hCo.le) hpos)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrate (min_le_left _ _)) hCt.le) hpos)
    _ = (Co + Ct) * Real.exp (-c / ε) * old.get j := by ring
    _ ≤ (Co + Ct) * Real.exp (-c / ε) * (2 * top.get k) :=
      mul_le_mul_of_nonneg_left htwice
        (mul_nonneg (add_pos hCo hCt).le (Real.exp_pos _).le)
    _ = Ccmp * Real.exp (-c / ε) * top.get k := by dsimp only [Ccmp]; ring

/-- With one minimum, the merger set is empty and the unpinned pool is a single zero. -/
theorem one_leaf_pool {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (hn : (minima U).card = 1) :
    ps = ∅ ∧ ∀ ε : Spectral.Noise,
      (fun ε D => pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)) ε ∅ = [0] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsingle⟩ := mergerTree U
  let : IsEmpty (Merger U) := hsingle hn
  have hps : ps = ∅ := Finset.eq_empty_of_isEmpty ps
  have hval : ps.val = 0 := congrArg Finset.val hps
  refine ⟨hps, fun ε => ?_⟩
  simp only [pooledSpectrum, ite_true, hval, Multiset.zero_bind, Multiset.sort_zero,
    List.append_nil]

/-- With no pins, zero energy is equivalent to an almost everywhere constant value. -/
theorem unpinned_zero_energy_constants {d : ℕ} (U : MorsePotential d) :
    ∀ ε : Spectral.Noise, let μ := gibbs U.U ε;
      (∃ f : Spectral.ScalarL2 U ε,
        Spectral.DirichletGradient U ε ∅ f 0 ∧ f ≠ 0 ∧ ∀ᵐ x ∂μ, f x = 1) ∧
      ∀ (f : Spectral.ScalarL2 U ε) (g : Spectral.VectorL2 U ε),
        Spectral.DirichletGradient U ε ∅ f g →
          (g = 0 ↔ (∃ a : ℝ, ∀ᵐ x ∂μ, f x = a)) ∧
          (Spectral.formEnergy U ε g = 0 ↔ g = 0) := by
  intro ε
  obtain ⟨_, _, _, hconstants⟩ := constant_weighted_pair U
  obtain ⟨_, _, hconst, fone, hne, hone, hae, _⟩ := hconstants ε
  refine ⟨⟨fone, hone, hne, hae⟩, ?_⟩
  intro f g hfg
  obtain ⟨hnull, hpair, _⟩ := weighted_ae_and_pinned_representatives U ε ∅
  obtain ⟨G, ⟨hG, hE⟩, _⟩ := pinnedFormDomain_gradient U ε ∅
  let F : pinnedFormDomain U ε ∅ := ⟨f, g, hfg⟩
  have hgG : g = G F := (hG F g).mp hfg
  have hz : (fun x => (0 : Spectral.VectorL2 U ε) x) =ᵐ[volume]
      (0 : Spectral.Point d → Spectral.Point d) :=
    (hnull _).mp (Lp.coeFn_zero _ _ _)
  constructor
  · constructor
    · intro hg
      have hweak := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hpair f g |>.mp hfg).1.1
      have hder : TauCeti.HasWeakFDerivOn volume ⊤ (fun x => f x) 0 := by
        apply hweak.congr_ae_deriv
        rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
        filter_upwards [hg ▸ hz] with x hx
        simp only [hx, Pi.zero_apply, map_zero]
      obtain ⟨a, ha⟩ := hder.exists_ae_eq_const isPreconnected_univ
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at ha
      exact ⟨a, (hnull _).mpr ha⟩
    · rintro ⟨a, ha⟩
      have ha' : (fun x => f x) =ᵐ[volume] (fun _ => a) := (hnull _).mp ha
      have hzero : Spectral.DirichletGradient U ε ∅ f 0 := by
        refine ⟨(hconst a).1.congr_ae ha'.symm hz.symm, ?_⟩
        exact ae_of_all _ fun _ hx => hx.elim
      exact hgG.trans ((hG F 0).mp hzero).symm
  · rw [hgG, hE F]
    simp only [mul_eq_zero, ne_of_gt ε.property.1, false_or, sq_eq_zero_iff,
      norm_eq_zero]

private theorem unpinned_first_minmax_eq_zero {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (ε : Spectral.Noise) : minmaxValue A ∅ ε 1 = 0 := by
  obtain ⟨⟨f, hf, hfne, hfone⟩, hkernel⟩ := unpinned_zero_energy_constants U ε
  obtain ⟨hne, _, hnonneg, hinf⟩ := hierarchy_minmax_real_infimum A ∅ ε 1
  have hballs : pinnedBalls A ∅ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
      let ⟨m, hm, _⟩ := mem_pinnedBalls.mp hx
      Finset.notMem_empty m hm
  let W := Submodule.span ℝ ({f} : Set (Spectral.ScalarL2 U ε))
  have hdim : Module.finrank ℝ W = 1 := finrank_span_singleton hfne
  have hW : W ≤ pinnedFormDomain U ε (pinnedBalls A ∅) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨0, hballs.symm ▸ hf⟩
  rw [hinf]
  refine le_antisymm ((csInf_le ⟨0, hnonneg⟩ ⟨W, hdim, hW, rfl⟩).trans ?_)
    (le_csInf hne hnonneg)
  obtain ⟨hqne, _, _⟩ := pinned_trial_quotient_bounded A ∅ ε W hW (hdim.symm ▸ Nat.one_pos)
  refine csSup_le hqne ?_
  rintro q ⟨u, hu, _, g, hg, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have ha : ∀ᵐ x ∂gibbs U.U ε, (a • f) x = a := by
    filter_upwards [Lp.coeFn_smul a f, hfone] with x hx hxone
    simpa only [Pi.smul_apply, smul_eq_mul, hxone, mul_one] using hx
  have hg' : Spectral.DirichletGradient U ε ∅ (a • f) g := hballs ▸ hg
  have hgzero := (hkernel _ _ hg').1.mpr ⟨a, ha⟩
  rw [Spectral.rayleighValue_eq, (hkernel _ _ hg').2.mpr hgzero, zero_div]

/-- The first unpinned variational value vanishes, and every later value is positive
for sufficiently small noise. With one minimum, the pooled list is exactly `[0]`. -/
theorem unpinned_simple_zero {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    let Λ := fun ε D => pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D);
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
        minmaxValue A ∅ ε 1 = 0 ∧ (∀ k : ℕ+, 1 < k → 0 < minmaxValue A ∅ ε k) ∧
        ((minima U).card = 1 → ps = ∅ ∧ Λ ε ∅ = [0]) := by
  obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
  let ends := fun P : Merger U => MergerEndpoints.canonical P
  obtain ⟨C, c, c₀, δ, hC, hc, hc₀, hδ, hδ₁, hcompare⟩ :=
    continuum_leaf_pencil_comparison B ps complete ρ ends κ (fun ε z => (hκ ε z).1)
  refine ⟨min δ (c / C), lt_min hδ (div_pos hc hC), (min_le_left _ _).trans hδ₁, ?_⟩
  intro ε hε
  refine ⟨unpinned_first_minmax_eq_zero A ε, ?_, fun hn => ?_⟩
  · obtain ⟨_, hslots, hgap⟩ := hcompare ε (hε.trans (min_le_left _ _)) ∅
    obtain ⟨_, _, hlen, _, _, hpositive⟩ :=
      leaf_pencil_kernel A B ps complete ρ ends ε (κ ε) (hκ ε)
    intro k hk
    have hk' : 1 < (k : ℕ) := hk
    by_cases h : (k : ℕ) ≤ (minima U).card
    · have hsmall := hε.trans (min_le_right δ (c / C))
      have hratio : C ≤ c / (ε : ℝ) := (le_div_iff₀ ε.property.1).mpr
        (mul_comm (ε : ℝ) C ▸ (le_div_iff₀ hC).mp hsmall)
      have hfactor : 0 < 1 - C * Real.exp (-c / (ε : ℝ)) := by
        rw [sub_pos, neg_div, Real.exp_neg, ← div_eq_mul_inv,
          div_lt_iff₀ (Real.exp_pos _), one_mul]
        exact (hratio.trans_lt (lt_add_one _)).trans_le (Real.add_one_le_exp _)
      let i : Fin (leafSpectrum A ps ρ ends (κ ε) ∅ ε).length :=
        ⟨(k : ℕ) - 1, by rw [hlen]; omega⟩
      have hi : 0 < i.val := by dsimp [i]; omega
      have hslot : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) = k := by
        apply Subtype.ext
        change (k : ℕ) - 1 + 1 = (k : ℕ)
        omega
      exact hslot ▸ (mul_pos hfactor (hpositive i hi)).trans_le (hslots i).1
    · have hle :
          (⟨(minima U).card - (∅ : Pins U).card + 1, Nat.succ_pos _⟩ : ℕ+) ≤ k := by
        change (minima U).card - (∅ : Pins U).card + 1 ≤ (k : ℕ)
        rw [Finset.card_empty, Nat.sub_zero]
        omega
      exact hc₀.trans_le (hgap.trans (hierarchy_minmax_mono A ∅ ε hle))
  · obtain ⟨hps, hpool⟩ := one_leaf_pool U A B κ hκ hR ps complete hn
    exact ⟨hps, hpool ε⟩

end EyringKramer.Multiwell.Hierarchy

end
