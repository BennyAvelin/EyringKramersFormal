/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ReducedStiffness
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMass
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ThermalScale
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.TieCorrectedMinima

import EyringKramer.Multiwell.Hierarchy.Absorption.OrderedSlots
import EyringKramer.Multiwell.Hierarchy.Assembly.Witnesses
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleBoxes

/-! # Absorption at deeper labels and at tied bottoms -/

open Set Matrix
open EyringKramer EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy

public noncomputable section

namespace EyringKramer.Provider.Multiwell.Hierarchy

open Classical in
/-- Saddle-box families exist. Each admits attained positive conductances and invertible relay
blocks for every allowed noise, pin set, merger and available bottom.

At each realized finite depth `s`, let `q` count the minima of depth `s` and let `D` pin the
strictly deeper minima. The first `q` Dirichlet values for `D` approximate the sorted block of
`q` positive reduced roots at depth `s`, each multiplied by `exp(-s / ε)`. There exist
positive constants and a small-noise window on which these `q` Dirichlet values match the
`q` unpinned slots after `D.card` with exponentially small relative error exactly when no
merger ties at `s`. This equivalence has its own existential bounds at each depth.

For a tied merger, the inherited bottom has the same active and relay sets and exact roots as
with only its inherited minimum pinned. Its sorted positive roots embed in the depth block,
and their scaled values approximate the corresponding Dirichlet slots. If `D'` removes the
tied inherited minima from `D`, the `q` slots for `D'` after `(D \ D').card` approximate
the `q` unpinned slots after `D.card`.

For each bottom `b` available at an unpinned merger of height `H`, pinning all minima of
potential strictly below `b` preserves the bottom, active and relay sets, and exact roots.
Ordered sublists of the pinned and unpinned low continuum values both approximate the sorted
positive roots multiplied by `exp(-(H - b) / ε)`. For the fixed box family and conductances,
the depth-block, tied-slot, tie-corrected and lower-potential sublist bounds share positive
constants `Ccmp` and `c` and a window `0 < ε ≤ ε₀ ≤ 1`, with error at most
`Ccmp * exp(-c / ε)` times the reference value. -/
theorem absorptionAndTies {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (M : MergerLabelling U) :
  Nonempty (SaddleBoxFamily A) ∧ ∀ B : SaddleBoxFamily A,
  let Noise := Ioc (0 : ℝ) 1
  let Pins := Finset ↥(minima U)
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  let n := (minima U).card
  let value := fun (D : Pins) (ε : Noise) (k : ℕ+) =>
    minmaxValue A D ε k
    ∃ Pset : Finset (Merger U), (∀ P, P ∈ Pset) ∧
    ∃ (κ : Noise → Saddle → ℝ),
      (∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) ∧
      let C := fun (ε : Noise) (P : Merger U) =>
        mergerLaplacian P (fun z => κ ε z.val / thermalScale d P.val.1 ε)
      ∃ (hR : ∀ (ε : Noise) (D : Pins) (P : Merger U)
          (b : ↥(availableBottoms D P)),
          IsUnit ((C ε P).submatrix
            (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
        let roots := fun (ε : Noise) (D : Pins) (P : Merger U)
            (b : ↥(availableBottoms D P)) =>
          (Spectral.pencilPolynomial (reducedStiffness D P b (C ε P) (hR ε D P b))
            (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots
        ∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
        (∀ s : ℝ, (∃ m, depth M m = (s : WithTop ℝ)) →
          let D := deeperMinima M s
          let D' := tieCorrectedMinima M s
          let l := D.card
          let q := (Finset.univ.filter fun m : ↥(minima U) =>
            depth M m = (s : WithTop ℝ)).card
          let r := (D \ D').card
          let block := fun ε : Noise => (Pset.val.bind fun P =>
            ((availableBottoms D P).attach.filter (fun b => P.val.1 - b.val = s)).val.bind
              fun b => (roots ε D P b).filter (0 < ·)).sort
          ((∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
            ∀ (j : Fin q) (ε : Noise), (ε : ℝ) ≤ ε₀ →
              let full := value ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
              |value D ε ⟨j.val + 1, Nat.succ_pos _⟩ - full| ≤
                Ccmp * Real.exp (-c / ε) * full) ↔ ¬ ∃ P, MergerTie M s P) ∧
          (∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            ∃ h : (block ε).length = q, ∀ j : Fin q,
              let y := Real.exp (-s / ε) * (block ε).get ⟨j.val, h.symm ▸ j.isLt⟩
              |value D ε ⟨j.val + 1, Nat.succ_pos _⟩ - y| ≤
                Ccmp * Real.exp (-c / ε) * y) ∧
          (∀ P, MergerTie M s P →
            ∃ (b : ↥(availableBottoms D P))
              (bpin : ↥(availableBottoms ({M.val.inherited P} : Pins) P)),
              b.val = U.U (M.val.inherited P).val ∧ bpin.val = b.val ∧
              activeChildren D P b = activeChildren {M.val.inherited P} P bpin ∧
              relayChildren D P b = relayChildren {M.val.inherited P} P bpin ∧
              P.val.1 - b.val = s ∧
              (∀ ε : Noise, roots ε D P b = roots ε {M.val.inherited P} P bpin) ∧
              ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                let L := ((roots ε {M.val.inherited P} P bpin).filter (0 < ·)).sort
                ∃ (h : (block ε).length = q) (i : Fin L.length ↪o Fin q),
                  ∀ k : Fin L.length,
                    let x := L.get k
                    let y := Real.exp (-s / ε) * x
                    x = (block ε).get ⟨(i k).val, h.symm ▸ (i k).isLt⟩ ∧
                    |value D ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y) ∧
          ∀ (j : Fin q) (ε : Noise), (ε : ℝ) ≤ ε₀ →
            let full := value ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
            |value D' ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - full| ≤
              Ccmp * Real.exp (-c / ε) * full) ∧
        ∀ (P : Merger U) (b : ↥(availableBottoms ∅ P)),
          let D := (Finset.univ : Pins).filter fun m => U.U m.val < b.val
          ∃ bD : ↥(availableBottoms D P), bD.val = b.val ∧
            activeChildren D P bD = activeChildren ∅ P b ∧
            relayChildren D P bD = relayChildren ∅ P b ∧
            (∀ ε : Noise, roots ε D P bD = roots ε ∅ P b) ∧
            ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                let L := ((roots ε ∅ P b).filter (0 < ·)).sort
                ∃ (i : Fin L.length ↪o Fin n) (j : Fin L.length ↪o Fin (n - D.card)),
                  ∀ k : Fin L.length,
                    let x := L.get k
                    let y := Real.exp (-(P.val.1 - b.val) / ε) * x
                    |value ∅ ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y ∧
                    |value D ε ⟨(j k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y := by
  refine ⟨exists_saddleBoxFamily A, ?_⟩
  intro B Noise Pins Saddle n value
  obtain ⟨ps, hps⟩ := exists_complete_merger_set U A
  obtain ⟨κ, hκ, hR⟩ := exists_exact_finite_data U A B ps hps
  refine ⟨ps, hps, κ, hκ, hR, ?_⟩
  obtain ⟨εBlock, CBlock, cBlock, hεBlock, hεBlock₁, hCBlock, hcBlock, hBlock⟩ :=
    absorbed_depth_block_comparison U A B κ hκ hR ps hps M
  obtain ⟨εTie, CTie, cTie, hεTie, _, hCTie, hcTie, hTie⟩ :=
    tied_single_pin_ordered_match U A B κ hκ hR ps hps M
  obtain ⟨εCorr, CCorr, cCorr, hεCorr, _, hCCorr, hcCorr, hCorr⟩ :=
    tie_corrected_absorption_match U A B κ hκ hR ps hps M
  obtain ⟨εLower, CLower, cLower, hεLower, _, hCLower, hcLower, hLower⟩ :=
    strict_lower_pins_ordered_match U A B κ hκ hR ps hps
  let ε₀ := min (min εBlock εTie) (min εCorr εLower)
  let Ccmp := max (max CBlock CTie) (max CCorr CLower)
  let c := min (min cBlock cTie) (min cCorr cLower)
  have hε₀Block : ε₀ ≤ εBlock := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀Tie : ε₀ ≤ εTie := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀Corr : ε₀ ≤ εCorr := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀Lower : ε₀ ≤ εLower := (min_le_right _ _).trans (min_le_right _ _)
  have hCcmp : 0 < Ccmp := hCBlock.trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  -- Each relative bound already implies that its reference value is nonnegative.
  have widen {x y C₁ c₁ : ℝ} {ε : Noise} (hC₁ : 0 < C₁)
      (hC : C₁ ≤ Ccmp) (hc : c ≤ c₁)
      (h : |x - y| ≤ C₁ * Real.exp (-c₁ / ε) * y) :
      |x - y| ≤ Ccmp * Real.exp (-c / ε) * y := by
    have hy : 0 ≤ y := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h)
      (mul_pos hC₁ (Real.exp_pos _))
    have he := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hc) ε.property.1.le)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hC he (Real.exp_nonneg _) hCcmp.le) hy)
  refine ⟨ε₀, Ccmp, c, lt_min (lt_min hεBlock hεTie) (lt_min hεCorr hεLower),
    hε₀Block.trans hεBlock₁, hCcmp, lt_min (lt_min hcBlock hcTie) (lt_min hcCorr hcLower),
    ?_, ?_⟩
  · intro s hs D D' l q r block
    have hblock : block = fun ε => positiveDepthBlock A D ε (κ ε) ps (hR ε D) s := by
      funext ε
      dsimp only [block]
      erw [positiveDepthBlock_eq_sort A D ε (κ ε) ps (hR ε D) s,
        taggedPositiveRoots_eq_bind A D ε (κ ε) ps (hR ε D)]
      simp only [Multiset.filter_bind, Multiset.map_bind]
      congr 1
      apply Multiset.bind_congr
      intro P _
      rw [Finset.filter_val, Multiset.bind_filter]
      apply Multiset.bind_congr
      intro b _
      simp only [Multiset.filter_map, Multiset.map_map, Function.comp_def]
      by_cases hb : P.val.1 - b.val = s
      · simp only [hb, ite_true, Multiset.filter_true, Multiset.map_id']
        rfl
      · simp only [hb, ite_false, Multiset.filter_false, Multiset.map_zero]
    rw [hblock]
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro h htie
        exact no_absorption_match_at_tie U A B κ hκ hR ps hps M s hs htie h
      · intro h
        obtain ⟨δ, K, a, hδ, hδ₁, hK, ha, hmatch⟩ :=
          absorption_match_of_no_tie U A B κ hκ hR ps hps M
        exact ⟨δ, K, a, hδ, hδ₁, hK, ha, hmatch s hs h⟩
    · intro ε hε
      obtain ⟨hlen, hbound⟩ := hBlock s hs ε (hε.trans hε₀Block)
      exact ⟨hlen, fun j => widen hCBlock
        ((le_max_left _ _).trans (le_max_left _ _))
        ((min_le_left _ _).trans (min_le_left _ _)) (hbound j)⟩
    · intro P htie
      obtain ⟨b, bpin, hb, hbpin, ha, hr, hdepth, hroots, hslots⟩ := hTie s hs P htie
      refine ⟨b, bpin, hb, hbpin, ha, hr, hdepth, hroots, ?_⟩
      intro ε hε L
      obtain ⟨hlen, i, hi⟩ := hslots ε (hε.trans hε₀Tie)
      exact ⟨hlen, i, fun k => ⟨(hi k).1, widen hCTie
        ((le_max_right _ _).trans (le_max_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _)) (hi k).2⟩⟩
    · intro j ε hε
      exact widen hCCorr ((le_max_left _ _).trans (le_max_right _ _))
        ((min_le_right _ _).trans (min_le_left _ _)) (hCorr s hs j ε (hε.trans hε₀Corr))
  · intro P b D
    obtain ⟨bD, hb, ha, hr, hroots, hslots⟩ := hLower P b
    refine ⟨bD, hb, ha, hr, hroots, ?_⟩
    intro ε hε L
    obtain ⟨i, j, hslots⟩ := hslots ε (hε.trans hε₀Lower)
    have widenLower {x y : ℝ} (h : |x - y| ≤ CLower * Real.exp (-cLower / ε) * y) :=
      widen hCLower ((le_max_right _ _).trans (le_max_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) h
    exact ⟨i, j, fun k => ⟨widenLower (hslots k).1, widenLower (hslots k).2⟩⟩

end EyringKramer.Provider.Multiwell.Hierarchy

end
