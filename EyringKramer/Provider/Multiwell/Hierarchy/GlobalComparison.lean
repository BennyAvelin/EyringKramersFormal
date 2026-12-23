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
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.FirstSplitting
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import EyringKramer.Multiwell.Hierarchy.Assembly.Geometry
import EyringKramer.Multiwell.Hierarchy.Assembly.Witnesses
import EyringKramer.Multiwell.Hierarchy.Assembly.OrderedComparison
import EyringKramer.Multiwell.Hierarchy.Assembly.TopAndZero
import EyringKramer.Multiwell.Hierarchy.Assembly.ScaledExpansion
import EyringKramer.Multiwell.Hierarchy.Network.LabellingMultiplicities
import EyringKramer.Multiwell.Hierarchy.Perturbation.DepthBlocks
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerTree
import EyringKramer.Multiwell.Hierarchy.LocalSeries

/-!
# Continuum and pooled-pencil comparison

At small noise the finite reduced pencils describe the low Dirichlet min–max values.
The depths determine the exponential scales, and the leading roots and splitting spectra
give the first two coefficients after rescaling.
-/

public noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
open EyringKramer EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy

namespace EyringKramer.Provider.Multiwell.Hierarchy

private theorem enlarge_global_relative_error {x y C c C' c' ε : ℝ}
    (h : |x - y| ≤ C * Real.exp (-c / ε) * y) (hC : 0 < C)
    (hCC : C ≤ C') (hc : c' ≤ c) (hε : 0 < ε) :
    |x - y| ≤ C' * Real.exp (-c' / ε) * y := by
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h)
    (mul_pos hC (Real.exp_pos _))
  have he : Real.exp (-c / ε) ≤ Real.exp (-c' / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hc) hε.le)
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he (hC.le.trans hCC))) hy)

open Classical in
/-- Minimum-ball families and merger labellings exist. Each ball family admits a complete finite
merger family and saddle boxes. Each box family admits attained positive conductances and
invertible relay blocks for every allowed noise, pin set, merger and available bottom.

For the fixed families and conductances, a common window `0 < ε ≤ ε₀ ≤ 1` and a positive
threshold work for all pin sets. Exactly the first `n - D.card` continuum values lie strictly
below the threshold, where `n` counts the minima and `D` is the pin set. They match the sorted
pencil pool with error at most `Ccmp * exp(-c / ε)` times the pooled value, for common positive
`Ccmp` and `c`, and are positive at each positive pooled slot. A positive root `x` at depth
`s` enters that pool as `exp(-s / ε) * x`, and every scaled root at greater depth is strictly
smaller than every scaled root at smaller depth. On the same window the unpinned spectrum
has a simple zero carried by the constants and depth multiplicities given by the labelling.
With at least two minima there is a merger covering all minima. Its full child pencil matches
its scaled positive group roots with a zero prepended. Replace those roots and the pool's zero
with the full pencil roots and sort the result to obtain the unpinned low-slot comparison
with the same relative bounds.

For each corrector sequence, conductances and minimum-ball and child masses normalized by
`ε^(d / 2) * exp(-t / ε)` at their respective saddle, minimum and child-bottom levels `t`
have all-order expansions. At each order `N` these local estimates share a remainder
`Cn * ε^(N + 1)` on a window `0 < ε ≤ εn ≤ 1`. The positive low-lying continuum slots,
skipping the first slot exactly when `D` is empty, are indexed by triples `(s, μ, τ)` in
lexicographic order of `(-s, μ, τ)`, with ties retained. Multiplication by `exp(s / ε)`
gives expansions with leading coefficient `μ > 0` and first coefficient `τ` from the
basis-independent splitting spectrum. At each order `N` a positive remainder constant and
a window `0 < ε ≤ εn ≤ ε₀` work for all pin sets and positive low slots, with remainder at
most `Cn * ε^(N + 1)`. -/
theorem globalComparison {d : ℕ} (U : MorsePotential d) :
  Nonempty (MinimumBallFamily U) ∧ ∀ A : MinimumBallFamily U,
  let Noise := Ioc (0 : ℝ) 1
  let Pins := Finset ↥(minima U)
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  let n := (minima U).card
  let value := fun (D : Pins) (ε : Noise) (k : ℕ+) =>
    minmaxValue A D ε k
  let zeroSlot := fun (D : Pins) => if D = ∅ then 1 else 0
  ∃ (Pset : Finset (Merger U)) (complete : ∀ P, P ∈ Pset),
    Nonempty (MergerLabelling U) ∧ Nonempty (SaddleBoxFamily A) ∧
    ∀ B : SaddleBoxFamily A,
    ∃ (κ : Noise → Saddle → ℝ),
      ∃ (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z),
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
        let pool := fun (ps : Finset (Merger U)) (ε : Noise) (D : Pins) =>
          ps.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
            ((roots ε D P b).filter (0 < ·)).map fun ν => (P.val.1 - b.val, ν)
        let Λ := fun (ε : Noise) (D : Pins) =>
          pooledSpectrum B D ε Pset complete (κ ε) (hκ ε) (hR ε D)
        ∃ δ ε₀ Ccmp c : ℝ, 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
          (∀ D : Pins, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            (∀ k : ℕ+, value D ε k < δ ↔ (k : ℕ) ≤ n - D.card) ∧
            (Λ ε D).length = n - D.card ∧
            (∀ k : Fin (Λ ε D).length,
              let L := (Λ ε D).get k
              |value D ε ⟨k.val + 1, Nat.succ_pos _⟩ - L| ≤ Ccmp * Real.exp (-c / ε) * L ∧
              (0 < L → 0 < value D ε ⟨k.val + 1, Nat.succ_pos _⟩)) ∧
            (∀ x ∈ pool Pset ε D, ∀ y ∈ pool Pset ε D, y.1 < x.1 →
              Real.exp (-x.1 / ε) * x.2 < Real.exp (-y.1 / ε) * y.2)) ∧
          (2 ≤ n →
            ∃ P : Merger U, ∀ m : ↥(minima U), ∃ v ∈ P.children, m.val ∈ v) ∧
          (∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
            value ∅ ε 1 = 0 ∧ (∀ k : ℕ+, 1 < k → 0 < value ∅ ε k) ∧
            (∃ f : Lp ℝ 2 μ,
              Spectral.DirichletGradient U ε ∅ f 0 ∧ ∀ᵐ x ∂μ, f x = 1) ∧
            (∀ (f : Lp ℝ 2 μ) (g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ),
              Spectral.DirichletGradient U ε ∅ f g →
                (g = 0 ↔ ∃ a : ℝ, ∀ᵐ x ∂μ, f x = a)) ∧
            (n = 1 → Pset = ∅ ∧ Λ ε ∅ = [0]) ∧
            (∀ P : Merger U, 2 ≤ n →
              (∀ m : ↥(minima U), ∃ v ∈ P.children, m.val ∈ v) →
                let full := (Spectral.pencilPolynomial
                  (mergerLaplacian P (fun z => κ ε z.val)) (fun v => childMass A P v ε)).roots
                let fullList := full.sort
                let grouped := 0 :: ((pool {P} ε ∅).map
                  fun (s, ν) => Real.exp (-s / ε) * ν).sort
                (∃ h : grouped.length = fullList.length, ∀ k : Fin grouped.length,
                  |fullList.get ⟨k.val, h ▸ k.isLt⟩ - grouped.get k| ≤
                    Ccmp * Real.exp (-c / ε) * grouped.get k) ∧
                let other := (pool (Pset.erase P) ε ∅).map
                  fun (s, ν) => Real.exp (-s / ε) * ν
                let topList := (full + other).sort
                topList.length = n ∧
                ∀ k : Fin topList.length,
                  |value ∅ ε ⟨k.val + 1, Nat.succ_pos _⟩ - topList.get k| ≤
                    Ccmp * Real.exp (-c / ε) * topList.get k)) ∧
          (∀ M : MergerLabelling U, ∀ s : ℝ, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            ((pool Pset ε ∅).filter fun x => x.1 = s).card =
              (Finset.univ.filter fun m : ↥(minima U) =>
                depth M m = (s : WithTop ℝ)).card) ∧
          ∃ (Q : ∀ m : ↥(minima U), (hessianMatrix U.U U.smooth m.val).PosDef)
            (F : Saddle → CorrectorData d),
            let geom := fun z : Saddle => saddleGeometry (separatingSaddlePoint z)
            (∀ z, (F z).e = (geom z).1 ∧ (F z).lam = (geom z).2.1 ∧
              (F z).S = (geom z).2.2 ∧ (F z).P = jet U.U U.smooth z.val) ∧
            (∃ p : Saddle → ℕ → MvPolynomial (Fin d) ℝ, ∀ z, IsCorrectorSeq (F z) (p z)) ∧
            ∀ (p : Saddle → ℕ → MvPolynomial (Fin d) ℝ)
              (hp : ∀ z, IsCorrectorSeq (F z) (p z)),
            let a := fun (m : ↥(minima U)) j =>
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) j
            let β := fun z j => capCoeff (F z) (p z) (hp z) j
            let g₀ := fun z : Saddle => (2 * Real.pi) ^ ((d : ℝ) / 2) * (geom z).2.1 /
              (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)
            let Cj := fun (P : Merger U) j =>
              mergerLaplacian P (fun z => g₀ z.val * β z.val j)
            let Mj := fun (P : Merger U) (v : ↥P.children) j => childMassCoeff P v Q j
            (∀ m, a m 0 = 1 ∧ a m 1 =
              laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
            (∀ z, β z 0 = 1 ∧
              let Basis := OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))
              let isEigenbasis := fun (w : Basis) (γ : Fin d → ℝ) =>
                ∀ i, 0 < γ i ∧ (geom z).2.2 *ᵥ WithLp.ofLp (w i) = γ i • WithLp.ofLp (w i)
              (∃ w γ, isEigenbasis w γ) ∧
              ∀ w γ, isEigenbasis w γ →
                let lam := (geom z).2.1
                let Fij := fun i j =>
                  (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![(geom z).1, w i, w j]
                let f₀ := ∑ i, Fij i i / γ i
                let Rz := f₀ ^ 2 / lam +
                  (∑ i, 2 * Fij i i ^ 2 / (γ i ^ 2 * (lam + 2 * γ i))) +
                  ∑ i, ∑ j, if i < j then
                    4 * Fij i j ^ 2 / (γ i * γ j * (lam + γ i + γ j)) else 0
                β z 1 = laplaceTerm U.U U.smooth z.val (geom z).2.2⁻¹ - Rz) ∧
            (∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ 1 ∧
              ∀ ε : Noise, (ε : ℝ) ≤ εn →
                let rem := Cn * (ε : ℝ) ^ (N + 1)
                (∀ z : Saddle, |κ ε z / thermalScale d (U.U z.val) ε -
                  g₀ z * (∑ j ∈ Finset.range (N + 1), β z j * (ε : ℝ) ^ j)| ≤ rem) ∧
                (∀ m : ↥(minima U),
                  let mass := ∫ x in Metric.closedBall m.val (A.radius m),
                    Real.exp (-U.U x / ε)
                  |mass / thermalScale d (U.U m.val) ε -
                    ((2 * Real.pi) ^ ((d : ℝ) / 2) /
                      Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
                      (∑ j ∈ Finset.range (N + 1), a m j * (ε : ℝ) ^ j)| ≤ rem) ∧
                (∀ (P : Merger U) (v : ↥P.children),
                  |childMass A P v ε / thermalScale d (childBottom P v) ε -
                    ∑ j ∈ Finset.range (N + 1), Mj P v j * (ε : ℝ) ^ j| ≤ rem)) ∧
            ∃ (hR₀ : ∀ (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)),
                IsUnit ((Cj P 0).submatrix
                  (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
              let S₀ := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)) =>
                reducedStiffness D P b (Cj P 0) (hR₀ D P b)
              let mass := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  j (v : ↥(activeChildren D P b)) => Mj P v.val j
              let lead := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)) =>
                ((Spectral.pencilPolynomial (S₀ D P b) (mass D P b 0)).roots).filter (0 < ·)
              let Cols := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset) => Fin ((lead D P b).count μ.val)
              let isBasis := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset)
                  (W : Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ) =>
                let M₀ := Matrix.diagonal (mass D P b 0)
                let eig := fun φ => S₀ D P b *ᵥ φ = μ.val • (M₀ *ᵥ φ)
                Wᵀ * M₀ * W = 1 ∧
                (∀ j, eig (fun v => W v j)) ∧
                ∀ φ, eig φ → φ ∈ Submodule.span ℝ (Set.range fun j v => W v j)
              let splitRoots := fun (D : Pins) (P : Merger U)
                  (b : ↥(availableBottoms D P)) (μ : ↥(lead D P b).toFinset)
                  (W : Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ) =>
                let T₀ := harmonicExtension D P b (Cj P 0) (hR₀ D P b)
                let B₁ := firstSplitting T₀ (Cj P 1) (mass D P b 1) μ.val W
                (Spectral.pencilPolynomial B₁ (fun _ => 1)).roots
              ∃ (V : ∀ (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset),
                  Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ),
                (∀ D P b μ, isBasis D P b μ (V D P b μ)) ∧
                (∀ D P b μ W, isBasis D P b μ W →
                  splitRoots D P b μ W = splitRoots D P b μ (V D P b μ)) ∧
                let triples := fun (D : Pins) => Pset.val.bind fun P =>
                  (availableBottoms D P).attach.val.bind fun b =>
                    ((lead D P b).toFinset.attach.val.bind fun μ =>
                      (splitRoots D P b μ (V D P b μ)).map fun τ => (P.val.1 - b.val, μ.val, τ))
                let ordered := fun (D : Pins) =>
                  (((triples D).map fun (s, μ, τ) => toLex (-s, toLex (μ, τ))).sort).map
                    fun t => (-(ofLex t).1, (ofLex (ofLex t).2).1, (ofLex (ofLex t).2).2)
                (∀ D : Pins, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                  (pool Pset ε D).map Prod.fst = (triples D).map Prod.fst) ∧
                ∃ ν : (D : Pins) → Fin (ordered D).length → ℕ → ℝ,
                  (∀ D k, let t := (ordered D).get k
                    0 < ν D k 0 ∧ ν D k 0 = t.2.1 ∧ ν D k 1 = t.2.2) ∧
                  ∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ ε₀ ∧
                    ∀ (D : Pins) (k : Fin (ordered D).length) (ε : Noise), (ε : ℝ) ≤ εn →
                      let s := ((ordered D).get k).1
                      let i := k.val + zeroSlot D
                      |Real.exp (s / ε) * value D ε ⟨i + 1, Nat.succ_pos _⟩ -
                        ∑ j ∈ Finset.range (N + 1), ν D k j * (ε : ℝ) ^ j| ≤
                          Cn * (ε : ℝ) ^ (N + 1) := by
  classical
  obtain ⟨hA, hM, hB⟩ := assembly_geometry_exists U
  refine ⟨hA, ?_⟩
  intro A Noise Pins Saddle n value zeroSlot
  obtain ⟨Pset, complete⟩ := exists_complete_merger_set U A
  refine ⟨Pset, complete, hM, hB A, ?_⟩
  intro B
  obtain ⟨κ, hκ, hR⟩ := exists_exact_finite_data U A B Pset complete
  refine ⟨κ, hκ, ?_⟩
  intro C
  refine ⟨hR, ?_⟩
  intro roots pool Λ
  obtain ⟨δ, εo, Co, co, hδ, hεo, hεo₁, hCo, hco, hordered⟩ :=
    ordered_pool_comparison U A B κ hκ hR Pset complete
  obtain ⟨εs, hεs, _, hsep⟩ := pooled_depth_separation U A B κ hκ hR Pset complete
  obtain ⟨εt, Ct, ct, hεt, _, hCt, hct, htop⟩ :=
    top_pencil_comparison U A B κ hκ hR Pset complete
  obtain ⟨εz, hεz, _, hzero⟩ := unpinned_simple_zero U A B κ hκ hR Pset complete
  let ε₀ := min (min εo εs) (min εt εz)
  let Ccmp := max Co Ct
  let c := min co ct
  have hε₀ : 0 < ε₀ := lt_min (lt_min hεo hεs) (lt_min hεt hεz)
  have hε₁ : ε₀ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans hεo₁)
  have hεo' : ε₀ ≤ εo := (min_le_left _ _).trans (min_le_left _ _)
  have hεs' : ε₀ ≤ εs := (min_le_left _ _).trans (min_le_right _ _)
  have hεt' : ε₀ ≤ εt := (min_le_right _ _).trans (min_le_left _ _)
  have hεz' : ε₀ ≤ εz := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, ε₀, Ccmp, c, hδ, hε₀, hε₁, hCo.trans_le (le_max_left _ _),
    lt_min hco hct, ?_, ?_, ?_, ?_, ?_⟩
  · intro D ε hε
    obtain ⟨hcount, hlen, herr⟩ := hordered D ε (hε.trans hεo')
    refine ⟨hcount, hlen, ?_, ?_⟩
    · intro k
      exact ⟨enlarge_global_relative_error (herr k).1 hCo (le_max_left _ _)
        (min_le_left _ _) ε.property.1, (herr k).2⟩
    · exact hsep D ε (hε.trans hεs')
  · intro hn
    obtain ⟨⟨P, hP, _⟩, _⟩ := (topMerger_and_singleLeaf U).1 hn
    exact ⟨P, fun m => Set.eq_univ_iff_forall.mp hP m⟩
  · intro ε hε
    obtain ⟨hz, hpos, hsingle⟩ := hzero ε (hε.trans hεz')
    obtain ⟨⟨f, hf, _, hone⟩, hconst⟩ := unpinned_zero_energy_constants U ε
    refine ⟨hz, hpos, ⟨f, hf, hone⟩, fun f g hfg => (hconst f g hfg).1, hsingle, ?_⟩
    intro P hn hcover
    obtain ⟨⟨hlen, herr⟩, hlenTop, htopSlots⟩ :=
      htop ε (hε.trans hεt') P hn hcover
    refine ⟨⟨hlen, fun k => ?_⟩, hlenTop, fun k => ?_⟩
    · exact enlarge_global_relative_error (herr k) hCt (le_max_right _ _)
        (min_le_right _ _) ε.property.1
    · exact enlarge_global_relative_error (htopSlots k) hCt (le_max_right _ _)
        (min_le_right _ _) ε.property.1
  · intro M s ε _
    exact (unabsorbed_depth_multiplicities A B κ hκ hR Pset complete M ε).2.1 s
  · obtain ⟨_, Q, F, _, hF, hpExists, hmass₀, _, _⟩ := exists_local_library_inputs B
    refine ⟨Q, F, hF, hpExists, ?_⟩
    intro p hp a β g₀ Cj Mj
    obtain ⟨hmass₁, hcap₁⟩ := original_first_local_coefficients B Q F hF
    refine ⟨fun m => ⟨hmass₀ m, hmass₁ m⟩, ?_, ?_, ?_⟩
    · intro z
      have hcap₀ := (saddle_coefficients_normal_moments (F z) (p z) (hp z)).1
      obtain ⟨⟨w, γ, hw, hγ⟩, hfirst⟩ := hcap₁ p hp z
      refine ⟨hcap₀, ⟨w, γ, fun i => ⟨hγ i, hw i⟩⟩, ?_⟩
      intro w γ hw
      exact (hfirst w γ (fun i => (hw i).2)).2.2
    · intro N
      obtain ⟨Cn, εn, hCn, hεn, hεn₁, hseries⟩ :=
        local_series B κ (fun ε z => (hκ ε z).1) Q F hF p hp N
      refine ⟨Cn, εn, hCn, hεn, hεn₁, ?_⟩
      intro ε hε
      obtain ⟨hs, hm, hc⟩ := hseries ε hε
      refine ⟨?_, ?_, ?_⟩
      · intro z
        rw [Finset.mul_sum]
        simpa only [β, g₀, normalizedEdgeWeight, separatingSaddlePoint,
          mul_left_comm, mul_comm, mul_assoc] using hs z
      · intro m
        rw [Finset.mul_sum]
        simpa only [minimumBallMass, mul_left_comm, mul_comm, mul_assoc] using hm m
      · intro P v
        simpa only [mul_comm] using hc P v
    · obtain ⟨hR₀, V, hV, hVind, ν, hν, hrem⟩ :=
        scaled_continuum_expansion U A B κ hκ hR Pset complete Q F hF p hp ε₀ hε₀ hε₁
      refine ⟨hR₀, V, hV, hVind, ?_, ν, hν, hrem⟩
      intro D ε hε
      exact (exact_depth_multiplicities A B κ hκ Q F hF p hp hR hR₀ V hV Pset
        ε₀ hε₀ hε₁ D ε hε).1

end EyringKramer.Provider.Multiwell.Hierarchy

end
