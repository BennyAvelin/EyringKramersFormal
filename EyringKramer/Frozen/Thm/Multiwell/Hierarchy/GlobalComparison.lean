/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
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

import EyringKramer.Provider.Multiwell.Hierarchy.GlobalComparison
/-! # `EyringKramer.Multiwell.Hierarchy.globalComparison` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The uniform count and pooled-pencil comparison, the unabsorbed zero and top merger,
and the all-order expansions with the leading coefficients and first splitting. -/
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
                          Cn * (ε : ℝ) ^ (N + 1) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.globalComparison U
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
