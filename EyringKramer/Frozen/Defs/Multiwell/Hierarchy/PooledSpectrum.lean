/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ReducedStiffness
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMass
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ThermalScale
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial

/-! # `EyringKramer.Multiwell.Hierarchy.pooledSpectrum` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The sorted physical Dirichlet pencil list Λ^D, with the single unabsorbed zero. -/
def pooledSpectrum {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (D : Finset ↥(minima U)) (ε : Ioc (0 : ℝ) 1)
    (Pset : Finset (Merger U)) (_complete : ∀ P, P ∈ Pset)
    (κ : {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z} → ℝ)
    (_conductance : ∀ z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ z)) ∧ 0 < κ z)
    (hR : ∀ (P : Merger U) (b : ↥(availableBottoms D P)),
      IsUnit ((mergerLaplacian P (fun z => κ z.val / thermalScale d P.val.1 ε)).submatrix
        (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det) : List ℝ :=
  let scaled := Pset.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
    let C := mergerLaplacian P (fun z => κ z.val / thermalScale d P.val.1 ε)
    let S := reducedStiffness D P b C (hR P b)
    let roots := (Spectral.pencilPolynomial S
      (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots
    (roots.filter (0 < ·)).map fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν
  (if D = ∅ then [0] else []) ++ scaled.sort


end EyringKramer.Multiwell.Hierarchy

end
