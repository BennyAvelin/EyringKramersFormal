/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Terminals

/-!
# Shifting the potential by a constant

Adding a constant to the potential preserves its critical points, Hessians and wells.
The terminal sets therefore carry over to the shifted potential.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- Adding a constant to a smooth function preserves its Hessian matrix at every point. -/
theorem hessianMatrix_add_const (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (c : ℝ) (hUc : ContDiff ℝ (⊤ : ℕ∞) fun x => U x + c) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun x => U x + c) hUc x = hessianMatrix U hU x := by
  have h : (fun y => fderiv ℝ (fun z => U z + c) y) = fun y => fderiv ℝ U y :=
    funext fun y => fderiv_add_const c
  simp only [hessianMatrix, h]

private theorem gradient_add_const' (U : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gradient (fun y => U y + c) x = gradient U x := by
  simp only [gradient, fderiv_add_const]

private theorem laplacian_add_const' {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y => U y + c) x = Δ U x := by
  have h := (hU.contDiffAt (x := x)).of_le (by norm_cast) |>.laplacian_add
    (contDiffAt_const (c := c))
  have h0 : Δ (fun _ : EuclideanSpace ℝ (Fin d) => c) x = 0 := by
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply]
  have he : (fun y => U y + c) = U + fun _ => c := rfl
  rw [he, h, h0, add_zero]

/-- Adding `c` to `U` gives an Eyring–Kramers potential with the same minima and saddle. -/
def EKPotential.addConst (V : EKPotential d) (c : ℝ) : EKPotential d where
  U := fun x => V.U x + c
  mA := V.mA
  mB := V.mB
  z := V.z
  isEKPotential :=
    have hs : ContDiff ℝ (⊤ : ℕ∞) fun x => V.U x + c :=
      V.isEKPotential.smooth.add contDiff_const
    { two_le_dim := V.isEKPotential.two_le_dim
      smooth := hs
      quadratic_lower := by
        obtain ⟨a, ha, C, hC⟩ := V.isEKPotential.quadratic_lower
        exact ⟨a, ha, C - c, fun x => by linarith [hC x]⟩
      confinement := by
        obtain ⟨K, hK, hKU⟩ := V.isEKPotential.confinement
        refine ⟨K, hK, fun x hx => ?_⟩
        rw [gradient_add_const', laplacian_add_const' V.isEKPotential.smooth]
        exact hKU x hx
      fderiv_eq_zero_iff := fun x => by
        rw [fderiv_add_const]
        exact V.isEKPotential.fderiv_eq_zero_iff x
      mA_ne_mB := V.isEKPotential.mA_ne_mB
      mA_ne_z := V.isEKPotential.mA_ne_z
      mB_ne_z := V.isEKPotential.mB_ne_z
      isLocalMin_mA := V.isEKPotential.isLocalMin_mA.add isLocalMin_const
      isLocalMin_mB := V.isEKPotential.isLocalMin_mB.add isLocalMin_const
      det_mA_ne_zero := by
        rw [hessianMatrix_add_const V.U V.isEKPotential.smooth c hs]
        exact V.isEKPotential.det_mA_ne_zero
      det_mB_ne_zero := by
        rw [hessianMatrix_add_const V.U V.isEKPotential.smooth c hs]
        exact V.isEKPotential.det_mB_ne_zero
      det_z_ne_zero := by
        rw [hessianMatrix_add_const V.U V.isEKPotential.smooth c hs]
        exact V.isEKPotential.det_z_ne_zero
      index_one := by
        rw [hessianMatrix_add_const V.U V.isEKPotential.smooth c hs]
        exact V.isEKPotential.index_one
      height := by
        rw [max_add_add_right]
        exact add_lt_add_left V.isEKPotential.height c }

/-- The shifted potential has value `U(x) + c` at each point. -/
@[simp]
theorem EKPotential.addConst_U (V : EKPotential d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (V.addConst c).U x = V.U x + c :=
  rfl

/-- The starting minimum is unchanged by a constant shift. -/
@[simp] theorem EKPotential.addConst_mA (V : EKPotential d) (c : ℝ) : (V.addConst c).mA = V.mA :=
  rfl

/-- The target minimum is unchanged by a constant shift. -/
@[simp] theorem EKPotential.addConst_mB (V : EKPotential d) (c : ℝ) : (V.addConst c).mB = V.mB :=
  rfl

/-- The saddle is unchanged by a constant shift. -/
@[simp] theorem EKPotential.addConst_z (V : EKPotential d) (c : ℝ) : (V.addConst c).z = V.z :=
  rfl

/-- The Hessian of an Eyring–Kramers potential is unchanged by a constant shift. -/
theorem hessianMatrix_addConst (V : EKPotential d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (V.addConst c).U (V.addConst c).isEKPotential.smooth x =
      hessianMatrix V.U V.isEKPotential.smooth x :=
  hessianMatrix_add_const V.U V.isEKPotential.smooth c _ x

private theorem setOf_addConst_lt (V : EKPotential d) (c : ℝ) :
    {x | (V.addConst c).U x < (V.addConst c).U (V.addConst c).z} = {x | V.U x < V.U V.z} := by
  ext x
  simp only [EKPotential.addConst_U, EKPotential.addConst_z, add_lt_add_iff_right, mem_ofPred_eq]

/-- A constant shift preserves the starting well. -/
theorem wellA_addConst (V : EKPotential d) (c : ℝ) : wellA (V.addConst c) = wellA V := by
  simp only [wellA, setOf_addConst_lt, EKPotential.addConst_mA]

/-- A constant shift preserves the target well. -/
theorem wellB_addConst (V : EKPotential d) (c : ℝ) : wellB (V.addConst c) = wellB V := by
  simp only [wellB, setOf_addConst_lt, EKPotential.addConst_mB]

/-- The terminals of `V`, as terminals of the shifted potential `U + c`. -/
def Terminals.addConst {V : EKPotential d} (Tm : Terminals V) (c : ℝ) :
    Terminals (V.addConst c) where
  A := Tm.A
  B := Tm.B
  exists_domain_A := Tm.exists_domain_A
  exists_domain_B := Tm.exists_domain_B
  disjoint := Tm.disjoint
  mA_mem_interior := Tm.mA_mem_interior
  subset_wellA := by rw [wellA_addConst]; exact Tm.subset_wellA
  mB_mem_interior := Tm.mB_mem_interior
  subset_wellB := by rw [wellB_addConst]; exact Tm.subset_wellB
  isConnected_compl_B := Tm.isConnected_compl_B

/-- The shifted starting terminal is the original set `A`. -/
@[simp] theorem Terminals.addConst_A {V : EKPotential d} (Tm : Terminals V) (c : ℝ) :
    (Tm.addConst c).A = Tm.A :=
  rfl

/-- The shifted target terminal is the original set `B`. -/
@[simp] theorem Terminals.addConst_B {V : EKPotential d} (Tm : Terminals V) (c : ℝ) :
    (Tm.addConst c).B = Tm.B :=
  rfl

end EyringKramer

end
