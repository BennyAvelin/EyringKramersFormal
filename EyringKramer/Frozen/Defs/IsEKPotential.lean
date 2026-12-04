/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.HessianMatrix

/-!
# `EyringKramer.IsEKPotential`

Smoothness, confinement, growth, and critical-point conditions for a potential with two minima
and one saddle of index one.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- Potential conditions: `d ≥ 2`, `U ∈ C^∞(ℝ^d)`, `U(x) ≥ c|x|² - C` with `c > 0`, the
confinement condition `|∇U|²/4 - ΔU/2 ≥ 1` outside a compact set, and the only critical points
of `U` are two nondegenerate local minima `mA`, `mB` and a nondegenerate saddle `z` of index one
(exactly one negative eigenvalue of `D²U(z)`, counted with multiplicity), with
`H = U z > max (U mA) (U mB)`. -/
structure IsEKPotential {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (mA mB z : EuclideanSpace ℝ (Fin d)) : Prop where
  two_le_dim : 2 ≤ d
  smooth : ContDiff ℝ (⊤ : ℕ∞) U
  quadratic_lower : ∃ c > 0, ∃ C : ℝ, ∀ x, c * ‖x‖ ^ 2 - C ≤ U x
  confinement : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
    ∀ x ∉ K, 1 ≤ ‖gradient U x‖ ^ 2 / 4 - Δ U x / 2
  fderiv_eq_zero_iff : ∀ x, fderiv ℝ U x = 0 ↔ x = mA ∨ x = mB ∨ x = z
  mA_ne_mB : mA ≠ mB
  mA_ne_z : mA ≠ z
  mB_ne_z : mB ≠ z
  isLocalMin_mA : IsLocalMin U mA
  isLocalMin_mB : IsLocalMin U mB
  det_mA_ne_zero : (hessianMatrix U smooth mA).det ≠ 0
  det_mB_ne_zero : (hessianMatrix U smooth mB).det ≠ 0
  det_z_ne_zero : (hessianMatrix U smooth z).det ≠ 0
  index_one : ((hessianMatrix U smooth z).charpoly.roots.filter (fun r => r < 0)).card = 1
  height : max (U mA) (U mB) < U z

end EyringKramer

end
