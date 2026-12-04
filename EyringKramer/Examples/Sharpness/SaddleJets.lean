/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Foundations.SaddleCoordinates
import EyringKramer.Setting.SaddleSpectrum
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor

/-! # Saddle jets and canonical saddle data of the coupled model

Near the saddle the coupled potential is the even quartic polynomial
`H - a s²/2 + b y²/2 + c s² y²`. Restricting to lines through the saddle gives the Taylor
jets. The Hessian is `diag(-a, b)`, so `λ = a`, `e = e₀` and `S = diag(a, b)`.
-/

public section

open Filter Topology Matrix MvPolynomial

namespace EyringKramer.Sharpness

/-- The saddle of the model is the origin. -/
theorem model_z_eq_zero (M : Model) : M.V.z = 0 := by
  rw [M.z_eq]
  ext i
  fin_cases i <;> rfl

/-- Along every line through the saddle, the potential is an even quartic polynomial near `0`. -/
theorem eventually_potential_line (M : Model) (v : EuclideanSpace ℝ (Fin 2)) :
    (fun t : ℝ => M.V.U (t • v)) =ᶠ[𝓝 0] fun t => M.profile.W 0 +
      t ^ 2 * (-(M.profile.a * v 0 ^ 2) / 2 + M.b * v 1 ^ 2 / 2) +
        t ^ 4 * (M.c * v 0 ^ 2 * v 1 ^ 2) := by
  have hcont : Tendsto (fun t : ℝ => t * v 0) (𝓝 0) (𝓝 0) := by
    exact ((continuous_id.mul continuous_const : Continuous fun t : ℝ => t * v 0)).tendsto' 0 0
      (zero_mul _)
  filter_upwards [hcont.eventually M.profile.spec.near_zero,
    hcont.eventually M.coupling.near_zero] with t hW hφ
  rw [M.potential_eq]
  simp only [potential, PiLp.smul_apply, smul_eq_mul]
  rw [hW, hφ]
  ring

/-- Iterated derivatives of a smooth function at `0` along a line are iterated derivatives of
its restriction. -/
private theorem iteratedFDeriv_line {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (v : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    iteratedFDeriv ℝ j U 0 (fun _ => v) = iteratedDeriv j (fun t : ℝ => U (t • v)) 0 := by
  let g : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.toSpanSingleton ℝ v
  have hg : (fun t : ℝ => U (t • v)) = U ∘ g := rfl
  rw [hg, iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_right hU 0 (by exact_mod_cast le_top)]
  simp only [g, ContinuousLinearMap.toSpanSingleton_apply, zero_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, one_smul]

/-- Iterated derivatives at `0` of an even quartic polynomial. -/
private theorem iteratedDeriv_even_quartic (A B Q : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => A + t ^ 2 * B + t ^ 4 * Q) 0 =
      (if j = 0 then A else 0) + (if j = 2 then 2 * B else 0) +
        (if j = 4 then 24 * Q else 0) := by
  have hfun : (fun t : ℝ => A + t ^ 2 * B + t ^ 4 * Q) =
      fun t => A * t ^ 0 + B * t ^ 2 + Q * t ^ 4 := by
    ext t
    ring
  rw [hfun, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
    iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
  split_ifs with h0 h2 h4 <;> (try subst_vars) <;> norm_num [Nat.factorial] at * <;> ring

/-- The diagonal iterated derivatives of the potential at the saddle. -/
theorem iteratedFDeriv_potential_saddle (M : Model) (v : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    iteratedFDeriv ℝ j M.V.U M.V.z (fun _ => v) =
      (if j = 0 then M.profile.W 0 else 0) +
        (if j = 2 then 2 * (-(M.profile.a * v 0 ^ 2) / 2 + M.b * v 1 ^ 2 / 2) else 0) +
        (if j = 4 then 24 * (M.c * v 0 ^ 2 * v 1 ^ 2) else 0) := by
  rw [model_z_eq_zero, iteratedFDeriv_line M.V.isEKPotential.smooth,
    (eventually_potential_line M v).iteratedDeriv_eq j, iteratedDeriv_even_quartic]

/-- Evaluation of the saddle jets of the model. -/
private theorem eval_saddle_jet (M : Model) (j : ℕ) (x : Fin 2 → ℝ) :
    eval x (jet M.V.U M.V.isEKPotential.smooth M.V.z j) =
      ((if j = 0 then M.profile.W 0 else 0) +
        (if j = 2 then 2 * (-(M.profile.a * x 0 ^ 2) / 2 + M.b * x 1 ^ 2 / 2) else 0) +
        (if j = 4 then 24 * (M.c * x 0 ^ 2 * x 1 ^ 2) else 0)) / (j.factorial : ℝ) := by
  have h := eval_jet M.V.U M.V.isEKPotential.smooth M.V.z
    (WithLp.toLp 2 x) j
  rw [iteratedFDeriv_potential_saddle] at h
  exact h

/-- The saddle jets of orders three to six are `0`, `c ξ₀² ξ₁²`, `0`, `0`. -/
theorem saddle_jets (M : Model) :
    jet M.V.U M.V.isEKPotential.smooth M.V.z 3 = 0 ∧
    jet M.V.U M.V.isEKPotential.smooth M.V.z 4 = quarticPoly M.c ∧
    jet M.V.U M.V.isEKPotential.smooth M.V.z 5 = 0 ∧
    jet M.V.U M.V.isEKPotential.smooth M.V.z 6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro x <;>
    rw [eval_saddle_jet] <;> norm_num [quarticPoly, Nat.factorial]

/-- The Hessian of the model at the saddle is `diag(-a, b)`. -/
theorem hessianMatrix_saddle (M : Model) :
    hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.z = diagonal ![-M.profile.a, M.b] := by
  set B := fderiv ℝ (fun y => fderiv ℝ M.V.U y) M.V.z
  have hQ (v : EuclideanSpace ℝ (Fin 2)) :
      B v v = -(M.profile.a * v 0 ^ 2) + M.b * v 1 ^ 2 := by
    have h := iteratedFDeriv_potential_saddle M v 2
    rw [iteratedFDeriv_two_apply] at h
    simp only [B]
    rw [h]
    norm_num
    ring
  have hsymm : B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    ((M.V.isEKPotential.smooth.contDiffAt).isSymmSndFDerivAt (by simp)) _ _
  have hpol := hQ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  simp only [map_add, add_apply, hQ, hsymm] at hpol
  have h01 : B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 0 := by
    norm_num at hpol
    linarith
  have hentry (i j : Fin 2) : hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.z i j =
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
  ext i j
  rw [hentry]
  fin_cases i <;> fin_cases j <;> simp [hQ, hsymm, h01]

/-- The canonical saddle data of the model: `λ = a`, `e = e₀` and `|D²U(z)| = diag(a, b)`. -/
theorem saddle_data (M : Model) :
    saddleLam M.V = M.profile.a ∧ saddleAxis M.V = EuclideanSpace.single 0 1 ∧
      saddleAbsHessian M.V = diagonal ![M.profile.a, M.b] := by
  obtain ⟨k, -, -, -, -, hnorm, hk, -, -, hlam, heig, -, -⟩ := saddle_axis_canonical M.V
  rw [hessianMatrix_saddle] at heig
  set e := saddleAxis M.V with he_def
  set L := saddleLam M.V with hL_def
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h0 h1
  norm_num at h0 h1
  have hb := M.b_pos
  have he1 : e 1 = 0 := by
    have : (M.b + L) * e 1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq e
    rw [hnorm, Fin.sum_univ_two] at h
    linarith
  rw [he1] at hsq
  have hk0 : k = 0 := by
    fin_cases k
    · rfl
    · exact absurd he1 (ne_of_gt hk)
  subst hk0
  have he0 : e 0 = 1 := by nlinarith
  have hLa : L = M.profile.a := by
    rw [he0] at h0
    rcases h0 with h | h
    · exact h.symm
    · norm_num at h
  have he : e = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    · simpa using he0
    · simpa using he1
  refine ⟨hLa, he, ?_⟩
  unfold saddleAbsHessian
  rw [hessianMatrix_saddle, ← he_def, ← hL_def, hLa, he]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [vecMulVec_apply]
    ring
  all_goals simp [vecMulVec_apply]

/-- The saddle coordinates keep the first component longitudinally and the second
component transversely. -/
theorem model_saddle_coordinates (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleS M.V x = x 0 ∧ saddleY M.V x = point 0 (x 1) := by
  have hs : saddleS M.V x = x 0 := by
    rw [saddleS, model_z_eq_zero, sub_zero, (saddle_data M).2.1,
      EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
  refine ⟨hs, ?_⟩
  rw [saddleY, hs, model_z_eq_zero, sub_zero, (saddle_data M).2.1]
  ext i
  delta point
  fin_cases i <;> simp

/-- The saddle Hessian quadratic form in the two physical coordinates. -/
theorem model_saddle_hessian_quadratic (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    1 / 2 * (x.ofLp ⬝ᵥ hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.z *ᵥ x.ofLp) =
      (-M.profile.a * (x 0) ^ 2 + M.b * (x 1) ^ 2) / 2 := by
  rw [hessianMatrix_saddle]
  simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero, cons_val_one]
  ring

/-- The positivity witnesses of the saddle corrector data of the model. -/
theorem saddle_witness (M : Model) :
    0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef :=
  (saddle_precision_posDef M.V).1

end EyringKramer.Sharpness

end
