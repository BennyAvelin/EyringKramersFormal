/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.NetworkTimeCoeff
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries

/-! # Residual of the finite network time series

The recurrence cancels every coefficient through the truncation order. Coordinate polynomials
factor the remaining finite product by the next power; finite-dimensional Big-O arithmetic then
absorbs the errors in the matrix and load expansions. The finite-polynomial argument adapts
`EyringKramer/Time/SeriesQuotient.lean`, under the same Apache 2.0 license.
-/

noncomputable section

open Asymptotics Filter Set Topology Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace EyringKramer.Multiwell.Network

private theorem time_coeff_convolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ℕ → Matrix ι ι ℝ) (M : ℕ → ι → ℝ) (h₀ : IsUnit (C 0).det) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), C j *ᵥ networkTimeCoeff (C 0)⁻¹ C M (n - j) =
      M n := by
  let t := networkTimeCoeff (C 0)⁻¹ C M
  have hrec : C 0 *ᵥ t n =
      M n - ∑ j : Fin n, C (j.val + 1) *ᵥ t (n - (j.val + 1)) := by
    change C 0 *ᵥ networkTimeCoeff (C 0)⁻¹ C M n = _
    rw [networkTimeCoeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h₀,
      Matrix.one_mulVec]
  rw [Finset.sum_range_succ' _ n]
  change (∑ j ∈ Finset.range n, C (j + 1) *ᵥ t (n - (j + 1))) +
    C 0 *ᵥ t n = M n
  rw [Finset.sum_range, hrec]
  exact add_sub_cancel _ _

private theorem time_polynomial_residual {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ℕ → Matrix ι ι ℝ) (M : ℕ → ι → ℝ) (h₀ : IsUnit (C 0).det) (N : ℕ) :
    (fun x : ℝ =>
      (∑ n ∈ Finset.range (N + 1), x ^ n • C n) *ᵥ
        (∑ n ∈ Finset.range (N + 1), x ^ n • networkTimeCoeff (C 0)⁻¹ C M n) -
      ∑ n ∈ Finset.range (N + 1), x ^ n • M n)
      =O[𝓝 (0 : ℝ)] (fun x => x ^ (N + 1)) := by
  let t := networkTimeCoeff (C 0)⁻¹ C M
  let p (a : ℕ → ℝ) := Polynomial.ofFn (N + 1) (fun n => a n)
  have pc (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ N) : (p a).coeff n = a n :=
    Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega)
  have pe (a : ℕ → ℝ) (x : ℝ) :
      (p a).eval x = ∑ n ∈ Finset.range (N + 1), x ^ n * a n := by
    have hdegree : (p a).natDegree < N + 1 :=
      Polynomial.ofFn_natDegree_lt (Nat.succ_pos N) _
    rw [Polynomial.eval_eq_sum_range' hdegree x]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [pc a n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)), mul_comm]
  apply isBigO_pi.mpr
  intro i
  let r : Polynomial ℝ :=
    (∑ j, p (fun n => C n i j) * p (fun n => t n j)) - p (fun n => M n i)
  have hdvd : (Polynomial.X : Polynomial ℝ) ^ (N + 1) ∣ r := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro n hn
    simp only [r, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have heq :
        (∑ j : ι, ∑ k ∈ Finset.range (n + 1),
          (p (fun n => C n i j)).coeff k * (p (fun n => t n j)).coeff (n - k)) =
        ∑ k ∈ Finset.range (n + 1), (C k *ᵥ t (n - k)) i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [pc _ k (by omega), pc _ (n - k) (by omega),
        Matrix.mulVec, dotProduct]
    rw [heq, pc (fun k => M k i) n (by omega)]
    have hc := congrFun (time_coeff_convolution C M h₀ n) i
    simpa only [Finset.sum_apply, sub_eq_zero] using hc
  refine (Polynomial.isBigO_eval_of_X_pow_dvd (w := id) tendsto_id hdvd).congr_left ?_
  intro x
  change r.eval x = _
  simp only [r, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, pe,
    t, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

public section

/-- The triangular network recurrence gives a residual of the next asymptotic order. -/
theorem network_time_series_residual {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ℕ → Matrix ι ι ℝ) (M : ℕ → ι → ℝ) (_h₀ : IsUnit (C 0).det)
    (A : Ioc (0 : ℝ) 1 → Matrix ι ι ℝ) (m : Ioc (0 : ℝ) 1 → ι → ℝ) (N : ℕ)
    (_hseries : ∃ BC BM ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (ε : ℝ) ≤ ε₀ →
        ‖A ε - ∑ n ∈ Finset.range (N + 1), (ε : ℝ) ^ n • C n‖ ≤
          BC * (ε : ℝ) ^ (N + 1) ∧
        ‖m ε - ∑ n ∈ Finset.range (N + 1), (ε : ℝ) ^ n • M n‖ ≤
          BM * (ε : ℝ) ^ (N + 1)) :
    let t := networkTimeCoeff (C 0)⁻¹ C M
    ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ‖A ε *ᵥ (∑ n ∈ Finset.range (N + 1), (ε : ℝ) ^ n • t n) - m ε‖ ≤
        B * (ε : ℝ) ^ (N + 1) := by
  let t := networkTimeCoeff (C 0)⁻¹ C M
  let val : Ioc (0 : ℝ) 1 → ℝ := Subtype.val
  let l := comap val (𝓝[>] (0 : ℝ))
  let cp (x : ℝ) := ∑ n ∈ Finset.range (N + 1), x ^ n • C n
  let mp (x : ℝ) := ∑ n ∈ Finset.range (N + 1), x ^ n • M n
  let tp (x : ℝ) := ∑ n ∈ Finset.range (N + 1), x ^ n • t n
  have basis := (nhdsGT_basis_Ioc (0 : ℝ)).comap val
  obtain ⟨BC, BM, η, hη, hseries⟩ := _hseries
  have hwindow : ∀ᶠ ε in l, val ε ≤ η :=
    basis.eventually_iff.mpr ⟨η, hη, fun _ hmem => hmem.2⟩
  have hA : (fun ε => A ε - cp (val ε)) =O[l] (fun ε => (val ε) ^ (N + 1)) :=
    isBigO_iff.mpr ⟨BC, hwindow.mono fun ε hε => by
      simpa only [cp, val, Real.norm_of_nonneg (pow_nonneg ε.property.1.le _)]
        using (hseries ε hε).1⟩
  have hm : (fun ε => m ε - mp (val ε)) =O[l] (fun ε => (val ε) ^ (N + 1)) :=
    isBigO_iff.mpr ⟨BM, hwindow.mono fun ε hε => by
      simpa only [mp, val, Real.norm_of_nonneg (pow_nonneg ε.property.1.le _)]
        using (hseries ε hε).2⟩
  have hv : Tendsto val l (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have ht (j : ι) : (fun ε => tp (val ε) j) =O[l] (fun _ => (1 : ℝ)) := by
    have hc : Continuous (fun x : ℝ => tp x j) := by
      simp only [tp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact ((hc.tendsto 0).comp hv).isBigO_one ℝ
  have herr : (fun ε => (A ε - cp (val ε)) *ᵥ tp (val ε))
      =O[l] (fun ε => (val ε) ^ (N + 1)) := by
    apply isBigO_pi.mpr
    intro i
    have hcoord (j : ι) := (isBigO_pi.mp (isBigO_pi.mp hA i) j).mul (ht j)
    simp only [mul_one] at hcoord
    simpa only [Matrix.mulVec, dotProduct, Pi.mul_apply, Finset.sum_apply, Finset.sum_fn] using
      (IsBigO.sum (s := Finset.univ) (fun j _ => hcoord j))
  have hpoly : (fun ε => cp (val ε) *ᵥ tp (val ε) - mp (val ε))
      =O[l] (fun ε => (val ε) ^ (N + 1)) :=
    (time_polynomial_residual C M _h₀ N).comp_tendsto hv
  have hfinal := (herr.add hpoly).sub hm
  have hres : (fun ε => A ε *ᵥ tp (val ε) - m ε)
      =O[l] (fun ε => (val ε) ^ (N + 1)) := by
    apply hfinal.congr_left
    intro ε
    rw [Matrix.sub_mulVec]
    abel
  obtain ⟨B, hbound⟩ := isBigO_iff.mp hres
  obtain ⟨ε₀, hε₀, hcut⟩ := basis.eventually_iff.mp hbound
  exact ⟨B, ε₀, hε₀, fun ε hε => by
    simpa only [tp, t, val, Real.norm_of_nonneg (pow_nonneg ε.property.1.le _)]
      using @hcut ε ⟨ε.property.1, hε⟩⟩

/-- Convergence to a positive definite matrix bounds the inverse near zero. -/
theorem norm_inv_le_of_tendsto_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    (C₀ : Matrix ι ι ℝ) (A : Ioc (0 : ℝ) 1 → Matrix ι ι ℝ) (_h₀ : C₀.PosDef)
    (_hlim : Tendsto A
      (Filter.comap (fun ε : Ioc (0 : ℝ) 1 => (ε : ℝ)) (𝓝 0)) (𝓝 C₀)) :
    ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ‖(A ε)⁻¹‖ ≤ B := by
  let val : Ioc (0 : ℝ) 1 → ℝ := Subtype.val
  let l := comap val (𝓝[>] (0 : ℝ))
  have hdet : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det _).mp _h₀.isUnit
  have hinv : ContinuousAt (fun C : Matrix ι ι ℝ => C⁻¹) C₀ :=
    continuousAt_matrix_inv C₀ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne_zero)
  have hlim : Tendsto (fun ε => (A ε)⁻¹) l (𝓝 C₀⁻¹) :=
    hinv.tendsto.comp (_hlim.mono_left (comap_mono nhdsWithin_le_nhds))
  obtain ⟨B, hbound⟩ := isBigO_iff.mp (hlim.isBigO_one ℝ)
  obtain ⟨ε₀, hε₀, hcut⟩ := ((nhdsGT_basis_Ioc (0 : ℝ)).comap val).eventually_iff.mp hbound
  exact ⟨B, ε₀, hε₀, fun ε hε => by
    simpa only [norm_one, mul_one] using @hcut ε ⟨ε.property.1, hε⟩⟩

end

end EyringKramer.Multiwell.Network

end
