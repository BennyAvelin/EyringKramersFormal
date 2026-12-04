/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
import EyringKramer.Correctors.Analysis.Taylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Passage.NeckScaleChoice
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.Taylor.Integral

/-! # Taylor coefficients and parity of the saddle weight

The normalized parameter derivatives of the continued saddle weight at zero are the coefficients
`weightPoly`. The polynomial of order `j` has parity `(-1)^j` under spatial reflection.
-/

noncomputable section

open MvPolynomial
open scoped ContDiff PowerSeries

namespace EyringKramer.CorrectorAnalysis

/-- Normalized derivatives at zero, with no convergence assumption. -/
private def taylorSeriesAtZero (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)

private theorem coeff_taylorSeriesAtZero (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeriesAtZero f) = iteratedDeriv n f 0 / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

private theorem taylorSeriesAtZero_deriv (f : ℝ → ℝ) :
    taylorSeriesAtZero (deriv f) = d⁄dX (taylorSeriesAtZero f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero,
    ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero]

private theorem taylorSeriesAtZero_mul {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    taylorSeriesAtZero (f * g) = taylorSeriesAtZero f * taylorSeriesAtZero g := by
  ext n
  rw [coeff_taylorSeriesAtZero, iteratedDeriv_mul (hf.contDiffAt.of_le (by simp))
    (hg.contDiffAt.of_le (by simp)), Finset.sum_div, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [coeff_taylorSeriesAtZero]
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

/-- The equation for the exponential determines its coefficients through order `m`
from the coefficients of the exponent through that order. -/
private theorem coeff_exp_of_agree {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf₀ : f 0 = 0) {a : PowerSeries ℝ} (ha : PowerSeries.constantCoeff a = 0)
    {m : ℕ}
    (h : ∀ n ≤ m, PowerSeries.coeff n a = PowerSeries.coeff n (taylorSeriesAtZero f)) :
    PowerSeries.coeff m ((PowerSeries.exp ℝ).subst a) =
      PowerSeries.coeff m (taylorSeriesAtZero (fun t => Real.exp (f t))) := by
  let A := (PowerSeries.exp ℝ).subst a
  let B := taylorSeriesAtZero (fun t => Real.exp (f t))
  have hA : d⁄dX A = A * d⁄dX a := by
    dsimp only [A]
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
      PowerSeries.derivative_exp]
  have hB : d⁄dX B = B * d⁄dX (taylorSeriesAtZero f) := by
    have hderiv : deriv (fun t => Real.exp (f t)) = (fun t => Real.exp (f t)) * deriv f :=
      funext fun t => (hf.differentiable (by simp) t).hasDerivAt.exp.deriv
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.exp (f t)) := Real.contDiff_exp.comp hf
    dsimp only [B]
    rw [← taylorSeriesAtZero_deriv, hderiv, taylorSeriesAtZero_mul hexp hf',
      taylorSeriesAtZero_deriv]
  change PowerSeries.coeff m A = PowerSeries.coeff m B
  suffices ∀ n ≤ m, PowerSeries.coeff n A = PowerSeries.coeff n B from this m le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply A]
      change MvPowerSeries.constantCoeff (PowerSeries.subst a (PowerSeries.exp ℝ)) = _
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha, PowerSeries.constantCoeff_exp]
      simp only [B, coeff_taylorSeriesAtZero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, hf₀, Real.exp_zero, map_one]
    | succ k =>
      have hmul :
          PowerSeries.coeff k (A * d⁄dX a) =
            PowerSeries.coeff k (B * d⁄dX (taylorSeriesAtZero f)) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun (i, j) hij => ?_
        have hsum : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih i (by omega) (by omega), PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative, h (j + 1) (by omega)]
      rw [← hA, ← hB, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hmul
      exact mul_right_cancel₀ (by positivity) hmul

private theorem coeff_neg_jet_sum {R : Type*} [CommRing R] (p : ℕ → R) (j n : ℕ) :
    PowerSeries.coeff n (-∑ l ∈ Finset.Icc 1 j, PowerSeries.monomial l (p (l + 2))) =
      if n ∈ Finset.Icc 1 j then -p (n + 2) else 0 := by
  simp only [map_neg, map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq, neg_ite, neg_zero]

private theorem saddle_exponent_coeff {d : ℕ} (V : EKPotential d)
    (ξ : EuclideanSpace ℝ (Fin d)) {r : {r : ℝ // IsNeckScale V r}} (n : ℕ) :
    PowerSeries.coeff (n + 1) (taylorSeriesAtZero (fun t => -secondOrderRemainder V.U V.z t ξ)) =
      -eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.z (n + 1 + 2)) := by
  let R := fun t => secondOrderRemainder V.U V.z t ξ
  let U := fun t : ℝ => V.U (V.z + t • ξ)
  let c := modelPotential V ξ
  let j := n + 1
  obtain ⟨hs, hid, -⟩ := taylor_continuation V r
  have hR := hs.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, ξ)))
  change ContDiff ℝ (⊤ : ℕ∞) R at hR
  have hU := V.isEKPotential.smooth.comp
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => V.z + t • ξ))
  change ContDiff ℝ (⊤ : ℕ∞) U at hU
  have heq : (fun t => t ^ 2 * R t) = fun t => (U t - V.U V.z) - c * t ^ 2 := by
    funext t
    rw [mul_comm c]
    exact hid t ξ
  have hRj : ContDiffAt ℝ (↑(2 + j) : ℕ∞ω) R 0 :=
    hR.contDiffAt.of_le (by simp)
  have hshift :
      iteratedDeriv (2 + j) (fun t => t ^ 2 * R t) 0 / ((2 + j).factorial : ℝ) =
        iteratedDeriv j R 0 / (j.factorial : ℝ) := by
    simpa only [sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
      TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 2 j hRj
  have hUc : ContDiffAt ℝ (↑(2 + j) : ℕ∞ω) (fun t => U t - V.U V.z) 0 :=
    (hU.sub contDiff_const).contDiffAt.of_le (by simp)
  have hc : ContDiffAt ℝ (↑(2 + j) : ℕ∞ω) (fun t : ℝ => c * t ^ 2) 0 := by fun_prop
  have hj : 2 + j ≠ 0 := by omega
  have hj₂ : 2 + j ≠ 2 := by omega
  rw [heq, iteratedDeriv_fun_sub hUc hc,
    iteratedDeriv_fun_sub (hU.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedDeriv_const_mul_field c (fun t : ℝ => t ^ 2),
    iteratedDeriv_const, ite_eq_right hj, sub_zero, iteratedDeriv_fun_pow_zero,
    ite_eq_right hj₂, Nat.cast_zero, mul_zero, sub_zero] at hshift
  have hline : iteratedDeriv (2 + j) U 0 =
      iteratedFDeriv ℝ (2 + j) V.U V.z (fun _ => ξ) := by
    have hd : ContDiffAt ℝ (↑(2 + j) : ℕ∞ω) V.U (V.z + (0 : ℝ) • ξ) :=
      V.isEKPotential.smooth.contDiffAt.of_le (by simp)
    simpa only [zero_smul, add_zero] using hd.iteratedDeriv_comp_add_smul
  rw [hline] at hshift
  have hjet (k : ℕ) : taylorValue V.U V.z k ξ =
      ∑ l ∈ Finset.range (k + 1),
        eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.z l) :=
    (smooth_taylor_jet_integral_remainder V.U V.isEKPotential.smooth V.z k ∅ isCompact_empty).1 ξ
  -- Compare successive Taylor sums to isolate the coefficient.
  have htop := hjet (2 + n + 1)
  simp only [taylorValue, Finset.sum_range_succ _ (2 + n + 1)] at htop
  have hprev := hjet (2 + n)
  unfold taylorValue at hprev
  rw [hprev, add_right_inj] at htop
  rw [coeff_taylorSeriesAtZero, iteratedDeriv_fun_neg, neg_div, ← hshift]
  rw [show 2 + j = 2 + n + 1 by omega, htop, show 2 + n + 1 = n + 1 + 2 by omega]

/-- At each order `j`, `weightPoly` evaluates to the `j`th parameter derivative of `weight` at zero
divided by `j!`. Reflecting the spatial argument multiplies the coefficient by `(-1)^j`. -/
public theorem weight_coefficients {d : ℕ} (V : EKPotential d) :
    ∀ j : ℕ, (∀ ξ : EuclideanSpace ℝ (Fin d),
      eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.z) j) =
        iteratedDeriv j (fun t => weight V t ξ) 0 / (j.factorial : ℝ)) ∧
      ∀ ξ : Fin d → ℝ,
        eval (-ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.z) j) =
          (-1) ^ j * eval ξ (weightPoly (jet V.U V.isEKPotential.smooth V.z) j) := by
  obtain ⟨r₀, hr₀, hscale⟩ := exists_isNeckScale V
  let r : {r : ℝ // IsNeckScale V r} := ⟨r₀, hscale r₀ ⟨hr₀, le_rfl⟩⟩
  intro j
  have hcoeff (ξ : EuclideanSpace ℝ (Fin d)) :
      eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.z) j) =
        iteratedDeriv j (fun t => weight V t ξ) 0 / (j.factorial : ℝ) := by
    let P := jet V.U V.isEKPotential.smooth V.z
    let f := fun t => -secondOrderRemainder V.U V.z t ξ
    let a := -∑ l ∈ Finset.Icc 1 j, PowerSeries.monomial l (P (l + 2))
    let p := fun l => eval (WithLp.ofLp ξ) (P l)
    let b := -∑ l ∈ Finset.Icc 1 j, PowerSeries.monomial l (p (l + 2))
    have ha : PowerSeries.constantCoeff a = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_neg_jet_sum]
      simp
    have hb : PowerSeries.constantCoeff b = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_neg_jet_sum p]
      simp
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      ((taylor_continuation V r).1.comp
        (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, ξ)))).neg
    have hf₀ : f 0 = 0 := by
      simp only [f, secondOrderRemainder, mul_zero, zero_smul, add_zero, sub_self,
        intervalIntegral.integral_zero, neg_zero]
    have hmap := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha)
      (h := eval (WithLp.ofLp ξ)) (PowerSeries.exp (MvPolynomial (Fin d) ℝ))
    have hab : MvPowerSeries.map (eval (WithLp.ofLp ξ)) a = b := by
      simp only [a, b, p, map_neg, map_sum, PowerSeries.monomial, MvPowerSeries.map_monomial]
    rw [← coeff_taylorSeriesAtZero]
    change eval (WithLp.ofLp ξ) (PowerSeries.coeff j (PowerSeries.subst a
      (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))) = _
    rw [← PowerSeries.coeff_map]
    change PowerSeries.coeff j (MvPowerSeries.map (eval (WithLp.ofLp ξ))
      (PowerSeries.subst a (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))) = _
    rw [hmap, hab, PowerSeries.map_exp]
    apply coeff_exp_of_agree hf hf₀ hb
    intro n hn
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply b, hb, coeff_taylorSeriesAtZero,
        iteratedDeriv_zero, hf₀, zero_div]
    | succ n =>
      rw [coeff_neg_jet_sum p, ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hn⟩)]
      exact (saddle_exponent_coeff V ξ (r := r) n).symm
  refine ⟨hcoeff, fun ξ => ?_⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ξ
  have hreflect : (fun t => weight V t (-x)) = fun t => weight V (-t) x := by
    funext t
    simp only [weight, secondOrderRemainder, smul_neg, mul_neg, neg_smul]
    have hdiag (z : EuclideanSpace ℝ (Fin d)) :
        iteratedFDeriv ℝ 2 V.U z (fun _ => -x) =
          iteratedFDeriv ℝ 2 V.U z (fun _ => x) := by
      simpa only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        neg_one_sq, one_smul] using (iteratedFDeriv ℝ 2 V.U z).map_smul_univ
        (fun _ => (-1 : ℝ)) (fun _ => x)
    simp only [hdiag]
  change eval (WithLp.ofLp (-x)) _ = _ * eval (WithLp.ofLp x) _
  rw [hcoeff, hcoeff, hreflect, iteratedDeriv_comp_neg j (fun t => weight V t x) 0]
  simp only [neg_zero, smul_eq_mul, mul_div_assoc]

end EyringKramer.CorrectorAnalysis
