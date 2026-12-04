/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.WellMass
import EyringKramer.Examples.Sharpness.Minima
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Lib.Gaussian.Tails
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Mass of the exact quadratic well

In a sufficiently small mass ball at the starting minimum, the potential is exactly
quadratic. The mass has leading term `2πε / √(αb)` with an exponentially small relative
error from truncating the Gaussian to the ball.
-/

public noncomputable section

open MeasureTheory Set Matrix

namespace EyringKramer.Sharpness

/-- In a sufficiently small ball, the relative mass error is the Gaussian tail. -/
theorem quadratic_well_mass (M : Model) :
    ∃ r₀ > 0, ∀ Ba : MassBall M.V, Ba.r ≤ r₀ →
      ∃ C > 0, ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |wellMass Ba ε / (2 * Real.pi * ε / Real.sqrt (M.profile.α * M.b)) - 1| ≤
          C * Real.exp (-δ / (ε : ℝ)) := by
  obtain ⟨r₀, hr₀, hquadratic, _⟩ := (exact_quadratic_minima M).1
  refine ⟨r₀, hr₀, fun Ba hBa => ?_⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![M.profile.α, M.b]
  have hS : S.PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact M.profile.α_pos
    · exact M.b_pos
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 Ba.r
  have hD : MeasurableSet D := measurableSet_ball
  have hD₀ : D ∈ nhds (0 : EuclideanSpace ℝ (Fin 2)) := Metric.ball_mem_nhds _ Ba.r_pos
  obtain ⟨C, hC, δ, hδ, htail⟩ :=
    quadratic_gaussian_polynomial_tails S hS D hD hD₀ 0 0 (by norm_num)
  refine ⟨C, hC, δ, hδ, 1, zero_lt_one, fun ε _ => ?_⟩
  have hphase (x : EuclideanSpace ℝ (Fin 2)) :
      quadraticPhase S x = (M.profile.α * (x 0) ^ 2 + M.b * (x 1) ^ 2) / 2 := by
    simp [quadraticPhase, S, Fin.sum_univ_two, diagonal_apply]
    ring
  have hZ : quadraticNormalization S ε =
      2 * Real.pi * ε / Real.sqrt (M.profile.α * M.b) := by
    norm_num [quadraticNormalization, S, Matrix.det_diagonal, Fin.prod_univ_two]
  have hmass : wellMass Ba ε = ∫ x in D, quadraticDensity S ε x := by
    have hshift := (measurePreserving_add_right volume M.V.mA).setIntegral_preimage_emb
      (Homeomorph.addRight M.V.mA).measurableEmbedding
      (fun x => Real.exp (-M.V.U x / ε)) (Metric.ball M.V.mA Ba.r)
    have hpre : (fun x => x + M.V.mA) ⁻¹' Metric.ball M.V.mA Ba.r = D := by
      ext x
      simp only [D, mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
    rw [hpre] at hshift
    rw [wellMass, ← hshift]
    apply setIntegral_congr_fun hD
    intro x hx
    have hx' : x + M.V.mA ∈ Metric.ball M.V.mA r₀ := by
      apply Metric.ball_subset_ball hBa
      rw [← hpre] at hx
      exact hx
    change Real.exp (-M.V.U (x + M.V.mA) / ε) = quadraticDensity S ε x
    rw [quadraticDensity, hphase, hquadratic _ hx', ← PiLp.sub_apply, ← PiLp.sub_apply,
      add_sub_cancel_right]
  obtain ⟨_, hZpos, htotal⟩ :=
    (quadratic_gaussian_integral_and_l2_bound S hS).1 ε ε.property.1
  let f := fun x => quadraticDensity S ε x / quadraticNormalization S ε
  have hnonneg (x) : 0 ≤ f x := div_nonneg (Real.exp_pos _).le hZpos.le
  -- The constant polynomial moment gives integrability for the Gaussian at noise ε.
  have hf : Integrable f := by
    let T := (ε : ℝ)⁻¹ • S
    have hT : T.PosDef := hS.smul (inv_pos.mpr ε.property.1)
    have hscaled : quadraticDensity T 1 = quadraticDensity S ε := by
      funext x
      have hsum : (∑ i, ∑ j, x i * T i j * x j) =
          (ε : ℝ)⁻¹ * (∑ i, ∑ j, x i * S i j * x j) := by
        simp only [Finset.mul_sum, T, Matrix.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hphaseT : quadraticPhase T x = quadraticPhase S x / ε := by
        simp only [quadraticPhase, hsum]
        ring
      simp only [quadraticDensity, hphaseT, div_one, neg_div]
    obtain ⟨_, _, htotalT, hmeasure, _⟩ := gaussian_precision_density T hT
    have hZT : quadraticNormalization T 1 = quadraticNormalization S ε := by
      rw [← htotalT, hscaled, htotal]
    have hone : Integrable (fun _ => (1 : ℝ)) (gaussianOfPrecision T hT) := by
      simpa only [MvPolynomial.eval_C] using
        (gaussian_polynomial_moments T hT).1 (MvPolynomial.C 1)
    rw [hmeasure, hscaled, hZT] at hone
    have hmeas : AEMeasurable f volume := by
      dsimp only [f, quadraticDensity, quadraticPhase]
      fun_prop
    simpa only [smul_eq_mul, mul_one] using
      (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hmeas
        (ae_of_all _ hnonneg)).mp hone
  have hprob : (∫ x, f x) = 1 := by
    dsimp only [f]
    rw [integral_div, htotal, div_self hZpos.ne']
  have hratio : wellMass Ba ε / (2 * Real.pi * ε / Real.sqrt (M.profile.α * M.b)) =
      ∫ x in D, f x := by
    rw [← hZ, hmass]
    exact (integral_div _ _).symm
  have hcompl : 1 - (∫ x in D, f x) = ∫ x in Dᶜ, f x := by
    rw [setIntegral_compl hD hf, hprob]
  rw [hratio, abs_sub_comm, hcompl, abs_of_nonneg (integral_nonneg hnonneg)]
  simpa only [pow_zero, one_mul] using (htail ε).1.2

end EyringKramer.Sharpness

end
