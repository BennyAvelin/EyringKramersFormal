/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Foundations.Gaussian
import EyringKramer.Coefficients.CorrectedField
import EyringKramer.Correctors.Algebra.FrameTransferAlgebra
import EyringKramer.Correctors.Analysis.PolynomialMoments
import EyringKramer.Correctors.Analysis.EnergyConvolution
import EyringKramer.Multiwell.LocalSaddle.PolynomialRecursion
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import EyringKramer.Multiwell.LocalSaddle.GaussianBounds
import EyringKramer.Multiwell.LocalSaddle.JetIdentities
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.LocalSaddle.EnergyComparison
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Correctors.Analysis.CutoffBasic
import EyringKramer.Correctors.Analysis.PolynomialMajorants
import EyringKramer.Correctors.Analysis.PolynomialTails
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Gaussian.Moments
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # Saddle energy coefficients -/

public noncomputable section

open MeasureTheory MvPolynomial Set Finset
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

open CorrectorAnalysis (taylorEnergyPolynomial taylorEnergyPolynomial_eq_energyPolynomial
  eval_taylorEnergyPolynomial_sum)

-- The recursion reflection argument adapts `Correctors/Algebra/Parity.lean`
-- (Benny Avelin, Apache-2.0) to the actual frame jets. Operator commutation uses
-- the orthogonal conjugation theorem, specialized to the negating isometry.
variable {d : ℕ}

private abbrev ParityPoly (d : ℕ) := MvPolynomial (Fin d) ℝ

private abbrev energyReflect (d : ℕ) : ParityPoly d →ₐ[ℝ] ParityPoly d :=
  linearSubst (-(1 : Matrix (Fin d) (Fin d) ℝ))

private theorem energyReflect_C (c : ℝ) : energyReflect d (C c) = C c :=
  (energyReflect d).commutes c

private theorem energyReflect_X (i : Fin d) : energyReflect d (X i) = -X i := by
  simp [energyReflect, Matrix.one_apply, apply_ite, ite_mul]

private theorem pderiv_energyReflect (i : Fin d) (q : ParityPoly d) :
    pderiv i (energyReflect d q) = -energyReflect d (pderiv i q) := by
  change pderiv i (linearSubst (-(1 : Matrix (Fin d) (Fin d) ℝ)) q) = _
  rw [pderiv_linearSubst]
  simp [energyReflect, Matrix.one_apply, apply_ite, ite_mul]

private theorem energy_frameMatrix_neg :
    frameMatrix (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) =
        -(1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp [frameMatrix, PiLp.single_apply, Matrix.one_apply]

private theorem energy_polyComp_neg (q : ParityPoly d) :
    polyComp (LinearIsometryEquiv.neg ℝ) q = energyReflect d q := by
  rw [energyReflect, ← energy_frameMatrix_neg, linearSubst_eq_aeval, polyComp]

private theorem ouOperator_energyReflect (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (q : ParityPoly d) :
    ouOperator lam S (energyReflect d q) = energyReflect d (ouOperator lam S q) := by
  simpa only [energy_polyComp_neg, energy_frameMatrix_neg, Matrix.transpose_neg,
    Matrix.transpose_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
    Matrix.mul_one, neg_neg] using
    ouOperator_polyComp_conjugate lam S (LinearIsometryEquiv.neg ℝ) q

private theorem energyReflect_pderiv_jet {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z)
    (j : ℕ) (i : Fin d) :
    energyReflect d (pderiv i (F.data.P (j + 2))) =
      C ((-1 : ℝ) ^ (j + 1)) * pderiv i (F.data.P (j + 2)) := by
  have hjet : (F.data.P (j + 2)).IsHomogeneous (j + 2) := by
    change (jet U.U U.smooth z.val (j + 2)).IsHomogeneous (j + 2)
    unfold jet
    apply IsHomogeneous.sum
    intro f _
    apply IsHomogeneous.C_mul
    simpa using
      (IsHomogeneous.prod Finset.univ (fun k => X (R := ℝ) (f k)) (fun _ => 1)
        (fun k _ => isHomogeneous_X ℝ (f k)))
  have hderiv :
      (pderiv i (F.data.P (j + 2))).IsHomogeneous (j + 1) :=
    hjet.pderiv
  simpa only [energyReflect, linearSubst_one, AlgHom.id_apply, smul_eq_C_mul] using
    hderiv.linearSubst_neg 1

private theorem energy_corrector_sign_mul (j k : ℕ) (hj : j ≤ k) :
    (-1 : ℝ) ^ (k + 1) * (-1) ^ (j + 1) = -((-1) ^ (k - j + 1)) := by
  rw [← pow_add, show k + 1 + (j + 1) = (k - j + 1 + 1) + 2 * j by omega,
    TauCeti.neg_one_pow_add_two_mul, pow_succ, mul_neg_one]

private theorem corrector_polynomial_parity {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) (k : ℕ) (hk : 1 ≤ k) (ξ : Fin d → ℝ) :
    eval (-ξ) (p k) = (-1 : ℝ) ^ (k + 1) * eval ξ (p k) := by
  classical
  obtain ⟨p₀, _, hunique⟩ := corrector_sequence_exists_unique F
  let D := F.data
  have hpD : IsCorrectorSeq D p := hp
  let s (n : ℕ) := C ((-1 : ℝ) ^ (n + 1)) (σ := Fin d)
  let q (n : ℕ) := s n * energyReflect d (p n)
  have hs_sq (n : ℕ) : s n * s n = 1 := by
    simp only [s, ← map_mul, TauCeti.neg_one_pow_mul_neg_one_pow, map_one]
  have hjet (j : ℕ) (i : Fin d) :
      energyReflect d (pderiv i (D.P (j + 2))) = s j * pderiv i (D.P (j + 2)) :=
    energyReflect_pderiv_jet F j i
  have haxis (j : ℕ) :
      energyReflect d (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) =
        s j * ∑ i, C (D.e i) * pderiv i (D.P (j + 2)) := by
    simp only [map_sum, map_mul, energyReflect_C, hjet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hcoordinate :
      energyReflect d (∑ i, C (D.e i) * X i) = -(∑ i, C (D.e i) * X i) := by
    simp only [map_sum, map_mul, energyReflect_C, energyReflect_X, mul_neg, Finset.sum_neg_distrib]
  have hq_deriv (i : Fin d) (m : ℕ) :
      pderiv i (q m) = -s m * energyReflect d (pderiv i (p m)) := by
    change pderiv i (C ((-1 : ℝ) ^ (m + 1)) * energyReflect d (p m)) = _
    rw [pderiv_C_mul, pderiv_energyReflect, mul_neg, neg_mul]
  -- Reflect the recurrence and compare the sign of the forcing and of each summand.
  have hq : IsCorrectorSeq D q := by
    intro n hn
    change ouOperator D.lam D.S (C ((-1 : ℝ) ^ (n + 1)) * energyReflect d (p n)) = _
    rw [ouOperator_C_mul, ouOperator_energyReflect, hpD n hn]
    change s n * energyReflect d _ = _
    simp only [map_sub, map_neg, haxis]
    rw [mul_sub, mul_neg, ← mul_assoc (s n) (s n), hs_sq, one_mul]
    congr 1
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hs : s n * s j = -s (n - j) := by
      simp only [s, ← map_mul, energy_corrector_sign_mul j n (Finset.mem_Ico.mp hj).2.le, map_neg]
    simp only [map_sub, map_mul, energyReflect_C, haxis, hcoordinate]
    rw [mul_sub]
    congr 1
    · simp only [map_sum, map_mul, hjet, Finset.mul_sum, hq_deriv]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        s n * (s j * pderiv i (D.P (j + 2)) * energyReflect d (pderiv i (p (n - j)))) =
            (s n * s j) * (pderiv i (D.P (j + 2)) * energyReflect d (pderiv i (p (n - j)))) :=
          by ring
        _ = _ := by rw [hs, mul_left_comm]
    · dsimp only [q]
      calc
        _ = -(s n * s j) * (C D.lam * (∑ i, C (D.e i) * X i) *
            (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) * energyReflect d (p (n - j))) := by ring
        _ = _ := by rw [hs, neg_neg]; ring
  have hqp : q k = p k := (hunique q hq k hk).trans (hunique p hp k hk).symm
  have heval := congrArg (eval ξ) hqp
  change eval ξ (s k * energyReflect d (p k)) = eval ξ (p k) at heval
  simp only [s, map_mul, eval_C, energyReflect, eval_linearSubst, Matrix.neg_mulVec,
    Matrix.one_mulVec] at heval
  rw [← heval, TauCeti.neg_one_pow_mul_neg_one_pow_mul]

/-- Corrector fields and weights have the parity of their order, and odd energy
coefficients have zero Gaussian mean. -/
theorem corrector_energy_parity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    (∀ (k : ℕ) (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      eval (WithLp.ofLp (-ξ)) (correctorField F.data p k i) =
        (-1 : ℝ) ^ k * eval (WithLp.ofLp ξ) (correctorField F.data p k i)) ∧
    (∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)),
      eval (WithLp.ofLp (-ξ)) (weightPoly F.data.P m) =
        (-1 : ℝ) ^ m * eval (WithLp.ofLp ξ) (weightPoly F.data.P m)) ∧
    ∀ n m : ℕ, Odd m → gaussMean z.precision F.posDef (energyPolynomial F.data p n m) = 0 := by
  classical
  have hparity := corrector_polynomial_parity F p hp
  have hprofile := profile_gradient F p hp
  have hfield (k : ℕ) (i : Fin d) (ξ : Fin d → ℝ) :
      eval (-ξ) (correctorField F.data p k i) =
        (-1 : ℝ) ^ k * eval ξ (correctorField F.data p k i) := by
    by_cases hk : k = 0
    · subst k
      simp only [hprofile.2.1 i, eval_C, pow_zero, one_mul]
    have hkpos : 1 ≤ k := by omega
    have hpoly : energyReflect d (p k) = C ((-1 : ℝ) ^ (k + 1)) * p k := by
      apply MvPolynomial.funext
      intro x
      simpa only [energyReflect, eval_linearSubst, Matrix.neg_mulVec, Matrix.one_mulVec,
        eval_mul, eval_C] using hparity k hkpos x
    have hderiv := congrArg (fun q => eval ξ (pderiv i q)) hpoly
    simp only [pderiv_energyReflect, pderiv_C_mul, map_neg, energyReflect,
      eval_linearSubst, Matrix.neg_mulVec, Matrix.one_mulVec, eval_mul, eval_C] at hderiv
    have hd : eval (-ξ) (pderiv i (p k)) = (-1) ^ k * eval ξ (pderiv i (p k)) := by
      rw [pow_succ, mul_neg_one, neg_mul] at hderiv
      exact neg_injective hderiv
    simp only [hprofile.2.2.1 k hkpos i, eval_sub, eval_mul, eval_C, eval_X,
      eval_sum, Pi.neg_apply, hd, hparity k hkpos, pow_succ,
      mul_neg, Finset.sum_neg_distrib]
    ring
  have hweight_euclidean := weight_polynomial_parity U.U U.smooth z.val z.property.1
  have hweight (m : ℕ) (ξ : Fin d → ℝ) :
      eval (-ξ) (weightPoly F.data.P m) =
        (-1 : ℝ) ^ m * eval ξ (weightPoly F.data.P m) := by
    simpa only [SaddleFrame.data, WithLp.ofLp_neg, WithLp.ofLp_toLp] using
      hweight_euclidean m (WithLp.toLp 2 ξ)
  refine ⟨?_, hweight_euclidean, ?_⟩
  · intro k i ξ
    simpa only [WithLp.ofLp_neg] using hfield k i (WithLp.ofLp ξ)
  · intro n m hm
    apply ((CorrectorAnalysis.polynomial_gaussian_integrable z.precision F.posDef
      (energyPolynomial F.data p n m) 1 zero_lt_one).2 ?_).2
    intro ξ
    have henergy : eval (-ξ) (energyPolynomial F.data p n m) =
        (-1 : ℝ) ^ m * eval ξ (energyPolynomial F.data p n m) := by
      simp only [energyPolynomial, eval_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hkj : k + j ≤ m
      · simp only [hkj, ite_true, eval_mul, eval_sum, hweight, hfield, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsign : (-1 : ℝ) ^ (m - k - j) * (-1) ^ k * (-1) ^ j = (-1) ^ m := by
          rw [← pow_add, ← pow_add, show m - k - j + k + j = m by omega]
        calc
          _ = ((-1 : ℝ) ^ (m - k - j) * (-1) ^ k * (-1) ^ j) *
              (eval ξ (weightPoly F.data.P (m - k - j)) *
                (eval ξ (correctorField F.data p k i) *
                  eval ξ (correctorField F.data p j i))) := by ring
          _ = _ := by rw [hsign]
      · simp only [hkj, ite_false, map_zero, mul_zero]
    rw [henergy, hm.neg_one_pow, neg_one_mul]

/-- The zeroth saddle coefficient is one, and every coefficient is the Gaussian mean of the
weighted corrector field convolution. -/
theorem saddle_series_coefficient_formula {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    capCoeff F.data p hp 0 = 1 ∧ ∀ n : ℕ,
      capCoeff F.data p hp n = gaussMean z.precision F.posDef
        (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          weightPoly F.data.P (2 * n - k - l) *
            ∑ i, correctorField F.data p k i * correctorField F.data p l i) := by
  refine ⟨?_, fun _ => rfl⟩
  -- The order-zero calculation follows Correctors/Algebra/LeadingCoefficient.lean.
  have hfield (i : Fin d) : correctorField F.data p 0 i = C (F.data.e i) :=
    (profile_gradient F p hp).2.1 i
  simp only [capCoeff, Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero,
    (weight_polynomial_formula F.data.P).1, hfield, F.data.sum_axis_mul_self, one_mul,
    gaussMean, map_one]
  change (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ)
    ∂ProbabilityTheory.multivariateGaussian 0 z.precision⁻¹) = 1
  rw [← saddle_gaussian_covariance F]
  simp only [integral_const, probReal_univ, one_smul]

-- The cutoff and finite-series calculations below adapt the Apache-2.0 proofs in
-- Correctors/Analysis/Energy.lean and EnergyExpansion.lean (Benny Avelin).
private theorem trial_gaussian_integral {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ ξ, f ξ ∂gaussianOfPrecision z.precision F.posDef) =
      (quadraticNormalization z.precision 1)⁻¹ *
        ∫ ξ, f ξ * Real.exp (-precisionQuadratic z.precision ξ) := by
  obtain ⟨_, hZ, _, hμ, _⟩ := gaussian_precision_density z.precision F.posDef
  rw [hμ, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (ρ := fun ξ => quadraticDensity z.precision 1 ξ / quadraticNormalization z.precision 1)
    (by unfold quadraticDensity quadraticPhase; fun_prop)
    (ae_of_all _ fun ξ => div_nonneg (Real.exp_nonneg _) hZ.le),
    ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [smul_eq_mul, quadraticDensity, div_one, quadraticPhase_eq_dotProduct,
    precisionQuadratic]
  ring

private theorem trial_cutoff_moment_bound {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ)
    (P : MvPolynomial (Fin d) ℝ) (ε : Ioc (0 : ℝ) 1) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P)
      (gaussianOfPrecision z.precision F.posDef) ∧
    |∫ ξ : EuclideanSpace ℝ (Fin d),
      χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
        ∂gaussianOfPrecision z.precision F.posDef| ≤
      ∫ ξ : EuclideanSpace ℝ (Fin d), |eval (WithLp.ofLp ξ) P|
        ∂gaussianOfPrecision z.precision F.posDef := by
  have hP := ((gaussian_polynomial_moments z.precision F.posDef).1 P).abs
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P) :=
    (((hχ.1.continuous.comp (by fun_prop)).pow 2).mul
      (P.continuous_eval.comp (PiLp.continuous_ofLp 2 _)))
  have hpoint (ξ : EuclideanSpace ℝ (Fin d)) :
      ‖χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P‖ ≤
        |eval (WithLp.ofLp ξ) P| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (hχ.2.1 _).1 (hχ.2.1 _).2)
  have hf := hP.mono' hcont.aestronglyMeasurable (ae_of_all _ hpoint)
  refine ⟨hf, ?_⟩
  have hnorm := norm_integral_le_integral_norm
    (μ := gaussianOfPrecision z.precision F.posDef)
    (fun ξ => χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P)
  apply le_trans _ (integral_mono_ae hf.norm hP (ae_of_all _ hpoint))
  simpa only [Real.norm_eq_abs] using hnorm

private theorem trial_cutoff_removal {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ)
    (P : MvPolynomial (Fin d) ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      |(∫ ξ : EuclideanSpace ℝ (Fin d),
          χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P
            ∂gaussianOfPrecision z.precision F.posDef) -
        gaussMean z.precision F.posDef P| ≤ C * Real.exp (-c / ε) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ (z.val + x)
  have hQ : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      saddleQuadratics z (z.val + x)) := by
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  have hnear : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in nhds 0,
      (saddleQuadratics z (z.val + x)).1 < 2 * N.r ∧
        (saddleQuadratics z (z.val + x)).2 < N.r / 2 := by
    apply ((continuous_fst.comp hQ).continuousAt.eventually_lt continuousAt_const ?_).and
      ((continuous_snd.comp hQ).continuousAt.eventually_lt continuousAt_const ?_)
    · simpa [saddleQuadratics] using mul_pos two_pos N.radius_pos
    · simpa [saddleQuadratics] using half_pos N.radius_pos
  obtain ⟨b, hb, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hone (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < b) : ψ x = 1 := by
    obtain ⟨hg, hj⟩ := hball (by simpa only [dist_zero_right] using hx)
    exact hχ.2.2.2.2.1 _ hg.le hj.le
  obtain ⟨C, c, hc, htail⟩ :=
    (CorrectorAnalysis.polynomial_gaussian_tail z.precision F.posDef P 1 b
      zero_lt_one hb).2 ψ (hχ.1.continuous.comp (by fun_prop)).measurable
        (fun x => hχ.2.1 _) hone
  have hZ := (gaussian_precision_density z.precision F.posDef).2.1
  refine ⟨(quadraticNormalization z.precision 1)⁻¹ * C, c, hc, fun ε => ?_⟩
  rw [gaussMean_eq_integral, trial_gaussian_integral F, trial_gaussian_integral F,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hZ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hZ.le)
  simpa only [ψ, neg_one_mul, quadraticPhase_eq_dotProduct, precisionQuadratic] using htail ε

private theorem trial_even_sum {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) (n : ℕ) (ε : Ioc (0 : ℝ) 1) :
    (∑ m ∈ Finset.range (2 * n + 2), (Real.sqrt (ε : ℝ)) ^ m *
      gaussMean z.precision F.posDef (energyPolynomial F.data p n m)) =
    ∑ k ∈ Finset.range (n + 1), (ε : ℝ) ^ k *
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k)) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, Finset.sum_range_two_mul]
  have hodd : (∑ k ∈ Finset.range (n + 1), (Real.sqrt (ε : ℝ)) ^ (2 * k + 1) *
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [(corrector_energy_parity F p hp).2.2 n (2 * k + 1) ⟨k, rfl⟩, mul_zero]
  rw [hodd, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_mul, Real.sq_sqrt ε.property.1.le]

variable {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

private theorem trial_model_mass (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    saddleLeading z = (z.lam / (2 * Real.pi)) * quadraticNormalization z.precision 1 := by
  have h := (leading_gaussian_density F p hp).2.1
  have hfun := (leading_gaussian_density F p hp).1
  have hZ := (gaussian_precision_density z.precision F.posDef).2.2.1
  rw [show (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-quadraticTerm U.U z.val ξ) * profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2) =
      (fun ξ => (z.lam / (2 * Real.pi)) * quadraticDensity z.precision 1 ξ) by
        funext ξ
        simpa only [quadraticDensity, div_one, quadraticPhase_eq_dotProduct,
          precisionQuadratic] using hfun ξ,
    integral_const_mul, hZ] at h
  exact h.symm

private theorem trial_main_normalized (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ)
    (n : ℕ) (ε : Ioc (0 : ℝ) 1) :
    gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε) /
      energyScale d L.H ε =
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
        ((z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ)) *
          normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ *
            ‖∑ k ∈ range (n + 1), (Real.sqrt (ε : ℝ)) ^ k •
              evalVec (correctorField F.data p k) ξ‖ ^ 2 := by
  have hscale : (Real.sqrt (ε : ℝ)) ^ d = (ε : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ε.property.1.le]
    congr 1
    ring
  have hK : energyScale d L.H ε ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)).ne'
  rw [main_energy_rescale, hscale]
  change energyScale d L.H ε * _ / energyScale d L.H ε = _
  rw [mul_div_cancel_left₀ _ hK]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => ?_)]
  · apply integral_congr_ae
    apply ae_of_all
    intro ξ
    dsimp only
    rw [profile_field_eq F p hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc
      _ = χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
          (Real.exp (-quadraticTerm U.U z.val ξ) *
            profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2) *
          normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ *
            ‖∑ k ∈ range (n + 1), (Real.sqrt (ε : ℝ)) ^ k •
              evalVec (correctorField F.data p k) ξ‖ ^ 2 := by ring
      _ = _ := by rw [(leading_gaussian_density F p hp).1]
  · have hz : χ (z.val + Real.sqrt (ε : ℝ) • ξ) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hξ (hχ.2.2.1 h))
    simp only [hz, zero_pow two_ne_zero, zero_mul]

private theorem trial_taylor_integral (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ)
    (n L' : ℕ) (ε : Ioc (0 : ℝ) 1) :
    (∫ ξ : EuclideanSpace ℝ (Fin d),
      χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
        ((z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ)) *
          (∑ w ∈ range (L' + 1), (Real.sqrt (ε : ℝ)) ^ w *
            eval (WithLp.ofLp ξ) (weightPoly F.data.P w)) *
          ‖∑ k ∈ range (n + 1), (Real.sqrt (ε : ℝ)) ^ k •
            evalVec (correctorField F.data p k) ξ‖ ^ 2) =
    saddleLeading z * ∑ l ∈ range (L' + 2 * n + 1), (Real.sqrt (ε : ℝ)) ^ l *
      (∫ ξ : EuclideanSpace ℝ (Fin d),
        χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
          eval (WithLp.ofLp ξ) (taylorEnergyPolynomial F.data p n L' l)
            ∂gaussianOfPrecision z.precision F.posDef) := by
  let t := Real.sqrt (ε : ℝ)
  let P := taylorEnergyPolynomial F.data p n L'
  let f := fun l (ξ : EuclideanSpace ℝ (Fin d)) =>
    χ (z.val + t • ξ) ^ 2 * eval (WithLp.ofLp ξ) (P l)
  have heq : (∫ ξ, ∑ l ∈ range (L' + 2 * n + 1), t ^ l * f l ξ
      ∂gaussianOfPrecision z.precision F.posDef) =
      ∑ l ∈ range (L' + 2 * n + 1), t ^ l *
        ∫ ξ, f l ξ ∂gaussianOfPrecision z.precision F.posDef := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro l _
      exact ((trial_cutoff_moment_bound N F χ hχ (P l) ε).1).const_mul _
  rw [← heq, trial_gaussian_integral F, trial_model_mass F p hp, mul_assoc,
    mul_inv_cancel_left₀ (quadraticNormalization_pos _ F.posDef zero_lt_one).ne',
    ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  have heval := eval_taylorEnergyPolynomial_sum F.data p n L' t ξ
  change χ (z.val + t • ξ) ^ 2 *
    ((z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ)) *
      _ * _ = _
  rw [mul_assoc (χ (z.val + t • ξ) ^ 2 * _), heval]
  dsimp only [f, P]
  simp_rw [show ∀ l, t ^ l * (χ (z.val + t • ξ) ^ 2 *
      eval (WithLp.ofLp ξ) (taylorEnergyPolynomial F.data p n L' l)) =
      χ (z.val + t • ξ) ^ 2 *
        (t ^ l * eval (WithLp.ofLp ξ) (taylorEnergyPolynomial F.data p n L' l))
      from fun _ => by ring, ← mul_sum]
  ring

private theorem trial_integrated_weight_error (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ B : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      |(∫ ξ : EuclideanSpace ℝ (Fin d),
          χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
            ((z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ)) *
              normalizedWeight U.U z.val (Real.sqrt (ε : ℝ)) ξ *
                ‖∑ k ∈ range (n + 1), (Real.sqrt (ε : ℝ)) ^ k •
                  evalVec (correctorField F.data p k) ξ‖ ^ 2) -
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
            ((z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ)) *
              (∑ w ∈ range (2 * n + 2), (Real.sqrt (ε : ℝ)) ^ w *
                eval (WithLp.ofLp ξ) (weightPoly F.data.P w)) *
              ‖∑ k ∈ range (n + 1), (Real.sqrt (ε : ℝ)) ^ k •
                evalVec (correctorField F.data p k) ξ‖ ^ 2)| ≤ B * (ε : ℝ) ^ (n + 1) := by
  classical
  let q := 3 * (2 * n + 2)
  obtain ⟨A, hA, hrem⟩ := (saddle_weight_remainder N F).2.2 (2 * n + 1)
  obtain ⟨P, hP⟩ :=
    CorrectorAnalysis.exists_sum_pow_smul_evalVec_sq_le (correctorField F.data p) n
  let Q : MvPolynomial (Fin d) ℝ := (C 2 * (1 + ∑ i, X i ^ 2)) ^ q * P
  have hQ (ξ : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖ξ‖) ^ q * |eval (WithLp.ofLp ξ) P| ≤ |eval (WithLp.ofLp ξ) Q| := by
    have hrad : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖ξ‖ - 1)]
    have heval : eval (WithLp.ofLp ξ) Q =
        (2 * (1 + ‖ξ‖ ^ 2)) ^ q * eval (WithLp.ofLp ξ) P := by
      simp only [Q, map_mul, map_pow, eval_C, map_add, map_one, map_sum, eval_X,
        EuclideanSpace.real_norm_sq_eq]
    rw [heval, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (1 + ‖ξ‖ ^ 2)) ^ q)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hrad q) (abs_nonneg _)
  let c := z.lam / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg F.lam_pos.le (by positivity)
  let W := fun ξ : EuclideanSpace ℝ (Fin d) =>
    c * (|eval (WithLp.ofLp ξ) Q| * Real.exp (-(7 / 8) * precisionQuadratic z.precision ξ))
  have hW : Integrable W :=
    ((((gaussian_normalization_moments_tails z.precision F.posDef).1 (7 / 8)
      (by norm_num)).2.1 Q)).const_mul c
  have hW₀ (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ W ξ := by dsimp only [W]; positivity
  refine ⟨A * ∫ ξ, W ξ, fun ε => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  have hδpos : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨hδpos.le, Real.sqrt_le_one.mpr ε.property.2⟩
  let ψ := fun ξ : EuclideanSpace ℝ (Fin d) => χ (z.val + δ • ξ)
  let R := fun ξ : EuclideanSpace ℝ (Fin d) =>
    ∑ k ∈ range (n + 1), δ ^ k • evalVec (correctorField F.data p k) ξ
  let ρ := fun ξ : EuclideanSpace ℝ (Fin d) => c * Real.exp (-precisionQuadratic z.precision ξ)
  let T := fun ξ : EuclideanSpace ℝ (Fin d) => ∑ j ∈ range (2 * n + 2),
    δ ^ j * eval (WithLp.ofLp ξ) (weightPoly F.data.P j)
  let G := fun ξ => ψ ξ ^ 2 * ρ ξ * normalizedWeight U.U z.val δ ξ * ‖R ξ‖ ^ 2
  let H := fun ξ => ψ ξ ^ 2 * ρ ξ * T ξ * ‖R ξ‖ ^ 2
  have hψcont : Continuous ψ := hχ.1.continuous.comp (by fun_prop)
  have hψcompact : HasCompactSupport ψ := hχ.2.2.2.1.comp_homeomorph
    ((Homeomorph.smulOfNeZero δ hδpos.ne').trans (Homeomorph.addLeft z.val))
  have hRcont : Continuous R := by
    apply continuous_finsetSum
    intro k _
    apply continuous_const.fun_smul
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i => (correctorField F.data p k i).continuous_eval.comp
        (PiLp.continuous_ofLp 2 _))
  have hρcont : Continuous ρ := by unfold ρ precisionQuadratic; fun_prop
  have hint (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : Continuous w) :
      Integrable (fun ξ => ψ ξ ^ 2 * ρ ξ * w ξ * ‖R ξ‖ ^ 2) := by
    have hcont : Continuous (fun ξ => ψ ξ ^ 2 * ρ ξ * w ξ * ‖R ξ‖ ^ 2) := by fun_prop
    apply hcont.integrable_of_hasCompactSupport
    have hs : HasCompactSupport (fun ξ => ψ ξ ^ 2) :=
      hψcompact.comp_left (g := fun a : ℝ => a ^ 2) (by norm_num)
    exact ((hs.mul_right (f' := ρ)).mul_right (f' := w)).mul_right
      (f' := fun ξ => ‖R ξ‖ ^ 2)
  have hG : Integrable G := hint (normalizedWeight U.U z.val δ) (by
    have hs := (weight_exponent_continuation U.U U.smooth z.val ∅
      (starConvex_empty _) Bornology.isBounded_empty z.precision F.posDef
        z.property.1 (by simp)).1
    exact ((hs.continuous.comp (continuous_const.prodMk continuous_id)).rexp))
  have hH : Integrable H := hint T (by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul
      ((weightPoly F.data.P j).continuous_eval.comp (PiLp.continuous_ofLp 2 _)))
  have hbound (ξ : EuclideanSpace ℝ (Fin d)) : |G ξ - H ξ| ≤ A * δ ^ (2 * n + 2) * W ξ := by
    by_cases hξ : z.val + δ • ξ ∈ N.domain
    · have hcut : ψ ξ ^ 2 ≤ 1 := pow_le_one₀ (hχ.2.1 _).1 (hχ.2.1 _).2
      have hr : |normalizedWeight U.U z.val δ ξ - T ξ| ≤
          A * δ ^ (2 * n + 2) * (1 + ‖ξ‖) ^ q *
            Real.exp (precisionQuadratic z.precision ξ / 8) := by
        simpa only [Nat.add_assoc, show (1 + 1 : ℕ) = 2 from rfl] using hrem ε ξ hξ
      have hdiff : G ξ - H ξ = ψ ξ ^ 2 * ρ ξ *
          (normalizedWeight U.U z.val δ ξ - T ξ) * ‖R ξ‖ ^ 2 := by dsimp only [G, H]; ring
      rw [hdiff, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hc (Real.exp_nonneg _))),
        abs_of_nonneg (sq_nonneg ‖R ξ‖)]
      calc
        _ ≤ 1 * ρ ξ *
            (A * δ ^ (2 * n + 2) * (1 + ‖ξ‖) ^ q *
              Real.exp (precisionQuadratic z.precision ξ / 8)) *
              |eval (WithLp.ofLp ξ) P| := by
          gcongr
          exact hP δ hδ ξ
        _ = A * δ ^ (2 * n + 2) *
            (c * Real.exp (-precisionQuadratic z.precision ξ) *
              Real.exp (precisionQuadratic z.precision ξ / 8) *
                ((1 + ‖ξ‖) ^ q * |eval (WithLp.ofLp ξ) P|)) := by dsimp only [ρ]; ring
        _ ≤ A * δ ^ (2 * n + 2) *
            (c * Real.exp (-precisionQuadratic z.precision ξ) *
              Real.exp (precisionQuadratic z.precision ξ / 8) *
                |eval (WithLp.ofLp ξ) Q|) := by gcongr; exact hQ ξ
        _ = _ := by
          dsimp only [W]
          rw [show -(7 / 8 : ℝ) * precisionQuadratic z.precision ξ =
            -precisionQuadratic z.precision ξ + precisionQuadratic z.precision ξ / 8 by ring,
            Real.exp_add]
          ring
    · have hz : ψ ξ = 0 := by
        change χ (z.val + δ • ξ) = 0
        exact image_eq_zero_of_notMem_tsupport (fun h => hξ (hχ.2.2.1 h))
      simp only [G, H, hz, zero_pow two_ne_zero, zero_mul, sub_self, abs_zero]
      positivity
  have hpower : δ ^ (2 * n + 2) = (ε : ℝ) ^ (n + 1) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, Real.sq_sqrt ε.property.1.le]
  change |(∫ ξ, G ξ) - ∫ ξ, H ξ| ≤ _
  rw [← integral_sub hG hH]
  calc
    _ ≤ ∫ ξ, A * δ ^ (2 * n + 2) * W ξ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le (f := fun ξ => G ξ - H ξ)
          (hW.const_mul _) (ae_of_all _ fun ξ => by
            simpa only [Real.norm_eq_abs] using hbound ξ)
    _ = _ := by rw [integral_const_mul, hpower]; ring

private theorem trial_finite_cutoff_removal (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1, ∀ m ∈ range (2 * n + 2),
      |(∫ ξ : EuclideanSpace ℝ (Fin d),
          χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
            eval (WithLp.ofLp ξ) (energyPolynomial F.data p n m)
              ∂gaussianOfPrecision z.precision F.posDef) -
        gaussMean z.precision F.posDef (energyPolynomial F.data p n m)| ≤
          C * Real.exp (-c / ε) := by
  classical
  choose C c hc hcut using fun m =>
    trial_cutoff_removal N F χ hχ (energyPolynomial F.data p n m)
  let s := range (2 * n + 2)
  have hs : s.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have ht : (s.image c).Nonempty := hs.image c
  let c₀ := (s.image c).min' ht
  have hc₀ : 0 < c₀ := by
    obtain ⟨m, _, hm⟩ := mem_image.mp (min'_mem _ ht)
    exact (hc m).trans_eq hm
  refine ⟨∑ m ∈ s, |C m|, c₀, hc₀, fun ε m hm => ?_⟩
  have hcm : c₀ ≤ c m := min'_le _ _ (mem_image_of_mem c hm)
  have hC : |C m| ≤ ∑ j ∈ s, |C j| := single_le_sum (fun j _ => abs_nonneg (C j)) hm
  calc
    _ ≤ C m * Real.exp (-c m / (ε : ℝ)) := hcut m ε
    _ ≤ |C m| * Real.exp (-c m / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
    _ ≤ (∑ j ∈ s, |C j|) * Real.exp (-c₀ / (ε : ℝ)) := by
      apply mul_le_mul hC _ (Real.exp_nonneg _) (sum_nonneg fun j _ => abs_nonneg (C j))
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hcm) ε.property.1.le)

private theorem trial_taylor_error (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      |(∑ l ∈ range (2 * n + 1 + 2 * n + 1), (Real.sqrt (ε : ℝ)) ^ l *
          (∫ ξ : EuclideanSpace ℝ (Fin d),
            χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
              eval (WithLp.ofLp ξ) (taylorEnergyPolynomial F.data p n (2 * n + 1) l)
                ∂gaussianOfPrecision z.precision F.posDef)) -
        ∑ m ∈ range (2 * n + 2), (Real.sqrt (ε : ℝ)) ^ m *
          gaussMean z.precision F.posDef (energyPolynomial F.data p n m)| ≤
            C * (ε : ℝ) ^ (n + 1) := by
  classical
  obtain ⟨C₀, c, hc, hcut⟩ := trial_finite_cutoff_removal N F p χ hχ n
  let L' := 2 * n + 1
  let P := taylorEnergyPolynomial F.data p n L'
  let B := fun l => ∫ ξ : EuclideanSpace ℝ (Fin d), |eval (WithLp.ofLp ξ) (P l)|
    ∂gaussianOfPrecision z.precision F.posDef
  let A := fun l => gaussMean z.precision F.posDef (energyPolynomial F.data p n l)
  let D := |C₀| * (((n + 1).factorial : ℝ) / c ^ (n + 1))
  refine ⟨(∑ _l ∈ range (L' + 1), D) + ∑ j ∈ range (2 * n), B (L' + 1 + j), fun ε => ?_⟩
  let t := Real.sqrt (ε : ℝ)
  let E := fun l => ∫ ξ : EuclideanSpace ℝ (Fin d),
    χ (z.val + t • ξ) ^ 2 * eval (WithLp.ofLp ξ) (P l)
      ∂gaussianOfPrecision z.precision F.posDef
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
  have ht_order : t ^ (L' + 1) = (ε : ℝ) ^ (n + 1) := by
    rw [show L' + 1 = 2 * (n + 1) by dsimp only [L']; omega,
      pow_mul, Real.sq_sqrt ε.property.1.le]
  have hexp : Real.exp (-c / (ε : ℝ)) ≤
      (((n + 1).factorial : ℝ) / c ^ (n + 1)) * (ε : ℝ) ^ (n + 1) := by
    have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos hc ε.property.1) (n + 1)
    rw [← neg_div, div_pow] at h
    convert h using 1
    field_simp
  have hlow (l : ℕ) (hl : l ∈ range (L' + 1)) :
      |E l - A l| ≤ D * (ε : ℝ) ^ (n + 1) := by
    have hle : l ≤ L' := Nat.le_of_lt_succ (mem_range.mp hl)
    have heq : P l = energyPolynomial F.data p n l :=
      taylorEnergyPolynomial_eq_energyPolynomial F.data p n L' l hle
    dsimp only [E, A]
    rw [heq]
    calc
      _ ≤ C₀ * Real.exp (-c / (ε : ℝ)) := hcut ε l hl
      _ ≤ |C₀| * Real.exp (-c / (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
      _ ≤ _ := by
        dsimp only [D]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  have hdiff :
      (∑ l ∈ range (L' + 1), t ^ l * E l) - (∑ l ∈ range (L' + 1), t ^ l * A l) =
        ∑ l ∈ range (L' + 1), t ^ l * (E l - A l) := by
    rw [← sum_sub_distrib]
    simp only [mul_sub]
  have hlow_sum : |∑ l ∈ range (L' + 1), t ^ l * (E l - A l)| ≤
      (∑ _l ∈ range (L' + 1), D) * (ε : ℝ) ^ (n + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro l hl
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht₁)).trans (hlow l hl)
  have hhigh_sum : |∑ j ∈ range (2 * n), t ^ (L' + 1 + j) * E (L' + 1 + j)| ≤
      (∑ j ∈ range (2 * n), B (L' + 1 + j)) * (ε : ℝ) ^ (n + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _), pow_add, ht_order, mul_assoc, mul_comm (B _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ε.property.1.le _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht₁)).trans
      (trial_cutoff_moment_bound N F χ hχ (P (L' + 1 + j)) ε).2
  change |(∑ l ∈ range (L' + 2 * n + 1), t ^ l * E l) -
    (∑ l ∈ range (L' + 1), t ^ l * A l)| ≤ _
  rw [show L' + 2 * n + 1 = L' + 1 + 2 * n by omega, sum_range_add,
    add_sub_right_comm, hdiff, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hlow_sum hhigh_sum)

private theorem trial_normalized_patch_error (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ B : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
          (gradient (trial N F p χ n ε)) / energyScale d L.H ε -
        gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε) /
          energyScale d L.H ε| ≤ B * (ε : ℝ) ^ (n + 1) := by
  obtain ⟨C, c, hC, hc, hpatch⟩ := leading_field_energy_bound N F p hp χ hχ n
  obtain ⟨D, hD, hbound⟩ := Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2)
    (by positivity) (c / 2) (half_pos hc)
  let A := (((n + 1).factorial : ℝ) / (c / 2) ^ (n + 1))
  refine ⟨C * D * A, fun ε => ?_⟩
  have hK : 0 < energyScale d L.H ε :=
    mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hphase : Real.exp (-(L.H + c) / (ε : ℝ)) =
      Real.exp (-L.H / (ε : ℝ)) * Real.exp (-c / (ε : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hratio : Real.exp (-(L.H + c) / (ε : ℝ)) / energyScale d L.H ε =
      (ε : ℝ) ^ (-((d : ℝ) / 2)) * Real.exp (-c / (ε : ℝ)) := by
    rw [hphase, energyScale, Real.rpow_neg ε.property.1.le]
    field_simp
  have hexp : Real.exp (-(c / 2) / (ε : ℝ)) ≤ A * (ε : ℝ) ^ (n + 1) := by
    have h := TauCeti.exp_neg_le_factorial_div_pow
      (div_pos (half_pos hc) ε.property.1) (n + 1)
    rw [← neg_div, div_pow] at h
    convert h using 1
    dsimp only [A]
    field_simp
  rw [← sub_div, abs_div, abs_of_pos hK]
  calc
    _ ≤ (C * Real.exp (-(L.H + c) / (ε : ℝ))) / energyScale d L.H ε :=
      div_le_div_of_nonneg_right (hpatch ε).2 hK.le
    _ = C * ((ε : ℝ) ^ (-((d : ℝ) / 2)) * Real.exp (-c / (ε : ℝ))) := by
      rw [mul_div_assoc, hratio]
    _ ≤ C * (D * Real.exp (-(c / 2) / (ε : ℝ))) :=
      mul_le_mul_of_nonneg_left ((hbound ε).2 c (c / 2) (by ring)) hC.le
    _ ≤ C * (D * (A * (ε : ℝ) ^ (n + 1))) := by gcongr
    _ = _ := by ring

/-- The trial energy has its finite saddle Gaussian series, with exponentially small
cutoff errors and vanishing odd coefficients. -/
theorem trial_energy_series {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
      (∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
            (gradient (trial N F p χ n ε)) / energyScale d L.H ε -
          saddleLeading z * ∑ m ∈ Finset.range (2 * n + 2), (Real.sqrt (ε : ℝ)) ^ m *
            gaussMean z.precision F.posDef (energyPolynomial F.data p n m)| ≤
              C * (ε : ℝ) ^ (n + 1)) ∧
      (∀ ε : Ioc (0 : ℝ) 1, ∀ m ∈ Finset.range (2 * n + 2),
        |(∫ ξ : (EuclideanSpace ℝ (Fin d)), χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
            eval (WithLp.ofLp ξ) (energyPolynomial F.data p n m)
              ∂gaussianOfPrecision z.precision F.posDef) -
          gaussMean z.precision F.posDef (energyPolynomial F.data p n m)| ≤
            C * Real.exp (-c / ε)) ∧
      (∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
            (gradient (trial N F p χ n ε)) / energyScale d L.H ε -
          saddleLeading z * ∑ k ∈ Finset.range (n + 1), (ε : ℝ) ^ k *
            gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k))| ≤
              C * (ε : ℝ) ^ (n + 1)) := by
  obtain ⟨B, hpatch⟩ := trial_normalized_patch_error N F p hp χ hχ n
  obtain ⟨A, hrem⟩ := trial_integrated_weight_error N F p χ hχ n
  obtain ⟨D, htaylor⟩ := trial_taylor_error N F p χ hχ n
  obtain ⟨C₀, c, hc, hcut⟩ := trial_finite_cutoff_removal N F p χ hχ n
  let C := max (B + A + |saddleLeading z| * D) C₀
  have hseries (ε : Ioc (0 : ℝ) 1) :
      |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
          (gradient (trial N F p χ n ε)) / energyScale d L.H ε -
        saddleLeading z * ∑ m ∈ range (2 * n + 2), (Real.sqrt (ε : ℝ)) ^ m *
          gaussMean z.precision F.posDef (energyPolynomial F.data p n m)| ≤
            C * (ε : ℝ) ^ (n + 1) := by
    let T := ∑ l ∈ range (2 * n + 1 + 2 * n + 1), (Real.sqrt (ε : ℝ)) ^ l *
      (∫ ξ : EuclideanSpace ℝ (Fin d),
        χ (z.val + Real.sqrt (ε : ℝ) • ξ) ^ 2 *
          eval (WithLp.ofLp ξ) (taylorEnergyPolynomial F.data p n (2 * n + 1) l)
            ∂gaussianOfPrecision z.precision F.posDef)
    let S := ∑ m ∈ range (2 * n + 2), (Real.sqrt (ε : ℝ)) ^ m *
      gaussMean z.precision F.posDef (energyPolynomial F.data p n m)
    let E := gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
      (gradient (trial N F p χ n ε)) / energyScale d L.H ε
    let M := gibbsEnergyOn U.U ε N.domain (mainField F p χ n ε) (mainField F p χ n ε) /
      energyScale d L.H ε
    have hmiddle : |M - saddleLeading z * T| ≤ A * (ε : ℝ) ^ (n + 1) := by
      dsimp only [M, T]
      rw [trial_main_normalized N F p hp χ hχ n ε,
        ← trial_taylor_integral N F p hp χ hχ n (2 * n + 1) ε]
      exact hrem ε
    have hlast : |saddleLeading z * T - saddleLeading z * S| ≤
        (|saddleLeading z| * D) * (ε : ℝ) ^ (n + 1) := by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (htaylor ε) (abs_nonneg _)
    change |E - saddleLeading z * S| ≤ _
    calc
      _ ≤ |E - M| + |M - saddleLeading z * S| := abs_sub_le _ _ _
      _ ≤ |E - M| + (|M - saddleLeading z * T| +
          |saddleLeading z * T - saddleLeading z * S|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ ≤ B * (ε : ℝ) ^ (n + 1) + (A * (ε : ℝ) ^ (n + 1) +
          (|saddleLeading z| * D) * (ε : ℝ) ^ (n + 1)) :=
        add_le_add (hpatch ε) (add_le_add hmiddle hlast)
      _ = (B + A + |saddleLeading z| * D) * (ε : ℝ) ^ (n + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ε.property.1.le _)
  refine ⟨C, c, 1, hc, zero_lt_one, fun ε _ => hseries ε, ?_, ?_⟩
  · intro ε m hm
    exact (hcut ε m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  · intro ε _
    simpa only [trial_even_sum F p hp n ε] using hseries ε

-- The local conductance comparison follows Correctors/Analysis/CapacitySeries.lean
-- (Benny Avelin, Apache-2.0). Finite-power uniqueness uses Tau Ceti via x ↦ x².
open Asymptotics Filter Topology

/-- Transport the positive-noise bound along x ↦ x² and use finite-power uniqueness. -/
private theorem energy_power_right_unique {M : ℕ} {a : ℕ → ℝ}
    (h : (fun x : ℝ => ∑ j ∈ range M, x ^ j • a j) =O[𝓝[>] 0] fun x => x ^ M) :
    ∀ k < M, a k = 0 := by
  let b (i : ℕ) := if i % 2 = 0 then a (i / 2) else 0
  have ht : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_ne_zero (show x ≠ 0 from hx)
  have he (x : ℝ) :
      (∑ i ∈ range (2 * M), x ^ i • b i) = ∑ j ∈ range M, (x ^ 2) ^ j • a j := by
    rw [sum_range_mul_eq_sum_sum]
    refine sum_congr rfl fun j _ => ?_
    have hindex : 2 * j / 2 = j := by omega
    simp [b, sum_range_succ, hindex, pow_mul]
  have hb : (fun x : ℝ => ∑ i ∈ range (2 * M), x ^ i • b i)
      =O[𝓝[≠] 0] fun x => x ^ (2 * M) :=
    ((h.comp_tendsto ht).congr_left fun x => (he x).symm).congr_right
      fun x => (pow_mul x 2 M).symm
  intro k hk
  have hz := TauCeti.eq_zero_of_isBigO_sum_pow_smul hb (2 * k) (by omega)
  have heven : (2 * k) % 2 = 0 := by omega
  have hindex : 2 * k / 2 = k := by omega
  simpa only [b, heven, ite_true, hindex] using hz

/-- The characterized conductance has the same normalized series as the trial energy. -/
private theorem conductance_energy_series {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m)))
    (κ : Ioc (0 : ℝ) 1 → ℝ) (hκ : ∀ ε, IsSaddleConductance N ε (κ ε)) (n : ℕ) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |κ ε / energyScale d L.H ε -
        ∑ k ∈ range (n + 1),
          (saddleLeading z * gaussMean z.precision F.posDef
            (energyPolynomial F.data p n (2 * k))) * (ε : ℝ) ^ k| ≤
              C * (ε : ℝ) ^ (n + 1) := by
  obtain ⟨C₁, _, ε₀, _, hε₀, _, _, hseries⟩ := trial_energy_series N F p hp χ hχ n
  obtain ⟨C₂, _, herror⟩ := trial_energy_error N F p hp χ hχ A hA n
  obtain ⟨_, _, _, hconductance⟩ := affine_trace_class N
  refine ⟨C₂ + C₁, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨⟨v, g, hv, hvalue⟩, hmin⟩ := (hconductance ε (κ ε)).mp (hκ ε)
  have hminimal := fun w h hw => hvalue ▸ hmin w h hw
  obtain ⟨hnonneg, _, hbound⟩ := herror ε v g hv hminimal
  have hK : 0 < energyScale d L.H ε :=
    mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hnormalized :
      |κ ε / energyScale d L.H ε -
        gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε))
          (gradient (trial N F p χ n ε)) / energyScale d L.H ε| ≤
            C₂ * (ε : ℝ) ^ (n + 1) := by
    rw [hvalue, abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg hnonneg hK.le)]
    exact (div_le_iff₀ hK).mpr hbound
  have hsum : (∑ k ∈ range (n + 1),
      (saddleLeading z * gaussMean z.precision F.posDef
        (energyPolynomial F.data p n (2 * k))) * (ε : ℝ) ^ k) =
      saddleLeading z * ∑ k ∈ range (n + 1), (ε : ℝ) ^ k *
        gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k)) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [hsum, add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hnormalized (hseries ε hε))

/-- Energy coefficients at different profile truncations agree through their common
order, and the profile truncated at that coefficient gives the capacity coefficient `capCoeff`. -/
theorem energy_coefficients_consistent {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : IsBoxCutoff N χ) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m)))
    (κ : Ioc (0 : ℝ) 1 → ℝ) (hκ : ∀ ε, IsSaddleConductance N ε (κ ε)) :
    ∀ (n m k : ℕ), k ≤ min n m →
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k)) =
        gaussMean z.precision F.posDef (energyPolynomial F.data p m (2 * k)) ∧
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k)) =
        capCoeff F.data p hp k := by
  have hleading : saddleLeading z ≠ 0 := by
    have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hdet : 0 < |(hessianMatrix U.U U.smooth z.val).det| :=
      abs_pos.mpr (U.morse z.val z.property.1)
    exact (div_pos (mul_pos (Real.rpow_pos_of_pos hpi _) F.lam_pos)
      (mul_pos hpi (Real.sqrt_pos.mpr hdet))).ne'
  have hconsistency (n m k : ℕ) (hk : k ≤ min n m) :
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k)) =
        gaussMean z.precision F.posDef (energyPolynomial F.data p m (2 * k)) := by
    let a j := saddleLeading z * gaussMean z.precision F.posDef
      (energyPolynomial F.data p n (2 * j))
    let b j := saddleLeading z * gaussMean z.precision F.posDef
      (energyPolynomial F.data p m (2 * j))
    obtain ⟨C₁, ε₁, hε₁, h₁⟩ := conductance_energy_series N F p hp χ hχ A hA κ hκ n
    obtain ⟨C₂, ε₂, hε₂, h₂⟩ := conductance_energy_series N F p hp χ hχ A hA κ hκ m
    have hpoly : (fun x : ℝ => (∑ j ∈ range (n + 1), a j * x ^ j) -
        ∑ j ∈ range (m + 1), b j * x ^ j)
        =O[𝓝[>] 0] fun x => x ^ (min n m + 1) := by
      apply Asymptotics.IsBigOWith.isBigO (c := |C₁| + |C₂|)
      apply Asymptotics.IsBigOWith.of_bound
      filter_upwards [self_mem_nhdsWithin,
        (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
        (eventually_le_nhds hε₁).filter_mono nhdsWithin_le_nhds,
        (eventually_le_nhds hε₂).filter_mono nhdsWithin_le_nhds] with x hx hx1 hxε₁ hxε₂
      have hxpos : 0 < x := hx
      let ε : Ioc (0 : ℝ) 1 := ⟨x, hxpos, hx1⟩
      have ha := h₁ ε hxε₁
      have hb := h₂ ε hxε₂
      have hpow₁ := pow_le_pow_of_le_one hxpos.le hx1
        (Nat.add_le_add_right (min_le_left n m) 1)
      have hpow₂ := pow_le_pow_of_le_one hxpos.le hx1
        (Nat.add_le_add_right (min_le_right n m) 1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxpos.le _)]
      calc
        _ ≤ |κ ε / energyScale d L.H ε - (∑ j ∈ range (n + 1), a j * x ^ j)| +
            |κ ε / energyScale d L.H ε - (∑ j ∈ range (m + 1), b j * x ^ j)| := by
          simpa only [abs_sub_comm] using abs_sub_le
            (∑ j ∈ range (n + 1), a j * x ^ j) (κ ε / energyScale d L.H ε)
            (∑ j ∈ range (m + 1), b j * x ^ j)
        _ ≤ C₁ * x ^ (n + 1) + C₂ * x ^ (m + 1) := add_le_add ha hb
        _ ≤ |C₁| * x ^ (n + 1) + |C₂| * x ^ (m + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg hxpos.le _))
            (mul_le_mul_of_nonneg_right (le_abs_self C₂) (pow_nonneg hxpos.le _))
        _ ≤ |C₁| * x ^ (min n m + 1) + |C₂| * x ^ (min n m + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow₁ (abs_nonneg C₁))
            (mul_le_mul_of_nonneg_left hpow₂ (abs_nonneg C₂))
        _ = _ := (add_mul _ _ _).symm
    have hcoeff : ∀ k, k ≤ min n m → a k = b k := by
      let M := min n m + 1
      have tail (c : ℕ → ℝ) (N : ℕ) (hN : M ≤ N) :
          (fun x : ℝ => (∑ j ∈ range N, c j * x ^ j) - ∑ j ∈ range M, c j * x ^ j)
            =O[𝓝[>] 0] fun x => x ^ M := by
        refine (IsBigO.fun_sum (A := fun j x => c j * x ^ j)
          (s := range N \ range M) ?_).congr_left fun x => ?_
        · intro j hj
          have hMj : M ≤ j := Nat.le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h)
          rcases eq_or_lt_of_le hMj with rfl | hj'
          · exact (isBigO_refl _ _).const_mul_left (c M)
          · exact ((isLittleO_pow_pow hj').mono nhdsWithin_le_nhds).isBigO.const_mul_left (c j)
        · exact eq_sub_iff_add_eq.mpr (sum_sdiff (range_mono hN))
      have hs : (fun x : ℝ => ∑ j ∈ range M, x ^ j • (a j - b j))
          =O[𝓝[>] 0] fun x => x ^ M := by
        refine ((hpoly.sub (tail a (n + 1) (Nat.succ_le_succ (min_le_left n m)))).add
          (tail b (m + 1) (Nat.succ_le_succ (min_le_right n m)))).congr_left fun x => ?_
        simp only [smul_eq_mul, mul_comm (x ^ _), sub_mul, sum_sub_distrib]
        abel
      intro k hk
      exact sub_eq_zero.mp (energy_power_right_unique hs k (Nat.lt_succ_of_le hk))
    exact mul_left_cancel₀ hleading (hcoeff k hk)
  intro n m k hk
  refine ⟨hconsistency n m k hk, ?_⟩
  rw [hconsistency n k k (le_min (hk.trans (min_le_left n m)) le_rfl)]
  unfold energyPolynomial capCoeff
  congr 1
  refine sum_congr rfl fun i hi => ?_
  refine sum_congr rfl fun j hj => ?_
  have hij : i + j ≤ 2 * k := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  exact ite_eq_left hij

end EyringKramer.Multiwell.LocalSaddle

end
