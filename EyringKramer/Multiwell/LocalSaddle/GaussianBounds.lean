/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Correctors.Algebra.Profile
public import EyringKramer.Foundations.Gaussian
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Coefficients.CorrectedField
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Correctors.Analysis.PolynomialMoments
import EyringKramer.Correctors.Analysis.PolynomialTails
import TauCeti.Analysis.SpecialFunctions.Erf.Inequalities

/-! # Gaussian normalization, polynomial moments and rescaled tails

The precision quadratic agrees with the shared quadratic phase. The general polynomial
moment and rescaled tail theorems supply the matrix estimates. The scalar profile is
identified with the complementary error function to retain its sharp tail rate.
-/

public noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

/-- The canonical saddle Gaussian is centered with covariance the inverse precision. -/
theorem saddle_gaussian_covariance {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) :
    gaussianOfPrecision z.precision F.posDef =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) z.precision⁻¹ :=
  rfl

private theorem phase_scaled {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (a : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    quadraticPhase (a • S) ξ = a * precisionQuadratic S ξ := by
  rw [quadraticPhase_eq_dotProduct]
  simp only [precisionQuadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private theorem leadingProfile_eq_erfc {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    leadingProfile lam x = TauCeti.Real.erfc (Real.sqrt (lam / 2) * x) / 2 := by
  let r := Real.sqrt (lam / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (half_pos hlam)
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcoef : Real.sqrt (lam / (2 * Real.pi)) = r / Real.sqrt Real.pi := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ lam / 2)]
    congr 1
    ring
  have hex (t : ℝ) : -(lam * t ^ 2 / 2) = -(r * t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (half_pos hlam).le]
    ring
  simp only [leadingProfile, hex, hcoef]
  rw [integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t ^ 2)) x hr,
    smul_eq_mul, TauCeti.Real.erfc_eq_integral_Ioi]
  dsimp [r] at hr ⊢
  field_simp

/-- Positive definite Gaussian normalization, absolute polynomial moments, odd cancellation,
and exponential tails, including the sharp scalar profile estimate used by the axial patch. -/
theorem gaussian_normalization_moments_tails {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    (∀ a : ℝ, 0 < a →
      (∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-a * precisionQuadratic S ξ)) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt ((a • S).det) ∧
      (∀ P : MvPolynomial (Fin d) ℝ,
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          |eval (WithLp.ofLp ξ) P| * Real.exp (-a * precisionQuadratic S ξ))) ∧
      (∀ P : MvPolynomial (Fin d) ℝ,
        (∀ ξ : EuclideanSpace ℝ (Fin d),
          eval (WithLp.ofLp (-ξ)) P = -eval (WithLp.ofLp ξ) P) →
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          eval (WithLp.ofLp ξ) P * Real.exp (-a * precisionQuadratic S ξ)) = 0) ∧
      (∀ (P : MvPolynomial (Fin d) ℝ) (ρ : ℝ), 0 < ρ →
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | ρ / Real.sqrt (ε : ℝ) ≤ ‖ξ‖},
            |eval (WithLp.ofLp ξ) P| * Real.exp (-a * precisionQuadratic S ξ)) ≤
            C * Real.exp (-c / ε))) ∧
    ∀ lam : ℝ, 0 < lam →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ leadingProfile lam x ∧
        leadingProfile lam x ≤ Real.exp (-lam * x ^ 2 / 2)) ∧
      ∀ s : ℝ, s ≠ 0 → ∀ ε : Ioc (0 : ℝ) 1,
        |leadingProfile lam (-s / Real.sqrt (ε : ℝ)) - (if 0 < s then 1 else 0)| ≤
          Real.exp (-lam * s ^ 2 / (2 * (ε : ℝ))) := by
  constructor
  · intro a ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := ((quadratic_gaussian_integral_and_l2_bound
        (a • S) (hS.smul ha)).1 1 zero_lt_one).2.2
      simpa only [quadraticDensity, phase_scaled, div_one, quadraticNormalization,
        mul_one, neg_mul] using h
    · intro P
      simpa only [quadraticPhase_eq_dotProduct, precisionQuadratic] using
        (CorrectorAnalysis.polynomial_gaussian_integrable S hS P a ha).1
    · intro P hP
      have hodd (x : Fin d → ℝ) : eval (-x) P = -eval x P := by
        simpa only [WithLp.ofLp_neg, WithLp.ofLp_toLp] using hP (WithLp.toLp 2 x)
      simpa only [quadraticPhase_eq_dotProduct, precisionQuadratic] using
        ((CorrectorAnalysis.polynomial_gaussian_integrable S hS P a ha).2 hodd).1
    · intro P ρ hρ
      obtain ⟨C, c, hc, htail⟩ :=
        (CorrectorAnalysis.polynomial_gaussian_tail S hS P a ρ ha hρ).1
      refine ⟨max C 1, c, zero_lt_one.trans_le (le_max_right C 1), hc, fun ε => ?_⟩
      have h := (htail ε).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg (-c / (ε : ℝ))))
      simpa only [quadraticPhase_eq_dotProduct, precisionQuadratic] using h
  · intro lam hlam
    have hnon (x : ℝ) : 0 ≤ leadingProfile lam x := by
      rw [leadingProfile_eq_erfc hlam]
      exact (div_pos (TauCeti.Real.erfc_pos _) zero_lt_two).le
    have hbound (x : ℝ) (hx : 0 ≤ x) :
        leadingProfile lam x ≤ Real.exp (-lam * x ^ 2 / 2) := by
      rw [leadingProfile_eq_erfc hlam]
      have h := TauCeti.Real.erfc_le_exp_neg_sq
        (mul_nonneg (Real.sqrt_nonneg (lam / 2)) hx)
      have hex : -(Real.sqrt (lam / 2) * x) ^ 2 = -lam * x ^ 2 / 2 := by
        rw [mul_pow, Real.sq_sqrt (half_pos hlam).le]
        ring
      rw [hex] at h
      have hpos := TauCeti.Real.erfc_pos (Real.sqrt (lam / 2) * x)
      exact (show TauCeti.Real.erfc (Real.sqrt (lam / 2) * x) / 2 ≤
        TauCeti.Real.erfc (Real.sqrt (lam / 2) * x) by linarith only [hpos]).trans h
    refine ⟨fun x hx => ⟨hnon x, hbound x hx⟩, ?_⟩
    intro s hs ε
    have hroot := Real.sqrt_pos.mpr ε.property.1
    have hex : -lam * (s / Real.sqrt (ε : ℝ)) ^ 2 / 2 =
        -lam * s ^ 2 / (2 * (ε : ℝ)) := by
      rw [div_pow, Real.sq_sqrt ε.property.1.le]
      ring
    by_cases hpos : 0 < s
    · rw [ite_eq_left hpos, neg_div]
      have heq : leadingProfile lam (-(s / Real.sqrt (ε : ℝ))) - 1 =
          -leadingProfile lam (s / Real.sqrt (ε : ℝ)) := by
        linarith only [leadingProfile_reflect hlam (s / Real.sqrt (ε : ℝ))]
      rw [heq, abs_neg, abs_of_nonneg (hnon _)]
      exact (hbound _ (div_pos hpos hroot).le).trans_eq (congrArg Real.exp hex)
    · rw [ite_eq_right hpos, sub_zero, abs_of_nonneg (hnon _)]
      have hneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hs
      have h := hbound (-s / Real.sqrt (ε : ℝ))
        (div_nonneg (neg_nonneg.mpr hneg.le) hroot.le)
      simpa only [neg_div, neg_sq, hex] using h

/-- The leading saddle energy density has mass `saddleLeading z`. Dividing by this mass
gives the Gaussian density with precision `z.precision`, and the zeroth coefficient is one. -/
theorem leading_gaussian_density {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (-quadraticTerm U.U z.val ξ) * profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2 =
        (z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ)) ∧
    (∫ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (-quadraticTerm U.U z.val ξ) * profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2) =
        saddleLeading z ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (-quadraticTerm U.U z.val ξ) * profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2 /
        saddleLeading z = Real.sqrt z.precision.det / (2 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.exp (-precisionQuadratic z.precision ξ)) ∧
    capCoeff F.data p hp 0 = 1 := by
  let e := WithLp.ofLp z.axis
  let H := hessianMatrix U.U U.smooth z.val
  obtain ⟨_, _, heig, _⟩ := Geometry.height_saddle_axis_spec z
  change H *ᵥ e = (-z.lam) • e at heig
  have hee : e ⬝ᵥ e = 1 := by
    simpa only [e, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, F.norm_axis, one_pow]
      using real_inner_self_eq_norm_sq z.axis
  have hSe : z.precision *ᵥ e = z.lam • e :=
    (Geometry.height_saddle_precision_posDef z).2.1
  have hphase (ξ : EuclideanSpace ℝ (Fin d)) :
      precisionQuadratic z.precision ξ =
        quadraticTerm U.U z.val ξ + z.lam * ⟪ξ, z.axis⟫ ^ 2 := by
    let x := WithLp.ofLp ξ
    let s : ℝ := ⟪ξ, z.axis⟫
    have hex : e ⬝ᵥ x = s := by
      simp only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, e, x]
    have hxSe : x ⬝ᵥ z.precision *ᵥ e = z.lam * s := by
      rw [hSe, dotProduct_smul, smul_eq_mul, dotProduct_comm x e, hex]
    have heSx : e ⬝ᵥ z.precision *ᵥ x = z.lam * s := by
      simpa only [star_trivial, hxSe] using
        F.posDef.isHermitian.star_dotProduct_mulVec_comm e x
    have heSe : e ⬝ᵥ z.precision *ᵥ e = z.lam := by
      rw [hSe, dotProduct_smul, smul_eq_mul, hee, mul_one]
    rw [(scaled_profile_identification F).1 ξ]
    simp only [saddleQuadratics, add_sub_cancel_left, WithLp.ofLp_sub, WithLp.ofLp_smul]
    change (x ⬝ᵥ z.precision *ᵥ x) / 2 =
      -(z.lam * s ^ 2 / 2) + ((x - s • e) ⬝ᵥ z.precision *ᵥ (x - s • e)) / 2 +
        z.lam * s ^ 2
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hxSe, heSx, heSe]
    ring
  have hcoef : 0 < z.lam / (2 * Real.pi) := div_pos F.lam_pos (by positivity)
  -- The density calculation generalizes Correctors/Analysis/ModelMeasure.lean.
  have hweight (ξ : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-quadraticTerm U.U z.val ξ) * profileDerivative z.lam ⟪ξ, z.axis⟫ ^ 2 =
        (z.lam / (2 * Real.pi)) * Real.exp (-precisionQuadratic z.precision ξ) := by
    rw [profileDerivative, mul_pow, Real.sq_sqrt hcoef.le, ← Real.exp_natCast_mul,
      mul_left_comm, ← Real.exp_add, hphase]
    congr 2
    ring
  have hdet : z.precision.det = |H.det| := by
    -- Right multiplication by the reflection reverses the sign of the unstable eigenvalue.
    have hmul : z.precision = H * (1 + (-2 : ℝ) • vecMulVec e e) := by
      change H + (2 * z.lam) • vecMulVec e e = _
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, heig,
        smul_vecMulVec, smul_smul, show (-2 : ℝ) * -z.lam = 2 * z.lam by ring]
    have hreflection : (1 + (-2 : ℝ) • vecMulVec e e).det = -1 := by
      rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
        dotProduct_smul, smul_eq_mul, hee]
      norm_num
    have hneg : z.precision.det = -H.det := by
      rw [hmul, det_mul, hreflection, mul_neg_one]
    rw [hneg, abs_of_neg (neg_pos.mp (hneg ▸ F.posDef.det_pos))]
  have hintegral : (∫ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (-precisionQuadratic z.precision ξ)) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt z.precision.det := by
    simpa only [one_smul, neg_mul, one_mul] using
      ((gaussian_normalization_moments_tails z.precision F.posDef).1 1 zero_lt_one).1
  have hleading : saddleLeading z =
      (z.lam / (2 * Real.pi)) * ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt z.precision.det) := by
    change (2 * Real.pi) ^ ((d : ℝ) / 2) * z.lam / (2 * Real.pi * Real.sqrt |H.det|) = _
    rw [← hdet, div_mul_div_comm, mul_comm z.lam]
  refine ⟨hweight, ?_, ?_, ?_⟩
  · simp_rw [hweight]
    rw [integral_const_mul, hintegral, hleading]
  · intro ξ
    have hroot := Real.sqrt_pos.mpr F.posDef.det_pos
    have hpow : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
    rw [hweight, hleading]
    field_simp [hcoef.ne', hroot.ne', hpow.ne']
  · -- The order-zero polynomial calculation is from Correctors/Algebra/LeadingCoefficient.lean.
    have hfield : correctorField F.data p 0 = fun i => C (F.data.e i) := rfl
    simp only [capCoeff, Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero,
      (weightPoly_first_five F.data.P).1, hfield, F.data.sum_axis_mul_self, one_mul,
      gaussMean, map_one]
    change (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ)
      ∂ProbabilityTheory.multivariateGaussian 0 z.precision⁻¹) = 1
    rw [← saddle_gaussian_covariance F]
    simp only [integral_const, probReal_univ, one_smul]

end EyringKramer.Multiwell.LocalSaddle

end
