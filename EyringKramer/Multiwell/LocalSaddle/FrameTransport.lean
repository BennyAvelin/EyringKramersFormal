/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Frame
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
import EyringKramer.Correctors.Algebra.FrameTransferAlgebra
import EyringKramer.Multiwell.LocalSaddle.BoxCutoff
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.EnergyComparison
import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.LocalSaddle.PolynomialRecursion
import EyringKramer.Multiwell.LocalSaddle.Profiles

/-! # Signed transport of the canonical saddle correctors -/

noncomputable section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ}

-- The vector calculation generalizes Correctors/Algebra/FrameTransferFields.lean.
private theorem correctorField_frame_pullback (D D' : CorrectorData d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ * σ = 1) (hO : O D'.e = σ • D.e) (hlam : D'.lam = D.lam)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) :
    correctorField D' (fun j => C σ * polyComp O (p j)) k =
      (C σ : MvPolynomial (Fin d) ℝ) • (((frameMatrix O).map C)ᵀ *ᵥ
        (fun i => polyComp O (correctorField D p k i))) := by
  have hsign : C σ * C σ = (1 : MvPolynomial (Fin d) ℝ) := by
    rw [← map_mul, hσ, map_one]
  have haxis : (frameMatrix O)ᵀ *ᵥ WithLp.ofLp D.e = σ • WithLp.ofLp D'.e := by
    have h := congrArg (fun v => (frameMatrix O)ᵀ *ᵥ v) (congrArg (WithLp.ofLp) hO)
    rw [← frameMatrix_mulVec, mulVec_mulVec, (frameMatrix_orthogonal O).1, one_mulVec,
      WithLp.ofLp_smul, mulVec_smul] at h
    rw [h, smul_smul, hσ, one_smul]
  have hcoord : polyComp O (∑ i, C (D.e i) * X i) = C σ * ∑ i, C (D'.e i) * X i := by
    apply MvPolynomial.funext
    intro x
    let ξ := WithLp.toLp 2 x
    change eval (WithLp.ofLp ξ) _ = eval (WithLp.ofLp ξ) _
    rw [eval_polyComp, eval_sum_C_mul_X, map_mul, eval_C, eval_sum_C_mul_X,
      ← O.inner_map_map D'.e ξ, hO, real_inner_smul_left, ← mul_assoc, hσ, one_mul]
  funext j
  have he := congrArg (C : ℝ →+* MvPolynomial (Fin d) ℝ) (congrFun haxis j)
  change C (∑ i, frameMatrix O i j * D.e i) = C (σ * D'.e j) at he
  simp only [map_sum, map_mul] at he
  by_cases hk : k = 0
  · simp only [correctorField, hk, ite_true, polyComp, aeval_C, algebraMap_eq,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rw [he, ← mul_assoc, hsign, one_mul]
  · simp only [correctorField, hk, ite_false, hlam, pderiv_C_mul,
      (polyComp_orthogonal_invariance O (p k) 1 Matrix.PosDef.one).1,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    simp only [polyComp, map_sub, map_mul, aeval_C, algebraMap_eq] at hcoord ⊢
    rw [hcoord]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hsum (a : MvPolynomial (Fin d) ℝ) :
        (∑ i, C (frameMatrix O i j) * (a * C (D.e i))) = a * (C σ * C (D'.e j)) := by
      rw [← he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [hsum]
    congr 1
    calc
      _ = (C σ * C σ) * (C D.lam * (∑ i, C (D'.e i) * X i) *
          (C σ * (aeval fun i => ∑ j, C (frameMatrix O i j) * X j) (p k)) *
            C (D'.e j)) := by rw [hsign, one_mul]
      _ = _ := by ring

-- Group the forcing terms in the recursion with the fields of orders k - j.
private theorem isCorrectorSeq_iff_field (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) :
    IsCorrectorSeq D p ↔ ∀ k : ℕ, 1 ≤ k →
      ouOperator D.lam D.S (p k) =
        -(∑ j ∈ Finset.Icc 1 k,
          (fun i => pderiv i (D.P (j + 2))) ⬝ᵥ correctorField D p (k - j)) := by
  unfold IsCorrectorSeq
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have htail :
      (∑ j ∈ Finset.Ico 1 k,
        (fun i => pderiv i (D.P (j + 2))) ⬝ᵥ correctorField D p (k - j)) =
      ∑ j ∈ Finset.Ico 1 k,
        (∑ i, pderiv i (D.P (j + 2)) * pderiv i (p (k - j)) -
          C D.lam * (∑ i, C (D.e i) * X i) *
            (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) * p (k - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne := Nat.sub_ne_zero_of_lt (Finset.mem_Ico.mp hj).2
    simp only [dotProduct, correctorField, ite_eq_right hne, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum _ _ (C D.lam * (∑ i, C (D.e i) * X i)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hzero (a : MvPolynomial (Fin d) ℝ) :
      (fun i => pderiv i a) ⬝ᵥ correctorField D p 0 = ∑ i, C (D.e i) * pderiv i a := by
    simp only [dotProduct, correctorField, ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Finset.Icc_eq_cons_Ico hk, Finset.sum_cons, Nat.sub_self, hzero, htail, neg_add,
    sub_eq_add_neg]

public section

-- The frame hypotheses are part of the statement.
set_option linter.unusedVariables false in
/-- Canonical correctors exist, and a frame with signed saddle axis transports the recursion,
the capacity coefficients, and the profiles. The leading profile is complemented when the
frame reverses the axis. -/
theorem canonical_corrector_transport {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) :
    (∃ p : ℕ → MvPolynomial (Fin d) ℝ, IsCorrectorSeq F.data p) ∧
    ∀ (O : (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d)))
      (σ : ℝ) (hσ : σ = 1 ∨ σ = - 1) (i₀ : Fin d)
      (hO : O (EuclideanSpace.single i₀ 1) = σ • z.axis),
      ∃ D' : CorrectorData d,
        D'.lam = z.lam ∧ D'.e = EuclideanSpace.single i₀ 1 ∧
        D'.S = (frameMatrix O)ᵀ * z.precision * frameMatrix O ∧
        (∀ k : ℕ, D'.P k = polyComp O (F.data.P k)) ∧
        (∀ q : MvPolynomial (Fin d) ℝ, ouOperator D'.lam D'.S (polyComp O q) =
          polyComp O (ouOperator z.lam z.precision q)) ∧
        (∀ q : MvPolynomial (Fin d) ℝ, gaussMean D'.S D'.posDef (polyComp O q) =
          gaussMean z.precision F.posDef q) ∧
        (∀ m : ℕ, weightPoly D'.P m = polyComp O (weightPoly F.data.P m)) ∧
        ∀ q : ℕ → MvPolynomial (Fin d) ℝ, ∀ hq : IsCorrectorSeq F.data q,
          IsCorrectorSeq D' (fun k => C σ * polyComp O (q k)) ∧
          ∀ r : ℕ → MvPolynomial (Fin d) ℝ, ∀ hr : IsCorrectorSeq D' r,
            (∀ k : ℕ, 1 ≤ k → r k = C σ * polyComp O (q k)) ∧
            (∀ n : ℕ, capCoeff D' r hr n = capCoeff F.data q hq n) ∧
            ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d)),
              profile D' r k ξ = σ * profile F.data q k (O ξ) +
                (if k = 0 then (1 - σ) / 2 else 0) := by
  obtain ⟨p, hp, _⟩ := corrector_sequence_exists_unique F
  refine ⟨⟨p, hp⟩, ?_⟩
  intro O σ hσ i₀ hO
  have hsign : σ * σ = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hsignC : C σ * C σ = (1 : MvPolynomial (Fin d) ℝ) := by
    rw [← map_mul, hsign, map_one]
  have hM := frameMatrix_orthogonal O
  let D' : CorrectorData d :=
    { lam := z.lam
      e := EuclideanSpace.single i₀ 1
      S := (frameMatrix O)ᵀ * z.precision * frameMatrix O
      P := fun k => polyComp O (F.data.P k)
      lam_pos := F.lam_pos
      norm_e := by simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
      posDef := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        apply F.posDef.conjTranspose_mul_mul_same
        intro x y h
        have hxy := congrArg (fun v => (frameMatrix O)ᵀ *ᵥ v) h
        simpa only [mulVec_mulVec, hM.1, one_mulVec] using hxy }
  have hou (a : MvPolynomial (Fin d) ℝ) :
      ouOperator D'.lam D'.S (polyComp O a) =
        polyComp O (ouOperator z.lam z.precision a) :=
    ouOperator_polyComp_conjugate _ _ O a
  have hmean (a : MvPolynomial (Fin d) ℝ) :
      gaussMean D'.S D'.posDef (polyComp O a) = gaussMean z.precision F.posDef a := by
    have hinv : D'.S⁻¹ = (frameMatrix O)ᵀ * z.precision⁻¹ * frameMatrix O := by
      change ((frameMatrix O)ᵀ * z.precision * frameMatrix O)⁻¹ = _
      simp only [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
        hM.2.2, transpose_transpose, Matrix.mul_assoc]
    have hcov : frameMatrix O * D'.S⁻¹ * (frameMatrix O)ᵀ = z.precision⁻¹ := by
      rw [hinv]
      simp only [← Matrix.mul_assoc, hM.2.1, Matrix.one_mul]
      rw [Matrix.mul_assoc, hM.2.1, Matrix.mul_one]
    have h := (polyComp_orthogonal_invariance O a _ D'.posDef.inv).2.2.2
    rw [hcov] at h
    exact h.symm
  have hw (m : ℕ) : weightPoly D'.P m = polyComp O (weightPoly F.data.P m) :=
    weightPoly_polyComp O _ m
  refine ⟨D', rfl, rfl, rfl, fun _ => rfl, hou, hmean, hw, ?_⟩
  intro q hq
  let p' : ℕ → MvPolynomial (Fin d) ℝ := fun k => C σ * polyComp O (q k)
  have hfield (k : ℕ) :
      correctorField D' p' k =
        (C σ : MvPolynomial (Fin d) ℝ) • (((frameMatrix O).map C)ᵀ *ᵥ
          (fun i => polyComp O (correctorField F.data q k i))) :=
    correctorField_frame_pullback F.data D' O hsign hO rfl q k
  have hforce (a : MvPolynomial (Fin d) ℝ) (k : ℕ) :
      (fun i => pderiv i (polyComp O a)) ⬝ᵥ correctorField D' p' k =
        C σ * polyComp O ((fun i => pderiv i a) ⬝ᵥ correctorField F.data q k) := by
    rw [pderiv_polyComp_vector, hfield, dotProduct_smul, dotProduct_frameMatrix_transpose]
    simp only [dotProduct, polyComp, map_sum, map_mul, smul_eq_mul]
  have hp' : IsCorrectorSeq D' p' := by
    apply (isCorrectorSeq_iff_field D' p').2
    intro k hk
    have hrec := (isCorrectorSeq_iff_field F.data q).1 hq k hk
    change ouOperator D'.lam D'.S (C σ * polyComp O (q k)) =
      -(∑ j ∈ Finset.Icc 1 k,
        (fun i => pderiv i (polyComp O (F.data.P (j + 2)))) ⬝ᵥ correctorField D' p' (k - j))
    rw [ouOperator_C_mul, hou, show ouOperator z.lam z.precision (q k) = _ from hrec]
    simp_rw [hforce]
    simp only [polyComp, map_neg, map_sum, mul_neg, Finset.mul_sum]
  refine ⟨hp', ?_⟩
  intro r hr
  obtain ⟨s, _, huniq⟩ := (ouOperator_triangular_existsUnique_correctorSeq D').2.2
  have heq (k : ℕ) (hk : 1 ≤ k) : r k = p' k :=
    (huniq r hr k hk).trans (huniq p' hp' k hk).symm
  have hfield_eq (k : ℕ) : correctorField D' r k = correctorField D' p' k := by
    by_cases hk : k = 0
    · simp only [correctorField, hk, ite_true]
    · simp only [correctorField, hk, ite_false, heq k (Nat.one_le_iff_ne_zero.mpr hk)]
  refine ⟨heq, ?_, ?_⟩
  · have hdot (k l : ℕ) :
        (∑ i, correctorField D' r k i * correctorField D' r l i) =
          polyComp O (∑ i, correctorField F.data q k i * correctorField F.data q l i) := by
      change correctorField D' r k ⬝ᵥ correctorField D' r l =
        polyComp O (correctorField F.data q k ⬝ᵥ correctorField F.data q l)
      rw [hfield_eq, hfield_eq, hfield, hfield, smul_dotProduct, dotProduct_smul,
        dotProduct_frameMatrix_transpose, smul_smul, hsignC, one_smul]
      simp only [dotProduct, polyComp, map_sum, map_mul]
    intro n
    unfold capCoeff
    change gaussMean D'.S D'.posDef _ = gaussMean z.precision F.posDef _
    rw [← hmean]
    congr 1
    simp_rw [hw, hdot]
    simp only [polyComp, map_sum, map_mul]
  · intro k ξ
    have hinner : ⟪ξ, D'.e⟫ = σ * ⟪O ξ, F.data.e⟫ := by
      rw [← O.inner_map_map ξ D'.e, show O D'.e = σ • F.data.e from hO,
        real_inner_smul_right]
    change profile D' r k ξ = _
    by_cases hk : k = 0
    · simp only [profile, hk, ite_true, hinner]
      change increasingProfile z.lam (σ * ⟪O ξ, z.axis⟫) =
        σ * increasingProfile z.lam ⟪O ξ, z.axis⟫ + (1 - σ) / 2
      rcases hσ with h | h
      · simp only [h, one_mul, sub_self, zero_div, add_zero]
      · simp only [h, neg_one_mul, (scaled_profile_identification F).2.1]
        linarith only [leadingProfile_reflect F.lam_pos ⟪O ξ, z.axis⟫]
    · simp only [profile, hk, ite_false, hinner, heq k (Nat.one_le_iff_ne_zero.mpr hk),
        p', eval_mul, eval_C, eval_polyComp, add_zero]
      have hsq : (σ * ⟪O ξ, F.data.e⟫) ^ 2 = ⟪O ξ, F.data.e⟫ ^ 2 := by
        rw [mul_pow, pow_two σ, hsign, one_mul]
      simp only [profileDerivative, hsq]
      change profileDerivative z.lam ⟪O ξ, F.data.e⟫ *
        (σ * eval (WithLp.ofLp (O ξ)) (q k)) =
        σ * (profileDerivative z.lam ⟪O ξ, F.data.e⟫ * eval (WithLp.ofLp (O ξ)) (q k))
      exact mul_left_comm _ _ _

open Set

/-- Every characterized local conductance has the canonical capacity-coefficient expansion. -/
theorem canonical_conductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∀ κ : Ioc (0 : ℝ) 1 → ℝ, (∀ ε, IsSaddleConductance N ε (κ ε)) →
      ∀ n : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |κ ε / (energyScale d L.H ε) -
          saddleLeading z * ∑ k ∈ Finset.range (n + 1), capCoeff F.data p hp k * (ε : ℝ) ^ k| ≤
            C * (ε : ℝ) ^ (n + 1) := by
  obtain ⟨χ, hχ⟩ := box_cutoff_exists N
  obtain ⟨_, _, _, hconductance⟩ := affine_trace_class N
  intro κ hκ n
  obtain ⟨C₁, _, ε₀, _, hε₀, _, _, hseries⟩ := trial_energy_series N F p hp χ hχ n
  obtain ⟨C₂, _, herror⟩ := trial_energy_error N F p hp χ hχ A hA n
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k)) =
        capCoeff F.data p hp k :=
    (energy_coefficients_consistent N F p hp χ hχ A hA κ hκ n n k (le_min hk hk)).2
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
  have hsum : (∑ k ∈ Finset.range (n + 1), (ε : ℝ) ^ k *
      gaussMean z.precision F.posDef (energyPolynomial F.data p n (2 * k))) =
      ∑ k ∈ Finset.range (n + 1), capCoeff F.data p hp k * (ε : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hcoeff k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), mul_comm]
  have htrial := hseries ε hε
  rw [hsum] at htrial
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hnormalized htrial)

end

end EyringKramer.Multiwell.LocalSaddle

end
