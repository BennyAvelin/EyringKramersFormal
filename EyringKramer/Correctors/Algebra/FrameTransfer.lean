/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.FrameTransferFields

/-!
# Transfer from canonical correctors to a source saddle frame

An orthogonal saddle frame gives the same capacity coefficients as the canonical
saddle data. Reversing the saddle axis changes the sign of the positive-index profiles
and complements the leading profile after composition with the frame.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer

/-- For an orthogonal saddle frame of orientation `ς`, the source precision is positive definite
and is the orthogonal conjugate of the canonical precision. Its longitudinal eigenvalue is
`saddleLam V`. The Taylor jets, shifted Ornstein–Uhlenbeck operator, longitudinal derivative,
Gaussian means, and weights transform under pullback, with a sign `ς` for the derivative.
The signed pullback of any canonical solution solves the source recursion, and every source
solution agrees with it at positive indices. Fields transform by the signed change of basis,
their dot products pull back as polynomials, and the capacity coefficients agree. Profiles
pull back with the sign `ς` and an order-zero offset of `(1 - ς) / 2`. -/
theorem sourceFrame_transfer {d : ℕ} (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) :
    ∃ hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef,
      (∀ j, jet (sourcePotential V O) (contDiff_sourcePotential V O) 0 j =
        polyComp O (jet V.U V.isEKPotential.smooth V.z j)) ∧
      sourcePrecision V O = (frameMatrix O)ᵀ * saddleAbsHessian V * frameMatrix O ∧
      sourcePrecision V O *ᵥ WithLp.ofLp (sourceAxis V) =
        saddleLam V • WithLp.ofLp (sourceAxis V) ∧
      (∀ q, ouOperator (saddleLam V) (sourcePrecision V O) (polyComp O q) =
        polyComp O (ouOperator (saddleLam V) (saddleAbsHessian V) q)) ∧
      (∀ q, ∑ i, C (sourceAxis V i) * pderiv i (polyComp O q) =
        C ς * polyComp O (∑ i, C (saddleAxis V i) * pderiv i q)) ∧
      (∀ q, gaussMean (sourcePrecision V O) hsrc.2 (polyComp O q) =
        gaussMean (saddleAbsHessian V) hS.2.2 q) ∧
      (∀ m, weightPoly (sourceCorrectorData V O hsrc).P m =
        polyComp O (weightPoly (saddleCorrectorData V hS).P m)) ∧
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        IsCorrectorSeq (sourceCorrectorData V O hsrc) (fun k => C ς * polyComp O (p k)) ∧
        ∀ q (hq : IsCorrectorSeq (sourceCorrectorData V O hsrc) q),
          (∀ k, 1 ≤ k → q k = C ς * polyComp O (p k)) ∧
          (∀ k i, ∑ j, C (frameMatrix O i j) *
              correctorField (sourceCorrectorData V O hsrc) q k j =
            C ς * polyComp O (correctorField (saddleCorrectorData V hS) p k i)) ∧
          (∀ k l, ∑ i, correctorField (sourceCorrectorData V O hsrc) q k i *
              correctorField (sourceCorrectorData V O hsrc) q l i =
            polyComp O (∑ i, correctorField (saddleCorrectorData V hS) p k i *
              correctorField (saddleCorrectorData V hS) p l i)) ∧
          (∀ n, capCoeff (sourceCorrectorData V O hsrc) q hq n =
            capCoeff (saddleCorrectorData V hS) p hp n) ∧
          ∀ k ξ, correctorProfile (sourceCorrectorData V O hsrc) q k ξ =
            (if k = 0 then (1 - ς) / 2 else 0) +
              ς * correctorProfile (saddleCorrectorData V hS) p k (O ξ) := by
  let hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef :=
    ⟨hS.1, sourcePrecision_posDef V hS.2.2 O ς hO⟩
  have hw (m : ℕ) : weightPoly (sourceCorrectorData V O hsrc).P m =
      polyComp O (weightPoly (saddleCorrectorData V hS).P m) := by
    change weightPoly (jet (sourcePotential V O) (contDiff_sourcePotential V O) 0) m = _
    rw [show jet (sourcePotential V O) (contDiff_sourcePotential V O) 0 =
        (fun j => polyComp O (jet V.U V.isEKPotential.smooth V.z j)) from
      funext (jet_sourcePotential V O)]
    exact weightPoly_polyComp O _ m
  refine ⟨hsrc, jet_sourcePotential V O, sourcePrecision_conjugate V O ς hO,
    sourcePrecision_mulVec_sourceAxis V O ς hO, ?_, axis_pderiv_polyComp V O ς hO,
    gaussMean_sourcePrecision V hS.2.2 O ς hO hsrc.2, hw, ?_⟩
  · intro q
    rw [sourcePrecision_conjugate V O ς hO]
    exact ouOperator_polyComp_conjugate _ _ O q
  · intro p hp
    have htrans := sourceCorrectorSeq_transfer V hS O ς hO hsrc p hp
    refine ⟨htrans, ?_⟩
    intro q hq
    obtain ⟨r, _, huniq⟩ :=
      (ouOperator_triangular_existsUnique_correctorSeq (sourceCorrectorData V O hsrc)).2.2
    have hqeq (k : ℕ) (hk : 1 ≤ k) : q k = C ς * polyComp O (p k) :=
      (huniq q hq k hk).trans (huniq _ htrans k hk).symm
    have hf (k : ℕ) : correctorField (sourceCorrectorData V O hsrc) q k =
        correctorField (sourceCorrectorData V O hsrc) (fun k => C ς * polyComp O (p k)) k := by
      by_cases hk : k = 0
      · simp only [correctorField, hk, ite_true]
      · simp only [correctorField, hk, ite_false, hqeq k (by omega)]
    refine ⟨hqeq, ?_, ?_, ?_, ?_⟩
    · intro k i
      rw [hf]
      exact correctorField_source_pushforward V hS O ς hO hsrc p k i
    · intro k l
      rw [hf, hf]
      exact correctorField_source_dot V hS O ς hO hsrc p k l
    · intro n
      unfold capCoeff
      change gaussMean (sourcePrecision V O) hsrc.2 _ =
        gaussMean (saddleAbsHessian V) hS.2.2 _
      rw [← gaussMean_sourcePrecision V hS.2.2 O ς hO hsrc.2]
      congr 1
      simp_rw [hf, correctorField_source_dot V hS O ς hO hsrc p, hw]
      simp only [polyComp, map_sum, map_mul]
    · intro k ξ
      have hprof := correctorProfile_source_pullback V hS O ς hO hsrc p k ξ
      by_cases hk : k = 0
      · simpa only [correctorProfile, hk, ite_true] using hprof
      · simpa only [correctorProfile, hk, ite_false, hqeq k (by omega)] using hprof

end EyringKramer

end
