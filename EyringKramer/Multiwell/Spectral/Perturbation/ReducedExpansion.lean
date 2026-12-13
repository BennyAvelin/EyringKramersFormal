/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EigenvalueRecursion
public import EyringKramer.Multiwell.Spectral.Network.Schur
public import EyringKramer.Multiwell.Spectral.Perturbation.OrderedEigenvalue
import EyringKramer.Multiwell.Network.CoefficientData
import EyringKramer.Multiwell.Spectral.Coefficients.ClusterStart
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Spectral.Perturbation.PencilSpectrum
import EyringKramer.Multiwell.Spectral.Perturbation.EigenvalueRecursion
import EyringKramer.Multiwell.Spectral.Perturbation.SimpleEigenvalue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-! # Remainders and symmetric comparison for the reduced polynomial pencil -/

public noncomputable section

open Set Matrix
namespace EyringKramer.Multiwell.Spectral.Perturbation

section SchurVariation

open scoped Matrix.Norms.L2Operator

-- Matrix adapter of the Schur variation estimate in
-- TauCeti/Analysis/Normed/Operator/SchurComplement.lean (Apache-2.0).
set_option maxHeartbeats 1000000 in
-- Rectangular blocks require repeated elaboration of the scoped operator norm instances.
private theorem truncation_schur_variation {I H R : Type*}
    [Fintype I] [Fintype H] [Fintype R] [DecidableEq I] [DecidableEq H]
    [DecidableEq R] (s : H → I) (r : R → I)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (X Y : Matrix I I ℝ) (hX : IsUnit (X.submatrix r r).det)
    (hY : IsUnit (Y.submatrix r r).det) {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hXB : ‖X‖ ≤ B) (hYB : ‖Y‖ ≤ B)
    (hXJ : ‖(X.submatrix r r)⁻¹‖ ≤ J) (hYJ : ‖(Y.submatrix r r)⁻¹‖ ≤ J) :
    ‖(X.submatrix s s - X.submatrix s r * (X.submatrix r r)⁻¹ * X.submatrix r s) -
      (Y.submatrix s s - Y.submatrix s r * (Y.submatrix r r)⁻¹ * Y.submatrix r s)‖ ≤
      (1 + J * B + B * J * J * B + B * J) * ‖X - Y‖ := by
  have subbound (a : H → I) (b : R → I)
      (ha : Function.Injective a) (hb : Function.Injective b) :
      ‖X.submatrix a b - Y.submatrix a b‖ ≤ ‖X - Y‖ := by
    change ‖(X - Y).submatrix a b‖ ≤ ‖X - Y‖
    exact l2_opNorm_submatrix_le _ ha hb
  have hss : ‖X.submatrix s s - Y.submatrix s s‖ ≤ ‖X - Y‖ := by
    change ‖(X - Y).submatrix s s‖ ≤ ‖X - Y‖
    exact l2_opNorm_submatrix_le _ hs hs
  have hrs : ‖X.submatrix r s - Y.submatrix r s‖ ≤ ‖X - Y‖ := by
    change ‖(X - Y).submatrix r s‖ ≤ ‖X - Y‖
    exact l2_opNorm_submatrix_le _ hr hs
  have hrr : ‖Y.submatrix r r - X.submatrix r r‖ ≤ ‖X - Y‖ := by
    change ‖(Y - X).submatrix r r‖ ≤ ‖X - Y‖
    exact (l2_opNorm_submatrix_le _ hr hr).trans_eq (norm_sub_rev Y X)
  have hinv : ‖(X.submatrix r r)⁻¹ - (Y.submatrix r r)⁻¹‖ ≤ J * ‖X - Y‖ * J := by
    rw [Matrix.inv_sub_inv (iff_of_true ((isUnit_iff_isUnit_det _).mpr hX)
      ((isUnit_iff_isUnit_det _).mpr hY))]
    exact (l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans (by
        gcongr))
  have hxr : ‖X.submatrix r s‖ ≤ B := (l2_opNorm_submatrix_le X hr hs).trans hXB
  have hyr : ‖Y.submatrix s r‖ ≤ B := (l2_opNorm_submatrix_le Y hs hr).trans hYB
  have ht :
      X.submatrix s r * (X.submatrix r r)⁻¹ * X.submatrix r s -
        Y.submatrix s r * (Y.submatrix r r)⁻¹ * Y.submatrix r s =
      (X.submatrix s r - Y.submatrix s r) * (X.submatrix r r)⁻¹ * X.submatrix r s +
      Y.submatrix s r * ((X.submatrix r r)⁻¹ - (Y.submatrix r r)⁻¹) * X.submatrix r s +
      Y.submatrix s r * (Y.submatrix r r)⁻¹ *
        (X.submatrix r s - Y.submatrix r s) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hp := norm_add_le
    ((X.submatrix s r - Y.submatrix s r) * (X.submatrix r r)⁻¹ * X.submatrix r s)
    (Y.submatrix s r * ((X.submatrix r r)⁻¹ - (Y.submatrix r r)⁻¹) * X.submatrix r s)
  have hprod :
      ‖X.submatrix s r * (X.submatrix r r)⁻¹ * X.submatrix r s -
        Y.submatrix s r * (Y.submatrix r r)⁻¹ * Y.submatrix r s‖ ≤
      ‖X - Y‖ * J * B + B * (J * ‖X - Y‖ * J) * B + B * J * ‖X - Y‖ := by
    rw [ht]
    refine (norm_add_le _ _).trans ((add_le_add hp (le_refl _)).trans ?_)
    have hsr := subbound s r hs hr
    apply add_le_add
    · apply add_le_add
      · exact (l2_opNorm_mul _ _).trans
          ((mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans (by
            gcongr))
      · exact (l2_opNorm_mul _ _).trans
          ((mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans (by
            gcongr))
    · exact (l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans (by
          gcongr))
  calc
    _ = ‖(X.submatrix s s - Y.submatrix s s) -
        (X.submatrix s r * (X.submatrix r r)⁻¹ * X.submatrix r s -
          Y.submatrix s r * (Y.submatrix r r)⁻¹ * Y.submatrix r s)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hss hprod)
    _ = _ := by ring


end SchurVariation

open scoped Matrix.Norms.Elementwise in
private theorem truncation_coefficient_remainders {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) (n : ℕ) :
    ∃ BC BM η : ℝ, 0 < η ∧ ∀ ε : Noise, (ε : ℝ) ≤ η →
      ‖(Matrix.toEuclideanLin (groundedLaplacian G D
          (fun e => Network.normalizedConductance L ε (κ ε e)) -
        ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j •
          groundedLaplacian G D (fun e =>
            saddleLeading e.val * capCoeff (F e).data (p e) (hp e) j))).toContinuousLinearMap‖ ≤
        BC * (ε : ℝ) ^ (n + 1) ∧
      ‖(fun v : FreeVertex G D =>
          Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) -
        ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j •
          (fun v : FreeVertex G D =>
            clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q j)‖ ≤
        BM * (ε : ℝ) ^ (n + 1) := by
  classical
  obtain ⟨ref, hlowest⟩ := Interfaces.exists_lowest_references G A
  obtain ⟨P, _, rfl, rfl, _, _⟩ :=
    exists_clusterStart_of_slowVertices_nonempty G A D h hh hD hne hdepth hslow ref hlowest
  obtain ⟨BC, BM, η, hη, hrem⟩ :=
    ((Network.normalized_network_coefficient_data P N).2 F p hp Q).2.2.2 κ hκ n
  let T : Matrix (FreeVertex G P.D) (FreeVertex G P.D) ℝ →L[ℝ]
      (EuclideanSpace ℝ (FreeVertex G P.D) →L[ℝ]
        EuclideanSpace ℝ (FreeVertex G P.D)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  obtain ⟨K, hK, hTK⟩ := T.bound
  refine ⟨K * BC, BM, η, hη, fun ε hε => ⟨?_, (hrem ε hε).2⟩⟩
  calc
    _ = ‖T (groundedLaplacian G P.D
        (fun e => Network.normalizedConductance L ε (κ ε e)) -
        ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j •
          groundedLaplacian G P.D (fun e =>
            saddleLeading e.val * capCoeff (F e).data (p e) (hp e) j))‖ := rfl
    _ ≤ _ := hTK _
    _ ≤ K * (BC * (ε : ℝ) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (hrem ε hε).1 hK.le
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator

/-- Express Euclidean quadratic bounds in the coordinate form used by `matrixBox`. -/
private theorem mem_matrixBox_of_euclidean_bounds {I : Type*} [Fintype I]
    {γ Γ : ℝ} (Z : Matrix I I ℝ) (hs : Z.IsSymm)
    (hz : ∀ x : EuclideanSpace ℝ I,
      γ * ‖x‖ ^ 2 ≤ ∑ v, x v * (Z *ᵥ (fun v => x v)) v ∧
        (∑ v, x v * (Z *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) :
    Z ∈ matrixBox γ Γ := by
  refine ⟨hs, fun c => ?_⟩
  simpa only [EuclideanSpace.real_norm_sq_eq, dotProduct] using hz (WithLp.toLp 2 c)

private theorem conductance_truncation_symm {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) (n : ℕ) (t : ℝ) :
    (matrixTruncation (Network.networkMatrixCoeff G D (fun e => saddleLeading e.val)
      (fun e j => capCoeff (F e).data (p e) (hp e) j)) n t).IsSymm := by
  rw [(truncations_eq G A D h Q F p hp n t).1]
  exact (Interfaces.groundedLaplacian_quadratic G D _).1

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
-- The block estimates involve several dependent finite index types.
/-- Polynomial truncation of the reduced pencil on the entire supplied noise window. -/
theorem reduced_truncation {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (G : ClusterGraph
    L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (hdepth : DepthCondition G A D h) (Q : ∀ m : ↥A.minima, (hessianMatrix U.U
    U.smooth m.val).PosDef) (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin
    d) ℝ) (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) (N : SaddleNeighborhoods A h) (κ :
    Noise → ↥G.E → ℝ) (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) (hslow :
    (slowVertices G A D h).Nonempty) (γ Γ mlo mhi : ℝ) (hγ : 0 < γ) (hmlo : 0 < mlo) (εN : ℕ →
    Noise) :
    let I := FreeVertex G D;
    let Vh := slowVertices G A D h;
    let Vr := relayVertices G A D h;
    let g₀ := fun e : ↥G.E => saddleLeading e.val;
    let X₀ := groundedLaplacian G D g₀;
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property);
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n);
    let M := fun n => Matrix.diagonal fun v : I => clusterMassCoeff A h (G.vertex_cluster
      v.val.val v.val.property) Q n;
    let CT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • C n;
    let MT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • M n;
    let CX := fun ε : Noise => groundedLaplacian G D (fun e =>
      EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε e));
    let mX := fun (ε : Noise) (v : I) => EyringKramer.Multiwell.Network.normalizedClusterMass A h
      (G.vertex_cluster v.val.val v.val.property) ε;
    let MH := fun ε : Noise => Matrix.diagonal fun v : ↥Vh => mX ε v.val;
    ∀ (hinterval : ∀ (n : ℕ) (ε : Noise), (ε : ℝ) ≤ (εN n : ℝ) → (∀ x : EuclideanSpace ℝ I, γ *
      ‖x‖ ^ 2 ≤ ∑ v, x v * ((CX ε) *ᵥ (fun v => x v)) v ∧ (∑ v, x v * ((CX ε) *ᵥ (fun v => x v))
      v) ≤ Γ * ‖x‖ ^ 2) ∧ (∀ x : EuclideanSpace ℝ I, γ * ‖x‖ ^ 2 ≤ ∑ v, x v * ((CT n ε) *ᵥ (fun v
      => x v)) v ∧ (∑ v, x v * ((CT n ε) *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) ∧ (∀ v : ↥Vh, mlo ≤
      mX ε v.val ∧ mX ε v.val ≤ mhi) ∧ (∀ v : ↥Vh, mlo ≤ MT n ε v.val v.val ∧ MT n ε v.val v.val ≤
      mhi)), ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) → ∃ (hRX : IsUnit ((CX
      ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det) (hRT : IsUnit ((CT n
      ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det), ‖(Matrix.toEuclideanLin
      (kronReduction G A D h (CX ε) hRX - kronReduction G A D h (CT n ε)
      hRT)).toContinuousLinearMap‖ + ‖(Matrix.toEuclideanLin (MH ε - (MT n ε).submatrix (fun v :
      ↥Vh => v.val) (fun v : ↥Vh => v.val))).toContinuousLinearMap‖ ≤ R * (ε : ℝ) ^ (n + 1) := by
  classical
  intro I Vh Vr g₀ X₀ m₀ C M CT MT CX mX MH hinterval n
  obtain ⟨v₀⟩ := hslow.coe_sort
  have hfree : Nonempty (FreeVertex G D) := ⟨v₀.val⟩
  obtain ⟨_, _, _, _, hcpt, _, hactual, _⟩ :=
    matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨B₀, hB₀⟩ := hcpt.isBounded.exists_norm_le
  let B : ℝ := |B₀| + (∑ j ∈ Finset.range (n + 1), ‖C j‖) + 1
  have hsum : 0 ≤ ∑ j ∈ Finset.range (n + 1), ‖C j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 < B := by dsimp only [B]; positivity
  have hXB (ε : Noise) : ‖CX ε‖ ≤ B :=
    (hB₀ _ (hactual ε)).trans (by dsimp only [B]; linarith only [le_abs_self B₀, hsum])
  have hTB (ε : Noise) : ‖CT n ε‖ ≤ B := by
    have hb : ‖CT n ε‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖C j‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ε.property.1.le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ε.property.1.le ε.property.2)
    exact hb.trans (by dsimp only [B]; linarith only [abs_nonneg B₀])
  obtain ⟨BC, BM, η, hη, hrem⟩ :=
    truncation_coefficient_remainders G A D h hh hD hne hdepth Q F p hp N κ hκ hslow n
  let mT (ε : Noise) (v : I) := ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j *
    clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q j
  have hMT (ε : Noise) : MT n ε = Matrix.diagonal (mT ε) := by
    have hd := (truncations_eq G A D h Q F p hp n ε).2.1
    change MT n ε = _ at hd
    simpa only [mT, mul_comm] using hd
  let massError (ε : Noise) := MH ε -
    (MT n ε).submatrix (fun v : ↥Vh => v.val) (fun v : ↥Vh => v.val)
  have hMass (ε : Noise) : massError ε =
      Matrix.diagonal (fun v : ↥Vh => mX ε v.val - mT ε v.val) := by
    dsimp only [massError]
    rw [hMT, Matrix.submatrix_diagonal _ _ Subtype.val_injective, ← Matrix.diagonal_sub]
    rfl
  have hmhi : 0 < mhi := by
    have hv := (hinterval n (εN n) le_rfl).2.2.1 v₀
    exact hmlo.trans_le (hv.1.trans hv.2)
  have hMbound (ε : Noise) (hε : (ε : ℝ) ≤ (εN n : ℝ)) :
      ‖massError ε‖ ≤ 2 * mhi := by
    obtain ⟨_, _, hx, ht⟩ := hinterval n ε hε
    rw [hMass]
    apply Matrix.l2_opNorm_diagonal_le (by positivity)
    intro v
    have htv : mlo ≤ mT ε v.val ∧ mT ε v.val ≤ mhi := by
      simpa only [hMT ε, Matrix.diagonal_apply_eq] using ht v
    have hxn : 0 ≤ mX ε v.val := hmlo.le.trans (hx v).1
    have htn : 0 ≤ mT ε v.val := hmlo.le.trans htv.1
    calc
      ‖mX ε v.val - mT ε v.val‖ ≤ ‖mX ε v.val‖ + ‖mT ε v.val‖ := norm_sub_le _ _
      _ ≤ mhi + mhi := by
        rw [Real.norm_of_nonneg hxn, Real.norm_of_nonneg htn]
        exact add_le_add (hx v).2 htv.2
      _ = _ := by ring
  have hMsmall (ε : Noise) (hε : (ε : ℝ) ≤ η) :
      ‖massError ε‖ ≤ (|BM| + 1) * (ε : ℝ) ^ (n + 1) := by
    rw [hMass]
    apply Matrix.l2_opNorm_diagonal_le
      (mul_nonneg (by positivity) (pow_nonneg ε.property.1.le _))
    intro v
    have hm := (norm_le_pi_norm _ v.val).trans (hrem ε hε).2
    have hmv : ‖mX ε v.val - mT ε v.val‖ ≤ BM * (ε : ℝ) ^ (n + 1) := by
      simpa only [mX, mT, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hm
    exact hmv.trans (mul_le_mul_of_nonneg_right
      (by linarith only [le_abs_self BM]) (pow_nonneg ε.property.1.le _))
  have extend (f : Noise → ℝ) {a b : ℝ} (hb : 0 ≤ b)
      (hf : ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) → f ε ≤ b)
      (hl : ∀ ε : Noise, (ε : ℝ) ≤ η → f ε ≤ a * (ε : ℝ) ^ (n + 1)) :
      ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) →
        f ε ≤ max a (b / η ^ (n + 1)) * (ε : ℝ) ^ (n + 1) := by
    intro ε hε
    by_cases he : (ε : ℝ) ≤ η
    · exact (hl ε he).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ε.property.1.le _))
    · have hpow : η ^ (n + 1) ≤ (ε : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ hη.le (le_of_not_ge he) _
      calc
        f ε ≤ b := hf ε hε
        _ = (b / η ^ (n + 1)) * η ^ (n + 1) :=
          (div_mul_cancel₀ b (pow_ne_zero _ hη.ne')).symm
        _ ≤ (b / η ^ (n + 1)) * (ε : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg hb (pow_nonneg hη.le _))
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg ε.property.1.le _)
  let RC := max BC (2 * B / η ^ (n + 1))
  let RM := max (|BM| + 1) (2 * mhi / η ^ (n + 1))
  let K := 1 + (1 / γ) * B + B * (1 / γ) * (1 / γ) * B + B * (1 / γ)
  have hRC : 0 ≤ RC := (div_nonneg (by positivity : 0 ≤ 2 * B)
    (pow_nonneg hη.le _)).trans (le_max_right _ _)
  have hRM : 0 ≤ RM := (by positivity : (0 : ℝ) ≤ |BM| + 1).trans (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCfull : ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) →
      ‖CX ε - CT n ε‖ ≤ RC * (ε : ℝ) ^ (n + 1) := by
    apply extend _ (by positivity : 0 ≤ 2 * B)
    · intro ε _
      exact (norm_sub_le _ _).trans ((add_le_add (hXB ε) (hTB ε)).trans_eq (by ring))
    · intro ε hε
      exact (hrem ε hε).1
  have hMfull : ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) →
      ‖massError ε‖ ≤ RM * (ε : ℝ) ^ (n + 1) :=
    extend _ (by positivity) hMbound hMsmall
  refine ⟨K * RC + RM + 1, by positivity, ?_⟩
  intro ε hε
  obtain ⟨hx, ht, _, _⟩ := hinterval n ε hε
  have hxs : (CX ε).IsSymm := (Interfaces.groundedLaplacian_quadratic G D _).1
  have hts : (CT n ε).IsSymm := conductance_truncation_symm G A D h Q F p hp n ε
  obtain ⟨hRX, _, _, hXI, _⟩ := schur_bounds G A D h γ Γ hγ (CX ε)
    (mem_matrixBox_of_euclidean_bounds _ hxs hx)
  obtain ⟨hRT, _, _, hTI, _⟩ := schur_bounds G A D h γ Γ hγ (CT n ε)
    (mem_matrixBox_of_euclidean_bounds _ hts ht)
  refine ⟨hRX, hRT, ?_⟩
  change ‖kronReduction G A D h (CX ε) hRX - kronReduction G A D h (CT n ε) hRT‖ +
    ‖massError ε‖ ≤ (K * RC + RM + 1) * (ε : ℝ) ^ (n + 1)
  have hS : ‖kronReduction G A D h (CX ε) hRX -
      kronReduction G A D h (CT n ε) hRT‖ ≤ K * ‖CX ε - CT n ε‖ :=
    truncation_schur_variation (fun v : ↥Vh => v.val) (fun v : ↥Vr => v.val)
      Subtype.val_injective Subtype.val_injective (CX ε) (CT n ε) hRX hRT hB.le
      (by positivity) (hXB ε) (hTB ε) hXI hTI
  calc
    _ ≤ K * ‖CX ε - CT n ε‖ + ‖massError ε‖ := add_le_add hS le_rfl
    _ ≤ K * (RC * (ε : ℝ) ^ (n + 1)) + RM * (ε : ℝ) ^ (n + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (hCfull ε hε) hK) (hMfull ε hε)
    _ = (K * RC + RM) * (ε : ℝ) ^ (n + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ε.property.1.le _)

section Whitening

private theorem reduced_inv_sqrt_sub_le {a x y : ℝ} (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤
      (a * Real.sqrt a)⁻¹ * |x - y| := by
  have hx0 := ha.trans_le hx
  have hy0 := ha.trans_le hy
  have hs := Real.sqrt_pos.mpr ha
  have hsx := Real.sqrt_pos.mpr hx0
  have hsy := Real.sqrt_pos.mpr hy0
  have hax := Real.sqrt_le_sqrt hx
  have hay := Real.sqrt_le_sqrt hy
  have hden : a * Real.sqrt a ≤ Real.sqrt x * Real.sqrt y *
      (Real.sqrt x + Real.sqrt y) := by
    have hxy : a ≤ Real.sqrt x * Real.sqrt y := by
      calc
        a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
        _ ≤ _ := mul_le_mul hax hay hs.le hsx.le
    exact (mul_le_mul hxy (by linarith only [hax, hay, hs.le]) hs.le
      (mul_nonneg hsx.le hsy.le))
  have heq : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    apply (eq_div_iff (ne_of_gt (mul_pos (mul_pos hsx hsy) (add_pos hsx hsy)))).mpr
    field_simp
    nlinarith only [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le]
  rw [heq, abs_div, abs_of_pos (mul_pos (mul_pos hsx hsy) (add_pos hsx hsy)),
    abs_sub_comm y x, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos ha hs) hden

private theorem reduced_whitening_norm {I : Type*} [Fintype I] [DecidableEq I]
    (m : I → ℝ) {a : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ m i) :
    ‖Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹)‖ ≤ (Real.sqrt a)⁻¹ := by
  apply Matrix.l2_opNorm_diagonal_le (inv_nonneg.mpr (Real.sqrt_nonneg a))
  intro i
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt (hm i))

private theorem reduced_whitening_sub {I : Type*} [Fintype I] [DecidableEq I]
    (m q : I → ℝ) {a : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ m i)
    (hq : ∀ i, a ≤ q i) :
    ‖Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹) -
      Matrix.diagonal (fun i => (Real.sqrt (q i))⁻¹)‖ ≤
      (a * Real.sqrt a)⁻¹ * ‖Matrix.diagonal m - Matrix.diagonal q‖ := by
  rw [Matrix.diagonal_sub]
  apply Matrix.l2_opNorm_diagonal_le (mul_nonneg (by positivity) (norm_nonneg _))
  intro i
  exact (reduced_inv_sqrt_sub_le ha (hm i) (hq i)).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Real.norm_eq_abs] using
        Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal m - Matrix.diagonal q) i i)
      (by positivity))

private theorem reduced_box_norm {I : Type*} [Fintype I] [DecidableEq I]
    {γ Γ : ℝ} (hγ : 0 ≤ γ) (hΓ : 0 ≤ Γ) (S : Matrix I I ℝ)
    (hS : S ∈ matrixBox γ Γ) : ‖S‖ ≤ Γ := by
  apply ContinuousLinearMap.norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le
    (Matrix.toEuclideanLin S).toContinuousLinearMap
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hS.1)) hΓ
  intro x hx
  have h := hS.2 (WithLp.ofLp x)
  rw [← EuclideanSpace.real_norm_sq_eq x, hx, one_pow, mul_one, mul_one] at h
  have heq : inner ℝ ((Matrix.toEuclideanLin S).toContinuousLinearMap x) x =
      dotProduct (WithLp.ofLp x) (S *ᵥ WithLp.ofLp x) :=
    Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec S (WithLp.ofLp x)
  simpa only [heq, RCLike.re_to_real, abs_of_nonneg (hγ.trans h.1)] using h.2

private theorem reduced_whitening_variation {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Matrix I I ℝ) (m q : I → ℝ) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hm : ∀ i, a ≤ m i) (hq : ∀ i, a ≤ q i) (hS : ‖S‖ ≤ B) (hT : ‖T‖ ≤ B) :
    let W := Matrix.diagonal fun i => (Real.sqrt (m i))⁻¹
    let Z := Matrix.diagonal fun i => (Real.sqrt (q i))⁻¹
    ‖W * S * W - Z * T * Z‖ ≤
      (2 * (a * Real.sqrt a)⁻¹ * B * (Real.sqrt a)⁻¹ + (Real.sqrt a)⁻¹ ^ 2) *
        (‖S - T‖ + ‖Matrix.diagonal m - Matrix.diagonal q‖) := by
  intro W Z
  let b := (Real.sqrt a)⁻¹
  let c := (a * Real.sqrt a)⁻¹
  let e := ‖Matrix.diagonal m - Matrix.diagonal q‖
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hW : ‖W‖ ≤ b := reduced_whitening_norm m ha hm
  have hZ : ‖Z‖ ≤ b := reduced_whitening_norm q ha hq
  have hd : ‖W - Z‖ ≤ c * e := reduced_whitening_sub m q ha hm hq
  have he : 0 ≤ e := norm_nonneg _
  have hdecomp : W * S * W - Z * T * Z =
      (W - Z) * S * W + Z * (S - T) * W + Z * T * (W - Z) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h₁ : ‖(W - Z) * S * W‖ ≤ c * e * B * b := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans
    gcongr
  have h₂ : ‖Z * (S - T) * W‖ ≤ b * ‖S - T‖ * b := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans
    gcongr
  have h₃ : ‖Z * T * (W - Z)‖ ≤ b * B * (c * e) := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans
    gcongr
  rw [hdecomp]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  change _ ≤ (2 * c * B * b + b ^ 2) * (‖S - T‖ + e)
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hc hB) hb) (norm_nonneg (S - T)),
    mul_nonneg (sq_nonneg b) he]

private theorem reduced_whitening_bound {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (m : I → ℝ) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hm : ∀ i, a ≤ m i) (hS : ‖S‖ ≤ B) :
    ‖Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹) * S *
      Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹)‖ ≤ B / a := by
  have hW := reduced_whitening_norm m ha hm
  have hs := (Real.sqrt_pos.mpr ha).ne'
  calc
    _ ≤ (Real.sqrt a)⁻¹ * B * (Real.sqrt a)⁻¹ := by
      apply (Matrix.l2_opNorm_mul _ _).trans
      apply (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans
      gcongr
    _ = _ := by field_simp; rw [Real.sq_sqrt ha.le]; ring

end Whitening

open scoped Matrix.Norms.Elementwise ContDiff in
private theorem reduced_analytic_whitening {I H R : Type*}
    [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]
    (s : H → I) (r : R → I) (C : ℝ → Matrix I I ℝ) (m : ℝ → H → ℝ) (t : ℝ)
    (hC : ∀ i j, ContDiffAt ℝ ω (fun u => C u i j) t)
    (hm : ∀ i, ContDiffAt ℝ ω (fun u => m u i) t)
    (hpos : ∀ i, 0 < m t i) (hR : IsUnit ((C t).submatrix r r).det) :
    AnalyticAt ℝ (fun u =>
      let W := Matrix.diagonal fun i => (Real.sqrt (m u i))⁻¹
      W * ((C u).submatrix s s - (C u).submatrix s r *
        ((C u).submatrix r r)⁻¹ * (C u).submatrix r s) * W) t := by
  have hw (i) : ContDiffAt ℝ ω (fun u => (Real.sqrt (m u i))⁻¹) t :=
    ((hm i).sqrt (hpos i).ne').inv (Real.sqrt_pos.mpr (hpos i)).ne'
  have hd : ContDiffAt ℝ ω (fun u => ((C u).submatrix r r).det) t :=
    ContDiffAt.matrix_det fun i j => hC (r i) (r j)
  have hi (i j) : ContDiffAt ℝ ω (fun u => ((C u).submatrix r r)⁻¹ i j) t := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hd.inv (isUnit_iff_ne_zero.mp hR)).mul
      (ContDiffAt.matrix_adjugate (fun i j => hC (r i) (r j)) i j)
  have hwd (i j) : ContDiffAt ℝ ω
      (fun u => (Matrix.diagonal fun k => (Real.sqrt (m u k))⁻¹) i j) t := by
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact hw i
    · exact contDiffAt_const
  have hsch (i j) : ContDiffAt ℝ ω (fun u =>
      ((C u).submatrix s s - (C u).submatrix s r *
        ((C u).submatrix r r)⁻¹ * (C u).submatrix r s) i j) t := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    exact (hC (s i) (s j)).sub (ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun l _ => (hC (s i) (r l)).mul (hi l k)).mul (hC (r k) (s j)))
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ ω (fun u => ∑ k,
    (∑ l, (Matrix.diagonal fun v => (Real.sqrt (m u v))⁻¹) i l *
      ((C u).submatrix s s - (C u).submatrix s r *
        ((C u).submatrix r r)⁻¹ * (C u).submatrix r s) l k) *
      (Matrix.diagonal fun v => (Real.sqrt (m u v))⁻¹) k j) t
  exact ContDiffAt.sum fun k _ =>
    (ContDiffAt.sum fun l _ => (hwd i l).mul (hsch l k)).mul (hwd k j)


set_option linter.unusedVariables false in
set_option maxHeartbeats 1500000 in
-- Finite polynomial families and dependent slow/relay index types need a larger budget.
open scoped Matrix.Norms.Elementwise ContDiff in
/-- Symmetric whitening of the actual reduced pencil and its analytic polynomial comparisons. -/
theorem reduced_symmetric_comparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (G :
    ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D
    ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h) (Q : ∀ m : ↥A.minima, (hessianMatrix
    U.U U.smooth m.val).PosDef) (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial
    (Fin d) ℝ) (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) (N : SaddleNeighborhoods A h) (κ :
    Noise → ↥G.E → ℝ) (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) (hslow :
    (slowVertices G A D h).Nonempty) (γ Γ mlo mhi : ℝ) (hγ : 0 < γ) (hmlo : 0 < mlo) (εN : ℕ →
    Noise) : let I := FreeVertex G D;
    let Vh := slowVertices G A D h;
    let Vr := relayVertices G A D h;
    let g₀ := fun e : ↥G.E => saddleLeading e.val;
    let X₀ := groundedLaplacian G D g₀;
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property);
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n);
    let M := fun n => Matrix.diagonal fun v : I => clusterMassCoeff A h (G.vertex_cluster v.val.val
      v.val.property) Q n;
    let CT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • C n;
    let MT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • M n;
    let CX := fun ε : Noise => groundedLaplacian G D (fun e =>
      EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε e));
    let mX := fun (ε : Noise) (v : I) => EyringKramer.Multiwell.Network.normalizedClusterMass A h
      (G.vertex_cluster v.val.val v.val.property) ε;
    let MH := fun ε : Noise => Matrix.diagonal fun v : ↥Vh => mX ε v.val;
    ∀ (hinterval : ∀ (n : ℕ) (ε : Noise), (ε : ℝ) ≤ (εN n : ℝ) → (∀ x : EuclideanSpace ℝ I, γ * ‖x‖
      ^ 2 ≤ ∑ v, x v * ((CX ε) *ᵥ (fun v => x v)) v ∧ (∑ v, x v * ((CX ε) *ᵥ (fun v => x v)) v) ≤ Γ
      * ‖x‖ ^ 2) ∧ (∀ x : EuclideanSpace ℝ I, γ * ‖x‖ ^ 2 ≤ ∑ v, x v * ((CT n ε) *ᵥ (fun v => x v))
      v ∧ (∑ v, x v * ((CT n ε) *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) ∧ (∀ v : ↥Vh, mlo ≤ mX ε v.val
      ∧ mX ε v.val ≤ mhi) ∧ (∀ v : ↥Vh, mlo ≤ MT n ε v.val v.val ∧ MT n ε v.val v.val ≤ mhi)), ∃ AX
      : Noise → Matrix ↥Vh ↥Vh ℝ, (∀ ε : Noise, ∃ hRX : IsUnit ((CX ε).submatrix (fun v : ↥Vr =>
      v.val) (fun v : ↥Vr => v.val)).det, let W := Matrix.diagonal fun v : ↥Vh => (Real.sqrt (mX ε
      v.val))⁻¹;
    AX ε = W * kronReduction G A D h (CX ε) hRX * W) ∧ ∀ n : ℕ, ∃ (δ : ℝ) (AT : ℝ → Matrix ↥Vh ↥Vh
      ℝ) (R : ℝ), 0 < δ ∧ 0 < R ∧ AnalyticOnNhd ℝ AT (Ioo (-δ) δ) ∧ (∀ t : ℝ, |t| < δ ∨ (0 < t ∧ t ≤
      (εN n : ℝ)) → ∃ hRT : IsUnit ((CT n t).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr =>
      v.val)).det, let W := Matrix.diagonal fun v : ↥Vh => (Real.sqrt (MT n t v.val v.val))⁻¹;
    AT t = W * kronReduction G A D h (CT n t) hRT * W ∧ (AT t).IsSymm) ∧ (∃ hR₀ : IsUnit
      (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det, let W := Matrix.diagonal fun
      v : ↥Vh => (Real.sqrt (m₀ v.val))⁻¹;
    AT 0 = W * kronReduction G A D h X₀ hR₀ * W) ∧ ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) →
      ‖(Matrix.toEuclideanLin (AX ε - AT ε)).toContinuousLinearMap‖ ≤ R * (ε : ℝ) ^ (n + 1) ∧
      ‖(Matrix.toEuclideanLin (AX ε)).toContinuousLinearMap‖ ≤ Γ / mlo ∧ ∃ (hAX : (AX ε).IsSymm)
      (hRX : IsUnit ((CX ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det),
      let SX := kronReduction G A D h (CX ε) hRX;
      ∃ (hSX : SX.IsSymm) (hmX : ∀ v : ↥Vh, 0 < mX ε v.val) (hrX : (pencilPolynomial SX (fun v : ↥Vh
      => mX ε v.val)).roots.card = Fintype.card ↥Vh), ∀ k : Fin (Fintype.card ↥Vh),
      Perturbation.orderedEigenvalue (AX ε) (hAX) k = pencilEigenvalue SX (fun v : ↥Vh => mX ε
      v.val) hSX hmX hrX k := open scoped Matrix.Norms.L2Operator in by
  classical
  intro I Vh Vr g₀ X₀ m₀ C M CT MT CX mX MH hinterval
  let s : ↥Vh → I := fun v => v.val
  let r : ↥Vr → I := fun v => v.val
  let SR (X : Matrix I I ℝ) : Matrix ↥Vh ↥Vh ℝ :=
    X.submatrix s s - X.submatrix s r * (X.submatrix r r)⁻¹ * X.submatrix r s
  let WX (ε : Noise) := Matrix.diagonal fun v : ↥Vh => (Real.sqrt (mX ε v.val))⁻¹
  let WT (n : ℕ) (t : ℝ) :=
    Matrix.diagonal fun v : ↥Vh => (Real.sqrt (MT n t v.val v.val))⁻¹
  let AX (ε : Noise) := WX ε * SR (CX ε) * WX ε
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  let γc := pencilGamma G D (conductanceBound G κ)
  let Γc := pencilBigGamma G D (conductanceBound G κ)
  obtain ⟨_, hγc, _, _, _, _, _, _⟩ :=
    matrix_bounds G A D h hh hD hne N κ hκ hfree
  have hRX (ε : Noise) : IsUnit ((CX ε).submatrix r r).det := by
    obtain ⟨_, _, _, hR, _⟩ := reduced_pencil G A D h hh hD hne N κ hκ ε
    exact hR
  have hCTsym (n : ℕ) (t : ℝ) : (CT n t).IsSymm :=
    conductance_truncation_symm G A D h Q F p hp n t
  have hMTdiag (n : ℕ) (t : ℝ) :
      (MT n t).submatrix s s = Matrix.diagonal (fun v : ↥Vh => MT n t v.val v.val) := by
    have he := (truncations_eq G A D h Q F p hp n t).2.1
    change MT n t = _ at he
    rw [he, Matrix.submatrix_diagonal _ _ Subtype.val_injective]
    simp only [Matrix.diagonal_apply_eq]
    rfl
  have hΓ : 0 ≤ Γ := by
    obtain ⟨v⟩ := hslow.coe_sort
    let x : EuclideanSpace ℝ I := PiLp.single 2 v.val 1
    have hx : ‖x‖ = 1 := by simp only [x, PiLp.norm_single, norm_one]
    have hb := (hinterval 0 (εN 0) le_rfl).1 x
    rw [hx, one_pow, mul_one, mul_one] at hb
    exact hγ.le.trans (hb.1.trans hb.2)
  obtain ⟨εnet, _, hwindows⟩ := network_windows G A D h hh hD hne hdepth N κ hκ hslow Q F p hp
  have hCzero (n : ℕ) : CT n 0 = X₀ := by
    have hzero := (coefficient_matrices_eq G A D h Q F p hp).2.1
    have hz : CT n 0 = C 0 := by
      simp only [CT, Finset.sum_range_succ', pow_zero, one_smul, pow_succ,
        mul_zero, zero_smul, Finset.sum_const_zero, zero_add]
    exact hz.trans hzero
  have hMzero (n : ℕ) (v : ↥Vh) : MT n 0 v.val v.val = m₀ v.val := by
    have hz : MT n 0 = M 0 := by
      simp only [MT, Finset.sum_range_succ', pow_zero, one_smul, pow_succ,
        mul_zero, zero_smul, Finset.sum_const_zero, zero_add]
    rw [hz]
    simp only [M, Matrix.diagonal_apply_eq]
    exact (mass_expansion G A D h hh hD hne hdepth hslow Q).1.1 v.val
  refine ⟨AX, fun ε => ⟨hRX ε, rfl⟩, ?_⟩
  intro n
  obtain ⟨δ, hδ, _, hlocal⟩ := hwindows n
  obtain ⟨B, hB, hrem⟩ :=
    reduced_truncation G A D h hh hD hne hdepth Q F p hp N κ hκ hslow
      γ Γ mlo mhi hγ hmlo εN hinterval n
  let AT (t : ℝ) := WT n t * SR (CT n t) * WT n t
  let K := 2 * (mlo * Real.sqrt mlo)⁻¹ * Γ * (Real.sqrt mlo)⁻¹ +
    (Real.sqrt mlo)⁻¹ ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hpairs := truncations_eq G A D h Q F p hp n 0
  have hpolyC (i j : I) (t : ℝ) : ContDiffAt ℝ ω (fun u => CT n u i j) t := by
    obtain ⟨q, hq⟩ := hpairs.2.2.2.2.1 i j
    change ∀ u, CT n u i j = q.eval u at hq
    rw [funext hq]
    simpa only [Polynomial.coe_aeval_eq_eval] using (q.contDiff_aeval ω).contDiffAt (x := t)
  have hpolyM (v : ↥Vh) (t : ℝ) :
      ContDiffAt ℝ ω (fun u => MT n u v.val v.val) t := by
    obtain ⟨q, hq⟩ := hpairs.2.2.2.2.2 v.val v.val
    change ∀ u, MT n u v.val v.val = q.eval u at hq
    rw [funext hq]
    simpa only [Polynomial.coe_aeval_eq_eval] using (q.contDiff_aeval ω).contDiffAt (x := t)
  have hlocalR (t : ℝ) (ht : |t| < δ) : IsUnit ((CT n t).submatrix r r).det :=
    (schur_bounds G A D h γc Γc hγc (CT n t) (hlocal t ht.le).1).choose
  have hlocalSym (t : ℝ) (ht : |t| < δ) : (SR (CT n t)).IsSymm :=
    (schur_bounds G A D h γc Γc hγc (CT n t) (hlocal t ht.le).1).choose_spec.1.1
  have hlocalPos (t : ℝ) (ht : |t| < δ) (v : ↥Vh) :
      0 < MT n t v.val v.val := by
    have hp := (pencil_constants G A D h hh hD hne N κ hκ hslow).1
    exact hp.trans_le ((hlocal t ht.le).2 v).1
  have hT (t : ℝ) (ht : |t| < δ ∨ (0 < t ∧ t ≤ (εN n : ℝ))) :
      ∃ hRT : IsUnit ((CT n t).submatrix r r).det,
        AT t = WT n t * kronReduction G A D h (CT n t) hRT * WT n t ∧
          (AT t).IsSymm := by
    rcases ht with ht | ht
    · refine ⟨hlocalR t ht, rfl, ?_⟩
      simpa only [AT, WT, Matrix.diagonal_transpose] using
        (hlocalSym t ht).mul_mul_transpose (WT n t)
    · let ε : Noise := ⟨t, ht.1, ht.2.trans (εN n).property.2⟩
      have hb := mem_matrixBox_of_euclidean_bounds (CT n t) (hCTsym n t)
        (hinterval n ε ht.2).2.1
      obtain ⟨hRT, hS, _⟩ := schur_bounds G A D h γ Γ hγ (CT n t) hb
      have hsym : (SR (CT n t)).IsSymm := hS.1
      refine ⟨hRT, rfl, ?_⟩
      simpa only [AT, WT, Matrix.diagonal_transpose] using hsym.mul_mul_transpose (WT n t)
  refine ⟨δ, AT, K * B + 1, hδ, by positivity, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have habs : |t| < δ := abs_lt.mpr ht
    exact reduced_analytic_whitening s r (CT n)
      (fun u (v : ↥Vh) => MT n u v.val v.val) t
      (fun i j => hpolyC i j t) (fun v => hpolyM v t)
      (hlocalPos t habs) (hlocalR t habs)
  · exact hT
  · have ht : |(0 : ℝ)| < δ := by simpa only [abs_zero] using hδ
    have hR₀ : IsUnit (X₀.submatrix r r).det := hCzero n ▸ hlocalR 0 ht
    refine ⟨hR₀, ?_⟩
    change WT n 0 * SR (CT n 0) * WT n 0 = _
    have hW : WT n 0 = Matrix.diagonal (fun v : ↥Vh => (Real.sqrt (m₀ v.val))⁻¹) := by
      simp only [WT, hMzero]
    rw [hW, hCzero]
    rfl
  · intro ε hε
    obtain ⟨hx, ht, hm, hmt⟩ := hinterval n ε hε
    have hxb := mem_matrixBox_of_euclidean_bounds (CX ε)
      (Interfaces.groundedLaplacian_quadratic G D _).1 hx
    have htb := mem_matrixBox_of_euclidean_bounds (CT n ε) (hCTsym n ε) ht
    obtain ⟨hRT, hST, _⟩ := schur_bounds G A D h γ Γ hγ (CT n ε) htb
    obtain ⟨_, _, _, _, hSXraw, _⟩ := schur G A D h γ Γ hγ (CX ε) hxb
    have hSX : SR (CX ε) ∈ matrixBox γ Γ := hSXraw
    have hST' : SR (CT n ε) ∈ matrixBox γ Γ := hST
    have hSXnorm := reduced_box_norm hγ.le hΓ _ hSX
    have hSTnorm := reduced_box_norm hγ.le hΓ _ hST'
    have hmX : ∀ v : ↥Vh, 0 < mX ε v.val := fun v => hmlo.trans_le (hm v).1
    constructor
    · obtain ⟨hRX', hRT', he⟩ := hrem ε hε
      have he' : ‖SR (CX ε) - SR (CT n ε)‖ +
          ‖MH ε - Matrix.diagonal (fun v : ↥Vh => MT n ε v.val v.val)‖ ≤
            B * (ε : ℝ) ^ (n + 1) := by
        change ‖SR (CX ε) - SR (CT n ε)‖ +
          ‖MH ε - (MT n ε).submatrix s s‖ ≤ _ at he
        rwa [hMTdiag] at he
      have hb := reduced_whitening_variation (SR (CX ε)) (SR (CT n ε))
        (fun v : ↥Vh => mX ε v.val) (fun v : ↥Vh => MT n ε v.val v.val)
        hmlo hΓ (fun v => (hm v).1) (fun v => (hmt v).1) hSXnorm hSTnorm
      change ‖AX ε - AT ε‖ ≤ _
      calc
        _ ≤ K * (‖SR (CX ε) - SR (CT n ε)‖ +
            ‖MH ε - Matrix.diagonal (fun v : ↥Vh => MT n ε v.val v.val)‖) := hb
        _ ≤ K * (B * (ε : ℝ) ^ (n + 1)) := mul_le_mul_of_nonneg_left he' hK
        _ ≤ (K * B + 1) * (ε : ℝ) ^ (n + 1) := by
          nlinarith only [pow_nonneg ε.property.1.le (n + 1)]
    · constructor
      · exact reduced_whitening_bound _ _ hmlo hΓ (fun v => (hm v).1) hSXnorm
      · obtain ⟨_, _, _, _, _, _, _, hroots⟩ :=
          pencil_determinant_factorization (SR (CX ε)) (fun v : ↥Vh => mX ε v.val) hSX.1 hmX
        obtain ⟨hAX, hread⟩ := orderedEigenvalue_eq_pencilEigenvalue
          (SR (CX ε)) (fun v : ↥Vh => mX ε v.val) hSX.1 hmX hroots
        exact ⟨hAX, hRX ε, hSX.1, hmX, hroots, hread⟩

set_option linter.unusedVariables false in
open Filter Topology in
open scoped Matrix.Norms.Elementwise in
/-- Uniform truncation and the all-orders expansion of each simple reduced eigenvalue. -/
theorem reduced_eigenvalue_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) (γ Γ mlo mhi : ℝ) (hγ : 0 < γ)
    (hmlo : 0 < mlo) (εN : ℕ → Noise) :
    let I := FreeVertex G D
    let Vh := slowVertices G A D h
    let Vr := relayVertices G A D h
    let g₀ := fun e : ↥G.E => saddleLeading e.val
    let X₀ := groundedLaplacian G D g₀
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    let CT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • C n
    let MT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • M n
    let CX := fun ε : Noise => groundedLaplacian G D (fun e =>
      EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε e))
    let mX := fun (ε : Noise) (v : I) => EyringKramer.Multiwell.Network.normalizedClusterMass A h
      (G.vertex_cluster v.val.val v.val.property) ε
    let MH := fun ε : Noise => Matrix.diagonal fun v : ↥Vh => mX ε v.val
    ∀ (hinterval : ∀ (n : ℕ) (ε : Noise), (ε : ℝ) ≤ (εN n : ℝ) →
      (∀ x : EuclideanSpace ℝ I, γ * ‖x‖ ^ 2 ≤ ∑ v, x v * ((CX ε) *ᵥ (fun v => x v)) v ∧
        (∑ v, x v * ((CX ε) *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ I, γ * ‖x‖ ^ 2 ≤ ∑ v, x v * ((CT n ε) *ᵥ (fun v => x v)) v ∧
        (∑ v, x v * ((CT n ε) *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) ∧
      (∀ v : ↥Vh, mlo ≤ mX ε v.val ∧ mX ε v.val ≤ mhi) ∧
      (∀ v : ↥Vh, mlo ≤ MT n ε v.val v.val ∧ MT n ε v.val v.val ≤ mhi)),
      (∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ ε : Noise, (ε : ℝ) ≤ (εN n : ℝ) →
        ∃ (hRX : IsUnit ((CX ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det)
          (hRT : IsUnit ((CT n ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det),
          ‖(Matrix.toEuclideanLin (kronReduction G A D h (CX ε) hRX -
            kronReduction G A D h (CT n ε) hRT)).toContinuousLinearMap‖ +
          ‖(Matrix.toEuclideanLin (MH ε - (MT n ε).submatrix
            (fun v : ↥Vh => v.val) (fun v : ↥Vh => v.val))).toContinuousLinearMap‖ ≤
            R * (ε : ℝ) ^ (n + 1)) ∧
      ∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
      let S₀ := kronReduction G A D h X₀ hR
      ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
        (hroots : (pencilPolynomial S₀ (fun v : ↥Vh => m₀ v.val)).roots.card = Fintype.card ↥Vh),
      let ν₀ : Fin (Fintype.card ↥Vh) → ℝ :=
        fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
      ∃ (δ : Noise), ∃ (hRX : ∀ ε : Noise, (ε : ℝ) ≤ (δ : ℝ) →
        IsUnit ((CX ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det),
      let SX := fun (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) => kronReduction G A D h (CX ε) (hRX ε he)
      ∃ (hSX : ∀ ε he, (SX ε he).IsSymm)
        (hmX : ∀ (ε : Noise), (ε : ℝ) ≤ (δ : ℝ) → ∀ v : ↥Vh, 0 < mX ε v.val)
        (hrX : ∀ ε he,
          (pencilPolynomial (SX ε he) (fun v : ↥Vh => mX ε v.val)).roots.card = Fintype.card ↥Vh),
      let νX := fun (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) k =>
        pencilEigenvalue (SX ε he) (fun v : ↥Vh => mX ε v.val) (hSX ε he) (hmX ε he) (hrX ε he) k
      (∀ k : Fin (Fintype.card ↥Vh), ∃ R : ℝ, 0 < R ∧
        ∀ (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)), |νX ε he k - ν₀ k| ≤ R * (ε : ℝ)) ∧
      ∀ (k : Fin (Fintype.card ↥Vh)), (∀ j, ν₀ j = ν₀ k → j = k) → ∀ φ : ↥Vh → ℝ,
        (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 →
        S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
        ∃ z : (ℕ → ℝ) × (ℕ → I → ℝ),
          EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h X₀ hR φ) z.1 z.2 ∧
          (∀ z' : (ℕ → ℝ) × (ℕ → I → ℝ),
            EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h X₀ hR φ) z'.1 z'.2 → z' = z) ∧
          ∀ n : ℕ, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ η ≤ (δ : ℝ) ∧
            ∀ (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)), (ε : ℝ) ≤ η →
              |νX ε he k - ∑ j ∈ Finset.range (n + 1), z.1 j * (ε : ℝ) ^ j| ≤
                R * (ε : ℝ) ^ (n + 1) := by
  classical
  intro I Vh Vr g₀ X₀ m₀ C M CT MT CX mX MH hinterval
  refine ⟨reduced_truncation G A D h hh hD hne hdepth Q F p hp N κ hκ hslow
    γ Γ mlo mhi hγ hmlo εN hinterval, ?_⟩
  intro hR S₀ hsym hM hroots ν₀
  obtain ⟨AX, _, hcomparison⟩ := reduced_symmetric_comparison G A D h hh hD hne hdepth
    Q F p hp N κ hκ hslow γ Γ mlo mhi hγ hmlo εN hinterval
  choose r AT error hr _ hanalytic hpoly hzero hcmp using hcomparison
  let δ := εN 0
  choose hAX hRX hSX hmX hrX hread using
    (fun (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) => (hcmp 0 ε he).2.2)
  let SX (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) := kronReduction G A D h (CX ε) (hRX ε he)
  let νX (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) (k : Fin (Fintype.card ↥Vh)) :=
    pencilEigenvalue (SX ε he) (fun v : ↥Vh => mX ε v.val) (hSX ε he) (hmX ε he) (hrX ε he) k
  let W₀ := Matrix.diagonal (fun v : ↥Vh => (Real.sqrt (m₀ v.val))⁻¹)
  let A₀ := W₀ * S₀ * W₀
  obtain ⟨hA₀, hread₀⟩ : ∃ hA₀ : A₀.IsSymm, ∀ k, orderedEigenvalue A₀ hA₀ k = ν₀ k :=
    orderedEigenvalue_eq_pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots
  have hinit (n : ℕ) : AT n 0 = A₀ := (hzero n).choose_spec
  -- Apply the real-parameter perturbation theorem on the order-zero noise window.
  let noise (t : ℝ) (ht : t ∈ Ioc 0 (δ : ℝ)) : Noise :=
    ⟨t, ht.1, ht.2.trans δ.property.2⟩
  let AXreal (t : ℝ) := if ht : t ∈ Ioc 0 (δ : ℝ) then AX (noise t ht) else 0
  have hform (t : ℝ) (ht : t ∈ Ioc 0 (δ : ℝ)) : AXreal t = AX (noise t ht) :=
    dite_eq_left ht
  have hsymX (t : ℝ) (ht : t ∈ Ioc 0 (δ : ℝ)) : (AXreal t).IsSymm := by
    rw [hform t ht]
    exact hAX (noise t ht) ht.2
  let ρ (n : ℕ) := min (r n) (εN n : ℝ)
  have hρ (n : ℕ) : 0 < ρ n := lt_min (hr n) (εN n).property.1
  have hsymT (n : ℕ) (t : ℝ) (ht : |t| < ρ n) : (AT n t).IsSymm :=
    (hpoly n t (Or.inl (ht.trans_le (min_le_left _ _)))).choose_spec.2
  have han (n : ℕ) : AnalyticOnNhd ℝ (AT n) (Ioo (-(ρ n)) (ρ n)) :=
    (hanalytic n).mono fun _ ht => abs_lt.mp ((abs_lt.mpr ht).trans_le (min_le_left _ _))
  have happ (n : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 (δ : ℝ)) (hn : t < ρ n) :
      ‖(Matrix.toEuclideanLin (AXreal t - AT n t)).toContinuousLinearMap‖ ≤
        error n * t ^ (n + 1) := by
    rw [hform t ht]
    exact (hcmp n (noise t ht) (hn.le.trans (min_le_right _ _))).1
  have hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Ioc 0 (δ : ℝ) →
      ‖(Matrix.toEuclideanLin (AXreal t)).toContinuousLinearMap‖ ≤ B := by
    refine ⟨Γ / mlo, fun t ht => ?_⟩
    rw [hform t ht]
    exact (hcmp 0 (noise t ht) ht.2).2.1
  obtain ⟨⟨B, hB, hfirst⟩, hsimpleExpansion⟩ := simple_eigenvalue
    AXreal A₀ δ δ.property.1 hsymX hA₀ AT ρ error hρ hsymT han hinit happ hbounded
  have hreadX (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) (k : Fin (Fintype.card ↥Vh)) :
      orderedEigenvalue (AXreal ε) (hsymX ε ⟨ε.property.1, he⟩) k = νX ε he k := by
    calc
      _ = orderedEigenvalue (AX ε) (hAX ε he) k := by
        congr 1
        exact hform ε ⟨ε.property.1, he⟩
      _ = _ := hread ε he k
  have hfirstX (k : Fin (Fintype.card ↥Vh)) (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) :
      |νX ε he k - ν₀ k| ≤ B * (ε : ℝ) := by
    simpa only [hreadX ε he k, hread₀ k] using hfirst k ε ⟨ε.property.1, he⟩
  refine ⟨δ, hRX, hSX, hmX, hrX, fun k => ⟨B, hB, hfirstX k⟩, ?_⟩
  intro k hsimple φ hnorm heig
  obtain ⟨_, z, hz, huniq, _, hlift⟩ := eigenvalue_recursion G A D h hh hD hne hdepth
    Q F p hp hR hsym hM hroots k hsimple φ hnorm heig
  refine ⟨z, hz, huniq, ?_⟩
  have hsimple₀ (j : Fin (Fintype.card ↥Vh))
      (hj : orderedEigenvalue A₀ hA₀ j = orderedEigenvalue A₀ hA₀ k) : j = k :=
    hsimple j ((hread₀ j).symm.trans (hj.trans (hread₀ k)))
  obtain ⟨b, σ, ell, _, _, hbranch, hjet, _, hrem⟩ := hsimpleExpansion k hsimple₀
  intro n
  cases n with
  | zero =>
    refine ⟨B, δ, hB, δ.property.1, le_rfl, ?_⟩
    intro ε he _
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, hz.1, pow_one]
      using hfirstX k ε he
  | succ n =>
    obtain ⟨s, hs, ellR, _, _, _, _, _, hpencil, hrecjet⟩ := hlift (n + 1) (Nat.succ_pos n)
    obtain ⟨hσ, _, _, _, _, hordered⟩ := hbranch (n + 1)
    -- Both analytic branches read the same ordered roots near zero.
    have hagree : Filter.EventuallyEq (nhds (0 : ℝ)) (ell (n + 1)) ellR := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hσ) hσ,
        Ioo_mem_nhds (neg_lt_zero.mpr hs) hs] with t ht ht'
      obtain ⟨htρ, _, _, hell⟩ := hordered t (abs_lt.mpr ht)
      obtain ⟨_, _, hRT, hST, hmT, hrT, hellR⟩ := hpencil t (abs_lt.mpr ht')
      obtain ⟨_, hAT, _⟩ := hpoly (n + 1) t
        (Or.inl (htρ.trans_le (min_le_left _ _)))
      obtain ⟨hW, hreadT⟩ := orderedEigenvalue_eq_pencilEigenvalue
        (kronReduction G A D h (CT (n + 1) t) hRT)
        (fun v : ↥Vh => MT (n + 1) t v.val v.val) hST hmT hrT
      refine hell.trans (?_ : _ = ellR t)
      refine Eq.trans ?_ ((hreadT k).trans hellR.symm)
      congr 1
    have hcoeff (j : ℕ) (hj : j ≤ n + 1) : b j = z.1 j := by
      rw [← hjet (n + 1) j hj, hagree.iteratedDeriv_eq j]
      exact (hrecjet j hj).1
    obtain ⟨R, η, hRpos, hη, hηδ, hRε⟩ := hrem (n + 1)
    refine ⟨R, η, hRpos, hη, hηδ, fun ε he hε => ?_⟩
    have hsum : (∑ j ∈ Finset.range (n + 1 + 1), b j * (ε : ℝ) ^ j) =
        ∑ j ∈ Finset.range (n + 1 + 1), z.1 j * (ε : ℝ) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcoeff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    simpa only [hreadX ε he k, hsum] using hRε ε ⟨ε.property.1, he⟩ hε

end EyringKramer.Multiwell.Spectral.Perturbation
