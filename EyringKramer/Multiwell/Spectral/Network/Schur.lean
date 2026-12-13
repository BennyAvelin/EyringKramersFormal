/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Network.Blocks
public import EyringKramer.Multiwell.Spectral.Network.DataObjects
public import EyringKramer.Multiwell.Spectral.Network.NormalizedData
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Spectral.Foundations.Indexing
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronExtension
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Network.GroundedForm
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Kron extension and Schur factorization -/

@[expose] public noncomputable section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- Apply the negative inverse relay block to the relay rows coupling the prescribed slow
coordinates. For positive definite `X`, these relay coordinates minimize the energy. -/
def relayExtension (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (X : FreeMatrix G D)
    (φ : SlowVertex G A D h → ℝ) : RelayVertex G A D h → ℝ := by
  classical
  exact -((relayBlock G A D h X)⁻¹ *ᵥ
    (X.submatrix (fun v : RelayVertex G A D h => v.val)
      (fun v : SlowVertex G A D h => v.val) *ᵥ φ))

/-- Coordinate restriction as a linear map on functions, before Euclidean norm transport. -/
def slowCoordinateRestriction (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) :
    (FreeVertex G D → ℝ) →ₗ[ℝ] (SlowVertex G A D h → ℝ) where
  toFun c v := c v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
/-- The Kron extension recovers its prescribed value at each slow vertex. -/
theorem kronExtension_apply_slow (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (X : FreeMatrix G D)
    (hR : IsUnit (relayBlock G A D h X).det)
    (φ : SlowVertex G A D h → ℝ) (v : SlowVertex G A D h) :
    kronExtension G A D h X hR φ v.val = φ v := by
  simp only [kronExtension, dite_eq_left v.property]

/-- The Kron extension solves the relay rows and pulls the full form back to the slow block. -/
theorem schur_factorization (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (γ Γ : ℝ) (hγ : 0 < γ)
    (X : FreeMatrix G D) (hX : X ∈ matrixBox γ Γ) :
    ∃ hR : IsUnit (relayBlock G A D h X).det,
      let SX := (kronReduction G A D h X hR)
      let EX := (kronExtension G A D h X hR)
      (∀ φ, (∀ v : SlowVertex G A D h, (X *ᵥ EX φ) v.val = (SX *ᵥ φ) v) ∧
        (∀ v : RelayVertex G A D h, (X *ᵥ EX φ) v.val = 0)) ∧
      (∀ φ ψ, dotProduct (EX φ) (X *ᵥ EX ψ) = dotProduct φ (SX *ᵥ ψ)) := by
  classical
  -- The lower bound in the box gives positive definiteness on every principal block.
  have hpos : X.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hX.1)
    intro c hc
    have hsq : 0 < ∑ i, c i ^ 2 := by
      simpa only [star_trivial, dotProduct, pow_two] using dotProduct_star_self_pos_iff.mpr hc
    rw [star_trivial]
    exact (mul_pos hγ hsq).trans_le (hX.2 c).1
  let rr := relayBlock G A D h X
  have hrr : rr.PosDef := hpos.submatrix Subtype.val_injective
  have hR : IsUnit rr.det := (isUnit_iff_isUnit_det rr).mp hrr.isUnit
  refine ⟨hR, ?_⟩
  dsimp only
  let SX := kronReduction G A D h X hR
  let EX := kronExtension G A D h X hR
  let hh := slowBlock G A D h X
  let hr := X.submatrix (fun v : SlowVertex G A D h => v.val)
    (fun v : RelayVertex G A D h => v.val)
  let rh := X.submatrix (fun v : RelayVertex G A D h => v.val)
    (fun v : SlowVertex G A D h => v.val)
  -- Use the same partition for the matrix, the extension, and the dot product.
  let e := (freeSplit G A D h).symm
  have hblocks : fromBlocks hh hr rh rr = X.submatrix e e :=
    fromBlocks_toBlocks (X.submatrix e e)
  have hEX (φ : SlowVertex G A D h → ℝ) :
      EX φ ∘ e = Sum.elim φ (relayExtension G A D h X φ) := by
    funext v
    rcases v with v | v
    · change kronExtension G A D h X hR φ v.val = φ v
      exact kronExtension_apply_slow G A D h X hR φ v
    · change kronExtension G A D h X hR φ v.val = relayExtension G A D h X φ v
      have hv := (mem_relayVertices_iff G A D h v.val).mp v.property
      simp only [kronExtension, dite_eq_right hv]
      rfl
  have hmul (φ : SlowVertex G A D h → ℝ) :
      (X *ᵥ EX φ) ∘ e = Sum.elim (SX *ᵥ φ) 0 := by
    have htransport : X.submatrix e e *ᵥ (EX φ ∘ e) = (X *ᵥ EX φ) ∘ e := by
      rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
    rw [← htransport, ← hblocks, hEX, fromBlocks_mulVec]
    change Sum.elim (hh *ᵥ φ + hr *ᵥ relayExtension G A D h X φ)
      (rh *ᵥ φ + rr *ᵥ relayExtension G A D h X φ) = Sum.elim (SX *ᵥ φ) 0
    have hslow : hh *ᵥ φ + hr *ᵥ relayExtension G A D h X φ = SX *ᵥ φ := by
      change hh *ᵥ φ + hr *ᵥ (-(rr⁻¹ *ᵥ rh *ᵥ φ)) = (hh - hr * rr⁻¹ * rh) *ᵥ φ
      rw [mulVec_neg, ← sub_eq_add_neg, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
    have hrelay : rh *ᵥ φ + rr *ᵥ relayExtension G A D h X φ = 0 := by
      change rh *ᵥ φ + rr *ᵥ (-(rr⁻¹ *ᵥ rh *ᵥ φ)) = 0
      rw [mulVec_neg, mulVec_mulVec (rh *ᵥ φ), mul_nonsing_inv rr hR, one_mulVec, add_neg_cancel]
    rw [hslow, hrelay]
  refine ⟨fun φ => ⟨fun v => congrFun (hmul φ) (Sum.inl v),
    fun v => congrFun (hmul φ) (Sum.inr v)⟩, ?_⟩
  intro φ ψ
  change dotProduct (EX φ) (X *ᵥ EX ψ) = dotProduct φ (SX *ᵥ ψ)
  rw [← comp_equiv_dotProduct_comp_equiv (EX φ) (X *ᵥ EX ψ) e, hEX, hmul,
    sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]

/-- The full energy splits into the reduced slow energy and the relay error energy. -/
theorem schur_minimization (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (γ Γ : ℝ) (hγ : 0 < γ)
    (X : FreeMatrix G D) (hX : X ∈ matrixBox γ Γ) :
    ∃ hR : IsUnit (relayBlock G A D h X).det,
      let SX := (kronReduction G A D h X hR)
      let _EX := (kronExtension G A D h X hR)
      (∀ c : FreeVertex G D → ℝ, dotProduct c (X *ᵥ c) =
        dotProduct (fun v : SlowVertex G A D h => c v.val)
          (SX *ᵥ (fun v : SlowVertex G A D h => c v.val)) +
        dotProduct ((fun v : RelayVertex G A D h => c v.val) -
          relayExtension G A D h X (fun v : SlowVertex G A D h => c v.val))
          (relayBlock G A D h X *ᵥ ((fun v : RelayVertex G A D h => c v.val) -
            relayExtension G A D h X (fun v : SlowVertex G A D h => c v.val)))) := by
  classical
  obtain ⟨hR, hrows, hform⟩ := schur_factorization G A D h γ Γ hγ X hX
  refine ⟨hR, ?_⟩
  dsimp only
  intro c
  let φ : SlowVertex G A D h → ℝ := fun v => c v.val
  let u := kronExtension G A D h X hR φ
  let a := c - u
  let r : RelayVertex G A D h → ℝ := (fun v => c v.val) - relayExtension G A D h X φ
  let ι : RelayVertex G A D h → FreeVertex G D := Subtype.val
  have hι : Function.Injective ι := Subtype.val_injective
  -- The difference between c and its Kron extension is supported on the relays.
  have ha : a = ι.extend r 0 := by
    funext v
    by_cases hv : v ∈ slowVertices G A D h
    · have hnot : ¬∃ w, ι w = v := by
        rintro ⟨w, rfl⟩
        exact (mem_relayVertices_iff G A D h w.val).mp w.property hv
      rw [Function.extend_apply' _ _ _ hnot]
      change c v - kronExtension G A D h X hR φ v = 0
      rw [kronExtension_apply_slow G A D h X hR φ ⟨v, hv⟩]
      exact sub_self _
    · let w : RelayVertex G A D h := ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩
      change a (ι w) = (ι.extend r 0) (ι w)
      rw [hι.extend_apply]
      change c v - kronExtension G A D h X hR φ v = r w
      simp only [kronExtension, dite_eq_right hv]
      rfl
  have hdot (f : FreeVertex G D → ℝ) :
      dotProduct a f = dotProduct r (f ∘ ι) := by
    rw [ha, extend_zero_dotProduct hι]
  have horth : dotProduct a (X *ᵥ u) = 0 := by
    rw [hdot, show (X *ᵥ u) ∘ ι = 0 from funext (hrows φ).2, dotProduct_zero]
  have horth' : dotProduct u (X *ᵥ a) = 0 :=
    (hX.1.dotProduct_mulVec_comm (x := u) (y := a)).trans horth
  have hrelay : (X *ᵥ a) ∘ ι = relayBlock G A D h X *ᵥ r := by
    change X.submatrix ι id *ᵥ a = (X.submatrix ι id).submatrix id ι *ᵥ r
    rw [ha, mulVec_extend_zero hι]
  have hc : u + a = c := by rw [add_comm, sub_add_cancel]
  change dotProduct c (X *ᵥ c) = dotProduct φ (kronReduction G A D h X hR *ᵥ φ) +
    dotProduct r (relayBlock G A D h X *ᵥ r)
  calc
    dotProduct c (X *ᵥ c) = dotProduct (u + a) (X *ᵥ (u + a)) := by rw [hc]
    _ = dotProduct u (X *ᵥ u) + dotProduct a (X *ᵥ a) := by
      simp only [mulVec_add, add_dotProduct, dotProduct_add, horth, horth', add_zero, zero_add]
    _ = _ := by rw [← hform φ φ, hdot, hrelay]

/-- Positive definiteness of the full matrix passes to its Kron reduction. -/
private theorem reduced_kron_posDef (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (X : FreeMatrix G D) (hX : X.PosDef)
    (hR : IsUnit (relayBlock G A D h X).det) : (kronReduction G A D h X hR).PosDef := by
  classical
  let hh := slowBlock G A D h X
  let hr := X.submatrix (fun v : SlowVertex G A D h => v.val)
    (fun v : RelayVertex G A D h => v.val)
  let rh := X.submatrix (fun v : RelayVertex G A D h => v.val)
    (fun v : SlowVertex G A D h => v.val)
  let rr := relayBlock G A D h X
  let e := (freeSplit G A D h).symm
  have hcross : hrᴴ = rh := by
    ext i j
    exact congrFun (congrFun hX.isHermitian i.val) j.val
  have hblocks : fromBlocks hh hr rh rr = X.submatrix e e :=
    fromBlocks_toBlocks (X.submatrix e e)
  have hfull : (fromBlocks hh hr hrᴴ rr).PosDef := by
    rw [hcross, hblocks]
    exact hX.submatrix e.injective
  have hrr : rr.PosDef := hX.submatrix Subtype.val_injective
  let : Invertible rr := invertibleOfIsUnitDet rr hR
  have hsemi := (PosDef.fromBlocks₂₂ hh hr hrr).mp hfull.posSemidef
  have hunit := isUnit_fromBlocks_iff_of_invertible₂₂.mp hfull.isUnit
  rw [invOf_eq_nonsing_inv] at hunit
  rw [hcross] at hsemi hunit
  exact hsemi.posDef_iff_isUnit.mpr hunit

private theorem schur_sum_sq_extend_zero {I J : Type*} [Fintype I] [Fintype J]
    {ι : J → I} (hι : Function.Injective ι) (c : J → ℝ) :
    ∑ i, (ι.extend c 0 i) ^ 2 = ∑ j, c j ^ 2 := by
  simpa only [dotProduct, pow_two, Function.comp_apply, hι.extend_apply] using
    (extend_zero_dotProduct hι c (ι.extend c 0))

private theorem schur_submatrix_mem_matrixBox {I J : Type*} [Fintype I] [Fintype J]
    {γ Γ : ℝ} {M : Matrix I I ℝ} (hM : M ∈ matrixBox γ Γ)
    {ι : J → I} (hι : Function.Injective ι) : M.submatrix ι ι ∈ matrixBox γ Γ := by
  refine ⟨hM.1.submatrix ι, fun c => ?_⟩
  have h := hM.2 (ι.extend c 0)
  rw [schur_sum_sq_extend_zero hι, extend_zero_dotProduct hι, mulVec_extend_zero hι] at h
  exact h

open scoped InnerProductSpace in
private theorem schur_matrixL2Norm_inv_le {I : Type*} [Fintype I] [DecidableEq I]
    {γ : ℝ} (hγ : 0 < γ) {M : Matrix I I ℝ} (hM : IsUnit M.det)
    (hlower : ∀ c : I → ℝ, γ * ∑ i, c i ^ 2 ≤ dotProduct c (M *ᵥ c)) :
    matrixL2Norm M⁻¹ ≤ 1 / γ := by
  unfold matrixL2Norm
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one hγ.le)
  intro x
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (M⁻¹ *ᵥ WithLp.ofLp x)
  change ‖y‖ ≤ 1 / γ * ‖x‖
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    positivity
  have hsolve : M *ᵥ WithLp.ofLp y = WithLp.ofLp x := by
    change M *ᵥ (M⁻¹ *ᵥ WithLp.ofLp x) = _
    rw [mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec]
  have h := hlower (WithLp.ofLp y)
  rw [hsolve, ← EuclideanSpace.real_norm_sq_eq y] at h
  have hcs : dotProduct (WithLp.ofLp y) (WithLp.ofLp x) ≤ ‖x‖ * ‖y‖ := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      real_inner_le_norm x y
  rw [div_mul_eq_mul_div, one_mul]
  apply (le_div_iff₀ hγ).mpr
  rw [mul_comm ‖y‖ γ]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  rw [mul_assoc, ← pow_two]
  exact h.trans hcs

/-- Kron reduction preserves the matrix bounds and gives the slow principal block of the inverse. -/
theorem schur_bounds (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (γ Γ : ℝ) (hγ : 0 < γ)
    (X : FreeMatrix G D) (hX : X ∈ matrixBox γ Γ) :
    ∃ hR : IsUnit (relayBlock G A D h X).det,
      let SX := (kronReduction G A D h X hR)
      let _EX := (kronExtension G A D h X hR)
      SX ∈ matrixBox γ Γ ∧ matrixL2Norm X⁻¹ ≤ 1 / γ ∧
        matrixL2Norm (relayBlock G A D h X)⁻¹ ≤ 1 / γ ∧
        slowBlock G A D h X⁻¹ = SX⁻¹ := by
  classical
  obtain ⟨hR, hrows, hform⟩ := schur_factorization G A D h γ Γ hγ X hX
  obtain ⟨_, hmin⟩ := schur_minimization G A D h γ Γ hγ X hX
  refine ⟨hR, ?_⟩
  dsimp only
  let SX := kronReduction G A D h X hR
  let EX := kronExtension G A D h X hR
  let ι : SlowVertex G A D h → FreeVertex G D := Subtype.val
  have hι : Function.Injective ι := Subtype.val_injective
  have hEX_slow (φ : SlowVertex G A D h → ℝ) (v : SlowVertex G A D h) :
      EX φ (ι v) = φ v := kronExtension_apply_slow G A D h X hR φ v
  have hXpos : X.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hX.1)
    intro c hc
    have hsq : 0 < ∑ i, c i ^ 2 := by
      simpa only [star_trivial, dotProduct, pow_two] using dotProduct_star_self_pos_iff.mpr hc
    rw [star_trivial]
    exact (mul_pos hγ hsq).trans_le (hX.2 c).1
  have hXunit : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hXpos.isUnit
  have hSpos : SX.PosDef := reduced_kron_posDef G A D h X hXpos hR
  have hSunit : IsUnit SX.det := (isUnit_iff_isUnit_det SX).mp hSpos.isUnit
  have hRbox : relayBlock G A D h X ∈ matrixBox γ Γ :=
    schur_submatrix_mem_matrixBox hX Subtype.val_injective
  refine ⟨?_, schur_matrixL2Norm_inv_le hγ hXunit (fun c => (hX.2 c).1),
    schur_matrixL2Norm_inv_le hγ hR (fun r => (hRbox.2 r).1), ?_⟩
  · refine ⟨isHermitian_iff_isSymm.mp hSpos.isHermitian, fun φ => ⟨?_, ?_⟩⟩
    · have hsq : ∑ v, φ v ^ 2 ≤ ∑ v, EX φ v ^ 2 :=
        Finset.sum_le_sum_of_injOn ι hι.injOn (Finset.subset_univ _)
          (fun v _ => by rw [hEX_slow φ v]) (fun v _ _ => sq_nonneg _)
      rw [← hform φ φ]
      exact (mul_le_mul_of_nonneg_left hsq hγ.le).trans (hX.2 (EX φ)).1
    · let c := ι.extend φ 0
      let r := (fun v : RelayVertex G A D h => c v.val) - relayExtension G A D h X φ
      have hsplit : dotProduct c (X *ᵥ c) =
          dotProduct φ (SX *ᵥ φ) + dotProduct r (relayBlock G A D h X *ᵥ r) := by
        have hrestrict : (fun v : SlowVertex G A D h => c v.val) = φ :=
          funext (hι.extend_apply φ 0)
        simpa only [hrestrict] using hmin c
      have hrelay : 0 ≤ dotProduct r (relayBlock G A D h X *ᵥ r) :=
        (mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hRbox.2 r).1
      calc
        dotProduct φ (SX *ᵥ φ) ≤ dotProduct c (X *ᵥ c) :=
          hsplit ▸ le_add_of_nonneg_right hrelay
        _ ≤ Γ * ∑ v, φ v ^ 2 := by
          simpa only [c, schur_sum_sq_extend_zero hι] using (hX.2 c).2
  · apply Matrix.mulVec_injective
    funext φ
    have hsolve : X *ᵥ EX (SX⁻¹ *ᵥ φ) = ι.extend φ 0 := by
      funext v
      by_cases hv : v ∈ slowVertices G A D h
      · let s : SlowVertex G A D h := ⟨v, hv⟩
        change (X *ᵥ EX (SX⁻¹ *ᵥ φ)) s.val = ι.extend φ 0 (ι s)
        rw [(hrows _).1 s, mulVec_mulVec, mul_nonsing_inv SX hSunit, one_mulVec,
          hι.extend_apply]
      · let r : RelayVertex G A D h := ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩
        have hnot : ¬∃ s, ι s = v := by
          rintro ⟨s, rfl⟩
          exact hv s.property
        rw [show (X *ᵥ EX (SX⁻¹ *ᵥ φ)) v = 0 from (hrows _).2 r,
          Function.extend_apply' _ _ _ hnot]
        rfl
    have hinv := congrArg (fun w => X⁻¹ *ᵥ w) hsolve
    rw [mulVec_mulVec, nonsing_inv_mul X hXunit, one_mulVec] at hinv
    funext v
    have hv : EX (SX⁻¹ *ᵥ φ) (ι v) = (X⁻¹ *ᵥ ι.extend φ 0) (ι v) :=
      congrFun hinv (ι v)
    rw [hEX_slow, mulVec_extend_zero hι] at hv
    exact hv.symm

/-- Schur factorization, energy decomposition, and bounds for matrices in the box. -/
theorem schur {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (γ Γ : ℝ) (hγ : 0 < γ) (X : FreeMatrix G D) (hX : X ∈ matrixBox γ Γ) :
    ∃ hR : IsUnit (relayBlock G A D h X).det,
      let SX := (kronReduction G A D h X hR)
      let EX := (kronExtension G A D h X hR)
      (∀ φ, (∀ v : SlowVertex G A D h, (X *ᵥ EX φ) v.val = (SX *ᵥ φ) v) ∧
        (∀ v : RelayVertex G A D h, (X *ᵥ EX φ) v.val = 0)) ∧
      (∀ φ ψ, dotProduct (EX φ) (X *ᵥ EX ψ) = dotProduct φ (SX *ᵥ ψ)) ∧
      (∀ c : FreeVertex G D → ℝ, dotProduct c (X *ᵥ c) =
        dotProduct (fun v : SlowVertex G A D h => c v.val)
          (SX *ᵥ (fun v : SlowVertex G A D h => c v.val)) +
        dotProduct ((fun v : RelayVertex G A D h => c v.val) -
          relayExtension G A D h X (fun v : SlowVertex G A D h => c v.val))
          (relayBlock G A D h X *ᵥ ((fun v : RelayVertex G A D h => c v.val) -
            relayExtension G A D h X (fun v : SlowVertex G A D h => c v.val)))) ∧
      SX ∈ matrixBox γ Γ ∧ matrixL2Norm X⁻¹ ≤ 1 / γ ∧
      matrixL2Norm (relayBlock G A D h X)⁻¹ ≤ 1 / γ ∧
      slowBlock G A D h X⁻¹ = SX⁻¹ := by
  obtain ⟨hR, hrows, hform⟩ := schur_factorization G A D h γ Γ hγ X hX
  obtain ⟨_, hmin⟩ := schur_minimization G A D h γ Γ hγ X hX
  obtain ⟨_, hbounds⟩ := schur_bounds G A D h γ Γ hγ X hX
  exact ⟨hR, hrows, hform, hmin, hbounds⟩

/-- Reindexing the matrix and diagonal mass preserves the pencil polynomial. -/
private theorem reduced_pencilPolynomial_submatrix {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I I ℝ) (m : I → ℝ) (e : J ≃ I) :
    pencilPolynomial (X.submatrix e e) (fun v => m (e v)) = pencilPolynomial X m := by
  classical
  unfold pencilPolynomial
  have hdiag : (diagonal (fun i => Polynomial.C (m i))).submatrix e e =
      diagonal (fun v => Polynomial.C (m (e v))) := submatrix_diagonal_equiv _ e
  rw [← submatrix_map, ← hdiag]
  exact det_submatrix_equiv_self e
    (X.map Polynomial.C - (Polynomial.X : Polynomial ℝ) •
      diagonal (fun i => Polynomial.C (m i)) : Matrix I I (Polynomial ℝ))

/-- Equal pencil polynomials give equal eigenvalues at matching numerical indices. -/
private theorem reduced_pencilEigenvalue_eq {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I I ℝ) (Y : Matrix J J ℝ) (m : I → ℝ) (n : J → ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hrX : (pencilPolynomial X m).roots.card = Fintype.card I)
    (hrY : (pencilPolynomial Y n).roots.card = Fintype.card J)
    (hp : pencilPolynomial X m = pencilPolynomial Y n)
    (k : Fin (Fintype.card I)) (l : Fin (Fintype.card J)) (hkl : k.val = l.val) :
    pencilEigenvalue X m hX hm hrX k = pencilEigenvalue Y n hY hn hrY l := by
  simp only [pencilEigenvalue, hp, List.get_eq_getElem]
  congr 1

set_option linter.unusedVariables false in
/-- The normalized reduced pencil, including the empty-relay identification. -/
theorem reduced_pencil {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) (ε : Noise) :
    let Cε := (groundedLaplacian G D (fun e => Network.normalizedConductance L ε (κ ε e)))
    let mε := ((fun v : FreeVertex G D =>
      Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε))
    ∃ (hm : ∀ v, 0 < mε v) (hx : Cε.IsSymm)
      (hrx : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
      (hR : IsUnit (relayBlock G A D h Cε).det),
      let SX := (kronReduction G A D h Cε hR)
      ∃ (hs : SX.IsSymm)
        (hr : (pencilPolynomial SX (fun v : SlowVertex G A D h => mε v.val)).roots.card =
          Fintype.card (SlowVertex G A D h)),
        SX.PosDef ∧ (¬ (relayVertices G A D h).Nonempty →
          SX = slowBlock G A D h Cε ∧
          ∀ (ks : Fin (Fintype.card (SlowVertex G A D h)))
            (kx : Fin (Fintype.card (FreeVertex G D))),
            ks.val = kx.val →
              pencilEigenvalue SX (fun v : SlowVertex G A D h => mε v.val)
                hs (fun v => hm v.val) hr ks = pencilEigenvalue Cε mε hx hm hrx kx) := by
  classical
  dsimp only
  let Cε := groundedLaplacian G D (fun e => Network.normalizedConductance L ε (κ ε e))
  let mε := fun v : FreeVertex G D =>
    Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε
  obtain ⟨hg, hmdata, _, hscale, hmscale, _⟩ := normalized_data_eq G A D h (κ ε) ε
  have hm : ∀ v, 0 < mε v := by
    intro v
    rw [show mε v = clusterMass A (G.vertex_cluster v.val.val v.val.property) ε /
      LocalSaddle.energyScale d h ε from hmdata v]
    exact div_pos (Interfaces.clusterMass_pos A _ _ ε) hmscale
  have hC : Cε.PosDef := (Network.grounded_laplacian_posDef G D hD hne _ (fun e => by
    rw [hg e]
    exact div_pos (LocalSaddle.saddle_conductance_pos (N.box e.val) ε (κ ε e)
      (hκ ε e)) hscale)).2.1
  have hx : Cε.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian
  obtain ⟨hrx, _⟩ := courant_fischer_minmax Cε mε hx hm
  have hR : IsUnit (relayBlock G A D h Cε).det :=
    (isUnit_iff_isUnit_det _).mp (hC.submatrix Subtype.val_injective).isUnit
  refine ⟨hm, hx, hrx, hR, ?_⟩
  let SX := kronReduction G A D h Cε hR
  have hS : SX.PosDef := reduced_kron_posDef G A D h Cε hC hR
  have hs : SX.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨hr, _⟩ := courant_fischer_minmax SX
    (fun v : SlowVertex G A D h => mε v.val) hs (fun v => hm v.val)
  refine ⟨hs, hr, hS, ?_⟩
  intro hempty
  have hn : IsEmpty (RelayVertex G A D h) := ⟨fun v => hempty ⟨v.val, v.property⟩⟩
  let := hn
  have hSX : SX = slowBlock G A D h Cε := by
    ext i j
    simp only [SX, kronReduction, slowBlock, Matrix.sub_apply, Matrix.mul_apply,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  refine ⟨hSX, ?_⟩
  have hall (v : FreeVertex G D) : v ∈ slowVertices G A D h := by
    by_contra hv
    exact hempty ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩
  let e : SlowVertex G A D h ≃ FreeVertex G D :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, hall v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpoly : pencilPolynomial SX (fun v : SlowVertex G A D h => mε v.val) =
      pencilPolynomial Cε mε := by
    rw [hSX]
    exact reduced_pencilPolynomial_submatrix Cε mε e
  intro ks kx hk
  exact reduced_pencilEigenvalue_eq SX Cε _ mε hs hx _ hm hr hrx hpoly ks kx hk

end EyringKramer.Multiwell.Spectral

end
