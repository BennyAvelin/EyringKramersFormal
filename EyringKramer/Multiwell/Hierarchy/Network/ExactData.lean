/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Multiwell.Hierarchy.Foundations.Coordinates
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Mass.BallMass
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Hierarchy.Perturbation.ReducedPencilKernel
import EyringKramer.Multiwell.Spectral.Local.Objects

/-! # Exact saddle conductances and normalized merger weights -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- All exact child masses are positive, with a positive bottom-attaining ball in each
active child, and remain positive after normalization at the group bottom. -/
theorem positive_exact_group_masses {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (P : Merger U) :
    (∀ (v : Child P) (ε : Spectral.Noise), 0 < childMass A P v ε) ∧
      ∀ (D : Pins U) (b : Bottom D P) (v : ActiveChild D P b) (ε : Spectral.Noise),
        (∃ m ∈ childMinima P v.val, U.U m.val = b.val ∧ 0 < minimumBallMass A m ε) ∧
          0 < normalizedChildMass A P b v.val ε := by
  have hBall (m : Minimum U) (ε : Spectral.Noise) : 0 < minimumBallMass A m ε := by
    obtain ⟨_, _, _, _, _, _, hpos, hfinite, hmass, _⟩ :=
      minimum_ball_weighted_mass A m ε
    rw [hmass]
    exact ENNReal.toReal_pos hpos.ne' hfinite.ne
  have hChild (v : Child P) (ε : Spectral.Noise) : 0 < childMass A P v ε := by
    obtain ⟨m, hm, _, _⟩ := exists_childBottom_minimum P v
    rw [childMass_eq_sum]
    exact Finset.sum_pos (fun n _ => hBall n ε) ⟨m, hm⟩
  refine ⟨hChild, ?_⟩
  intro D b v ε
  obtain ⟨m, hm, hbottom, _⟩ := exists_childBottom_minimum P v.val
  have hv : childBottom P v.val = b.val :=
    ((Finset.mem_filter.mp v.property).2).1
  refine ⟨⟨m, hm, hbottom.trans hv, hBall m ε⟩, ?_⟩
  rw [normalizedChildMass_eq_div]
  exact div_pos (hChild v.val ε) (Spectral.energy_scale_pos d b.val ε)

open Classical in
/-- The original saddle boxes give positive exact conductances and positive merger weights. -/
theorem exists_positive_exact_conductances {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A) :
    ∃ (κ : Spectral.Noise → SeparatingSaddle U → ℝ),
      (∀ (ε : Spectral.Noise) (z : SeparatingSaddle U),
        0 < κ ε z ∧ ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z) ∧
          ∀ q' k, IsLocalSaddleConductance (B.boxes z) ε q' k →
            k = κ ε z ∧ q' =ᵐ[MeasureTheory.volume.restrict (B.boxes z).domain] q) ∧
      ∀ (P : Merger U) (z : MergerEdge P) (ε : Spectral.Noise),
        0 < thermalScale d P.val.1 ε ∧ 0 < normalizedEdgeWeight d P.val.1 ε (κ ε z.val) := by
  have hBox (ε : Spectral.Noise) (z : SeparatingSaddle U) :
      ∃ k, 0 < k ∧ ∃ q, IsLocalSaddleConductance (B.boxes z) ε q k ∧
        ∀ q' k', IsLocalSaddleConductance (B.boxes z) ε q' k' →
          k' = k ∧ q' =ᵐ[MeasureTheory.volume.restrict (B.boxes z).domain] q := by
    obtain ⟨_, q, k, hq, hk, _, _, hUnique⟩ :=
      localSaddleConductance_existsUnique (B.boxes z) ε
    exact ⟨k, hk, q, hq, hUnique⟩
  choose κ hκ using hBox
  refine ⟨κ, hκ, ?_⟩
  intro P z ε
  have hScale : 0 < thermalScale d P.val.1 ε := Spectral.energy_scale_pos d P.val.1 ε
  refine ⟨hScale, ?_⟩
  rw [normalizedEdgeWeight_eq_div]
  exact div_pos (hκ ε z.val).1 hScale

open Classical in
/-- The exact relay block is positive definite and invertible, with determinant one if empty. -/
theorem exact_relay_certificate {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) :
    ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      let R := (normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val
      R.PosDef ∧ IsUnit R.det ∧ (IsEmpty (RelayChild D P b) → R.det = 1) := by
  intro ε D P b R
  have hpos : R.PosDef := by
    apply relay_block_posDef D P b
    intro z
    rw [normalizedEdgeWeight_eq_div]
    exact div_pos (hκ ε z.val).2 (Spectral.energy_scale_pos d P.val.1 ε)
  refine ⟨hpos, (Matrix.isUnit_iff_isUnit_det R).mp hpos.isUnit, ?_⟩
  intro hEmpty
  let _ := hEmpty
  exact Matrix.det_isEmpty

open Matrix

open Classical in
/-- The exact reduced pencil has one root per active child, counted with multiplicity.
It has a simple zero exactly without grounds, and positive eigenspaces lie in the group space. -/
theorem exact_reduced_root_count {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P) :
    let m := (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)
    let M := Matrix.diagonal m
    let S := reducedStiffness D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b)
    let roots := exactReducedRoots A D ε (κ ε) P b (hR ε D)
    let X := groupSpace D P b m
    M.PosDef ∧ S.PosSemidef ∧ roots.card = Fintype.card (ActiveChild D P b) ∧
      (∀ ν ∈ roots, 0 ≤ ν) ∧ roots.count 0 = (if groundChildren D P b = ∅ then 1 else 0) ∧
      ∀ ν : ℝ, 0 < ν →
        roots.count ν = Module.finrank ℝ ↥(X ⊓ LinearMap.ker (S.mulVecLin - ν • M.mulVecLin)) := by
  intro m M S roots X
  let I := ActiveChild D P b
  let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ ε z.val)
  have hw (z : MergerEdge P) : 0 < w z := by
    dsimp only [w]
    rw [normalizedEdgeWeight_eq_div]
    exact div_pos (hκ ε z.val).2 (Spectral.energy_scale_pos d P.val.1 ε)
  have hReduced : S.PosSemidef ∧ (∀ x, S *ᵥ x = 0 ↔
      if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0) :=
    reduced_stiffness_kernel D P b w hw (hR ε D P b)
  obtain ⟨hS, hkernel⟩ := hReduced
  have hm (i : I) : 0 < m i := ((positive_exact_group_masses A P).2 D b i ε).2
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let W := diagonal fun i : I => (Real.sqrt (m i))⁻¹
  let H := W * S * W
  obtain ⟨_, hcard, _, hH, hroots, _⟩ := symmetric_pencil_roots S m hsymm hm
  have hroots' : H.charpoly.roots = roots := hroots
  have hWstar : Wᴴ = W :=
    (isHermitian_diagonal fun i : I => (Real.sqrt (m i))⁻¹).eq
  have hHpos : H.PosSemidef := by
    simpa only [H, hWstar] using hS.conjTranspose_mul_mul_same W
  have hWunit : IsUnit W.det := by
    dsimp only [W]
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      inv_ne_zero (Real.sqrt_pos.2 (hm i)).ne'
  have hWMW : W * M * W = 1 := by
    dsimp only [W, M]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have hs := Real.sqrt_pos.2 (hm i)
    change (Real.sqrt (m i))⁻¹ * m i * (Real.sqrt (m i))⁻¹ = 1
    calc
      _ = (Real.sqrt (m i))⁻¹ * (Real.sqrt (m i)) ^ 2 * (Real.sqrt (m i))⁻¹ :=
        congrArg (fun a => (Real.sqrt (m i))⁻¹ * a * (Real.sqrt (m i))⁻¹)
          (Real.sq_sqrt (hm i).le).symm
      _ = 1 := by field_simp
  let K (ν : ℝ) := LinearMap.ker (S.mulVecLin - ν • M.mulVecLin)
  have hcount (ν : ℝ) : roots.count ν = Module.finrank ℝ ↥(K ν) := by
    -- In the whitened coordinates, the roots at ν become zero eigenvalues of T.
    let T := H - scalar I ν
    have hT : T.IsHermitian := by
      apply isHermitian_iff_isSymm.mpr
      exact hH.sub (isSymm_diagonal _)
    have hshift : T.charpoly.roots.count 0 = roots.count ν := by
      change (H - scalar I ν).charpoly.roots.count 0 = roots.count ν
      rw [charpoly_sub_scalar, ← hroots', Polynomial.count_roots, Polynomial.count_roots]
      simpa only [Polynomial.C_1, one_mul, zero_add] using
        (Polynomial.rootMultiplicity_comp_C_mul_X_add_C H.charpoly 1 ν 0 isUnit_one)
    have hzeros : Fintype.card {i // hT.eigenvalues i = 0} =
        Fintype.card I - T.rank := by
      simpa only [not_not, hT.rank_eq_card_non_zero_eigs] using
        Fintype.card_subtype_compl (fun i => hT.eigenvalues i ≠ 0)
    have hcountZero : T.charpoly.roots.count 0 = Fintype.card I - T.rank := by
      rw [← hzeros, Fintype.card_subtype, hT.roots_charpoly_eq_eigenvalues, Multiset.count_map]
      simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Finset.filter_val,
        Finset.card, eq_comm]
    have hcongr : W * (S - ν • M) * W = T := by
      change W * (S - ν • M) * W = W * S * W - scalar I ν
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hWMW]
      rw [scalar_apply, smul_one_eq_diagonal]
    have hrank : T.rank = (S - ν • M).rank := by
      rw [← hcongr, rank_mul_eq_left_of_isUnit_det _ _ hWunit,
        rank_mul_eq_right_of_isUnit_det _ _ hWunit]
    have hK : K ν = LinearMap.ker (S - ν • M).mulVecLin := by
      ext x
      simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        mulVecLin_apply, sub_mulVec, smul_mulVec]
    rw [← hshift, hcountZero, hrank, hK]
    have hdim := (S - ν • M).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hdim
    change (S - ν • M).rank + Module.finrank ℝ ↥(S - ν • M).mulVecLin.ker =
      Fintype.card I at hdim
    omega
  let one : I → ℝ := fun _ => 1
  refine ⟨PosDef.diagonal hm, hS, hcard, ?_, ?_, ?_⟩
  · intro ν hν
    rw [← hroots', hHpos.isHermitian.roots_charpoly_eq_eigenvalues] at hν
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hν
    simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
      hHpos.eigenvalues_nonneg i
  · exact reduced_pencil_count_zero D P b S m hsymm hm hkernel
  · intro ν hν
    change roots.count ν = Module.finrank ℝ ↥(X ⊓ K ν)
    rw [hcount]
    suffices h : K ν ≤ X by rw [inf_eq_right.mpr h]
    intro x hx
    by_cases hG : groundChildren D P b = ∅
    · have hone : S *ᵥ one = 0 := (hkernel one).mpr (by
        rw [ite_eq_left hG]
        exact ⟨1, fun _ => rfl⟩)
      have heig : S *ᵥ x = ν • (M *ᵥ x) := by
        simpa only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          mulVecLin_apply, sub_eq_zero] using hx
      -- Pairing the eigenvalue equation with the constant null vector gives zero mass mean.
      have horth : ν • dotProduct one (M *ᵥ x) = 0 := by
        rw [← dotProduct_smul, ← heig, ← hsymm.eq, dotProduct_transpose_mulVec,
          hone, dotProduct_zero]
      change x ∈ groupSpace D P b m
      rw [groupSpace, ite_eq_left hG, LinearMap.mem_ker]
      simpa only [activeMassMean, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, M, dotProduct, mulVec_diagonal, one, one_mul] using
        (smul_eq_zero.mp horth).resolve_left hν.ne'
    · change x ∈ groupSpace D P b m
      rw [groupSpace, ite_eq_right hG]
      exact Submodule.mem_top

end EyringKramer.Multiwell.Hierarchy

end
