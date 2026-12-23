/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Perturbation.GraphCompression
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Hierarchy.Perturbation.SpectralBlocks
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-! # Rescaling an ordered spectrum -/

set_option autoImplicit false

public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- For a scalar leading matrix, shifting and dividing by the noise lowers the expansion
order by one and transports each increasingly ordered eigenvalue. -/
theorem full_eigenspace_rescaling {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm) (N : ℕ) (μ : ℝ)
    (hzero : g 0 = μ • 1) (he : HasNoiseExpansion G g (N + 1)) :
    let H := fun t : Spectral.Noise => t.val⁻¹ • (G t - μ • 1)
    HasNoiseExpansion H (fun j => g (j + 1)) N ∧
      ∀ t, ∃ hH : (H t).IsSymm, ∀ k : Fin (Fintype.card I),
        Spectral.Perturbation.orderedEigenvalue (G t) (hG t) k =
          μ + t.val * Spectral.Perturbation.orderedEigenvalue (H t) hH k := by
  intro H
  constructor
  · obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hbound⟩ := he
    refine ⟨fun t => t⁻¹ • (f t - μ • 1), fun t => by dsimp [H]; rw [hf t], ?_⟩
    refine ⟨C, δ, hC, hδ, hδ₁, fun t ht htδ => ?_⟩
    let P := ∑ j ∈ Finset.range (N + 1), (t ^ j) • g (j + 1)
    have hsplit : (∑ j ∈ Finset.range (N + 1 + 1), (t ^ j) • g j) =
        μ • 1 + t • P := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_smul, hzero, P, Finset.smul_sum, pow_succ', mul_smul]
      exact add_comm _ _
    have hrem : ‖(f t - μ • 1) - t • P‖ ≤ C * t ^ (N + 1 + 1) := by
      rw [sub_sub, ← hsplit]
      exact hbound t ht htδ
    change ‖t⁻¹ • (f t - μ • 1) - P‖ ≤ C * t ^ (N + 1)
    calc
      ‖t⁻¹ • (f t - μ • 1) - P‖ = t⁻¹ * ‖(f t - μ • 1) - t • P‖ := by
        conv_lhs => rw [← inv_smul_smul₀ ht.ne' P, ← smul_sub]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      _ ≤ t⁻¹ * (C * t ^ (N + 1 + 1)) := mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr ht.le)
      _ = C * t ^ (N + 1) := by
        rw [pow_succ', mul_left_comm t⁻¹ C, ← mul_assoc t⁻¹ t, inv_mul_cancel₀ ht.ne',
          one_mul]
  · intro t
    have hμ : (μ • (1 : Matrix I I ℝ)).IsSymm := hzero ▸ hg
    have hH : (H t).IsSymm := ((hG t).sub hμ).smul _
    refine ⟨hH, fun k => ?_⟩
    have ht : 0 < t.val := t.property.1
    have hG_eq : G t = μ • 1 + t.val • H t := by
      dsimp [H]
      rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
    let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
    let hHermG := Matrix.isHermitian_iff_isSymm.mpr (hG t)
    let F := fun x : ℝ => μ + t.val * x
    have hdiag : G t = Unitary.conjStarAlgAut ℝ _ hHerm.eigenvectorUnitary
        (Matrix.diagonal (F ∘ hHerm.eigenvalues)) := by
      have hd : Matrix.diagonal (F ∘ hHerm.eigenvalues) =
          μ • (1 : Matrix I I ℝ) + t.val • Matrix.diagonal hHerm.eigenvalues := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
          Matrix.diagonal_add]
        simp only [F, Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [hd, map_add, map_smul, map_smul, map_one, hG_eq]
      conv_lhs =>
        rw [hHerm.spectral_theorem, RCLike.ofReal_real_eq_id, Function.id_comp]
    have hroots : (G t).charpoly.roots = (H t).charpoly.roots.map F := by
      conv_lhs =>
        rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm,
          ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
          Matrix.roots_charpoly_diagonal]
      rw [hHerm.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp,
        Multiset.map_map]
    have hord := hHermG.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, hHerm.roots_charpoly_eq_eigenvalues₀, RCLike.ofReal_real_eq_id,
      Function.id_comp] at hord
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, RCLike.re_to_real,
      Function.comp_def, Multiset.coe_sort] at hord
    have hanti : Antitone (fun i => F (hHerm.eigenvalues₀ i)) :=
      fun i j hij =>
        add_le_add_right (mul_le_mul_of_nonneg_left (hHerm.eigenvalues₀_antitone hij) ht.le) μ
    rw [List.mergeSort_of_pairwise (by
      simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise] using hanti.sortedGE_ofFn)]
      at hord
    exact congrFun (List.ofFn_inj.mp hord.symm) k.rev

-- On the expansion window, every positive power of the noise is bounded by the noise.
private theorem ordered_truncate_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : Spectral.Noise → X} {g : ℕ → X} {N : ℕ} (he : HasNoiseExpansion G g N) :
    HasNoiseExpansion G g 0 := by
  obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hbound⟩ := he
  let S := ∑ j ∈ Finset.range N, ‖g (j + 1)‖
  refine ⟨f, hf, C + S, δ, add_pos_of_pos_of_nonneg hC
    (Finset.sum_nonneg fun _ _ => norm_nonneg _), hδ, hδ₁, ?_⟩
  intro t ht htδ
  have ht₁ := htδ.trans hδ₁
  let P := ∑ j ∈ Finset.range N, (t ^ (j + 1)) • g (j + 1)
  have hrem : ‖(f t - g 0) - P‖ ≤ C * t ^ (N + 1) := by
    rw [sub_sub, add_comm (g 0) P]
    simpa only [Finset.sum_range_succ', pow_zero, one_smul, P] using hbound t ht htδ
  have htail : ‖P‖ ≤ S * t := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le _), mul_comm _ t]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [pow_one] using
        pow_le_pow_of_le_one ht.le ht₁ (Nat.succ_le_succ (Nat.zero_le j))) (norm_nonneg _)
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_smul, pow_one]
  calc
    ‖f t - g 0‖ ≤ ‖(f t - g 0) - P‖ + ‖P‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((f t - g 0) - P) P
    _ ≤ C * t + S * t := add_le_add
      (hrem.trans (mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one ht.le ht₁ (Nat.succ_le_succ (Nat.zero_le N))) hC.le))
      htail
    _ = (C + S) * t := (add_mul C S t).symm

open Classical in
/-- The invariant graph identifies the isolated roots with those of the compressed matrix.
Shifting and dividing by the positive noise preserves their order and lowers the expansion
order by one. -/
theorem isolated_eigenspace_rescaling {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (G : Spectral.Noise → Matrix (E ⊕ F) (E ⊕ F) ℝ)
    (g : ℕ → Matrix (E ⊕ F) (E ⊕ F) ℝ) (hG : ∀ t, (G t).IsSymm) (μ : ℝ)
    (h₀ : (g 0).IsSymm) (hJ : (g 0).toBlocks₁₁ = μ • 1) (hK : (g 0).toBlocks₂₁ = 0)
    (X : Spectral.Noise → Matrix F E ℝ) (hx : HasNoiseExpansion X (fun _ => 0) 0)
    [Nonempty F] (N : ℕ) (he : HasNoiseExpansion G g (N + 1)) (x : ℕ → Matrix F E ℝ)
    (hex : HasNoiseExpansion X x (N + 1)) (hcount : (g 0).charpoly.roots.count μ = Fintype.card E)
    (δ₀ r : ℝ) (hδ₀ : 0 < δ₀) (hInv : ∀ (t : Spectral.Noise), t.val ≤ δ₀ →
      G t * graphInclusion (X t) =
        graphInclusion (X t) * ((G t).toBlocks₁₁ + ((G t).toBlocks₂₁)ᵀ * X t))
    (hr : 0 < r) (hgap : ∀ l ∈ (g 0).charpoly.roots, l ≠ μ → 3 * r < |l - μ|) :
    let H := fun t => (graphIsometry (X t))ᵀ * G t * graphIsometry (X t)
    let H' := fun t : Spectral.Noise => t.val⁻¹ • (H t - μ • 1)
    (∀ t, (H' t).IsSymm) ∧
      (∃ h : ℕ → Matrix E E ℝ, h 0 = (g 1).toBlocks₁₁ ∧ HasNoiseExpansion H' h N) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ min δ₀ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        ((G t).charpoly.roots.filter (fun l => |l - μ| < r)).sort =
          (H' t).charpoly.roots.sort.map (fun l => μ + t.val * l) := by
  intro H H'
  obtain ⟨hH, c, hc, hc₀, hc₁⟩ :=
    invariant_graph_compressed_expansion G g hG μ h₀ hJ hK X hx (N + 1) he x hex
  have hcSymm : (c 0).IsSymm := by
    rw [hc₀]
    exact Matrix.isSymm_one.smul μ
  obtain ⟨hExpansion, hOrdered⟩ := full_eigenspace_rescaling H c hH hcSymm N μ hc₀ hc
  refine ⟨fun t => (hOrdered t).choose,
    ⟨fun j => c (j + 1), hc₁ (Nat.succ_le_succ (Nat.zero_le N)), hExpansion⟩, ?_⟩
  have he₀ := ordered_truncate_zero he
  obtain ⟨δ, hδ, hδ₁, hSpectrum⟩ :=
    invariant_graph_compressed_spectrum G g hG μ h₀ hJ hK X hx he₀ hcount δ₀ r hδ₀ hInv
      hr hgap
  refine ⟨δ, hδ, hδ₁, fun t ht => ?_⟩
  obtain ⟨hH', hSlots⟩ := hOrdered t
  let a := fun l : ℝ => μ + t.val * l
  have hRoots : (H t).charpoly.roots = (H' t).charpoly.roots.map a := by
    let hHerm := Matrix.isHermitian_iff_isSymm.mpr (hH t)
    let hHerm' := Matrix.isHermitian_iff_isSymm.mpr hH'
    have hEigenvalues : hHerm.eigenvalues₀ = a ∘ hHerm'.eigenvalues₀ := by
      funext k
      simpa only [a, Function.comp_apply, Spectral.Perturbation.orderedEigenvalue, Fin.rev_rev]
        using hSlots k.rev
    rw [hHerm.roots_charpoly_eq_eigenvalues₀, hHerm'.roots_charpoly_eq_eigenvalues₀]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.map_map, hEigenvalues]
  rw [← (hSpectrum t ht).2, hRoots]
  symm
  apply Multiset.map_sort
  intro l _ m _
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ t.property.1]

open Classical in
/-- Whitening carries the full mass-orthonormal leading eigenspace to an orthonormal
one, and its first compression subtracts the leading eigenvalue times the mass variation. -/
theorem normalized_pencil_first_compression {I : Type*} [Fintype I] [DecidableEq I]
    {J : Type*} [Fintype J] [DecidableEq J] (A₀ A₁ : Matrix I I ℝ)
    (m₀ m₁ : I → ℝ) (hA₀ : A₀.IsSymm) (hm : ∀ i, 0 < m₀ i) (μ : ℝ)
    (V : Matrix I J ℝ) (hV : IsPencilEigenbasis A₀ m₀ μ V) :
    let W₀ := diagonalMassInvSqrt m₀
    let W₁ := diagonal fun i => -(m₁ i) / (2 * (Real.sqrt (m₀ i)) ^ 3)
    let Q := diagonal (fun i => Real.sqrt (m₀ i)) * V
    let G₁ := W₁ * A₀ * W₀ + W₀ * A₁ * W₀ + W₀ * A₀ * W₁
    IsPencilEigenbasis (W₀ * A₀ * W₀) (fun _ => 1) μ Q ∧
      Qᵀ * G₁ * Q = Vᵀ * (A₁ - μ • diagonal m₁) * V := by
  intro W₀ W₁ Q G₁
  let S := diagonal fun i => Real.sqrt (m₀ i)
  have hs (i : I) : Real.sqrt (m₀ i) ≠ 0 := (Real.sqrt_pos.mpr (hm i)).ne'
  have hSW : S * W₀ = 1 := by
    dsimp [S, W₀, diagonalMassInvSqrt]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hs i)
  have hWS : W₀ * S = 1 := by
    simpa only [S, W₀, diagonalMassInvSqrt, transpose_mul, diagonal_transpose,
      transpose_one] using congrArg transpose hSW
  have hSS : S * S = diagonal m₀ := by
    dsimp [S]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hm i).le
  have hMW : diagonal m₀ * W₀ = S := by
    rw [← hSS, Matrix.mul_assoc, hSW, Matrix.mul_one]
  have hWM : W₀ * diagonal m₀ = S := by
    rw [← hSS, ← Matrix.mul_assoc, hWS, Matrix.one_mul]
  have hWQ : W₀ * Q = V := by
    change W₀ * (S * V) = V
    rw [← Matrix.mul_assoc, hWS, Matrix.one_mul]
  have hQtW : Qᵀ * W₀ = Vᵀ := by
    change (S * V)ᵀ * W₀ = Vᵀ
    rw [transpose_mul, show Sᵀ = S from diagonal_transpose _, Matrix.mul_assoc, hSW,
      Matrix.mul_one]
  obtain ⟨horth, heig, hfull⟩ := hV
  have hAV : A₀ * V = μ • (diagonal m₀ * V) := by
    ext i j
    exact congrFun (heig j) i
  have hGQ : (W₀ * A₀ * W₀) * Q = μ • Q := by
    calc
      (W₀ * A₀ * W₀) * Q = W₀ * (A₀ * V) := by
        simp only [Matrix.mul_assoc, hWQ]
      _ = μ • Q := by rw [hAV, Matrix.mul_smul, ← Matrix.mul_assoc, hWM]
  constructor
  · unfold IsPencilEigenbasis
    simp only [diagonal_one, one_mulVec, Matrix.mul_one]
    refine ⟨?_, ?_, ?_⟩
    · change (S * V)ᵀ * (S * V) = 1
      rw [transpose_mul, show Sᵀ = S from diagonal_transpose _]
      calc
        Vᵀ * S * (S * V) = Vᵀ * (S * S) * V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSS]; exact horth
    · intro j
      exact congrArg (fun M : Matrix I J ℝ => M.col j) hGQ
    · intro x hx
      have hx' : A₀ *ᵥ (W₀ *ᵥ x) = μ • (diagonal m₀ *ᵥ (W₀ *ᵥ x)) := by
        have he := congrArg (fun y => S *ᵥ y) hx
        simpa only [mulVec_mulVec, mulVec_smul, ← Matrix.mul_assoc, hSW, Matrix.one_mul,
          hMW] using he
      have hxspan := hfull (W₀ *ᵥ x) hx'
      change W₀ *ᵥ x ∈ Submodule.span ℝ (Set.range V.col) at hxspan
      rw [← range_mulVecLin] at hxspan
      obtain ⟨c, hc⟩ := hxspan
      change x ∈ Submodule.span ℝ (Set.range Q.col)
      rw [← range_mulVecLin]
      refine ⟨c, ?_⟩
      change (S * V) *ᵥ c = x
      change V *ᵥ c = W₀ *ᵥ x at hc
      rw [← mulVec_mulVec, hc, mulVec_mulVec, hSW, one_mulVec]
  · have hD : S * W₁ * diagonal m₀ = (-1 / 2 : ℝ) • diagonal m₁ := by
      dsimp [S, W₁]
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; rw [← Real.sq_sqrt (hm i).le]
      field_simp [hs i]
    have hleft : Qᵀ * (W₁ * A₀ * W₀) * Q =
        (-μ / 2) • (Vᵀ * diagonal m₁ * V) := by
      calc
        Qᵀ * (W₁ * A₀ * W₀) * Q = Qᵀ * W₁ * (A₀ * V) := by
          simp only [Matrix.mul_assoc, hWQ]
        _ = μ • (Vᵀ * (S * W₁ * diagonal m₀) * V) := by
          rw [hAV, Matrix.mul_smul]
          change μ • (((S * V)ᵀ * W₁) * (diagonal m₀ * V)) = _
          rw [transpose_mul, show Sᵀ = S from diagonal_transpose _]
          simp only [Matrix.mul_assoc]
        _ = (-μ / 2) • (Vᵀ * diagonal m₁ * V) := by
          rw [hD, Matrix.mul_smul, smul_mul, smul_smul]
          congr 1
          ring
    have hright : Qᵀ * (W₀ * A₀ * W₁) * Q =
        (-μ / 2) • (Vᵀ * diagonal m₁ * V) := by
      -- The other mass correction is the transpose of the first one.
      simpa only [W₀, W₁, diagonalMassInvSqrt, transpose_mul, transpose_transpose,
        hA₀.eq, diagonal_transpose, transpose_smul, Matrix.mul_assoc] using
        congrArg transpose hleft
    have hmiddle : Qᵀ * (W₀ * A₁ * W₀) * Q = Vᵀ * A₁ * V := by
      calc
        Qᵀ * (W₀ * A₁ * W₀) * Q = (Qᵀ * W₀) * A₁ * (W₀ * Q) := by
          simp only [Matrix.mul_assoc]
        _ = Vᵀ * A₁ * V := by rw [hQtW, hWQ]
    change Qᵀ * (W₁ * A₀ * W₀ + W₀ * A₁ * W₀ + W₀ * A₀ * W₁) * Q = _
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      hleft, hright, hmiddle, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_mul]
    rw [add_right_comm, ← add_smul, show -μ / 2 + -μ / 2 = -μ by ring,
      neg_smul, add_comm, sub_eq_add_neg]

-- Multiplication by the positive noise restores the order lost during rescaling.
private theorem ordered_affine_lift {f F : Spectral.Noise → ℝ} {a : ℕ → ℝ}
    {N : ℕ} (μ : ℝ) (he : HasNoiseExpansion f a N)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ t : Spectral.Noise, t.val ≤ ρ → F t = μ + t.val * f t) :
    HasNoiseExpansion F (fun j => if j = 0 then μ else a (j - 1)) (N + 1) := by
  have hsum (t : Spectral.Noise) :
      (∑ j ∈ Finset.range (N + 1 + 1),
        t.val ^ j • (if j = 0 then μ else a (j - 1))) =
        μ + t.val * ∑ j ∈ Finset.range (N + 1), t.val ^ j • a j := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, Nat.add_sub_cancel, pow_succ', smul_eq_mul, Finset.mul_sum, mul_assoc, one_mul]
    exact add_comm _ _
  obtain ⟨g, hg, hex⟩ := he
  obtain ⟨C, δ, hC, hδ, hδ₁, hb⟩ := (hasOneSidedExpansion_iff_noise g a N).mp hex
  refine hasNoiseExpansion_of_window hC (lt_min hδ hρ) ((min_le_left _ _).trans hδ₁) ?_
  intro t ht
  have h := hb t (ht.trans (min_le_left _ _))
  rw [hg] at h
  rw [hF t (ht.trans (min_le_right _ _)), hsum, add_sub_add_left_eq_sub, ← mul_sub,
    norm_mul, Real.norm_of_nonneg t.property.1.le, pow_succ' _ (N + 1), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h t.property.1.le

private theorem ordered_expansion_zero {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm) (he : HasNoiseExpansion G g 0) :
    ∃ v : Fin (Fintype.card I) → ℕ → ℝ,
      ∀ k, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
        (G t) (hG t) k) (v k) 0 ∧
        v k 0 = Spectral.Perturbation.orderedEigenvalue (g 0) hg k := by
  obtain ⟨C, δ, hC, hδ, hδ₁, hb⟩ := ordered_spectrum_order_zero G g hG hg he
  refine ⟨fun k j => if j = 0 then Spectral.Perturbation.orderedEigenvalue (g 0) hg k
    else 0, fun k => ⟨?_, by simp only [↓reduceIte]⟩⟩
  refine hasNoiseExpansion_of_window hC hδ hδ₁ (fun t ht => ?_)
  simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_smul, ↓reduceIte,
    pow_one, Real.norm_eq_abs] using hb t ht k

private theorem ordered_eigenbasis_projection {I L M : Type*} [Fintype I] [Fintype L]
    [Fintype M] [DecidableEq I] [DecidableEq L] [DecidableEq M] (A : Matrix I I ℝ) (μ : ℝ)
    (P : Matrix I L ℝ) (Q : Matrix I M ℝ)
    (hP : IsPencilEigenbasis A (fun _ => 1) μ P)
    (hQ : IsPencilEigenbasis A (fun _ => 1) μ Q) : P * (Pᵀ * Q) = Q := by
  obtain ⟨hPorth, _, hPfull⟩ := hP
  obtain ⟨_, hQeig, _⟩ := hQ
  simp only [diagonal_one, Matrix.mul_one] at hPorth
  ext i j
  have hspan := hPfull (fun i => Q i j) (hQeig j)
  change (fun i => Q i j) ∈ Submodule.span ℝ (Set.range P.col) at hspan
  rw [← range_mulVecLin] at hspan
  obtain ⟨c, hc⟩ := hspan
  change P *ᵥ c = Q.col j at hc
  have heq : P *ᵥ (Pᵀ *ᵥ Q.col j) = Q.col j := by
    rw [← hc]
    congr 1
    rw [mulVec_mulVec, hPorth, one_mulVec]
  exact congrFun heq i

private theorem ordered_compression_charpoly {I J K : Type*} [Fintype I] [Fintype J]
    [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] (A B : Matrix I I ℝ) (μ : ℝ)
    (U : Matrix I J ℝ) (V : Matrix I K ℝ) (hU : IsPencilEigenbasis A (fun _ => 1) μ U)
    (hV : IsPencilEigenbasis A (fun _ => 1) μ V) :
    (Uᵀ * B * U).charpoly = (Vᵀ * B * V).charpoly := by
  have hproj := ordered_eigenbasis_projection A μ U V hU hV
  have hproj' := ordered_eigenbasis_projection A μ V U hV hU
  have hUorth := hU.1
  have hVorth := hV.1
  simp only [diagonal_one, Matrix.mul_one] at hUorth hVorth
  let R := Uᵀ * V
  have hR : Rᵀ * R = 1 := by
    change (Uᵀ * V)ᵀ * (Uᵀ * V) = 1
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hproj, hVorth]
  have hR' : R * Rᵀ = 1 := by
    change (Uᵀ * V) * (Uᵀ * V)ᵀ = 1
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hproj', hUorth]
  have hcard : Fintype.card J = Fintype.card K := by
    have htrace := Matrix.trace_mul_comm R Rᵀ
    rw [hR, hR', Matrix.trace_one, Matrix.trace_one] at htrace
    exact Nat.cast_inj.mp htrace
  have hconj : Vᵀ * B * V = Rᵀ * (Uᵀ * B * U) * R := by
    rw [← hproj]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, R]
  rw [hconj, Matrix.mul_assoc Rᵀ, Matrix.charpoly_mul_comm_of_le _ _ hcard.le,
    Nat.sub_eq_zero_of_le hcard.ge, pow_zero, one_mul, Matrix.mul_assoc _ R Rᵀ, hR',
    Matrix.mul_one]

private theorem ordered_expansion_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Spectral.Noise → X} {a : ℕ → X} {N : ℕ}
    (L : X →L[ℝ] Y) (he : HasNoiseExpansion f a N) :
    HasNoiseExpansion (fun t => L (f t)) (fun j => L (a j)) N := by
  obtain ⟨F, hF, C, δ, hC, hδ, hδ₁, hb⟩ := he
  refine ⟨fun t => L (F t), fun t => congrArg L (hF t), (‖L‖ + 1) * C, δ,
    mul_pos (by positivity) hC, hδ, hδ₁, ?_⟩
  intro t ht htδ
  rw [mul_assoc]
  simp only [← map_smul, ← map_sum, ← map_sub]
  exact (L.le_opNorm _).trans (mul_le_mul (by linarith) (hb t ht htδ)
    (norm_nonneg _) (by positivity))

private theorem ordered_noise_coefficients_agree {f : Spectral.Noise → ℝ}
    {a b : ℕ → ℝ} {M N : ℕ} (ha : HasNoiseExpansion f a M)
    (hb : HasNoiseExpansion f b N) (j : ℕ) (hj : j ≤ min M N) : a j = b j := by
  obtain ⟨F, hF, ha⟩ := ha
  obtain ⟨H, hH, hb⟩ := hb
  have hb' : HasOneSidedExpansion F b N := by
    apply (hasOneSidedExpansion_iff_noise F b N).mpr
    obtain ⟨C, δ, hC, hδ, hδ₁, hrem⟩ := (hasOneSidedExpansion_iff_noise H b N).mp hb
    refine ⟨C, δ, hC, hδ, hδ₁, fun t ht => ?_⟩
    simpa only [hF t, hH t] using hrem t ht
  exact one_sided_coefficients_agree F a b M N ha hb' j hj

private theorem ordered_leading_symm {I : Type*} [Fintype I] [DecidableEq I]
    {G : Spectral.Noise → Matrix I I ℝ} {g : ℕ → Matrix I I ℝ} {N : ℕ}
    (hG : ∀ t, (G t).IsSymm) (he : HasNoiseExpansion G g N) : (g 0).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have entry (k l : I) : HasNoiseExpansion (fun t => G t k l) (fun n => g n k l) N :=
    ordered_expansion_map (Matrix.entryLinearMap ℝ ℝ k l).toContinuousLinearMap he
  have h := entry j i
  simp_rw [(hG _).apply i j] at h
  exact ordered_noise_coefficients_agree h (entry i j) 0 (Nat.zero_le _)

private theorem ordered_graph_family {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] [Nonempty F]
    (μ : ℝ) (J : Spectral.Noise → Matrix E E ℝ)
    (K : Spectral.Noise → Matrix F E ℝ) (L : Spectral.Noise → Matrix F F ℝ)
    (L₀ : Matrix F F ℝ) (W : Matrix F F ℝ)
    (hJ : HasNoiseExpansion J (fun _ => μ • 1) 0)
    (hK : HasNoiseExpansion K (fun _ => 0) 0)
    (hL : HasNoiseExpansion L (fun _ => L₀) 0) :
    ∃ (X : Spectral.Noise → Matrix F E ℝ) (δ : ℝ),
      HasNoiseExpansion X (fun _ => 0) 0 ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : Spectral.Noise, t.val ≤ δ →
        X t = invariantGraphMap μ W (J t) (K t) (L t) L₀ (X t) := by
  classical
  let M := fun t => invariantGraphMap μ W (J t) (K t) (L t) L₀
  obtain ⟨C, δ₀, hC, hδ₀, hδ₀₁, hb⟩ :=
    invariant_graph_map_bounds μ J K L L₀ W hJ hK hL
  obtain ⟨δ, hδ, hδδ₀, hfix⟩ := invariant_graph_contraction M C δ₀ hC hδ₀ hδ₀₁
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2.1)
  let X := fun t : Spectral.Noise =>
    if ht : t.val ≤ δ then (hfix t ht).2.choose else 0
  have hsmall (t : Spectral.Noise) (ht : t.val ≤ δ) : ‖X t‖ ≤ C * t.val := by
    dsimp only [X]
    rw [dite_eq_left ht]
    exact (hfix t ht).2.choose_spec.2.2.1
  refine ⟨X, δ, ?_, hδ, hδδ₀.trans hδ₀₁, ?_⟩
  · refine hasNoiseExpansion_of_window hC hδ (hδδ₀.trans hδ₀₁) (fun t ht => ?_)
    simpa only [Nat.zero_add, Finset.sum_range_one, smul_zero, sub_zero, pow_one]
      using hsmall t ht
  · intro t ht
    dsimp only [X]
    rw [dite_eq_left ht]
    exact (hfix t ht).2.choose_spec.2.1.symm

-- The two block inclusions are injective, so restriction contracts the remainder norm.
private theorem ordered_submatrix_expansion {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L]
    {G : Spectral.Noise → Matrix I J ℝ} {g : ℕ → Matrix I J ℝ} {N : ℕ}
    {r : K → I} {c : L → J} (hr : Function.Injective r) (hc : Function.Injective c)
    (he : HasNoiseExpansion G g N) :
    HasNoiseExpansion (fun t => (G t).submatrix r c)
      (fun j => (g j).submatrix r c) N := by
  obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hb⟩ := he
  refine ⟨fun t => (f t).submatrix r c, fun t => by simp only [hf],
    C, δ, hC, hδ, hδ₁, ?_⟩
  intro t ht htδ
  have h := (l2_opNorm_submatrix_le _ hr hc).trans (hb t ht htδ)
  rw [submatrix_sub] at h
  have hsum : (∑ j ∈ Finset.range (N + 1), t ^ j • g j).submatrix r c =
      ∑ j ∈ Finset.range (N + 1), t ^ j • (g j).submatrix r c := by
    ext i j
    simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  simpa only [Pi.sub_apply, hsum] using h

private theorem ordered_block_group_rescaling {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] [Nonempty F]
    (G : Spectral.Noise → Matrix (E ⊕ F) (E ⊕ F) ℝ)
    (g : ℕ → Matrix (E ⊕ F) (E ⊕ F) ℝ) (hG : ∀ t, (G t).IsSymm)
    (μ : ℝ) (h₀ : (g 0).IsSymm) (hJ : (g 0).toBlocks₁₁ = μ • 1)
    (hK : (g 0).toBlocks₂₁ = 0) (hW : IsUnit ((g 0).toBlocks₂₂ - μ • 1).det)
    (hj₀ : HasNoiseExpansion (fun t => (G t).toBlocks₁₁) (fun _ => μ • 1) 0)
    (hk₀ : HasNoiseExpansion (fun t => (G t).toBlocks₂₁) (fun _ => 0) 0)
    (hl₀ : HasNoiseExpansion (fun t => (G t).toBlocks₂₂) (fun _ => (g 0).toBlocks₂₂) 0)
    (N : ℕ) (he : HasNoiseExpansion G g (N + 1))
    (hcount : (g 0).charpoly.roots.count μ = Fintype.card E)
    (r : ℝ) (hr : 0 < r)
    (hgap : ∀ l ∈ (g 0).charpoly.roots, l ≠ μ → 3 * r < |l - μ|) :
    ∃ (H : Spectral.Noise → Matrix E E ℝ) (h : ℕ → Matrix E E ℝ),
      (∀ t, (H t).IsSymm) ∧ h 0 = (g 1).toBlocks₁₁ ∧ HasNoiseExpansion H h N ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        ((G t).charpoly.roots.filter (fun l => |l - μ| < r)).sort =
          (H t).charpoly.roots.sort.map (fun l => μ + t.val * l) := by
  let J := fun t => (G t).toBlocks₁₁
  let K := fun t => (G t).toBlocks₂₁
  let L := fun t => (G t).toBlocks₂₂
  let W := ((g 0).toBlocks₂₂ - μ • 1)⁻¹
  have hj : HasNoiseExpansion J (fun j => (g j).toBlocks₁₁) (N + 1) :=
    ordered_submatrix_expansion Sum.inl_injective Sum.inl_injective he
  have hk : HasNoiseExpansion K (fun j => (g j).toBlocks₂₁) (N + 1) :=
    ordered_submatrix_expansion Sum.inr_injective Sum.inl_injective he
  have hl : HasNoiseExpansion L (fun j => (g j).toBlocks₂₂) (N + 1) :=
    ordered_submatrix_expansion Sum.inr_injective Sum.inr_injective he
  obtain ⟨X, δ, hX, hδ, _, hfix⟩ :=
    ordered_graph_family (E := E) (F := F) μ J K L ((g 0).toBlocks₂₂) W hj₀ hk₀ hl₀
  obtain ⟨x, _, hex⟩ :=
    invariant_graph_expansion (E := E) (F := F) μ J K L ((g 0).toBlocks₂₂) W
    (fun j => (g j).toBlocks₁₁) (fun j => (g j).toBlocks₂₁)
    (fun j => (g j).toBlocks₂₂) hJ hK rfl (N + 1) hj hk hl X hX δ hδ hfix
  have hInv (t : Spectral.Noise) (ht : t.val ≤ δ) :
      G t * graphInclusion (X t) =
        graphInclusion (X t) * ((G t).toBlocks₁₁ + ((G t).toBlocks₂₁)ᵀ * X t) := by
    have hb := (invariant_graph_equation (E := E) (F := F) μ (J t) (K t) (L t)
      ((g 0).toBlocks₂₂) hW (X t)).mpr (hfix t ht)
    have h12 : (K t)ᵀ = (G t).toBlocks₁₂ := by
      ext i j
      exact (hG t).apply (Sum.inl i) (Sum.inr j)
    simpa only [J, K, L, h12, fromBlocks_toBlocks] using hb
  obtain ⟨hsymm, ⟨h, hh₀, hh⟩, δ', hδ', _, hroots⟩ :=
    isolated_eigenspace_rescaling (E := E) (F := F) G g hG μ h₀ hJ hK X hX N he x hex hcount
      δ r hδ hInv hr hgap
  exact ⟨_, h, hsymm, hh₀, hh, δ', hδ', hroots⟩

private theorem ordered_roots_list {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.IsSymm) :
    A.charpoly.roots.sort =
      List.ofFn (Spectral.Perturbation.orderedEigenvalue A hA) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hdesc : A.charpoly.roots.sort (· ≥ ·) = List.ofFn hH.eigenvalues₀ := by
    simpa only [show (RCLike.re : ℝ → ℝ) = id from funext fun _ => rfl, Multiset.map_id]
      using hH.sort_roots_charpoly_eq_eigenvalues₀
  have hp : List.Perm A.charpoly.roots.sort (A.charpoly.roots.sort (· ≥ ·)) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, Multiset.sort_eq]
  rw [hp.eq_reverse_of_sortedLE_of_sortedGE (Multiset.pairwise_sort _ _).sortedLE
    (Multiset.pairwise_sort _ _).sortedGE, hdesc, List.ofFn_eq_map, ← List.map_reverse,
    List.finRange_reverse, List.map_map, List.ofFn_eq_map]
  rfl

private theorem ordered_filtered_roots_list {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.IsSymm) (p : ℝ → Prop) [DecidablePred p] :
    (A.charpoly.roots.filter p).sort =
      (List.ofFn (Spectral.Perturbation.orderedEigenvalue A hA)).filter p := by
  rw [← ordered_roots_list A hA]
  have hp : List.Perm (A.charpoly.roots.filter p).sort (A.charpoly.roots.sort.filter p) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, ← Multiset.filter_coe, Multiset.sort_eq]
  exact hp.eq_of_pairwise' (Multiset.pairwise_sort _ _)
    ((Multiset.pairwise_sort A.charpoly.roots (· ≤ ·)).filter fun l => decide (p l))

open Classical in
private theorem ordered_isolated_slots {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm)
    (he : HasNoiseExpansion G g 0) (μ r : ℝ) (hμ : μ ∈ (g 0).charpoly.roots) (hr : 0 < r)
    (hgap : ∀ l ∈ (g 0).charpoly.roots, l ≠ μ → 3 * r < |l - μ|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
      ((G t).charpoly.roots.filter fun l => |l - μ| < r).card =
        (g 0).charpoly.roots.count μ ∧
      ((G t).charpoly.roots.filter (fun l => |l - μ| < r)).sort =
        ((List.finRange (Fintype.card I)).filter fun k =>
          Spectral.Perturbation.orderedEigenvalue (g 0) hg k = μ).map
            (fun k => Spectral.Perturbation.orderedEigenvalue (G t) (hG t) k) := by
  have hc : HasNoiseExpansion G (fun _ => g 0) 0 := by
    obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hb⟩ := he
    exact ⟨f, hf, C, δ, hC, hδ, hδ₁, hb⟩
  obtain ⟨ρ, hρ, _, hcount⟩ :=
    ordered_spectrum_isolating_interval G (g 0) hG hg hc μ r hμ hr hgap
  obtain ⟨C, δ, hC, hδ, _, hb⟩ := ordered_spectrum_order_zero G g hG hg he
  refine ⟨min ρ (min δ (r / (2 * C))),
    lt_min hρ (lt_min hδ (div_pos hr (mul_pos (by norm_num) hC))), ?_⟩
  intro t ht
  have hn := hcount t (ht.trans (min_le_left _ _))
  refine ⟨hn, ?_⟩
  have ht' := ht.trans (min_le_right _ _)
  have hsmall : C * t.val < r := by
    have hb' := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp
      (ht'.trans (min_le_right _ _))
    linarith only [hb', hr]
  let a := Spectral.Perturbation.orderedEigenvalue (G t) (hG t)
  let b := Spectral.Perturbation.orderedEigenvalue (g 0) hg
  let slots := List.finRange (Fintype.card I)
  let lead := slots.filter fun k => b k = μ
  let near := slots.filter fun k => |a k - μ| < r
  -- One inclusion suffices because the isolating interval has the prescribed count.
  have hsub : lead.Sublist near := by
    refine List.sublist_filter_iff.mpr ⟨lead, List.filter_sublist, ?_⟩
    symm
    apply List.filter_eq_self.mpr
    intro k hk
    have heq : b k = μ := of_decide_eq_true (List.mem_filter.mp hk).2
    apply decide_eq_true
    rw [← heq]
    exact (hb t (ht'.trans (min_le_left _ _)) k).trans_lt hsmall
  have hl := congrArg List.length (ordered_filtered_roots_list (g 0) hg (fun l => l = μ))
  have ha := congrArg List.length (ordered_filtered_roots_list (G t) (hG t)
    (fun l => |l - μ| < r))
  rw [Multiset.length_sort, List.ofFn_eq_map, List.filter_map, List.length_map] at hl ha
  have hcnt : ((g 0).charpoly.roots.filter (fun l => l = μ)).card =
      (g 0).charpoly.roots.count μ := by
    rw [Multiset.count_eq_card_filter_eq]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)
  have hlen : lead.length = near.length := hl.symm.trans (hcnt.trans (hn.symm.trans ha))
  rw [ordered_filtered_roots_list (G t) (hG t), List.ofFn_eq_map, List.filter_map]
  exact congrArg (List.map a) (hsub.eq_of_length hlen).symm

private theorem ordered_group_lift {I E : Type*} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E]
    (G : Spectral.Noise → Matrix I I ℝ) (H : Spectral.Noise → Matrix E E ℝ)
    (hG : ∀ t, (G t).IsSymm) (hH : ∀ t, (H t).IsSymm)
    (h : ℕ → Matrix E E ℝ) (hh : (h 0).IsSymm) (μ : ℝ) (N : ℕ)
    (s : List (Fin (Fintype.card I)))
    (hrows : ∃ δ : ℝ, 0 < δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
      s.map (fun k => Spectral.Perturbation.orderedEigenvalue (G t) (hG t) k) =
        (H t).charpoly.roots.sort.map (fun l => μ + t.val * l))
    (u : Fin (Fintype.card E) → ℕ → ℝ)
    (hu : ∀ k, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
      (H t) (hH t) k) (u k) N ∧
      u k 0 = Spectral.Perturbation.orderedEigenvalue (h 0) hh k) :
    ∃ a : Fin s.length → ℕ → ℝ,
      (∀ j, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
        (G t) (hG t) (s.get j)) (a j) (N + 1) ∧ a j 0 = μ) ∧
      List.ofFn (fun j => a j 1) = (h 0).charpoly.roots.sort := by
  obtain ⟨δ, hδ, hrows⟩ := hrows
  have hrows' (t : Spectral.Noise) (ht : t.val ≤ δ) :
      s.map (fun k => Spectral.Perturbation.orderedEigenvalue (G t) (hG t) k) =
        List.ofFn (fun k => μ + t.val *
          Spectral.Perturbation.orderedEigenvalue (H t) (hH t) k) := by
    simpa only [ordered_roots_list (H t) (hH t), List.map_ofFn, Function.comp_def]
      using hrows t ht
  have hlen : s.length = Fintype.card E := by
    let t : Spectral.Noise := ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _⟩
    simpa only [List.length_map, List.length_ofFn] using
      congrArg List.length (hrows' t (min_le_left _ _))
  let a := fun (j : Fin s.length) (n : ℕ) =>
    if n = 0 then μ else u (Fin.cast hlen j) (n - 1)
  refine ⟨a, fun j => ⟨?_, by simp only [a, ↓reduceIte]⟩, ?_⟩
  · apply ordered_affine_lift μ (hu (Fin.cast hlen j)).1 hδ
    intro t ht
    have heq := List.getElem_of_eq (hrows' t ht) (i := j.val) (by
      simpa only [List.length_map] using j.isLt)
    simpa only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem,
      Fin.cast] using heq
  · simp only [a, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
    simp_rw [(hu _).2]
    rw [ordered_roots_list (h 0) hh]
    exact (List.ofFn_congr hlen.symm
      (Spectral.Perturbation.orderedEigenvalue (h 0) hh)).symm

open Classical in
private theorem ordered_gap_radius (roots : Multiset ℝ) (μ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ l ∈ roots, l ≠ μ → 3 * r < |l - μ| := by
  let s := roots.toFinset.erase μ
  by_cases hs : s.Nonempty
  · obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image s (fun l => |l - μ|) hs
    have hlμ : l ≠ μ := (Finset.mem_erase.mp hl).1
    have hp : 0 < |l - μ| := abs_pos.mpr (sub_ne_zero.mpr hlμ)
    refine ⟨|l - μ| / 4, div_pos hp (by norm_num), fun k hk hkμ => ?_⟩
    have hm := hmin k (Finset.mem_erase.mpr ⟨hkμ, Multiset.mem_toFinset.mpr hk⟩)
    linarith only [hm, hp]
  · refine ⟨1, zero_lt_one, fun l hl hlμ => ?_⟩
    exact (hs ⟨l, Finset.mem_erase.mpr ⟨hlμ, Multiset.mem_toFinset.mpr hl⟩⟩).elim

private theorem ordered_conjugate_charpoly {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (V : Matrix I J ℝ)
    (hcard : Fintype.card I = Fintype.card J) (hV : V * Vᵀ = 1) :
    (Vᵀ * A * V).charpoly = A.charpoly := by
  have h := Matrix.charpoly_mul_comm_of_le (Vᵀ * A) V hcard.le
  rw [← hcard, Nat.sub_self, pow_zero, one_mul, ← Matrix.mul_assoc V, hV,
    Matrix.one_mul] at h
  exact h

private theorem ordered_empty_group_rescaling {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] [IsEmpty F]
    (G : Spectral.Noise → Matrix (E ⊕ F) (E ⊕ F) ℝ)
    (g : ℕ → Matrix (E ⊕ F) (E ⊕ F) ℝ) (hG : ∀ t, (G t).IsSymm)
    (μ : ℝ) (h₀ : (g 0).IsSymm) (hJ : (g 0).toBlocks₁₁ = μ • 1)
    (N : ℕ) (he : HasNoiseExpansion G g (N + 1)) (r ρ : ℝ) (hρ : 0 < ρ)
    (hcount : ∀ t : Spectral.Noise, t.val ≤ ρ →
      ((G t).charpoly.roots.filter fun l => |l - μ| < r).card = Fintype.card E) :
    ∃ (H : Spectral.Noise → Matrix E E ℝ) (h : ℕ → Matrix E E ℝ),
      (∀ t, (H t).IsSymm) ∧ h 0 = (g 1).toBlocks₁₁ ∧ HasNoiseExpansion H h N ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        ((G t).charpoly.roots.filter (fun l => |l - μ| < r)).sort =
          (H t).charpoly.roots.sort.map (fun l => μ + t.val * l) := by
  -- With empty complement, restriction to the first block is just reindexing.
  let C := fun t => (G t).toBlocks₁₁
  let c := fun j => (g j).toBlocks₁₁
  have hc : HasNoiseExpansion C c (N + 1) :=
    ordered_submatrix_expansion Sum.inl_injective Sum.inl_injective he
  have hC (t : Spectral.Noise) : (C t).IsSymm := (hG t).submatrix Sum.inl
  let H := fun t : Spectral.Noise => t.val⁻¹ • (C t - μ • 1)
  obtain ⟨hHexp, hslots⟩ :=
    full_eigenspace_rescaling C c hC (h₀.submatrix Sum.inl) N μ hJ hc
  let hH : ∀ t, (H t).IsSymm := fun t => (hslots t).choose
  refine ⟨H, fun j => c (j + 1), hH, rfl, hHexp, ρ, hρ, fun t ht => ?_⟩
  have hchar : (C t).charpoly = (G t).charpoly :=
    Matrix.charpoly_reindex (Equiv.sumEmpty E F) (G t)
  have hfull : ((G t).charpoly.roots.filter fun l => |l - μ| < r) =
      (G t).charpoly.roots := by
    apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
    rw [hcount t ht, ← hchar, ← Multiset.length_sort (r := (· ≤ ·)),
      ordered_roots_list _ (hC t), List.length_ofFn]
  rw [hfull, ← hchar, ordered_roots_list _ (hC t), ordered_roots_list _ (hH t),
    List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  exact (hslots t).choose_spec k

open Classical in
-- Construct one rescaled model for the full multiplicity of each leading value.
private theorem ordered_leading_group_model {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm) (N : ℕ)
    (he : HasNoiseExpansion G g (N + 1)) (μ : ℝ) (hμ : μ ∈ (g 0).charpoly.roots) :
    ∃ (H : Spectral.Noise → Matrix (Fin ((g 0).charpoly.roots.count μ))
        (Fin ((g 0).charpoly.roots.count μ)) ℝ)
      (h : ℕ → Matrix (Fin ((g 0).charpoly.roots.count μ))
        (Fin ((g 0).charpoly.roots.count μ)) ℝ) (hH : ∀ t, (H t).IsSymm),
      HasNoiseExpansion H h N ∧ (h 0).IsSymm ∧
      (∀ (V : Matrix I (Fin ((g 0).charpoly.roots.count μ)) ℝ),
        IsPencilEigenbasis (g 0) (fun _ => 1) μ V →
        (h 0).charpoly = (Vᵀ * g 1 * V).charpoly) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        ((List.finRange (Fintype.card I)).filter fun k =>
          Spectral.Perturbation.orderedEigenvalue (g 0) hg k = μ).map
            (fun k => Spectral.Perturbation.orderedEigenvalue (G t) (hG t) k) =
              (H t).charpoly.roots.sort.map (fun l => μ + t.val * l) := by
  let E := Fin ((g 0).charpoly.roots.count μ)
  let F := Fin (Fintype.card I - (g 0).charpoly.roots.count μ)
  have he₀ := ordered_truncate_zero he
  obtain ⟨W, _, hWWt, hU, hJ, hK, _, hW, hj₀, hk₀, hl₀⟩ :=
    leading_eigenspace_blocks G g hG hg μ hμ he₀
  let B := fun t => Wᵀ * G t * W
  let b := fun j => Wᵀ * g j * W
  have hB (t : Spectral.Noise) : (B t).IsSymm := by
    change (Wᵀ * G t * W)ᵀ = Wᵀ * G t * W
    simp only [transpose_mul, transpose_transpose, (hG t).eq, Matrix.mul_assoc]
  have hb₀ : (b 0).IsSymm := by
    change (Wᵀ * g 0 * W)ᵀ = Wᵀ * g 0 * W
    simp only [transpose_mul, transpose_transpose, hg.eq, Matrix.mul_assoc]
  have heB : HasNoiseExpansion B b (N + 1) := by
    let L := ((mulRightLinearMap (E ⊕ F) ℝ W).comp
      (mulLeftLinearMap I ℝ Wᵀ)).toContinuousLinearMap
    exact ordered_expansion_map L he
  have hcard : Fintype.card I = Fintype.card (E ⊕ F) := by
    have hle := Multiset.count_le_card μ (g 0).charpoly.roots
    have hrootsCard : (g 0).charpoly.roots.card = Fintype.card I := by
      rw [(Matrix.isHermitian_iff_isSymm.mpr hg).roots_charpoly_eq_eigenvalues₀]
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [hrootsCard] at hle
    simp only [E, F, Fintype.card_sum, Fintype.card_fin]
    omega
  have hchar (A : Matrix I I ℝ) : (Wᵀ * A * W).charpoly = A.charpoly :=
    ordered_conjugate_charpoly A W hcard hWWt
  have hcount : (b 0).charpoly.roots.count μ = Fintype.card E := by
    change ((Wᵀ * g 0 * W).charpoly.roots.count μ) = Fintype.card E
    rw [hchar]
    exact (Fintype.card_fin _).symm
  obtain ⟨r, hr, hgap⟩ := ordered_gap_radius (g 0).charpoly.roots μ
  obtain ⟨ρ, hρ, hiso⟩ := ordered_isolated_slots G g hG hg he₀ μ r hμ hr hgap
  have hgapB : ∀ l ∈ (b 0).charpoly.roots, l ≠ μ → 3 * r < |l - μ| := by
    simpa only [b, hchar] using hgap
  have hmodel : ∃ (H : Spectral.Noise → Matrix E E ℝ) (h : ℕ → Matrix E E ℝ),
      (∀ t, (H t).IsSymm) ∧ h 0 = (b 1).toBlocks₁₁ ∧ HasNoiseExpansion H h N ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        ((B t).charpoly.roots.filter (fun l => |l - μ| < r)).sort =
          (H t).charpoly.roots.sort.map (fun l => μ + t.val * l) := by
    cases isEmpty_or_nonempty F with
    | inl hF =>
      let := hF
      refine ordered_empty_group_rescaling B b hB μ hb₀ hJ N heB r ρ hρ ?_
      intro t ht
      simpa only [B, hchar, E, Fintype.card_fin] using (hiso t ht).1
    | inr hF =>
      let := hF
      exact ordered_block_group_rescaling B b hB μ hb₀ hJ hK (hW hF)
        hj₀ hk₀ hl₀ N heB hcount r hr hgapB
  obtain ⟨H, h, hH, hh₀, hh, δ, hδ, hrows⟩ := hmodel
  refine ⟨H, h, hH, hh, ordered_leading_symm hH hh, ?_, ?_⟩
  · intro V hV
    have hcomp : (b 1).toBlocks₁₁ =
        (Matrix.of fun i j => W i (Sum.inl j))ᵀ * g 1 *
          (Matrix.of fun i j => W i (Sum.inl j)) := by
      ext i j
      rfl
    rw [hh₀, hcomp]
    exact ordered_compression_charpoly (g 0) (g 1) μ _ V hU hV
  · refine ⟨min ρ δ, lt_min hρ hδ, fun t ht => ?_⟩
    have heq := hrows t (ht.trans (min_le_right _ _))
    simp only [B, hchar] at heq
    exact (hiso t (ht.trans (min_le_left _ _))).2.symm.trans heq

open Classical in
-- Each group has a finite model, so the induction hypothesis only needs `Fin m` carriers.
private theorem ordered_expansion_step (N : ℕ)
    (ih : ∀ (m : ℕ) (H : Spectral.Noise → Matrix (Fin m) (Fin m) ℝ)
      (h : ℕ → Matrix (Fin m) (Fin m) ℝ) (hH : ∀ t, (H t).IsSymm)
      (hh : (h 0).IsSymm), HasNoiseExpansion H h N →
        ∃ u : Fin (Fintype.card (Fin m)) → ℕ → ℝ,
          ∀ k, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
            (H t) (hH t) k) (u k) N ∧
            u k 0 = Spectral.Perturbation.orderedEigenvalue (h 0) hh k)
    {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm)
    (he : HasNoiseExpansion G g (N + 1)) :
    ∃ v : Fin (Fintype.card I) → ℕ → ℝ,
      (∀ k, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
        (G t) (hG t) k) (v k) (N + 1) ∧
        v k 0 = Spectral.Perturbation.orderedEigenvalue (g 0) hg k) ∧
      ∀ (μ : ℝ), μ ∈ (g 0).charpoly.roots →
        ∀ (V : Matrix I (Fin ((g 0).charpoly.roots.count μ)) ℝ),
          IsPencilEigenbasis (g 0) (fun _ => 1) μ V →
            (((List.ofFn v).filter fun c => c 0 = μ).map fun c => c 1) =
              (Vᵀ * g 1 * V).charpoly.roots.sort := by
  let slots := fun μ : ℝ => (List.finRange (Fintype.card I)).filter fun k =>
    Spectral.Perturbation.orderedEigenvalue (g 0) hg k = μ
  have hgroups (μ : ℝ) (hμ : μ ∈ (g 0).charpoly.roots) :
      ∃ a : Fin (slots μ).length → ℕ → ℝ,
        (∀ j, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
          (G t) (hG t) ((slots μ).get j)) (a j) (N + 1) ∧ a j 0 = μ) ∧
        ∀ (V : Matrix I (Fin ((g 0).charpoly.roots.count μ)) ℝ),
          IsPencilEigenbasis (g 0) (fun _ => 1) μ V →
            List.ofFn (fun j => a j 1) = (Vᵀ * g 1 * V).charpoly.roots.sort := by
    obtain ⟨H, h, hH, hh, hh₀, hcomp, hrows⟩ :=
      ordered_leading_group_model G g hG hg N he μ hμ
    obtain ⟨u, hu⟩ := ih ((g 0).charpoly.roots.count μ) H h hH hh₀ hh
    obtain ⟨a, ha, ha₁⟩ := ordered_group_lift G H hG hH h hh₀ μ N (slots μ) hrows u hu
    refine ⟨a, ha, fun V hV => ?_⟩
    rw [ha₁, hcomp V hV]
  have hslot (k : Fin (Fintype.card I)) :
      ∃ a : ℕ → ℝ, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
        (G t) (hG t) k) a (N + 1) ∧
        a 0 = Spectral.Perturbation.orderedEigenvalue (g 0) hg k := by
    let μ := Spectral.Perturbation.orderedEigenvalue (g 0) hg k
    have hμ : μ ∈ (g 0).charpoly.roots := by
      rw [← Multiset.mem_sort (r := (· ≤ ·)), ordered_roots_list (g 0) hg]
      exact List.mem_ofFn.mpr ⟨k, rfl⟩
    obtain ⟨a, ha, _⟩ := hgroups μ hμ
    have hk : k ∈ slots μ := by
      simp only [slots, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, μ]
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hk
    refine ⟨a j, ?_⟩
    simpa only [hj] using ha j
  choose v hv using hslot
  refine ⟨v, hv, fun μ hμ V hV => ?_⟩
  obtain ⟨a, ha, hformula⟩ := hgroups μ hμ
  have hagree (j : Fin (slots μ).length) : v ((slots μ).get j) 1 = a j 1 :=
    ordered_noise_coefficients_agree (hv _).1 (ha j).1 1 (by omega)
  have hfilter : (((List.ofFn v).filter fun c => c 0 = μ).map fun c => c 1) =
      (slots μ).map (fun k => v k 1) := by
    rw [List.ofFn_eq_map, List.filter_map, List.map_map]
    change ((List.finRange (Fintype.card I)).filter fun k => v k 0 = μ).map
      (fun k => v k 1) = (slots μ).map (fun k => v k 1)
    congr 1
    apply List.filter_congr
    intro k _
    simp only [(hv k).2]
  calc
    (((List.ofFn v).filter fun c => c 0 = μ).map fun c => c 1) =
        (slots μ).map (fun k => v k 1) := hfilter
    _ = List.ofFn (fun j => v ((slots μ).get j) 1) :=
      (List.ofFn_getElem_eq_map (slots μ) (fun k => v k 1)).symm
    _ = List.ofFn (fun j => a j 1) := congrArg List.ofFn (funext hagree)
    _ = (Vᵀ * g 1 * V).charpoly.roots.sort := hformula V hV
  rfl

-- Restrict the induction motive to finite ordinal carriers; the step handles any universe.
private theorem ordered_expansions_fin (N : ℕ) :
    ∀ (m : ℕ) (G : Spectral.Noise → Matrix (Fin m) (Fin m) ℝ)
      (g : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : ∀ t, (G t).IsSymm)
      (hg : (g 0).IsSymm), HasNoiseExpansion G g N →
        ∃ v : Fin (Fintype.card (Fin m)) → ℕ → ℝ,
          ∀ k, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
            (G t) (hG t) k) (v k) N ∧
            v k 0 = Spectral.Perturbation.orderedEigenvalue (g 0) hg k := by
  induction N with
  | zero =>
    intro m G g hG hg he
    exact ordered_expansion_zero G g hG hg he
  | succ N ih =>
    intro m G g hG hg he
    obtain ⟨v, hv, _⟩ := ordered_expansion_step N ih G g hG hg he
    exact ⟨v, hv⟩

open Classical in
/-- Increasingly ordered eigenvalues have finite noise expansions; the first coefficients
in a leading group are the spectrum of its orthogonal compression. -/
theorem ordered_symmetric_expansions {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm) (N : ℕ)
    (he : HasNoiseExpansion G g N) :
    ∃ v : Fin (Fintype.card I) → ℕ → ℝ,
      (∀ k, HasNoiseExpansion (fun t => Spectral.Perturbation.orderedEigenvalue
        (G t) (hG t) k) (v k) N ∧
        v k 0 = Spectral.Perturbation.orderedEigenvalue (g 0) hg k) ∧
      (1 ≤ N → ∀ (μ : ℝ) (hμ : μ ∈ (g 0).charpoly.roots)
        (V : Matrix I (Fin ((g 0).charpoly.roots.count μ)) ℝ),
        IsPencilEigenbasis (g 0) (fun _ => 1) μ V →
          (((List.ofFn v).filter fun c => c 0 = μ).map fun c => c 1) =
            (Vᵀ * g 1 * V).charpoly.roots.sort) := by
  cases N with
  | zero =>
    obtain ⟨v, hv⟩ := ordered_expansion_zero G g hG hg he
    exact ⟨v, hv, by omega⟩
  | succ N =>
    obtain ⟨v, hv, hfirst⟩ :=
      ordered_expansion_step N (ordered_expansions_fin N) G g hG hg he
    exact ⟨v, hv, fun _ => hfirst⟩

open Classical in
/-- The increasingly ordered roots of a symmetric pencil have compatible noise expansions.
The first coefficients in each leading group are the ordered roots of the first compression. -/
theorem ordered_symmetric_pencils {I : Type*} [Fintype I] [DecidableEq I]
    (A : Spectral.Noise → Matrix I I ℝ) (m : Spectral.Noise → I → ℝ)
    (a : ℕ → Matrix I I ℝ) (b : ℕ → I → ℝ) (hA : ∀ t, (A t).IsSymm)
    (hm : ∀ t i, 0 < m t i) (hb : ∀ i, 0 < b 0 i) (N : ℕ)
    (hAe : HasNoiseExpansion A a N)
    (hBe : HasNoiseExpansion (fun t => diagonal (m t)) (fun j => diagonal (b j)) N) :
    let lead := (Spectral.pencilPolynomial (a 0) (b 0)).roots
    ∃ (r : Spectral.Noise → Fin (Fintype.card I) → ℝ)
      (v : Fin (Fintype.card I) → ℕ → ℝ),
      (∀ t, List.ofFn (r t) = (Spectral.pencilPolynomial (A t) (m t)).roots.sort) ∧
      List.ofFn (fun k => v k 0) = lead.sort ∧
      (∀ k, HasNoiseExpansion (fun t => r t k) (v k) N) ∧
      (1 ≤ N → ∀ (μ : ℝ) (hμ : μ ∈ lead) (J : Type*) [Fintype J] [DecidableEq J]
        (V : Matrix I J ℝ), IsPencilEigenbasis (a 0) (b 0) μ V →
        (((List.ofFn v).filter fun c => c 0 = μ).map fun c => c 1) =
          (Spectral.pencilPolynomial (Vᵀ * (a 1 - μ • diagonal (b 1)) * V)
            (fun _ => 1)).roots.sort) ∧
      ((∀ n, HasNoiseExpansion A a n ∧
        HasNoiseExpansion (fun t => diagonal (m t)) (fun j => diagonal (b j)) n) →
        ∃ w : Fin (Fintype.card I) → ℕ → ℝ,
          (∀ k j, j ≤ N → w k j = v k j) ∧
          ∀ k n, HasNoiseExpansion (fun t => r t k) (w k) n) := by
  intro lead
  let W := fun t => diagonalMassInvSqrt (m t)
  let G := fun t => W t * A t * W t
  obtain ⟨g, hg, hg₀, hg₁, hG⟩ := diagonal_mass_normalization A m a b hA hm hb N hAe hBe
  have hGsymm (t : Spectral.Noise) : (G t).IsSymm := (hG t).1
  have hgSymm := ordered_leading_symm hGsymm hg
  have haSymm := ordered_leading_symm hA hAe
  obtain ⟨_, _, _, _, hlead, _⟩ := symmetric_pencil_roots (a 0) (b 0) haSymm hb
  have hgRoots : (g 0).charpoly.roots = lead := by
    rw [hg₀]
    exact hlead
  let r := fun t => Spectral.Perturbation.orderedEigenvalue (G t) (hGsymm t)
  obtain ⟨v, hv, hfirst⟩ := ordered_symmetric_expansions G g hGsymm hgSymm N hg
  refine ⟨r, v, ?_, ?_, fun k => (hv k).1, ?_, ?_⟩
  · intro t
    exact (ordered_roots_list (G t) (hGsymm t)).symm.trans
      (congrArg (fun s : Multiset ℝ => s.sort) (hG t).2)
  · simp only [(hv _).2, ← ordered_roots_list (g 0) hgSymm, hgRoots]
  · intro hN μ hμ J _ decJ V hV
    have hμ' : μ ∈ (g 0).charpoly.roots := hgRoots ▸ hμ
    obtain ⟨U, _, _, hU, _⟩ :=
      leading_eigenspace_blocks G g hGsymm hgSymm μ hμ' (ordered_truncate_zero hg)
    let U₀ : Matrix I (Fin ((g 0).charpoly.roots.count μ)) ℝ :=
      Matrix.of fun i j => U i (Sum.inl j)
    let Q := diagonal (fun i => Real.sqrt (b 0 i)) * V
    obtain ⟨hQ, hcomp⟩ :=
      normalized_pencil_first_compression (a 0) (a 1) (b 0) (b 1) haSymm hb μ V hV
    have hQ' : IsPencilEigenbasis (g 0) (fun _ => 1) μ Q := by
      rw [hg₀]
      exact hQ
    have hcomp' : Qᵀ * g 1 * Q = Vᵀ * (a 1 - μ • diagonal (b 1)) * V := by
      rw [hg₁ hN]
      exact hcomp
    rw [hfirst hN μ hμ' U₀ hU, ordered_compression_charpoly (g 0) (g 1) μ U₀ Q hU hQ',
      hcomp']
    let S := Vᵀ * (a 1 - μ • diagonal (b 1)) * V
    have hp : Spectral.pencilPolynomial S (fun _ => 1) =
        Polynomial.C ((-1 : ℝ) ^ Fintype.card J) * S.charpoly := by
      have hdec : decJ = Classical.decEq J := Subsingleton.elim _ _
      subst decJ
      unfold Spectral.pencilPolynomial Matrix.charpoly Matrix.charmatrix
      rw [map_pow, map_neg, map_one, ← Matrix.det_neg, neg_sub, Matrix.scalar_apply]
      simp only [map_one, diagonal_one, Matrix.smul_one_eq_diagonal, RingHom.mapMatrix_apply]
    change S.charpoly.roots.sort = (Spectral.pencilPolynomial S (fun _ => 1)).roots.sort
    rw [hp, Polynomial.roots_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  · intro hall
    have hex (n : ℕ) : ∃ u : Fin (Fintype.card I) → ℕ → ℝ,
        ∀ k, HasNoiseExpansion (fun t => r t k) (u k) n := by
      obtain ⟨d, hd, _, _, _⟩ :=
        diagonal_mass_normalization A m a b hA hm hb n (hall n).1 (hall n).2
      obtain ⟨u, hu, _⟩ :=
        ordered_symmetric_expansions G d hGsymm (ordered_leading_symm hGsymm hd) n hd
      exact ⟨u, fun k => (hu k).1⟩
    choose u hu using hex
    let w := fun k j => u j k j
    refine ⟨w, fun k j hj => ?_, fun k n => ?_⟩
    · exact ordered_noise_coefficients_agree (hu j k) (hv k).1 j (le_min le_rfl hj)
    · obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hrem⟩ := hu n k
      refine ⟨f, hf, C, δ, hC, hδ, hδ₁, fun t ht htδ => ?_⟩
      have hsum : (∑ j ∈ Finset.range (n + 1), t ^ j • w k j) =
          ∑ j ∈ Finset.range (n + 1), t ^ j • u n k j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [show w k j = u n k j from
          ordered_noise_coefficients_agree (hu j k) (hu n k) j (le_min le_rfl hle)]
      rw [hsum]
      exact hrem t ht htδ

end EyringKramer.Multiwell.Hierarchy
