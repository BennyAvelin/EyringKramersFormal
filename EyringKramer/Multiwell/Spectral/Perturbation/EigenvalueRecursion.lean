/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Network.Schur
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EigenvalueRecursion
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Geometry.Neighborhoods
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import EyringKramer.Multiwell.Spectral.Perturbation.PencilSpectrum
import EyringKramer.Multiwell.Spectral.Perturbation.SimpleEigenvalue
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-! # Singular-pencil recursion and analytic polynomial lifts -/

public section

open Matrix

namespace EyringKramer.Multiwell.Spectral

private theorem recursion_range_iff {I : Type*} [Fintype I]
    (B : Matrix I I ℝ) (hB : B.IsSymm) (ψ : I → ℝ)
    (hker : ∀ x : I → ℝ, B *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ) (y : I → ℝ) :
    (∃ x : I → ℝ, B *ᵥ x = y) ↔ (∑ v, ψ v * y v) = 0 := by
  classical
  let T := Matrix.toEuclideanLin B
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hB)
  have hspan : T.ker = Submodule.span ℝ {WithLp.toLp 2 ψ} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change WithLp.toLp 2 (B *ᵥ WithLp.ofLp x) = WithLp.toLp 2 0 ↔
      ∃ a : ℝ, WithLp.toLp 2 (a • ψ) = x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (hker _).mp (WithLp.toLp_injective 2 hx)
      exact ⟨a, congrArg (WithLp.toLp 2) ha.symm⟩
    · rintro ⟨a, ha⟩
      have h := congrArg (fun z : EuclideanSpace ℝ I => WithLp.ofLp z) ha
      exact congrArg (WithLp.toLp 2) ((hker _).mpr ⟨a, h.symm⟩)
  have hrange : T.range = T.kerᗮ := by
    rw [T.orthogonal_ker, hT.adjoint_eq]
  have hy : (∃ x : I → ℝ, B *ᵥ x = y) ↔ WithLp.toLp 2 y ∈ T.range := by
    rw [LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨WithLp.toLp 2 x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨WithLp.ofLp x, congrArg WithLp.ofLp hx⟩
  rw [hy, hrange, hspan, Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, dotProduct]

set_option linter.unusedVariables false in
open Classical in
/-- The leading singular pencil has the Kron-extended eigenline as its kernel, and its range
is the Euclidean orthogonal complement of that line. -/
theorem Perturbation.recursion_kernel_range {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
    let I := FreeVertex G D
    let Vh := slowVertices G A D h
    let Vr := relayVertices G A D h
    let g₀ := fun e : ↥G.E => saddleLeading e.val
    let X₀ := groundedLaplacian G D g₀
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    ∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
    let S₀ := kronReduction G A D h X₀ hR
    ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
      (hroots : (pencilPolynomial S₀ (fun v : ↥Vh => m₀ v.val)).roots.card =
        Fintype.card ↥Vh)
      (k : Fin (Fintype.card ↥Vh)),
    let ν₀ : Fin (Fintype.card ↥Vh) → ℝ :=
      fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
    ∀ (hsimple : ∀ j : Fin (Fintype.card ↥Vh), ν₀ j = ν₀ k → j = k) (φ : ↥Vh → ℝ),
      (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 →
      S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
      let ψ₀ := kronExtension G A D h X₀ hR φ
      (∀ x : I → ℝ, (C 0 - ν₀ k • M 0) *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀) ∧
        (∀ y : I → ℝ,
          (∃ x : I → ℝ, (C 0 - ν₀ k • M 0) *ᵥ x = y) ↔
          (∑ v, ψ₀ v * y v) = 0) := by
  intro I Vh Vr g₀ X₀ m₀ C M hR S₀ hsym hM hroots k ν₀ hsimple φ hnorm heig ψ₀
  let E := kronExtension G A D h X₀ hR
  let B := C 0 - ν₀ k • M 0
  let Bslow := S₀ - ν₀ k • diagonal (fun v : ↥Vh => m₀ v.val)
  have hC : C 0 = X₀ := by
    have hc := coefficient_matrices_eq G A D h Q F p hp
    exact (hc.1 0).symm.trans hc.2.1
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  have hslow : Vh.Nonempty := ⟨v.val, v.property⟩
  have hfree : Nonempty I := ⟨v.val⟩
  have hm := (mass_expansion G A D h hh hD hne hdepth hslow Q).1
  have hmSlow (x : I → ℝ) (w : ↥Vh) : (M 0 *ᵥ x) w.val = m₀ w.val * x w.val := by
    rw [show (M 0 *ᵥ x) w.val = _ from mulVec_diagonal _ _ _, hm.1]
  have hmRelay (x : I → ℝ) (w : ↥Vr) : (M 0 *ᵥ x) w.val = 0 := by
    rw [show (M 0 *ᵥ x) w.val = _ from mulVec_diagonal _ _ _, hm.2.1 w 0, zero_mul]
  obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A h hh
  have hconductance (ε : Noise) (e : ↥G.E) :
      ∃ c, IsSaddleConductance (N.box e.val) ε c :=
    (saddleConductance_existsUnique (N.box e.val) ε).1.exists
  choose κ hκ using hconductance
  obtain ⟨_, hγ, _, _, _, _, _, hbox⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨_, hrows, _, _, _⟩ := schur G A D h _ _ (mul_pos two_pos hγ) X₀ hbox
  have hE (u : ↥Vh → ℝ) (w : ↥Vh) : E u w.val = u w :=
    kronExtension_apply_slow G A D h X₀ hR u w
  have hKron (u : ↥Vh → ℝ) :
      (∀ w : ↥Vh, (X₀ *ᵥ E u) w.val = (S₀ *ᵥ u) w) ∧
        (∀ w : ↥Vr, (X₀ *ᵥ E u) w.val = 0) := hrows u
  have hslowEq (u : ↥Vh → ℝ) :
      Bslow *ᵥ u = 0 ↔ S₀ *ᵥ u = ν₀ k • (fun w : ↥Vh => m₀ w.val * u w) := by
    have hdiag : diagonal (fun w : ↥Vh => m₀ w.val) *ᵥ u =
        (fun w : ↥Vh => m₀ w.val * u w) := funext (mulVec_diagonal _ _)
    dsimp only [Bslow]
    rw [sub_mulVec, smul_mulVec, sub_eq_zero, hdiag]
  -- Invert the relay block on the difference with the Kron extension.
  have hextend (x : I → ℝ) (hx : B *ᵥ x = 0) : x = E (fun w => x w.val) := by
    let z := x - E (fun w => x w.val)
    have hzSlow (w : ↥Vh) : z w.val = 0 := by
      change x w.val - E (fun w => x w.val) w.val = 0
      rw [hE, sub_self]
    have hzRelay (w : ↥Vr) : (X₀ *ᵥ z) w.val = 0 := by
      have hrow := congrFun hx w.val
      change ((C 0 - ν₀ k • M 0) *ᵥ x) w.val = 0 at hrow
      rw [sub_mulVec, smul_mulVec, hC, Pi.sub_apply, Pi.smul_apply, hmRelay, smul_zero,
        sub_zero] at hrow
      change (X₀ *ᵥ (x - E (fun w => x w.val))) w.val = 0
      rw [mulVec_sub, Pi.sub_apply, hrow, (hKron (fun w => x w.val)).2 w, sub_zero]
    have hrr : relayBlock G A D h X₀ *ᵥ (fun w : ↥Vr => z w.val) = 0 := by
      funext w
      change (∑ j : ↥Vr, X₀ w.val j.val * z j.val) = 0
      rw [← hzRelay w]
      change (∑ j : ↥Vr, X₀ w.val j.val * z j.val) = ∑ j : I, X₀ w.val j * z j
      rw [← Finset.sum_subtype Vr (fun _ => Iff.rfl) (fun j => X₀ w.val j * z j)]
      apply Finset.sum_subset (Finset.subset_univ Vr)
      intro j _ hj
      have hjSlow : j ∈ Vh := by
        by_contra hn
        exact hj ((mem_relayVertices_iff G A D h j).mpr hn)
      rw [hzSlow ⟨j, hjSlow⟩, mul_zero]
    have hz : (fun w : ↥Vr => z w.val) = 0 :=
      mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hR) (hrr.trans (mulVec_zero _).symm)
    funext w
    apply sub_eq_zero.mp
    by_cases hw : w ∈ Vh
    · exact hzSlow ⟨w, hw⟩
    · exact congrFun hz ⟨w, (mem_relayVertices_iff G A D h w).mpr hw⟩
  have hBext (u : ↥Vh → ℝ) : B *ᵥ E u = 0 ↔ Bslow *ᵥ u = 0 := by
    have hs (w : ↥Vh) : (B *ᵥ E u) w.val = (Bslow *ᵥ u) w := by
      simp only [B, Bslow, sub_mulVec, smul_mulVec, hC, Pi.sub_apply, Pi.smul_apply,
        hmSlow, hE, (hKron u).1, mulVec_diagonal]
    refine ⟨fun hx => funext fun w => (hs w).symm.trans (congrFun hx w.val), ?_⟩
    intro hx
    funext w
    by_cases hw : w ∈ Vh
    · exact (hs ⟨w, hw⟩).trans (congrFun hx ⟨w, hw⟩)
    · let r : ↥Vr := ⟨w, (mem_relayVertices_iff G A D h w).mpr hw⟩
      change (B *ᵥ E u) r.val = 0
      simp only [B, sub_mulVec, smul_mulVec, hC, Pi.sub_apply, Pi.smul_apply,
        (hKron u).2 r, hmRelay, smul_zero, sub_zero]
  have hsimpleIndex := pencil_simple_index S₀ (fun w : ↥Vh => m₀ w.val) hsym hM hroots k
  have hdim := hsimpleIndex.2.mp (hsimpleIndex.1.mp hsimple)
  have hφ : Bslow *ᵥ φ = 0 := (hslowEq φ).mpr heig
  have hφne : φ ≠ 0 := by
    intro hz
    simp only [hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_ne_one] at hnorm
  have hspan : LinearMap.ker Bslow.toLin' = Submodule.span ℝ {φ} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim (LinearMap.mem_ker.mpr hφ) hφne
  have hker (x : I → ℝ) : B *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀ := by
    constructor
    · intro hx
      let u : ↥Vh → ℝ := fun w => x w.val
      have hxu : x = E u := hextend x hx
      have hu : u ∈ LinearMap.ker Bslow.toLin' :=
        LinearMap.mem_ker.mpr ((hBext u).mp (hxu ▸ hx))
      rw [hspan, Submodule.mem_span_singleton] at hu
      obtain ⟨a, ha⟩ := hu
      refine ⟨a, ?_⟩
      rw [hxu, ← ha]
      change E (a • φ) = a • E φ
      funext w
      by_cases hw : w ∈ slowVertices G A D h
      · simp only [E, kronExtension, Pi.smul_apply, dite_eq_left hw]
      · simp only [E, kronExtension, Pi.smul_apply, dite_eq_right hw, mulVec_smul, smul_neg]
    · rintro ⟨a, rfl⟩
      rw [mulVec_smul, show B *ᵥ ψ₀ = 0 from (hBext φ).mpr hφ, smul_zero]
  have hB : B.IsSymm := by
    change (C 0 - ν₀ k • M 0).IsSymm
    rw [hC]
    exact hbox.1.sub ((isSymm_diagonal _).smul (ν₀ k))
  exact ⟨hker, recursion_range_iff B hB ψ₀ hker⟩

open Classical in
private noncomputable def recursionScalar {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ψ₀ : I → ℝ) (n : ℕ)
    (a : ℕ → ℝ) (v : ℕ → I → ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 n, ∑ q, ψ₀ q * (C j *ᵥ v (n - j)) q) -
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
        a i * ∑ q, ψ₀ q * (M j *ᵥ v l) q

open Classical in
private noncomputable def recursionForcing {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (n : ℕ) (a : ℕ → ℝ) (v : ℕ → I → ℝ) : I → ℝ :=
  -(∑ j ∈ Finset.Icc 1 n, C j *ᵥ v (n - j)) +
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
        a i • (M j *ᵥ v l)

open Classical in
private noncomputable def recursionRhs {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (n : ℕ) (a : ℕ → ℝ) (v : ℕ → I → ℝ) : I → ℝ :=
  -(∑ j ∈ Finset.Icc 1 n, C j *ᵥ v (n - j)) +
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
        a i • (M j *ᵥ v l)

private theorem recursion_rhs_split {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (n : ℕ) (hn : 0 < n)
    (a : ℕ → ℝ) (v : ℕ → I → ℝ) :
    recursionRhs C M n a v = recursionForcing C M n a v + a n • (M 0 *ᵥ v 0) := by
  classical
  have hlast : (∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ (Finset.range n).filter (fun l => n + j + l = n),
        a n • (M j *ᵥ v l)) = a n • (M 0 *ᵥ v 0) := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · intro l hl hl0
        have := (Finset.mem_filter.mp hl).2
        omega
      · simp only [Finset.mem_filter, Finset.mem_range, add_zero, and_true]
        exact fun h => (h hn).elim
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro l hl
      have := (Finset.mem_filter.mp hl).2
      omega
    · simp
  unfold recursionRhs recursionForcing
  rw [Finset.sum_range_succ, hlast, add_assoc]

private theorem recursion_forcing_dot {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ψ₀ : I → ℝ) (n : ℕ)
    (a : ℕ → ℝ) (v : ℕ → I → ℝ) :
    ψ₀ ⬝ᵥ recursionForcing C M n a v = -recursionScalar C M ψ₀ n a v := by
  classical
  simp only [recursionForcing, dotProduct_add, dotProduct_neg,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simp only [recursionScalar, dotProduct]
  ring

private theorem recursion_solvable {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ν₀ : ℝ) (ψ₀ : I → ℝ)
    (hrange : ∀ y : I → ℝ, (∃ x, (C 0 - ν₀ • M 0) *ᵥ x = y) ↔ ψ₀ ⬝ᵥ y = 0)
    (hnorm : ψ₀ ⬝ᵥ (M 0 *ᵥ ψ₀) = 1)
    (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) (v : ℕ → I → ℝ) (hv : v 0 = ψ₀) :
    (∃ x, (C 0 - ν₀ • M 0) *ᵥ x = recursionRhs C M n a v) ↔
      a n = recursionScalar C M ψ₀ n a v := by
  rw [hrange, recursion_rhs_split C M n hn, hv, dotProduct_add,
    recursion_forcing_dot, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  exact ⟨fun h => by linarith only [h], fun h => by rw [h, neg_add_cancel]⟩

private theorem recursion_gauge_unique {I : Type*} [Fintype I]
    (B M₀ : Matrix I I ℝ) (ψ₀ : I → ℝ)
    (hker : ∀ x : I → ℝ, B *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀)
    (hnorm : ψ₀ ⬝ᵥ (M₀ *ᵥ ψ₀) = 1)
    (y x z : I → ℝ) (hx : B *ᵥ x = y) (hz : B *ᵥ z = y)
    (hgx : ψ₀ ⬝ᵥ (M₀ *ᵥ x) = 0) (hgz : ψ₀ ⬝ᵥ (M₀ *ᵥ z) = 0) : x = z := by
  have hd : B *ᵥ (x - z) = 0 := by rw [mulVec_sub, hx, hz, sub_self]
  obtain ⟨t, ht⟩ := (hker _).mp hd
  have hg : ψ₀ ⬝ᵥ (M₀ *ᵥ (x - z)) = 0 := by
    rw [mulVec_sub, dotProduct_sub, hgx, hgz, sub_self]
  rw [ht, mulVec_smul, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hg
  exact sub_eq_zero.mp (ht.trans (by rw [hg, zero_smul]))

private theorem recursion_gauge_exists {I : Type*} [Fintype I]
    (B M₀ : Matrix I I ℝ) (ψ₀ : I → ℝ) (hker : B *ᵥ ψ₀ = 0)
    (hnorm : ψ₀ ⬝ᵥ (M₀ *ᵥ ψ₀) = 1)
    (y : I → ℝ) (hy : ∃ x, B *ᵥ x = y) :
    ∃ x, B *ᵥ x = y ∧ ψ₀ ⬝ᵥ (M₀ *ᵥ x) = 0 := by
  obtain ⟨z, hz⟩ := hy
  refine ⟨z - (ψ₀ ⬝ᵥ (M₀ *ᵥ z)) • ψ₀, ?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul, hker, smul_zero, sub_zero, hz]
  · rw [mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, hnorm,
      smul_eq_mul, mul_one, sub_self]

private theorem recursion_forcing_congr {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (n : ℕ) (a b : ℕ → ℝ) (v w : ℕ → I → ℝ)
    (ha : ∀ i, i < n → a i = b i) (hv : ∀ i, i < n → v i = w i) :
    recursionForcing C M n a v = recursionForcing C M n b w := by
  classical
  unfold recursionForcing
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hv (n - j) (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l hl
    rw [ha i (Finset.mem_range.mp hi), hv l (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)]

private theorem recursion_scalar_congr {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ψ₀ : I → ℝ) (n : ℕ)
    (a b : ℕ → ℝ) (v w : ℕ → I → ℝ)
    (ha : ∀ i, i < n → a i = b i) (hv : ∀ i, i < n → v i = w i) :
    recursionScalar C M ψ₀ n a v = recursionScalar C M ψ₀ n b w := by
  apply neg_injective
  rw [← recursion_forcing_dot, ← recursion_forcing_dot,
    recursion_forcing_congr C M n a b v w ha hv]

/-- Finite jets need only satisfy the vector equation and gauge: solvability supplies the
scalar equation, and induction identifies both jets with the full recursion. -/
private theorem recursion_finite_jet_unique {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ν₀ : ℝ) (ψ₀ : I → ℝ)
    (hker : ∀ x : I → ℝ,
      (C 0 - ν₀ • M 0) *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀)
    (hrange : ∀ y : I → ℝ,
      (∃ x, (C 0 - ν₀ • M 0) *ᵥ x = y) ↔ ψ₀ ⬝ᵥ y = 0)
    (hnorm : ψ₀ ⬝ᵥ (M 0 *ᵥ ψ₀) = 1)
    (a b : ℕ → ℝ) (v w : ℕ → I → ℝ)
    (hrec : EigenvalueRecursion C M ν₀ ψ₀ b w)
    (ha₀ : a 0 = ν₀) (hv₀ : v 0 = ψ₀) (N : ℕ)
    (hjet : ∀ n, 0 < n → n ≤ N →
      (C 0 - ν₀ • M 0) *ᵥ v n = recursionRhs C M n a v ∧
        ψ₀ ⬝ᵥ (M 0 *ᵥ v n) = 0) :
    ∀ n, n ≤ N → a n = b n ∧ v n = w n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN
    by_cases hn : n = 0
    · subst n
      exact ⟨ha₀.trans hrec.1.symm, hv₀.trans hrec.2.1.symm⟩
    have hn' := Nat.pos_of_ne_zero hn
    have hprev (i : ℕ) (hi : i < n) := ih i hi (Nat.le_trans hi.le hnN)
    obtain ⟨heq, hgauge⟩ := hjet n hn' hnN
    have ha : a n = b n := by
      have hs := (recursion_solvable C M ν₀ ψ₀ hrange hnorm n hn' a v hv₀).mp
        ⟨v n, heq⟩
      exact hs.trans ((recursion_scalar_congr C M ψ₀ n a b v w
        (fun i hi => (hprev i hi).1) (fun i hi => (hprev i hi).2)).trans
          (hrec.2.2 n hn').1.symm)
    refine ⟨ha, ?_⟩
    apply recursion_gauge_unique (C 0 - ν₀ • M 0) (M 0) ψ₀ hker hnorm
      (recursionRhs C M n a v) _ _ heq _ hgauge (hrec.2.2 n hn').2.2
    rw [(hrec.2.2 n hn').2.1]
    change recursionRhs C M n b w = recursionRhs C M n a v
    rw [recursion_rhs_split C M n hn', recursion_rhs_split C M n hn',
      recursion_forcing_congr C M n a b v w
        (fun i hi => (hprev i hi).1) (fun i hi => (hprev i hi).2),
      ha, (hprev 0 hn').2]

private theorem recursion_induction {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ν₀ : ℝ) (ψ₀ : I → ℝ)
    (hker : ∀ x : I → ℝ,
      (C 0 - ν₀ • M 0) *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀)
    (hrange : ∀ y : I → ℝ,
      (∃ x, (C 0 - ν₀ • M 0) *ᵥ x = y) ↔ ψ₀ ⬝ᵥ y = 0)
    (hnorm : ψ₀ ⬝ᵥ (M 0 *ᵥ ψ₀) = 1) :
    ∃ z : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M ν₀ ψ₀ z.1 z.2 ∧
      ∀ z' : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M ν₀ ψ₀ z'.1 z'.2 → z' = z := by
  classical
  have hψ : (C 0 - ν₀ • M 0) *ᵥ ψ₀ = 0 := (hker _).mpr ⟨1, (one_smul _ _).symm⟩
  have hsolve (n : ℕ) (a : ℕ → ℝ) (v : ℕ → I → ℝ) :
      ∃ x, (C 0 - ν₀ • M 0) *ᵥ x = recursionForcing C M n a v +
          recursionScalar C M ψ₀ n a v • (M 0 *ᵥ ψ₀) ∧
        ψ₀ ⬝ᵥ (M 0 *ᵥ x) = 0 := by
    apply recursion_gauge_exists _ (M 0) ψ₀ hψ hnorm
    apply (hrange _).mpr
    rw [dotProduct_add, recursion_forcing_dot, dotProduct_smul, hnorm,
      smul_eq_mul, mul_one, neg_add_cancel]
  choose solve hsolve using hsolve
  let step (n : ℕ) (past : ∀ i, i < n → ℝ × (I → ℝ)) : ℝ × (I → ℝ) :=
    if n = 0 then (ν₀, ψ₀) else
      let a := fun i => if hi : i < n then (past i hi).1 else 0
      let v := fun i => if hi : i < n then (past i hi).2 else 0
      (recursionScalar C M ψ₀ n a v, solve n a v)
  let w : ℕ → ℝ × (I → ℝ) := fun n => Nat.strongRecOn n step
  have hw (n : ℕ) : w n = step n (fun i _ => w i) := Nat.strongRecOn_eq step n
  have hw₀ : w 0 = (ν₀, ψ₀) := by rw [hw]; simp only [step, ite_eq_left rfl]
  have hrec : EigenvalueRecursion C M ν₀ ψ₀ (fun n => (w n).1) (fun n => (w n).2) := by
    refine ⟨congrArg Prod.fst hw₀, congrArg Prod.snd hw₀, ?_⟩
    intro n hn
    let a := fun i => if hi : i < n then (w i).1 else 0
    let v := fun i => if hi : i < n then (w i).2 else 0
    have ha (i : ℕ) (hi : i < n) : a i = (w i).1 := dite_eq_left hi
    have hv (i : ℕ) (hi : i < n) : v i = (w i).2 := dite_eq_left hi
    have hstep : w n = (recursionScalar C M ψ₀ n a v, solve n a v) := by
      rw [hw]
      exact ite_eq_right (Nat.ne_of_gt hn)
    have hs := recursion_scalar_congr C M ψ₀ n a (fun i => (w i).1)
      v (fun i => (w i).2) ha hv
    have hf := recursion_forcing_congr C M n a (fun i => (w i).1)
      v (fun i => (w i).2) ha hv
    have heq : (w n).1 = recursionScalar C M ψ₀ n (fun i => (w i).1)
        (fun i => (w i).2) := (congrArg Prod.fst hstep).trans hs
    refine ⟨heq, ?_, ?_⟩
    · change (C 0 - ν₀ • M 0) *ᵥ (w n).2 =
        recursionRhs C M n (fun i => (w i).1) (fun i => (w i).2)
      rw [recursion_rhs_split C M n hn, heq, congrArg Prod.snd hw₀,
        congrArg Prod.snd hstep]
      exact (hsolve n a v).1.trans (by rw [hf, hs])
    · change ψ₀ ⬝ᵥ (M 0 *ᵥ (w n).2) = 0
      rw [congrArg Prod.snd hstep]
      exact (hsolve n a v).2
  refine ⟨⟨fun n => (w n).1, fun n => (w n).2⟩, hrec, ?_⟩
  intro z hz
  have heq (n : ℕ) : z.1 n = (w n).1 ∧ z.2 n = (w n).2 :=
    recursion_finite_jet_unique C M ν₀ ψ₀ hker hrange hnorm z.1 (fun i => (w i).1)
      z.2 (fun i => (w i).2) hrec hz.1 hz.2.1 n
      (fun i hi _ => ⟨(hz.2.2 i hi).2.1, (hz.2.2 i hi).2.2⟩) n le_rfl
  exact Prod.ext (funext fun n => (heq n).1) (funext fun n => (heq n).2)

open Classical in
/-- The leading diagonal mass pairing of a Kron extension is its slow mass pairing. -/
private theorem recursion_kron_mass_pairing {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (X : FreeMatrix G D)
    (hR : IsUnit (relayBlock G A D h X).det) (φ : SlowVertex G A D h → ℝ)
    (m : FreeVertex G D → ℝ) (hm : ∀ w : RelayVertex G A D h, m w.val = 0) :
    let ψ := kronExtension G A D h X hR φ
    ψ ⬝ᵥ (Matrix.diagonal m *ᵥ ψ) =
      ∑ w : SlowVertex G A D h, m w.val * (φ w * φ w) := by
  intro ψ
  calc
    _ = ∑ w ∈ slowVertices G A D h, ψ w * (Matrix.diagonal m *ᵥ ψ) w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have hr := (mem_relayVertices_iff G A D h w).mpr hw
      rw [Matrix.mulVec_diagonal, hm ⟨w, hr⟩, zero_mul, mul_zero]
    _ = _ := by
      rw [Finset.sum_subtype (slowVertices G A D h) (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro w _
      have hψ : ψ w.val = φ w := kronExtension_apply_slow G A D h X hR φ w
      rw [Matrix.mulVec_diagonal, hψ]
      ring

set_option linter.unusedVariables false in
open Classical in
/-- The normalized singular-pencil recursion has a unique solution, and its scalar equation
is exactly the solvability condition for the vector equation. -/
theorem Perturbation.recursion_exists_unique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
    let I := FreeVertex G D
    let Vh := slowVertices G A D h
    let Vr := relayVertices G A D h
    let g₀ := fun e : ↥G.E => saddleLeading e.val
    let X₀ := groundedLaplacian G D g₀
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    ∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
    let S₀ := kronReduction G A D h X₀ hR
    ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
      (hroots : (pencilPolynomial S₀ (fun v : ↥Vh => m₀ v.val)).roots.card =
        Fintype.card ↥Vh)
      (k : Fin (Fintype.card ↥Vh)),
    let ν₀ : Fin (Fintype.card ↥Vh) → ℝ :=
      fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
    ∀ (hsimple : ∀ j : Fin (Fintype.card ↥Vh), ν₀ j = ν₀ k → j = k) (φ : ↥Vh → ℝ),
      (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 →
      S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
      let ψ₀ := kronExtension G A D h X₀ hR φ
      (∃ z : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M (ν₀ k) ψ₀ z.1 z.2 ∧
        (∀ z' : (ℕ → ℝ) × (ℕ → I → ℝ),
          EigenvalueRecursion C M (ν₀ k) ψ₀ z'.1 z'.2 → z' = z)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (a : ℕ → ℝ) (v : ℕ → I → ℝ), v 0 = ψ₀ →
        ((∃ x : I → ℝ, (C 0 - ν₀ k • M 0) *ᵥ x =
          -(∑ j ∈ Finset.Icc 1 n, C j *ᵥ v (n - j)) +
            ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
                a i • (M j *ᵥ v l)) ↔
          a n = (∑ j ∈ Finset.Icc 1 n, ∑ q, ψ₀ q * (C j *ᵥ v (n - j)) q) -
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
              ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
                a i * ∑ q, ψ₀ q * (M j *ᵥ v l) q) := by
  intro I Vh Vr g₀ X₀ m₀ C M hR S₀ hsym hM hroots k ν₀ hsimple φ hnorm heig ψ₀
  obtain ⟨hker, hrange⟩ := Perturbation.recursion_kernel_range G A D h hh hD hne
    hdepth Q F p hp hR hsym hM hroots k hsimple φ hnorm heig
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  have hslow : Vh.Nonempty := ⟨v.val, v.property⟩
  have hm := (mass_expansion G A D h hh hD hne hdepth hslow Q).1
  have hmass : ψ₀ ⬝ᵥ (M 0 *ᵥ ψ₀) = 1 := by
    refine (recursion_kron_mass_pairing G A D h X₀ hR φ
      (fun w => clusterMassCoeff A h (G.vertex_cluster w.val.val w.val.property) Q 0)
      (fun w => hm.2.1 w 0)).trans ?_
    simpa only [hm.1] using hnorm
  exact ⟨recursion_induction C M (ν₀ k) ψ₀ hker hrange hmass,
    fun n hn a v hv => recursion_solvable C M (ν₀ k) ψ₀ hrange hmass n hn a v hv⟩

open scoped Matrix.Norms.Elementwise ContDiff in
/-- Entrywise regularity of the relay inverse used by both analytic lift constructions. -/
private theorem recursion_relay_inverse_contDiffAt {I : Type*} [Fintype I] [DecidableEq I]
    (X : ℝ → Matrix I I ℝ) (t : ℝ)
    (hX : ∀ i j, ContDiffAt ℝ ω (fun z => X z i j) t)
    (hR : IsUnit (X t).det) (i j : I) :
    ContDiffAt ℝ ω (fun z => (X z)⁻¹ i j) t := by
  have hdet : ContDiffAt ℝ ω (fun z => (X z).det) t :=
    ContDiffAt.matrix_det hX
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hdet.inv (isUnit_iff_ne_zero.mp hR)).mul
    (ContDiffAt.matrix_adjugate hX i j)

open scoped Matrix.Norms.Elementwise ContDiff in
/-- The Kron extension of an analytic slow vector has an analytic representative
on any interval where the relay determinant is a unit. -/
private theorem recursion_analytic_kron_lift {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ)
    (X : ℝ → FreeMatrix G D) (φ : ℝ → SlowVertex G A D h → ℝ) (r : ℝ)
    (hX : AnalyticOnNhd ℝ X (Set.Ioo (-r) r))
    (hφ : AnalyticOnNhd ℝ φ (Set.Ioo (-r) r))
    (hR : ∀ t, |t| < r → IsUnit ((X t).submatrix
      (fun v : RelayVertex G A D h => v.val)
      (fun v : RelayVertex G A D h => v.val)).det) :
    ∃ u : ℝ → FreeVertex G D → ℝ,
      AnalyticOnNhd ℝ u (Set.Ioo (-r) r) ∧
        ∀ t (ht : |t| < r), u t = kronExtension G A D h (X t) (hR t ht) (φ t) := by
  classical
  let s : SlowVertex G A D h → FreeVertex G D := Subtype.val
  let q : RelayVertex G A D h → FreeVertex G D := Subtype.val
  let u (t : ℝ) (v : FreeVertex G D) :=
    if hv : v ∈ slowVertices G A D h then φ t ⟨v, hv⟩
    else -(((X t).submatrix q q)⁻¹ *ᵥ
      ((X t).submatrix q s *ᵥ φ t)) ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩
  refine ⟨u, ?_, fun _ _ => rfl⟩
  intro t ht
  have hC (i j : FreeVertex G D) : ContDiffAt ℝ ω (fun z => X z i j) t :=
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hX t ht) i) j).contDiffAt
  have hV (i : SlowVertex G A D h) : ContDiffAt ℝ ω (fun z => φ z i) t :=
    (analyticAt_pi_iff.mp (hφ t ht) i).contDiffAt
  have hinv (i j) : ContDiffAt ℝ ω
      (fun z => ((X z).submatrix q q)⁻¹ i j) t :=
    recursion_relay_inverse_contDiffAt (fun z => (X z).submatrix q q) t
      (fun i j => hC (q i) (q j)) (hR t (abs_lt.mpr ht)) i j
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro v
  by_cases hv : v ∈ slowVertices G A D h
  · simpa only [u, dite_eq_left hv] using hV ⟨v, hv⟩
  · simp only [u, dite_eq_right hv, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    exact (ContDiffAt.sum fun i _ => (hinv _ i).mul
      (ContDiffAt.sum fun j _ => (hC (q i) (s j)).mul (hV j))).neg

open scoped ContDiff in
/-- Dividing by the leading mass pairing gives an analytic eigenvector with initial value `ψ₀`
and pairing `ψ₀ ⬝ᵥ (M₀ *ᵥ u t) = 1` on a smaller two-sided interval. -/
private theorem recursion_analytic_gauge {I : Type*} [Fintype I]
    (X M : ℝ → Matrix I I ℝ) (M₀ : Matrix I I ℝ) (ψ₀ : I → ℝ)
    (ell : ℝ → ℝ) (w : ℝ → I → ℝ) (r : ℝ) (hr : 0 < r)
    (hw : AnalyticOnNhd ℝ w (Set.Ioo (-r) r))
    (heig : ∀ t, |t| < r → X t *ᵥ w t = ell t • (M t *ᵥ w t))
    (hnorm : ψ₀ ⬝ᵥ (M₀ *ᵥ ψ₀) = 1)
    (a : ℝ) (ha : a ≠ 0) (hw₀ : w 0 = a • ψ₀) :
    ∃ (δ : ℝ) (u : ℝ → I → ℝ), 0 < δ ∧ δ ≤ r ∧
      AnalyticOnNhd ℝ u (Set.Ioo (-δ) δ) ∧ u 0 = ψ₀ ∧
        ∀ t, |t| < δ → X t *ᵥ u t = ell t • (M t *ᵥ u t) ∧
          ψ₀ ⬝ᵥ (M₀ *ᵥ u t) = 1 := by
  classical
  let pairing (t : ℝ) := ψ₀ ⬝ᵥ (M₀ *ᵥ w t)
  have hp (t : ℝ) (ht : t ∈ Set.Ioo (-r) r) : AnalyticAt ℝ pairing t := by
    have hv (i : I) : ContDiffAt ℝ ω (fun z => w z i) t :=
      (analyticAt_pi_iff.mp (hw t ht) i).contDiffAt
    apply ContDiffAt.analyticAt
    change ContDiffAt ℝ ω (fun z => ∑ i, ψ₀ i * ∑ j, M₀ i j * w z j) t
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
      (ContDiffAt.sum fun j _ => contDiffAt_const.mul (hv j))
  have hp₀ : pairing 0 = a := by
    change ψ₀ ⬝ᵥ (M₀ *ᵥ w 0) = a
    rw [hw₀, mulVec_smul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hpne : pairing 0 ≠ 0 := hp₀ ▸ ha
  obtain ⟨η, hη, hηne⟩ := Metric.eventually_nhds_iff.mp
    ((hp 0 ⟨neg_lt_zero.mpr hr, hr⟩).continuousAt.eventually_ne hpne)
  let δ := min r η
  have hδ : 0 < δ := lt_min hr hη
  have hlocal (t : ℝ) (ht : |t| < δ) : pairing t ≠ 0 :=
    hηne (by simpa only [Real.dist_eq, sub_zero] using ht.trans_le (min_le_right r η))
  let u := fun t => (pairing t)⁻¹ • w t
  refine ⟨δ, u, hδ, min_le_left r η, ?_, ?_, ?_⟩
  · intro t ht
    have htr : t ∈ Set.Ioo (-r) r :=
      abs_lt.mp ((abs_lt.mpr ht).trans_le (min_le_left r η))
    exact ((hp t htr).inv (hlocal t (abs_lt.mpr ht))).smul (hw t htr)
  · change (pairing 0)⁻¹ • w 0 = ψ₀
    rw [hp₀, hw₀, smul_smul, inv_mul_cancel₀ ha, one_smul]
  · intro t ht
    have htr := ht.trans_le (min_le_left r η)
    constructor
    · change X t *ᵥ ((pairing t)⁻¹ • w t) =
        ell t • (M t *ᵥ ((pairing t)⁻¹ • w t))
      rw [mulVec_smul, mulVec_smul, heig t htr, smul_comm]
    · change ψ₀ ⬝ᵥ (M₀ *ᵥ ((pairing t)⁻¹ • w t)) = 1
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (hlocal t ht)

private theorem recursion_jet_mul (f g : ℝ → ℝ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    iteratedDeriv n (fun t => f t * g t) 0 / (n.factorial : ℝ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℝ)) *
          (iteratedDeriv (n - i) g 0 / ((n - i).factorial : ℝ)) := by
  change iteratedDeriv n (f * g) 0 / _ = _
  rw [← (hf.mul hg).coeff_taylorSeries_eq_iteratedDeriv_div n,
    TauCeti.taylorSeries_mul hf hg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [hf.coeff_taylorSeries_eq_iteratedDeriv_div,
    hg.coeff_taylorSeries_eq_iteratedDeriv_div]

private theorem recursion_truncation_jet {I : Type*}
    (C : ℕ → Matrix I I ℝ) (N n : ℕ) (hn : n ≤ N) (i j : I) :
    iteratedDeriv n
      (fun t : ℝ => (∑ k ∈ Finset.range (N + 1), t ^ k • C k) i j) 0 /
        (n.factorial : ℝ) = C n i j := by
  classical
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [iteratedDeriv_fun_sum (fun k _ => by fun_prop)]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single n]
  · rw [ite_eq_left rfl,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · intro k _ hkn
    rw [ite_eq_right (Ne.symm hkn), Nat.cast_zero, zero_mul]
  · intro hnmem
    exact (hnmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim

private theorem recursion_truncation_mulVec_jet {I : Type*} [Fintype I]
    (C : ℕ → Matrix I I ℝ) (u : ℝ → I → ℝ) (hu : AnalyticAt ℝ u 0)
    (N n : ℕ) (hn : n ≤ N) (i : I) :
    iteratedDeriv n
      (fun t : ℝ => ((∑ k ∈ Finset.range (N + 1), t ^ k • C k) *ᵥ u t) i) 0 /
        (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (C j *ᵥ fun v => iteratedDeriv (n - j) (fun t => u t v) 0 /
          ((n - j).factorial : ℝ)) i := by
  classical
  let CT (t : ℝ) := ∑ k ∈ Finset.range (N + 1), t ^ k • C k
  have hC (v : I) : AnalyticAt ℝ (fun t => CT t i v) 0 := by
    apply ContDiffAt.analyticAt
    simp only [CT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hU (v : I) := analyticAt_pi_iff.mp hu v
  calc
    _ = ∑ v : I, ∑ j ∈ Finset.range (n + 1),
        (iteratedDeriv j (fun t => CT t i v) 0 / (j.factorial : ℝ)) *
          (iteratedDeriv (n - j) (fun t => u t v) 0 / ((n - j).factorial : ℝ)) := by
      change iteratedDeriv n (fun t => ∑ v, CT t i v * u t v) 0 / _ = _
      rw [iteratedDeriv_fun_sum (fun v _ => (hC v).contDiffAt.mul (hU v).contDiffAt),
        Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ =>
        recursion_jet_mul (fun t => CT t i v) (fun t => u t v) (hC v) (hU v) n
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hjN := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
      simp only [CT, recursion_truncation_jet C N j hjN]
      rfl

open scoped ContDiff Topology in
private theorem recursion_analytic_coefficient_equation {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ell : ℝ → ℝ) (u : ℝ → I → ℝ)
    (N : ℕ) (r : ℝ) (hr : 0 < r)
    (hell : AnalyticAt ℝ ell 0) (hu : AnalyticAt ℝ u 0)
    (heig : ∀ t : ℝ, |t| < r →
      (∑ j ∈ Finset.range (N + 1), t ^ j • C j) *ᵥ u t =
        ell t • ((∑ j ∈ Finset.range (N + 1), t ^ j • M j) *ᵥ u t)) :
    let a := fun n => iteratedDeriv n ell 0 / (n.factorial : ℝ)
    let v := fun n i => iteratedDeriv n (fun t => u t i) 0 / (n.factorial : ℝ)
    ∀ n, n ≤ N →
      (∑ j ∈ Finset.range (n + 1), C j *ᵥ v (n - j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
          a i • (M j *ᵥ v (n - i - j)) := by
  classical
  intro a v n hn
  let CT (t : ℝ) := ∑ j ∈ Finset.range (N + 1), t ^ j • C j
  let MT (t : ℝ) := ∑ j ∈ Finset.range (N + 1), t ^ j • M j
  have hMTu (q : I) : AnalyticAt ℝ (fun t => (MT t *ᵥ u t) q) 0 := by
    apply ContDiffAt.analyticAt
    have hU (i : I) : ContDiffAt ℝ ω (fun t => u t i) 0 :=
      (analyticAt_pi_iff.mp hu i).contDiffAt
    change ContDiffAt ℝ ω (fun t => ∑ i, MT t q i * u t i) 0
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.mul _ (hU i)
    simp only [MT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < r :=
    Metric.eventually_nhds_iff.mpr ⟨r, hr, fun t ht => by
      simpa only [Real.dist_eq, sub_zero] using ht⟩
  funext q
  have heq : (fun t => (CT t *ᵥ u t) q) =ᶠ[𝓝 0]
      (fun t => ell t * (MT t *ᵥ u t) q) :=
    hnear.mono fun t ht => congrFun (heig t ht) q
  have hj := congrArg (fun z : ℝ => z / (n.factorial : ℝ)) (heq.iteratedDeriv_eq n)
  rw [recursion_truncation_mulVec_jet C u hu N n hn q,
    recursion_jet_mul ell (fun t => (MT t *ᵥ u t) q) hell (hMTu q) n] at hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hj]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show iteratedDeriv (n - i) (fun t => (MT t *ᵥ u t) q) 0 /
      ((n - i).factorial : ℝ) = _ from
    recursion_truncation_mulVec_jet M u hu N (n - i) ((Nat.sub_le n i).trans hn) q,
    Finset.mul_sum]

private theorem recursion_convolution_split {I : Type*} [Fintype I]
    (M : ℕ → Matrix I I ℝ) (a : ℕ → ℝ) (v : ℕ → I → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
      a i • (M j *ᵥ v (n - i - j))) =
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
            a i • (M j *ᵥ v l)) + a 0 • (M 0 *ᵥ v n) := by
  classical
  have hinner (i : ℕ) (hi : i ≤ n) :
      (∑ j ∈ Finset.range (n - i + 1), a i • (M j *ᵥ v (n - i - j))) =
        ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range (n + 1)).filter (fun l => i + j + l = n),
            a i • (M j *ᵥ v l) := by
    calc
      _ = ∑ j ∈ Finset.range (n - i + 1),
          ∑ l ∈ (Finset.range (n + 1)).filter (fun l => i + j + l = n),
            a i • (M j *ᵥ v l) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        symm
        apply Finset.sum_eq_single (n - i - j)
        · intro l hl hne
          have hl' := (Finset.mem_filter.mp hl).2
          omega
        · intro hnmem
          apply (hnmem _).elim
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        apply Finset.sum_eq_zero
        intro l hl
        have hj' : ¬ j < n - i + 1 := by simpa only [Finset.mem_range] using hj
        have hl' := (Finset.mem_filter.mp hl).2
        omega
  have hlast : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      if i + j + n = n then a i • (M j *ᵥ v n) else 0) = a 0 • (M 0 *ᵥ v n) := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp only [zero_add, ite_true]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (by omega)]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  have hsplit (i j : ℕ) :
      (∑ l ∈ (Finset.range (n + 1)).filter (fun l => i + j + l = n),
        a i • (M j *ᵥ v l)) =
      (∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
        a i • (M j *ᵥ v l)) +
      (if i + j + n = n then a i • (M j *ᵥ v n) else 0) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_range_succ]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l => i + j + l = n),
          a i • (M j *ᵥ v l) :=
      Finset.sum_congr rfl fun i hi =>
        hinner i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by simp only [hsplit, Finset.sum_add_distrib, hlast]

private theorem recursion_coefficient_to_rhs {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (a : ℕ → ℝ) (v : ℕ → I → ℝ) (n : ℕ)
    (hcoeff : (∑ j ∈ Finset.range (n + 1), C j *ᵥ v (n - j)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        a i • (M j *ᵥ v (n - i - j))) :
    (C 0 - a 0 • M 0) *ᵥ v n = recursionRhs C M n a v := by
  classical
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : 0 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc, not_and]
    omega
  rw [recursion_convolution_split] at hcoeff
  conv at hcoeff =>
    lhs
    rw [hrange, Finset.sum_insert hzero, Nat.sub_zero]
  rw [sub_mulVec, smul_mulVec]
  unfold recursionRhs
  calc
    _ = (C 0 *ᵥ v n + ∑ j ∈ Finset.Icc 1 n, C j *ᵥ v (n - j)) -
        ((∑ j ∈ Finset.Icc 1 n, C j *ᵥ v (n - j)) + a 0 • (M 0 *ᵥ v n)) := by abel
    _ = _ := by rw [hcoeff]; abel

open scoped Topology ContDiff in
private theorem recursion_analytic_gauge_jet {I : Type*} [Fintype I]
    (M₀ : Matrix I I ℝ) (ψ₀ : I → ℝ) (u : ℝ → I → ℝ)
    (hu : AnalyticAt ℝ u 0)
    (hgauge : ∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ ⬝ᵥ (M₀ *ᵥ u t) = 1)
    (n : ℕ) (hn : 0 < n) :
    ψ₀ ⬝ᵥ (M₀ *ᵥ fun v => iteratedDeriv n (fun t => u t v) 0 /
      (n.factorial : ℝ)) = 0 := by
  classical
  have hU (v : I) : ContDiffAt ℝ n (fun t => u t v) 0 :=
    (analyticAt_pi_iff.mp hu v).contDiffAt
  have heq : (fun t => ψ₀ ⬝ᵥ (M₀ *ᵥ u t)) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := hgauge
  have hder := heq.iteratedDeriv_eq n
  simp only [dotProduct, mulVec] at hder ⊢
  have houter (i : I) : ContDiffAt ℝ n
      (fun t => ψ₀ i * ∑ j, M₀ i j * u t j) 0 :=
    contDiffAt_const.mul (ContDiffAt.sum fun j _ => contDiffAt_const.mul (hU j))
  rw [iteratedDeriv_fun_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => houter i)] at hder
  simp only [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hU j)),
    iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hn)] at hder
  have hdiv := congrArg (fun z : ℝ => z / (n.factorial : ℝ)) hder
  simp only [Finset.sum_div, mul_div_assoc, zero_div] at hdiv
  exact hdiv

open scoped Topology in
/-- Any analytic normalized eigenpair of a polynomial truncation realizes the unique
singular-pencil recursion through the truncation order, in both scalar and vector components. -/
private theorem recursion_analytic_jet_identification {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ν₀ : ℝ) (ψ₀ : I → ℝ)
    (hker : ∀ x : I → ℝ,
      (C 0 - ν₀ • M 0) *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀)
    (hrange : ∀ y : I → ℝ,
      (∃ x, (C 0 - ν₀ • M 0) *ᵥ x = y) ↔ ψ₀ ⬝ᵥ y = 0)
    (hnorm : ψ₀ ⬝ᵥ (M 0 *ᵥ ψ₀) = 1)
    (z : (ℕ → ℝ) × (ℕ → I → ℝ)) (hz : EigenvalueRecursion C M ν₀ ψ₀ z.1 z.2)
    (N : ℕ) (r : ℝ) (hr : 0 < r) (ell : ℝ → ℝ) (u : ℝ → I → ℝ)
    (hell : AnalyticAt ℝ ell 0) (hu : AnalyticAt ℝ u 0)
    (hell₀ : ell 0 = ν₀) (hu₀ : u 0 = ψ₀)
    (heig : ∀ t : ℝ, |t| < r →
      (∑ j ∈ Finset.range (N + 1), t ^ j • C j) *ᵥ u t =
        ell t • ((∑ j ∈ Finset.range (N + 1), t ^ j • M j) *ᵥ u t))
    (hgauge : ∀ t : ℝ, |t| < r → ψ₀ ⬝ᵥ (M 0 *ᵥ u t) = 1) :
    ∀ n : ℕ, n ≤ N → iteratedDeriv n ell 0 / (n.factorial : ℝ) = z.1 n ∧
      ∀ v : I, iteratedDeriv n (fun t => u t v) 0 / (n.factorial : ℝ) = z.2 n v := by
  let a := fun n => iteratedDeriv n ell 0 / (n.factorial : ℝ)
  let v := fun n i => iteratedDeriv n (fun t => u t i) 0 / (n.factorial : ℝ)
  have ha₀ : a 0 = ν₀ := by
    simpa only [a, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hell₀
  have hv₀ : v 0 = ψ₀ := by
    simpa only [v, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hu₀
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < r :=
    Metric.eventually_nhds_iff.mpr ⟨r, hr, fun t ht => by
      simpa only [Real.dist_eq, sub_zero] using ht⟩
  have hjet (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
      (C 0 - ν₀ • M 0) *ᵥ v n = recursionRhs C M n a v ∧
        ψ₀ ⬝ᵥ (M 0 *ᵥ v n) = 0 := by
    constructor
    · rw [← ha₀]
      exact recursion_coefficient_to_rhs C M a v n
        (recursion_analytic_coefficient_equation C M ell u N r hr hell hu heig n hnN)
    · exact recursion_analytic_gauge_jet (M 0) ψ₀ u hu
        (hnear.mono fun t ht => hgauge t ht) n hn
  intro n hn
  have h := recursion_finite_jet_unique C M ν₀ ψ₀ hker hrange hnorm
    a z.1 v z.2 hz ha₀ hv₀ N hjet n hn
  exact ⟨h.1, fun i => congrFun h.2 i⟩

open scoped Matrix.Norms.Elementwise Topology in
/-- An ordered eigenvalue that is simple at zero has a local analytic branch agreeing
with the same ordered eigenvalue nearby, with an analytic eigenvector nonzero at zero. -/
private theorem recursion_simple_local_branch {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (r : ℝ) (hr : 0 < r)
    (hA : AnalyticOnNhd ℝ A (Set.Ioo (-r) r))
    (hsym : ∀ t, |t| < r → (A t).IsSymm)
    (hzero : (A 0).IsSymm) (k : Fin (Fintype.card I))
    (hsimple : ∀ j, Perturbation.orderedEigenvalue (A 0) hzero j =
      Perturbation.orderedEigenvalue (A 0) hzero k → j = k) :
    ∃ (δ : ℝ) (ell : ℝ → ℝ) (u : ℝ → I → ℝ), 0 < δ ∧ δ < r ∧
      AnalyticOnNhd ℝ ell (Set.Ioo (-δ) δ) ∧
      AnalyticOnNhd ℝ u (Set.Ioo (-δ) δ) ∧
      ell 0 = Perturbation.orderedEigenvalue (A 0) hzero k ∧ u 0 ≠ 0 ∧
      ∀ t, |t| < δ → ∃ ht : |t| < r,
        A t *ᵥ u t = ell t • u t ∧
          ell t = Perturbation.orderedEigenvalue (A t) (hsym t ht) k := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := I) (n := I)).trans
    LinearMap.toContinuousLinearMap
  have hcont : ContinuousAt (fun t => ‖L (A t)‖) 0 :=
    (L.toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp
      (hA 0 ⟨neg_lt_zero.mpr hr, hr⟩).continuousAt).norm
  obtain ⟨b, hb, hbound⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually_lt continuousAt_const (lt_add_one _))
  let bar := min r b / 2
  have hbar : 0 < bar := half_pos (lt_min hr hb)
  have hbarR : bar < r := (half_lt_self (lt_min hr hb)).trans_le (min_le_left r b)
  have hbarB : bar < b := (half_lt_self (lt_min hr hb)).trans_le (min_le_right r b)
  have hactual (t : ℝ) (ht : t ∈ Set.Ioc 0 bar) : (A t).IsSymm :=
    hsym t (by rw [abs_of_pos ht.1]; exact ht.2.trans_lt hbarR)
  have happrox (N : ℕ) (t : ℝ) (_ht : t ∈ Set.Ioc 0 bar) (_htr : t < r) :
      ‖(Matrix.toEuclideanLin (A t - A t)).toContinuousLinearMap‖ ≤ 0 * t ^ (N + 1) := by
    simp only [sub_self, map_zero, norm_zero, zero_mul, le_refl]
  have hbounded : ∃ B : ℝ, ∀ t : ℝ, t ∈ Set.Ioc 0 bar →
      ‖(Matrix.toEuclideanLin (A t)).toContinuousLinearMap‖ ≤ B := by
    refine ⟨‖L (A 0)‖ + 1, fun t ht => le_of_lt (hbound ?_)⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2.trans_lt hbarB
  obtain ⟨_, δ, ell, u, _, hbranch, _⟩ :=
    (Perturbation.simple_eigenvalue A (A 0) bar hbar hactual hzero
      (fun _ => A) (fun _ => r) (fun _ => 0) (fun _ => hr) (fun _ => hsym)
      (fun _ => hA) (fun _ => rfl) happrox hbounded).2 k hsimple
  obtain ⟨hδ, hδr, hell, hu, hell₀, hlocal⟩ := hbranch 0
  have h₀ := hlocal 0 (by simpa only [abs_zero] using hδ)
  refine ⟨δ 0, ell 0, u 0, hδ, hδr, hell, hu, hell₀, h₀.2.2.1, ?_⟩
  intro t ht
  obtain ⟨htr, heig, _, hread⟩ := hlocal t ht
  exact ⟨htr, heig, hread⟩

private theorem recursion_kron_eigenpair {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h γ Γ : ℝ) (hγ : 0 < γ)
    (X : FreeMatrix G D) (hX : X ∈ matrixBox γ Γ)
    (hR : IsUnit (X.submatrix
      (fun v : RelayVertex G A D h => v.val)
      (fun v : RelayVertex G A D h => v.val)).det)
    (m : FreeVertex G D → ℝ)
    (hm : ∀ v : RelayVertex G A D h, m v.val = 0)
    (ν : ℝ) (φ : SlowVertex G A D h → ℝ)
    (heig : kronReduction G A D h X hR *ᵥ φ =
      ν • (fun v : SlowVertex G A D h => m v.val * φ v)) :
    X *ᵥ kronExtension G A D h X hR φ =
      ν • (Matrix.diagonal m *ᵥ kronExtension G A D h X hR φ) := by
  classical
  obtain ⟨_, hrows, _⟩ := schur_factorization G A D h γ Γ hγ X hX
  funext v
  by_cases hv : v ∈ slowVertices G A D h
  · let w : SlowVertex G A D h := ⟨v, hv⟩
    change (X *ᵥ kronExtension G A D h X hR φ) w.val =
      ν * (Matrix.diagonal m *ᵥ kronExtension G A D h X hR φ) w.val
    rw [(hrows φ).1 w, congrFun heig w, Matrix.mulVec_diagonal,
      kronExtension_apply_slow G A D h X hR φ w]
    rfl
  · let w : RelayVertex G A D h := ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩
    change (X *ᵥ kronExtension G A D h X hR φ) w.val =
      ν * (Matrix.diagonal m *ᵥ kronExtension G A D h X hR φ) w.val
    rw [(hrows φ).2 w, Matrix.mulVec_diagonal, hm w, zero_mul, mul_zero]

open scoped Matrix.Norms.Elementwise in
/-- A nonzero analytic reduced eigenvector lifts to a full eigenvector and admits the
normalization required by the recursion, using the leading kernel and mass pairing. -/
private theorem recursion_normalized_kron_branch {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h γ Γ : ℝ) (hγ : 0 < γ)
    (X : ℝ → FreeMatrix G D) (m : ℝ → FreeVertex G D → ℝ)
    (ell : ℝ → ℝ) (φ : ℝ → SlowVertex G A D h → ℝ)
    (M₀ : FreeMatrix G D) (ψ₀ : FreeVertex G D → ℝ) (r : ℝ) (hr : 0 < r)
    (hX : AnalyticOnNhd ℝ X (Set.Ioo (-r) r))
    (hφ : AnalyticOnNhd ℝ φ (Set.Ioo (-r) r)) (hφ₀ : φ 0 ≠ 0)
    (hbox : ∀ t, |t| < r → X t ∈ matrixBox γ Γ)
    (hR : ∀ t, |t| < r → IsUnit ((X t).submatrix
      (fun v : RelayVertex G A D h => v.val)
      (fun v : RelayVertex G A D h => v.val)).det)
    (hm : ∀ t, |t| < r → ∀ v : RelayVertex G A D h, m t v.val = 0)
    (heig : ∀ t (ht : |t| < r), kronReduction G A D h (X t) (hR t ht) *ᵥ φ t =
      ell t • (fun v : SlowVertex G A D h => m t v.val * φ t v))
    (hM₀ : Matrix.diagonal (m 0) = M₀)
    (hker : ∀ x : FreeVertex G D → ℝ,
      (X 0 - ell 0 • M₀) *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀)
    (hnorm : ψ₀ ⬝ᵥ (M₀ *ᵥ ψ₀) = 1) :
    ∃ (δ : ℝ) (u : ℝ → FreeVertex G D → ℝ), 0 < δ ∧ δ ≤ r ∧
      AnalyticOnNhd ℝ u (Set.Ioo (-δ) δ) ∧ u 0 = ψ₀ ∧
      ∀ t, |t| < δ → X t *ᵥ u t = ell t • (Matrix.diagonal (m t) *ᵥ u t) ∧
        ψ₀ ⬝ᵥ (M₀ *ᵥ u t) = 1 := by
  classical
  obtain ⟨w, hw, hweq⟩ := recursion_analytic_kron_lift G A D h X φ r hX hφ hR
  have hfull (t : ℝ) (ht : |t| < r) :
      X t *ᵥ w t = ell t • (Matrix.diagonal (m t) *ᵥ w t) := by
    rw [hweq t ht]
    exact recursion_kron_eigenpair G A D h γ Γ hγ (X t) (hbox t ht)
      (hR t ht) (m t) (hm t ht) (ell t) (φ t) (heig t ht)
  have ht₀ : |(0 : ℝ)| < r := by simpa only [abs_zero] using hr
  have hkernel : (X 0 - ell 0 • M₀) *ᵥ w 0 = 0 := by
    rw [sub_mulVec, smul_mulVec, sub_eq_zero, ← hM₀]
    exact hfull 0 ht₀
  obtain ⟨a, ha⟩ := (hker (w 0)).mp hkernel
  have hane : a ≠ 0 := by
    intro hz
    have hwzero : w 0 = 0 := by rw [ha, hz, zero_smul]
    apply hφ₀
    funext v
    have hslow := kronExtension_apply_slow G A D h (X 0) (hR 0 ht₀) (φ 0) v
    rw [← hweq 0 ht₀, hwzero] at hslow
    exact hslow.symm
  exact recursion_analytic_gauge X (fun t => Matrix.diagonal (m t)) M₀ ψ₀ ell w r hr
    hw hfull hnorm a hane ha

set_option linter.unusedVariables false in
open Set in
open scoped Matrix.Norms.Elementwise ContDiff in
/-- The simple reduced branch lifts analytically and realizes the unique recursion jets. -/
theorem Perturbation.recursion_analytic_lift {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ) (hh : h <
    L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h) (Q : ∀ m :
    ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) (F : ∀ e : ↥G.E, SaddleFrame e.val) (p
    : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ) (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
    let I := FreeVertex G D;
    let Vh := slowVertices G A D h;
    let Vr := relayVertices G A D h;
    let g₀ := fun e : ↥G.E => saddleLeading e.val;
    let X₀ := groundedLaplacian G D g₀;
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property);
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e)
        n);
    let M := fun n => Matrix.diagonal fun v : I => clusterMassCoeff A h (G.vertex_cluster
        v.val.val v.val.property) Q n;
    let CT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • C n;
    let MT := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (N + 1), t ^ n • M n;
    ∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
    let S₀ := kronReduction G A D h X₀ hR;
    ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val) (hroots : (pencilPolynomial S₀ (fun v :
        ↥Vh => m₀ v.val)).roots.card = Fintype.card ↥Vh) (k : Fin (Fintype.card ↥Vh)),
    let ν₀ : Fin (Fintype.card ↥Vh) → ℝ := fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀
        v.val) hsym hM hroots j;
    ∀ (hsimple : ∀ j : Fin (Fintype.card ↥Vh), ν₀ j = ν₀ k → j = k) (φ : ↥Vh → ℝ), (∑ v : ↥Vh,
        m₀ v.val * (φ v * φ v)) = 1 → S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
    let ψ₀ := kronExtension G A D h X₀ hR φ;
    ∃ z : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M (ν₀ k) ψ₀ z.1 z.2 ∧ (∀ z' : (ℕ → ℝ) ×
        (ℕ → I → ℝ), EigenvalueRecursion C M (ν₀ k) ψ₀ z'.1 z'.2 → z' = z) ∧ ∀ N : ℕ, 1 ≤ N → ∃
        δ : ℝ, 0 < δ ∧ ∃ (ell : ℝ → ℝ) (u : ℝ → I → ℝ), AnalyticOnNhd ℝ ell (Ioo (-δ) δ) ∧
        AnalyticOnNhd ℝ u (Ioo (-δ) δ) ∧ ell 0 = ν₀ k ∧ u 0 = ψ₀ ∧ (∀ t : ℝ, |t| < δ → CT N t *ᵥ
        u t = ell t • (MT N t *ᵥ u t) ∧ (∑ v, ψ₀ v * (M 0 *ᵥ u t) v) = 1 ∧ ∃ (hRN : IsUnit ((CT
        N t).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det),
    let ST := kronReduction G A D h (CT N t) hRN;
    let mT := fun v : ↥Vh => MT N t v.val v.val;
    ∃ (hST : ST.IsSymm) (hmT : ∀ v, 0 < mT v) (hrT : (pencilPolynomial ST mT).roots.card =
        Fintype.card ↥Vh), ell t = pencilEigenvalue ST mT hST hmT hrT k) ∧ ∀ n : ℕ, n ≤ N →
        iteratedDeriv n ell 0 / (n.factorial : ℝ) = z.1 n ∧ ∀ v : I, iteratedDeriv n (fun t => u
        t v) 0 / (n.factorial : ℝ) = z.2 n v := by
  classical
  intro I Vh Vr g₀ X₀ m₀ C M CT MT hR S₀ hsym hM hroots k ν₀ hsimple φ hnorm heig ψ₀
  obtain ⟨z, hz, huniq⟩ :=
    (Perturbation.recursion_exists_unique G A D h hh hD hne hdepth Q F p hp
      hR hsym hM hroots k hsimple φ hnorm heig).1
  obtain ⟨hker, hrange⟩ := Perturbation.recursion_kernel_range G A D h hh hD hne
    hdepth Q F p hp hR hsym hM hroots k hsimple φ hnorm heig
  refine ⟨z, hz, huniq, ?_⟩
  intro N hN
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  have hslow : Vh.Nonempty := ⟨v.val, v.property⟩
  have hfree : Nonempty I := ⟨v.val⟩
  obtain ⟨B⟩ := Geometry.exists_saddle_neighborhoods A h hh
  have hconductance (ε : Noise) (e : ↥G.E) :
      ∃ c, IsSaddleConductance (B.box e.val) ε c :=
    (saddleConductance_existsUnique (B.box e.val) ε).1.exists
  choose κ hκ using hconductance
  let γ := pencilGamma G D (conductanceBound G κ)
  let Γ := pencilBigGamma G D (conductanceBound G κ)
  have hγ : 0 < γ := (matrix_bounds G A D h hh hD hne B κ hκ hfree).2.1
  obtain ⟨_, _, hwindows⟩ :=
    network_windows G A D h hh hD hne hdepth B κ hκ hslow Q F p hp
  obtain ⟨r, hr, _, hlocal⟩ := hwindows N
  have hbox (t : ℝ) (ht : |t| < r) : CT N t ∈ matrixBox γ Γ :=
    (hlocal t ht.le).1
  let s : ↥Vh → I := Subtype.val
  let q : ↥Vr → I := Subtype.val
  let SR (t : ℝ) := (CT N t).submatrix s s -
    (CT N t).submatrix s q * ((CT N t).submatrix q q)⁻¹ * (CT N t).submatrix q s
  let m (t : ℝ) (v : I) := MT N t v v
  let W (t : ℝ) := Matrix.diagonal fun v : ↥Vh => (Real.sqrt (m t v.val))⁻¹
  let AT (t : ℝ) := W t * SR t * W t
  have hRT (t : ℝ) (ht : |t| < r) : IsUnit ((CT N t).submatrix q q).det :=
    (schur_bounds G A D h γ Γ hγ (CT N t) (hbox t ht)).choose
  have hST (t : ℝ) (ht : |t| < r) : (SR t).IsSymm :=
    (schur_bounds G A D h γ Γ hγ (CT N t) (hbox t ht)).choose_spec.1.1
  have hmpos (t : ℝ) (ht : |t| < r) (v : ↥Vh) : 0 < m t v.val :=
    (pencil_constants G A D h hh hD hne B κ hκ hslow).1.trans_le
      ((hlocal t ht.le).2 v).1
  have hrootT (t : ℝ) (ht : |t| < r) :
      (pencilPolynomial (SR t) (fun v : ↥Vh => m t v.val)).roots.card =
        Fintype.card ↥Vh := by
    obtain ⟨_, _, _, _, _, _, _, hrootsT⟩ :=
      pencil_determinant_factorization (SR t) (fun v : ↥Vh => m t v.val)
        (hST t ht) (hmpos t ht)
    exact hrootsT
  have hATsym (t : ℝ) (ht : |t| < r) : (AT t).IsSymm :=
    (Perturbation.orderedEigenvalue_eq_pencilEigenvalue (SR t)
      (fun v : ↥Vh => m t v.val) (hST t ht) (hmpos t ht) (hrootT t ht)).choose
  have hpolyC (i j : I) (t : ℝ) : ContDiffAt ℝ ω (fun u => CT N u i j) t := by
    dsimp only [CT]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hpolyM (v : I) (t : ℝ) : ContDiffAt ℝ ω (fun u => m u v) t := by
    dsimp only [m, MT]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hAT : AnalyticOnNhd ℝ AT (Ioo (-r) r) := by
    intro t ht
    have ht' := abs_lt.mpr ht
    have hw (v : ↥Vh) : ContDiffAt ℝ ω
        (fun u => (Real.sqrt (m u v.val))⁻¹) t :=
      ((hpolyM v.val t).sqrt (hmpos t ht' v).ne').inv
        (Real.sqrt_pos.mpr (hmpos t ht' v)).ne'
    have hi (i j) : ContDiffAt ℝ ω
        (fun u => ((CT N u).submatrix q q)⁻¹ i j) t :=
      recursion_relay_inverse_contDiffAt (fun u => (CT N u).submatrix q q) t
        (fun i j => hpolyC (q i) (q j) t) (hRT t ht') i j
    have hwd (i j) : ContDiffAt ℝ ω (fun u => W u i j) t := by
      simp only [W, Matrix.diagonal_apply]
      split_ifs
      · exact hw i
      · exact contDiffAt_const
    have hs (i j) : ContDiffAt ℝ ω (fun u => SR u i j) t := by
      simp only [SR, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      exact (hpolyC (s i) (s j) t).sub (ContDiffAt.sum fun k _ =>
        (ContDiffAt.sum fun l _ => (hpolyC (s i) (q l) t).mul (hi l k)).mul
          (hpolyC (q k) (s j) t))
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    change ContDiffAt ℝ ω (fun u => ∑ k, (∑ l, W u i l * SR u l k) * W u k j) t
    exact ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun l _ => (hwd i l).mul (hs l k)).mul (hwd k j)
  have ht₀ : |(0 : ℝ)| < r := by simpa only [abs_zero] using hr
  have hCTzero : CT N 0 = X₀ := by
    have hz : CT N 0 = C 0 := by
      simp only [CT, Finset.sum_range_succ', pow_zero, one_smul, pow_succ,
        mul_zero, zero_smul, Finset.sum_const_zero, zero_add]
    exact hz.trans (coefficient_matrices_eq G A D h Q F p hp).2.1
  have hMTzero : MT N 0 = M 0 := by
    simp only [MT, Finset.sum_range_succ', pow_zero, one_smul, pow_succ,
      mul_zero, zero_smul, Finset.sum_const_zero, zero_add]
  have hmexp := (mass_expansion G A D h hh hD hne hdepth hslow Q).1
  have hmzero (v : I) : m 0 v = m₀ v := by
    dsimp only [m]
    rw [hMTzero]
    rw [show M 0 v v = clusterMassCoeff A h _ Q 0 from Matrix.diagonal_apply_eq _ v]
    exact hmexp.1 v
  have hSRzero : SR 0 = S₀ := by
    dsimp only [SR]
    rw [hCTzero]
    rfl
  have hread₀ (j) : Perturbation.orderedEigenvalue (AT 0) (hATsym 0 ht₀) j = ν₀ j := by
    have hz : AT 0 = (Matrix.diagonal fun v : ↥Vh => (Real.sqrt (m₀ v.val))⁻¹) * S₀ *
        (Matrix.diagonal fun v : ↥Vh => (Real.sqrt (m₀ v.val))⁻¹) := by
      simp only [AT, W, hmzero, hSRzero]
    obtain ⟨_, hread⟩ := Perturbation.orderedEigenvalue_eq_pencilEigenvalue
      S₀ (fun v => m₀ v.val) hsym hM hroots
    simpa only [hz] using hread j
  have hsimpleA (j) (hj : Perturbation.orderedEigenvalue (AT 0) (hATsym 0 ht₀) j =
      Perturbation.orderedEigenvalue (AT 0) (hATsym 0 ht₀) k) : j = k :=
    hsimple j (by simpa only [hread₀] using hj)
  obtain ⟨b, ell, uW, hb, hbr, hell, huW, hell₀, huW₀, hbranch⟩ :=
    recursion_simple_local_branch AT r hr hAT hATsym (hATsym 0 ht₀) k hsimpleA
  let φT (t : ℝ) := W t *ᵥ uW t
  have hφT : AnalyticOnNhd ℝ φT (Ioo (-b) b) := by
    intro t ht
    have htr := (abs_lt.mpr ht).trans hbr
    apply analyticAt_pi_iff.mpr
    intro v
    change AnalyticAt ℝ (fun z => (W z *ᵥ uW z) v) t
    simp only [W, Matrix.mulVec_diagonal]
    exact (((hpolyM v.val t).sqrt (hmpos t htr v).ne').inv
      (Real.sqrt_pos.mpr (hmpos t htr v)).ne').analyticAt.mul
        (analyticAt_pi_iff.mp (huW t ht) v)
  have hφT₀ : φT 0 ≠ 0 := by
    intro hzero
    apply huW₀
    funext v
    have hv := congrFun hzero v
    simp only [φT, W, Matrix.mulVec_diagonal, Pi.zero_apply] at hv
    exact (mul_eq_zero.mp hv).resolve_left
      (inv_ne_zero (Real.sqrt_pos.mpr (hmpos 0 ht₀ v)).ne')
  have hslowEig (t : ℝ) (ht : |t| < b) : SR t *ᵥ φT t =
      ell t • (fun v : ↥Vh => m t v.val * φT t v) := by
    obtain ⟨htr, he, _⟩ := hbranch t ht
    funext v
    let a := (Real.sqrt (m t v.val))⁻¹
    have hane : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hmpos t htr v)).ne'
    have hmass : m t v.val * a * a = 1 := by
      have hs := Real.sq_sqrt (hmpos t htr v).le
      calc
        _ = (Real.sqrt (m t v.val) * a) * (Real.sqrt (m t v.val) * a) := by
          nth_rw 1 [← hs]
          ring
        _ = 1 := by simp only [a, mul_inv_cancel₀
          (Real.sqrt_pos.mpr (hmpos t htr v)).ne', mul_one]
    have hv := congrFun he v
    change ((W t * SR t * W t) *ᵥ uW t) v = ell t * uW t v at hv
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hv
    apply mul_left_cancel₀ hane
    change a * (SR t *ᵥ φT t) v = a * (ell t * (m t v.val * φT t v))
    rw [hv]
    simp only [φT, W, Matrix.mulVec_diagonal]
    change ell t * uW t v = a * (ell t * (m t v.val * (a * uW t v)))
    calc
      _ = (m t v.val * a * a) * (ell t * uW t v) := by rw [hmass, one_mul]
      _ = _ := by ring
  have hMTdiag (t : ℝ) : MT N t = Matrix.diagonal (m t) := by
    have hd := (truncations_eq G A D h Q F p hp N t).2.1
    change MT N t = _ at hd
    change MT N t = Matrix.diagonal (fun v => MT N t v v)
    rw [hd]
    simp only [Matrix.diagonal_apply_eq]
    rfl
  have hmrelay (t : ℝ) (w : ↥Vr) : m t w.val = 0 := by
    have hd := (truncations_eq G A D h Q F p hp N t).2.2.2.1 w w.val
    exact hd.1
  have hmass : ψ₀ ⬝ᵥ (M 0 *ᵥ ψ₀) = 1 := by
    refine (recursion_kron_mass_pairing G A D h X₀ hR φ
      (fun w => clusterMassCoeff A h (G.vertex_cluster w.val.val w.val.property) Q 0)
      (fun w => hmexp.2.1 w 0)).trans ?_
    simpa only [hmexp.1] using hnorm
  have hellzero : ell 0 = ν₀ k := hell₀.trans (hread₀ k)
  have hXanalytic : AnalyticOnNhd ℝ (CT N) (Ioo (-b) b) := by
    intro t _
    exact (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hpolyC i j t).analyticAt
  have hMzero : Matrix.diagonal (m 0) = M 0 := by rw [← hMTdiag, hMTzero]
  have hkernel (x : I → ℝ) : (CT N 0 - ell 0 • M 0) *ᵥ x = 0 ↔
      ∃ a : ℝ, x = a • ψ₀ := by
    rw [hCTzero, hellzero]
    have hCzero : C 0 = X₀ := (coefficient_matrices_eq G A D h Q F p hp).2.1
    rw [← hCzero]
    exact hker x
  obtain ⟨δ, u, hδ, hδb, hu, hu₀, hfull⟩ :=
    recursion_normalized_kron_branch G A D h γ Γ hγ (CT N) m ell φT (M 0) ψ₀ b hb
      hXanalytic hφT hφT₀ (fun t ht => hbox t (ht.trans hbr))
      (fun t ht => hRT t (ht.trans hbr)) (fun t _ => hmrelay t)
      (fun t ht => hslowEig t ht) hMzero hkernel hmass
  have hsub : Ioo (-δ) δ ⊆ Ioo (-b) b := fun t ht =>
    abs_lt.mp ((abs_lt.mpr ht).trans_le hδb)
  have hellδ : AnalyticOnNhd ℝ ell (Ioo (-δ) δ) := hell.mono hsub
  have hfull' (t : ℝ) (ht : |t| < δ) :
      CT N t *ᵥ u t = ell t • (MT N t *ᵥ u t) := by
    rw [hMTdiag]
    exact (hfull t ht).1
  refine ⟨δ, hδ, ell, u, hellδ, hu, hellzero, hu₀, ?_, ?_⟩
  · intro t ht
    have htr := (ht.trans_le hδb).trans hbr
    refine ⟨hfull' t ht, (hfull t ht).2, hRT t htr, hST t htr, hmpos t htr,
      hrootT t htr, ?_⟩
    exact (hbranch t (ht.trans_le hδb)).choose_spec.2.trans
      ((Perturbation.orderedEigenvalue_eq_pencilEigenvalue (SR t)
        (fun v : ↥Vh => m t v.val) (hST t htr) (hmpos t htr) (hrootT t htr)).choose_spec k)
  · exact recursion_analytic_jet_identification C M (ν₀ k) ψ₀ hker hrange hmass z hz
      N δ hδ ell u (hellδ 0 ⟨neg_lt_zero.mpr hδ, hδ⟩)
      (hu 0 ⟨neg_lt_zero.mpr hδ, hδ⟩) hellzero hu₀ hfull' (fun t ht => (hfull t ht).2)

set_option linter.unusedVariables false in
open Set in
/-- The singular pencil determines a unique normalized recursion whose coefficients agree
with the Taylor coefficients of the analytic polynomial lifts. -/
theorem Perturbation.eigenvalue_recursion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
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
    ∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
    let S₀ := kronReduction G A D h X₀ hR
    ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
      (hroots : (pencilPolynomial S₀ (fun v : ↥Vh => m₀ v.val)).roots.card = Fintype.card ↥Vh)
      (k : Fin (Fintype.card ↥Vh)),
    let ν₀ : Fin (Fintype.card ↥Vh) → ℝ :=
      fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
    ∀ (hsimple : ∀ j : Fin (Fintype.card ↥Vh), ν₀ j = ν₀ k → j = k) (φ : ↥Vh → ℝ),
      (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 →
      S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
    let ψ₀ := kronExtension G A D h X₀ hR φ
    ((∀ x : I → ℝ, (C 0 - ν₀ k • M 0) *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • ψ₀) ∧
      (∀ y : I → ℝ,
        (∃ x : I → ℝ, (C 0 - ν₀ k • M 0) *ᵥ x = y) ↔ (∑ v, ψ₀ v * y v) = 0)) ∧
    ∃ z : (ℕ → ℝ) × (ℕ → I → ℝ),
      EigenvalueRecursion C M (ν₀ k) ψ₀ z.1 z.2 ∧
      (∀ z' : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M (ν₀ k) ψ₀ z'.1 z'.2 → z' = z) ∧
      (∀ (n : ℕ), 0 < n → ∀ (a : ℕ → ℝ) (v : ℕ → I → ℝ), v 0 = ψ₀ →
        ((∃ x : I → ℝ, (C 0 - ν₀ k • M 0) *ᵥ x =
          -(∑ j ∈ Finset.Icc 1 n, C j *ᵥ v (n - j)) +
            ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
                a i • (M j *ᵥ v l)) ↔
          a n = (∑ j ∈ Finset.Icc 1 n, ∑ q, ψ₀ q * (C j *ᵥ v (n - j)) q) -
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
              ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
                a i * ∑ q, ψ₀ q * (M j *ᵥ v l) q)) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ δ : ℝ, 0 < δ ∧ ∃ (ell : ℝ → ℝ) (u : ℝ → I → ℝ),
        AnalyticOnNhd ℝ ell (Ioo (-δ) δ) ∧ AnalyticOnNhd ℝ u (Ioo (-δ) δ) ∧
        ell 0 = ν₀ k ∧ u 0 = ψ₀ ∧
        (∀ t : ℝ, |t| < δ →
          CT N t *ᵥ u t = ell t • (MT N t *ᵥ u t) ∧ (∑ v, ψ₀ v * (M 0 *ᵥ u t) v) = 1 ∧
          ∃ (hRN : IsUnit ((CT N t).submatrix (fun v : ↥Vr => v.val)
            (fun v : ↥Vr => v.val)).det),
          let ST := kronReduction G A D h (CT N t) hRN
          let mT := fun v : ↥Vh => MT N t v.val v.val
          ∃ (hST : ST.IsSymm) (hmT : ∀ v, 0 < mT v)
            (hrT : (pencilPolynomial ST mT).roots.card = Fintype.card ↥Vh),
            ell t = pencilEigenvalue ST mT hST hmT hrT k) ∧
        ∀ n : ℕ, n ≤ N → iteratedDeriv n ell 0 / (n.factorial : ℝ) = z.1 n ∧
          ∀ v : I, iteratedDeriv n (fun t => u t v) 0 / (n.factorial : ℝ) = z.2 n v := by
  intro I Vh Vr g₀ X₀ m₀ C M CT MT hR S₀ hsym hM hroots k ν₀ hsimple φ hnorm heig ψ₀
  refine ⟨Perturbation.recursion_kernel_range G A D h hh hD hne hdepth Q F p hp
    hR hsym hM hroots k hsimple φ hnorm heig, ?_⟩
  obtain ⟨z, hz, huniq, hlift⟩ :=
    Perturbation.recursion_analytic_lift G A D h hh hD hne hdepth Q F p hp
      hR hsym hM hroots k hsimple φ hnorm heig
  exact ⟨z, hz, huniq,
    (Perturbation.recursion_exists_unique G A D h hh hD hne hdepth Q F p hp
      hR hsym hM hroots k hsimple φ hnorm heig).2, hlift⟩

end EyringKramer.Multiwell.Spectral
