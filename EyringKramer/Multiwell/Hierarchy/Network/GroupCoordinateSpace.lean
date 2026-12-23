/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Spectral.Network.EigenvalueScale
import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import EyringKramer.Multiwell.Spectral.Network.PencilRoots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-! # Mass-orthonormal coordinates on exact bottom groups -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The inverse-mass operator preserves the ungrounded group space, and square-root
mass scaling identifies this space with the orthogonal complement of scaled constants. -/
theorem exact_group_complement {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P)
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (m : ActiveChild D P b → ℝ) (hm : ∀ v, 0 < m v)
    (hS : (reducedStiffness D P b (normalizedMergerStiffness P ε κ) (hR P b)).IsSymm)
    (hG : groundChildren D P b = ∅)
    (hone : reducedStiffness D P b (normalizedMergerStiffness P ε κ) (hR P b) *ᵥ
      (fun _ => 1) = 0) :
    let X := groupSpace D P b m
    let S := reducedStiffness D P b (normalizedMergerStiffness P ε κ) (hR P b)
    let W := diagonal fun v => Real.sqrt (m v)
    (∀ x ∈ X, (fun v => (S *ᵥ x) v / m v) ∈ X) ∧
      (fun x => W *ᵥ x) '' (↑X : Set (ActiveChild D P b → ℝ)) =
        {y | dotProduct (fun v => Real.sqrt (m v)) y = 0} := by
  intro X S W
  have hsqrt (v) : Real.sqrt (m v) ≠ 0 := (Real.sqrt_pos.mpr (hm v)).ne'
  have hmean (x : ActiveChild D P b → ℝ) :
      x ∈ X ↔ (∑ v, m v * x v) = 0 := by
    change x ∈ groupSpace D P b m ↔ _
    rw [groupSpace, ite_eq_left hG, LinearMap.mem_ker]
    simp only [activeMassMean, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
  constructor
  · intro x _
    rw [hmean]
    have hsum : dotProduct (fun _ => 1) (S *ᵥ x) = 0 := by
      change S.IsSymm at hS
      change S *ᵥ (fun _ => 1) = 0 at hone
      rw [← hS.eq, dotProduct_transpose_mulVec, hone, dotProduct_zero]
    simpa only [dotProduct, one_mul, mul_div_cancel₀ _ (hm _).ne'] using hsum
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change dotProduct (fun v => Real.sqrt (m v)) (W *ᵥ x) = 0
      rw [dotProduct]
      simp only [W, mulVec_diagonal, ← mul_assoc, Real.mul_self_sqrt (hm _).le]
      exact (hmean x).mp hx
    · intro hy
      refine ⟨fun v => y v / Real.sqrt (m v), ?_, ?_⟩
      · change (fun v => y v / Real.sqrt (m v)) ∈ X
        rw [hmean]
        change (∑ v, Real.sqrt (m v) * y v) = 0 at hy
        convert hy using 1
        apply Finset.sum_congr rfl
        intro v _
        calc
          _ = Real.sqrt (m v) ^ 2 * (y v / Real.sqrt (m v)) :=
            congrArg (fun t => t * (y v / Real.sqrt (m v)))
              (Real.sq_sqrt (hm v).le).symm
          _ = _ := by field_simp
      · funext v
        simp only [W, mulVec_diagonal]
        exact mul_div_cancel₀ _ (hsqrt v)

open Classical in
/-- Positive eigenmodes give all coordinates of the exact mass complement. -/
private theorem exact_group_positive_basis {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P)
    (m : ActiveChild D P b → ℝ) (hm : ∀ v, 0 < m v)
    (S : Matrix (ActiveChild D P b) (ActiveChild D P b) ℝ)
    (hS : S.PosSemidef)
    (hkernel : ∀ x, S *ᵥ x = 0 ↔
      if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (e : (J → ℝ) ≃ₗ[ℝ] groupSpace D P b m) (ν : J → ℝ),
      (∀ j, 0 < ν j) ∧
      (∀ a c : J → ℝ, (∑ v, m v * (e a).val v * (e c).val v) = dotProduct a c) ∧
      (∀ a : J → ℝ, dotProduct (e a).val (S *ᵥ (e a).val) =
        ∑ j, ν j * a j ^ 2) ∧
      ((Spectral.pencilPolynomial S m).roots.filter (0 < ·)) =
        Finset.univ.val.map ν := by
  let X := groupSpace D P b m
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨ν, x, hν, heig, horth, hform⟩ :=
    Spectral.generalized_spectral_basis S m hsymm hm
  let N := Fin (Fintype.card (ActiveChild D P b))
  have hcoord (u : ActiveChild D P b → ℝ) (j : N) :
      x.equivFun u j = ∑ v, m v * x j v * u v := by
    let f : (ActiveChild D P b → ℝ) →ₗ[ℝ] ℝ :=
      ∑ v, (m v * x j v) • LinearMap.proj v
    have hf : f = (LinearMap.proj j).comp x.equivFun.toLinearMap := by
      apply x.ext
      intro k
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.equivFun_self, horth]
      exact if_congr eq_comm rfl rfl
    have he := LinearMap.congr_fun hf u
    simpa only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, LinearMap.comp_apply, LinearEquiv.coe_coe] using he.symm
  have hnonneg (j : N) : 0 ≤ ν j := by
    have hpos := hS.dotProduct_mulVec_nonneg (x j)
    have hp : dotProduct (x j) (fun v => m v * x j v) = 1 := by
      simpa only [dotProduct, mul_left_comm, ← mul_assoc, ite_true] using horth j j
    simpa only [star_trivial, heig, dotProduct_smul, hp, smul_eq_mul, mul_one] using hpos
  have hmem (j : N) (hj : 0 < ν j) : x j ∈ X := by
    by_cases hG : groundChildren D P b = ∅
    · have hone : S *ᵥ (fun _ => 1) = 0 := (hkernel _).mpr (by
        rw [ite_eq_left hG]
        exact ⟨1, fun _ => rfl⟩)
      have hp : ν j * dotProduct (fun _ => 1) (fun v => m v * x j v) = 0 := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← heig, ← hsymm.eq,
          dotProduct_transpose_mulVec, hone, dotProduct_zero]
      change x j ∈ groupSpace D P b m
      rw [groupSpace, ite_eq_left hG, LinearMap.mem_ker]
      simpa only [activeMassMean, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, dotProduct, one_mul] using
        (mul_eq_zero.mp hp).resolve_left hj.ne'
    · rw [show X = ⊤ from ite_eq_right hG]
      exact Submodule.mem_top
  have hzero (u : X) (j : N) (hj : ¬ 0 < ν j) : x.equivFun u.val j = 0 := by
    have hz : ν j = 0 := le_antisymm (not_lt.mp hj) (hnonneg j)
    have hxzero : S *ᵥ x j = 0 := by rw [heig, hz, zero_smul]
    by_cases hG : groundChildren D P b = ∅
    · obtain ⟨t, ht⟩ := (ite_eq_left hG ▸ (hkernel (x j)).mp hxzero)
      have hu : (∑ v, m v * u.val v) = 0 := by
        have hu := u.property
        change u.val ∈ groupSpace D P b m at hu
        rw [groupSpace, ite_eq_left hG, LinearMap.mem_ker] at hu
        simpa only [activeMassMean, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul] using hu
      rw [hcoord]
      simp_rw [ht]
      calc
        _ = t * ∑ v, m v * u.val v := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          ring
        _ = 0 := by rw [hu, mul_zero]
    · have hx := (hkernel (x j)).mp hxzero
      rw [ite_eq_right hG] at hx
      exact (x.ne_zero j hx).elim
  let J := {j : N // 0 < ν j}
  let lift := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : J → N)
  have hlpos (a : J → ℝ) (j : J) : lift a j.val = a j :=
    Subtype.val_injective.extend_apply a 0 j
  have hlneg (a : J → ℝ) (j : {j : N // ¬ 0 < ν j}) : lift a j.val = 0 :=
    Function.extend_val_apply' (p := fun k : N => 0 < ν k) (g := a) (j := 0) j.property
  have hlift (a : J → ℝ) : x.equivFun.symm (lift a) ∈ X := by
    rw [Module.Basis.equivFun_symm_apply]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : 0 < ν j
    · exact X.smul_mem _ (hmem j hj)
    · rw [hlneg a ⟨j, hj⟩, zero_smul]
      exact X.zero_mem
  let E : (J → ℝ) ≃ₗ[ℝ] X :=
    { toFun := fun a => ⟨x.equivFun.symm (lift a), hlift a⟩
      invFun := fun u j => x.equivFun u.val j.val
      left_inv := by
        intro a
        funext j
        simp only [LinearEquiv.apply_symm_apply, hlpos]
      right_inv := by
        intro u
        apply Subtype.ext
        apply x.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        funext j
        by_cases hj : 0 < ν j
        · exact hlpos _ ⟨j, hj⟩
        · exact (hlneg _ ⟨j, hj⟩).trans (hzero u j hj).symm
      map_add' := by
        intro a c
        apply Subtype.ext
        change x.equivFun.symm (lift (a + c)) =
          x.equivFun.symm (lift a) + x.equivFun.symm (lift c)
        rw [map_add, map_add]
      map_smul' := by
        intro t a
        apply Subtype.ext
        change x.equivFun.symm (lift (t • a)) = t • x.equivFun.symm (lift a)
        rw [map_smul, map_smul] }
  have hmass (a : J → ℝ) : (∑ v, m v * (E a).val v ^ 2) = ∑ j, a j ^ 2 := by
    change (∑ v, m v * x.equivFun.symm (lift a) v ^ 2) = _
    rw [(hform (lift a)).1]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < ν j)]
    simp only [hlpos, hlneg,
      zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_univ]) fun _ _ => rfl
  have hpair (a c : J → ℝ) :
      (∑ v, m v * (E a).val v * (E c).val v) = dotProduct a c := by
    have hsum := hmass (a + c)
    have ha := hmass a
    have hc := hmass c
    simp only [map_add, Submodule.coe_add, Pi.add_apply] at hsum
    have hexpand : (∑ v, m v * ((E a).val v + (E c).val v) ^ 2) =
        (∑ v, m v * (E a).val v ^ 2) + (∑ v, m v * (E c).val v ^ 2) +
          2 * ∑ v, m v * (E a).val v * (E c).val v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    have hexpand' : (∑ j, (a j + c j) ^ 2) =
        (∑ j, a j ^ 2) + (∑ j, c j ^ 2) + 2 * dotProduct a c := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexpand, hexpand', ha, hc] at hsum
    linarith only [hsum]
  have henergy (a : J → ℝ) : dotProduct (E a).val (S *ᵥ (E a).val) =
      ∑ j, ν j.val * a j ^ 2 := by
    change dotProduct (x.equivFun.symm (lift a)) (S *ᵥ x.equivFun.symm (lift a)) = _
    rw [(hform (lift a)).2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < ν j)]
    simp only [hlpos, hlneg,
      zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_univ]) fun _ _ => rfl
  obtain ⟨hr, hread⟩ := Spectral.pencil_eigenvalue_eq_of_basis S m hsymm hm ν x hν heig
  have hsort : (Spectral.pencilPolynomial S m).roots.sort (· ≤ ·) = List.ofFn ν := by
    apply List.ext_get
    · rw [Multiset.length_sort, List.length_ofFn, hr]
    · intro j hj hj'
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact hread ⟨j, by simpa only [List.length_ofFn] using hj'⟩
  have hroots : (Spectral.pencilPolynomial S m).roots = Finset.univ.val.map ν := by
    rw [Fin.univ_val_map, ← hsort, Multiset.sort_eq]
  refine ⟨J, inferInstance, inferInstance, E, (fun j => ν j.val),
    (fun j => j.property), hpair, henergy, ?_⟩
  rw [hroots, Multiset.filter_map]
  exact (Finset.univ_val_map_subtype_restrict ν (fun j : N => 0 < ν j)).symm

open Classical in
private theorem group_diagonal_scaled_roots {I : Type*} [Fintype I] [DecidableEq I]
    (ν : I → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Spectral.pencilPolynomial (a • diagonal ν) (fun _ => b)).roots =
      (Finset.univ.val.map ν).map (fun t => a / b * t) := by
  have hunit : (Spectral.pencilPolynomial (diagonal ν) (fun _ => 1)).roots =
      Finset.univ.val.map ν := by
    obtain ⟨_, _, _, _, hr, _⟩ := symmetric_pencil_roots (diagonal ν) (fun _ => 1)
      (isSymm_diagonal ν) (fun _ => zero_lt_one)
    simpa only [Real.sqrt_one, inv_one, diagonal_one, Matrix.one_mul, Matrix.mul_one,
      roots_charpoly_diagonal] using hr.symm
  have hscale := Spectral.network_pencil_rescale (diagonal ν) (fun _ => 1)
    a⁻¹ b⁻¹ (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')
  simp only [inv_inv] at hscale
  have hmass : b • (fun _ : I => (1 : ℝ)) = fun _ => b := by
    ext i
    exact mul_one b
  rw [hmass, inv_div_inv] at hscale
  rw [hscale, Polynomial.roots_C_mul _ (pow_ne_zero _ ha.ne')]
  have hroots := (Spectral.pencilPolynomial (diagonal ν) (fun _ => 1)).roots_comp_C_mul_X_add_C
    (b / a) 0 (isUnit_iff_ne_zero.mpr (div_ne_zero hb.ne' ha.ne'))
  simpa only [Polynomial.C_0, add_zero, Ring.inverse_eq_inv, inv_div, sub_zero, hunit]
    using hroots

open Classical in
/-- Reindex the positive group coordinates by their dimension and scale both pencil forms. -/
theorem exact_group_scaled_coordinate_basis {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P)
    (m : ActiveChild D P b → ℝ) (hm : ∀ v, 0 < m v)
    (S : Matrix (ActiveChild D P b) (ActiveChild D P b) ℝ)
    (hS : S.PosSemidef)
    (hkernel : ∀ x, S *ᵥ x = 0 ↔
      if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    let X := groupSpace D P b m
    let I := Fin (Module.finrank ℝ X)
    ∃ (e : (I → ℝ) ≃ₗ[ℝ] X) (C : Matrix I I ℝ), C.IsSymm ∧
      (∀ u v : I → ℝ, (∑ j, m j * (e u).val j * (e v).val j) = dotProduct u v) ∧
      (∀ u : I → ℝ, dotProduct (e u).val (S *ᵥ (e u).val) = dotProduct u (C *ᵥ u)) ∧
      (Spectral.pencilPolynomial (a • C) (fun _ => c)).roots =
        ((Spectral.pencilPolynomial S m).roots.filter (0 < ·)).map (fun t => a / c * t) := by
  intro X I
  obtain ⟨J, hJ, hdec, E, ν, _, hpair, henergy, hroots⟩ :=
    exact_group_positive_basis D P b m hm S hS hkernel
  let _ := hJ
  let _ := hdec
  have hcard : Fintype.card J = Module.finrank ℝ X := by
    simpa only [Module.finrank_fintype_fun_eq_card] using E.finrank_eq
  let r : J ≃ I := (Fintype.equivFin J).trans (finCongr hcard)
  let q : (I → ℝ) ≃ₗ[ℝ] (J → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ r
  let e : (I → ℝ) ≃ₗ[ℝ] X := q.trans E
  let C := diagonal fun i : I => ν (r.symm i)
  have he (u : I → ℝ) : e u = E (fun j => u (r j)) := rfl
  have horth (u v : I → ℝ) :
      (∑ j, m j * (e u).val j * (e v).val j) = dotProduct u v := by
    rw [he, he, hpair]
    exact r.sum_comp (fun i => u i * v i)
  have hdiag (u : I → ℝ) : dotProduct u (C *ᵥ u) = ∑ i, ν (r.symm i) * u i ^ 2 := by
    simp only [C, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨e, C, isSymm_diagonal _, horth, ?_, ?_⟩
  · intro u
    rw [he, henergy, hdiag]
    apply Fintype.sum_equiv r
    intro j
    rw [r.symm_apply_apply]
  · rw [group_diagonal_scaled_roots _ a c ha hc, hroots]
    congr 1
    have hr := congrArg (Multiset.map (fun i => ν (r.symm i)))
      (Multiset.map_univ_val_equiv r)
    simpa only [Multiset.map_map, Function.comp_def, r.symm_apply_apply] using hr.symm

end EyringKramer.Multiwell.Hierarchy

end
