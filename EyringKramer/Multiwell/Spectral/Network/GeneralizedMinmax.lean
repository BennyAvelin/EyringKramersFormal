/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Forms

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Diagonal
import EyringKramer.Multiwell.Spectral.Network.PencilRoots

/-! # Diagonal-mass variational objects -/

@[expose] public noncomputable section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The diagonal-mass Rayleigh quotient on coordinate vectors. -/
def pencilRayleigh (C : Matrix I I ℝ) (m : I → ℝ) (c : I → ℝ) : ℝ :=
  dotProduct c (C *ᵥ c) / ∑ i, m i * c i ^ 2

/-- The real Rayleigh supremum of a finite subspace, excluding its zero vector. -/
def pencilSup (C : Matrix I I ℝ) (m : I → ℝ) (W : Submodule ℝ (I → ℝ)) : ℝ :=
  sSup (pencilRayleigh C m '' {c | c ∈ W ∧ c ≠ 0})

/-- The real Rayleigh infimum of a finite subspace, excluding its zero vector. -/
def pencilInf (C : Matrix I I ℝ) (m : I → ℝ) (W : Submodule ℝ (I → ℝ)) : ℝ :=
  sInf (pencilRayleigh C m '' {c | c ∈ W ∧ c ≠ 0})

/-- The infimum of Rayleigh suprema over subspaces of dimension `k`. -/
def pencilMinmax (C : Matrix I I ℝ) (m : I → ℝ) (k : ℕ) : ℝ :=
  sInf (pencilSup C m '' {W : Submodule ℝ (I → ℝ) | Module.finrank ℝ W = k})

/-- The supremum of Rayleigh infima over subspaces of codimension `k`. -/
def pencilMaxmin (C : Matrix I I ℝ) (m : I → ℝ) (k : ℕ) : ℝ :=
  sSup (pencilInf C m '' {W : Submodule ℝ (I → ℝ) |
    Module.finrank ℝ W + k = Fintype.card I})

/-- The Euclidean operator norm, distinct from the default elementwise matrix norm. -/
def matrixL2Norm (C : Matrix I I ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin C).toContinuousLinearMap‖

set_option linter.unusedDecidableInType false in
open scoped InnerProductSpace in
/-- A real symmetric pencil with positive diagonal mass has an increasing mass-orthonormal
eigenbasis, in which both quadratic forms are diagonal. -/
theorem generalized_spectral_basis {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i) :
    ∃ (ν : Fin (Fintype.card I) → ℝ)
      (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ)),
      Monotone ν ∧ (∀ j, C *ᵥ x j = ν j • (fun i => m i * x j i)) ∧
      (∀ j k, (∑ i, m i * x j i * x k i) = if j = k then 1 else 0) ∧
      ∀ a : Fin (Fintype.card I) → ℝ,
        (∑ i, m i * (x.equivFun.symm a i) ^ 2) = ∑ j, a j ^ 2 ∧
        dotProduct (x.equivFun.symm a) (C *ᵥ x.equivFun.symm a) = ∑ j, ν j * a j ^ 2 := by
  let r : I → ℝ := fun i => (Real.sqrt (m i))⁻¹
  have hsqrt (i : I) : Real.sqrt (m i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hm i))
  have hr (i : I) : r i ≠ 0 := inv_ne_zero (hsqrt i)
  have hmass (i : I) : m i * r i * r i = 1 := by
    calc
      m i * r i * r i = (Real.sqrt (m i) * r i) * (Real.sqrt (m i) * r i) := by
        conv_lhs => rw [← Real.sq_sqrt (hm i).le]
        ring
      _ = 1 := by simp only [r, mul_inv_cancel₀ (hsqrt i), mul_one]
  let D := diagonal r
  let A := D * C * D
  have hD : Dᵀ = D := diagonal_transpose r
  have hA : A.IsSymm := by
    change (D * C * D)ᵀ = D * C * D
    rw [transpose_mul, transpose_mul, hD, hC.eq, Matrix.mul_assoc]
  have hA_mulVec (v : I → ℝ) : A *ᵥ v = D *ᵥ (C *ᵥ (D *ᵥ v)) := by
    change (D * C * D) *ᵥ v = _
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  let T := Matrix.toEuclideanLin A
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hA)
  let ν : Fin (Fintype.card I) → ℝ := fun j => hT.eigenvalues finrank_euclideanSpace j.rev
  let b := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hb (j : Fin (Fintype.card I)) : T (b j) = ν j • b j := by
    simpa only [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, ν,
      RCLike.ofReal_real_eq_id, id_eq] using hT.apply_eigenvectorBasis finrank_euclideanSpace j.rev
  have hb_repr (u : EuclideanSpace ℝ I) (j : Fin (Fintype.card I)) :
      b.repr (T u) j = ν j * b.repr u j := by
    simpa only [b, OrthonormalBasis.repr_reindex, Fin.revPerm_symm, Fin.revPerm_apply, ν,
      RCLike.ofReal_real_eq_id, id_eq] using
      hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace u j.rev
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (I → ℝ)).trans
      (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (r i) (hr i))
  have he (u : EuclideanSpace ℝ I) (i : I) : e u i = r i * u i := rfl
  have he_mulVec (u : EuclideanSpace ℝ I) : e u = D *ᵥ WithLp.ofLp u :=
    funext fun i => (he u i).trans (mulVec_diagonal r (WithLp.ofLp u) i).symm
  have hpair (u v : EuclideanSpace ℝ I) :
      (∑ i, m i * e u i * e v i) = ⟪u, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [he, he]
    calc
      m i * (r i * u i) * (r i * v i) = (m i * r i * r i) * (u i * v i) := by ring
      _ = _ := by rw [hmass, one_mul]
  let x := b.toBasis.map e
  have hx (a : Fin (Fintype.card I) → ℝ) :
      x.equivFun.symm a = e (b.repr.symm (WithLp.toLp 2 a)) := by
    change (b.toBasis.map e).equivFun.symm a = _
    rw [Module.Basis.map_equivFun, OrthonormalBasis.coe_toBasis_repr]
    rfl
  refine ⟨ν, x, fun j k hjk => hT.eigenvalues_antitone _ (Fin.rev_le_rev.mpr hjk), ?_, ?_, ?_⟩
  · intro j
    change C *ᵥ e (b j) = ν j • (fun i => m i * e (b j) i)
    funext i
    apply mul_left_cancel₀ (hr i)
    have hi := congrArg (fun u : EuclideanSpace ℝ I => u i) (hb j)
    change (A *ᵥ WithLp.ofLp (b j)) i = ν j * b j i at hi
    rw [hA_mulVec, mulVec_diagonal, ← he_mulVec] at hi
    change r i * (C *ᵥ e (b j)) i = r i * (ν j * (m i * e (b j) i))
    rw [hi, he]
    calc
      ν j * b j i = (m i * r i * r i) * (ν j * b j i) := by rw [hmass, one_mul]
      _ = _ := by ring
  · intro j k
    exact (hpair (b j) (b k)).trans (b.inner_eq_ite j k)
  · intro a
    let u := b.repr.symm (WithLp.toLp 2 a)
    have hu : b.repr u = WithLp.toLp 2 a := b.repr.apply_symm_apply _
    rw [hx a]
    change (∑ i, m i * e u i ^ 2) = ∑ j, a j ^ 2 ∧
      dotProduct (e u) (C *ᵥ e u) = ∑ j, ν j * a j ^ 2
    constructor
    · simp only [pow_two, ← mul_assoc]
      rw [hpair, ← b.repr.inner_map_map, hu, EuclideanSpace.inner_toLp_toLp, star_trivial]
      rfl
    · calc
        dotProduct (e u) (C *ᵥ e u) = ⟪T u, u⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          change dotProduct (e u) (C *ᵥ e u) = dotProduct (WithLp.ofLp u) (A *ᵥ WithLp.ofLp u)
          rw [he_mulVec, hA_mulVec, dotProduct_comm (D *ᵥ WithLp.ofLp u),
            ← dotProduct_transpose_mulVec, hD]
        _ = ∑ j, ν j * a j ^ 2 := by
          rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct]
          apply Finset.sum_congr rfl
          intro j _
          change b.repr u j * b.repr (T u) j = ν j * a j ^ 2
          rw [hb_repr, hu]
          change a j * (ν j * a j) = ν j * a j ^ 2
          ring

set_option linter.unusedDecidableInType false in
open scoped InnerProductSpace in
/-- The quadratic form on the span of the first eigenvectors is bounded by the last selected
eigenvalue times the diagonal mass form. -/
theorem spectral_span_bound {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (_hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (ν : Fin (Fintype.card I) → ℝ)
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ)) (hν : Monotone ν)
    (heig : ∀ j, C *ᵥ x j = ν j • (fun i => m i * x j i))
    (horth : ∀ j k, (∑ i, m i * x j i * x k i) = if j = k then 1 else 0)
    (k : Fin (Fintype.card I)) (c : I → ℝ)
    (hc : c ∈ Submodule.span ℝ (x '' {j | j ≤ k})) :
    dotProduct c (C *ᵥ c) ≤ ν k * ∑ i, m i * c i ^ 2 := by
  let e : (I → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I :=
    (LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt (m i)) (Real.sqrt_pos.2 (hm i)).ne').trans
      (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  have hpair (u v : I → ℝ) : ⟪e u, e v⟫_ℝ = ∑ i, m i * u i * v i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change (Real.sqrt (m i) * u i) * (Real.sqrt (m i) * v i) = m i * u i * v i
    calc
      _ = Real.sqrt (m i) ^ 2 * u i * v i := by ring
      _ = _ := by rw [Real.sq_sqrt (hm i).le]
  let y := x.map e
  have hy : Orthonormal ℝ y := by
    rw [orthonormal_iff_ite]
    intro j l
    exact (hpair (x j) (x l)).trans (horth j l)
  let b := y.toOrthonormalBasis hy
  have hb : (b : Fin (Fintype.card I) → EuclideanSpace ℝ I) = e ∘ x := by
    change (b : Fin (Fintype.card I) → EuclideanSpace ℝ I) = y
    rw [← b.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
  let L := (diagonal (fun i => (m i)⁻¹) * C).toLin'
  have hL (u : I → ℝ) (i : I) : L u i = (m i)⁻¹ * (C *ᵥ u) i := by
    change ((diagonal (fun i => (m i)⁻¹) * C) *ᵥ u) i = _
    rw [← mulVec_mulVec, mulVec_diagonal]
  let T := e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap
  have hT (u : I → ℝ) : T (e u) = e (L u) := by
    change e (L (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have heigT (j : Fin (Fintype.card I)) : T (b j) = ν j • b j := by
    rw [hb]
    change T (e (x j)) = ν j • e (x j)
    rw [hT, ← map_smul]
    congr 1
    funext i
    rw [hL, heig]
    change (m i)⁻¹ * (ν j * (m i * x j i)) = ν j * x j i
    field_simp [(hm i).ne']
  have hspan : e c ∈ b.spanIndices {j | j ≤ k} := by
    rw [b.spanIndices_eq_span, hb, Set.image_comp]
    change e c ∈ Submodule.span ℝ (e.toLinearMap '' (x '' {j | j ≤ k}))
    rw [← e.toLinearMap.map_span]
    exact ⟨c, hc, rfl⟩
  have henergy : ⟪T (e c), e c⟫_ℝ = dotProduct c (C *ᵥ c) := by
    rw [hT, hpair, dotProduct_comm c, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [hL, ← mul_assoc (m i), mul_inv_cancel₀ (hm i).ne', one_mul]
  have hmass : ‖e c‖ ^ 2 = ∑ i, m i * c i ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
    change ⟪e c, e c⟫_ℝ = _
    simp only [hpair, pow_two, mul_assoc]
  have hbound := T.re_inner_le_of_eigenbasis b (μ := ν) heigT
    (fun j (hj : j ≤ k) => hν hj) hspan
  change ⟪T (e c), e c⟫_ℝ ≤ ν k * ‖e c‖ ^ 2 at hbound
  rwa [henergy, hmass] at hbound

omit [DecidableEq I] in
private theorem pencil_rayleigh_bounds_of_basis
    (C : Matrix I I ℝ) (m : I → ℝ)
    (ν : Fin (Fintype.card I) → ℝ)
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ))
    (hform : ∀ a : Fin (Fintype.card I) → ℝ,
      (∑ i, m i * (x.equivFun.symm a i) ^ 2) = ∑ j, a j ^ 2 ∧
      dotProduct (x.equivFun.symm a) (C *ᵥ x.equivFun.symm a) = ∑ j, ν j * a j ^ 2) :
    (∀ c : I → ℝ, c ≠ 0 → ∀ r : ℝ,
        (∀ j, x.equivFun c j ≠ 0 → ν j ≤ r) → pencilRayleigh C m c ≤ r) ∧
      (∀ c : I → ℝ, c ≠ 0 → ∀ r : ℝ,
        (∀ j, x.equivFun c j ≠ 0 → r ≤ ν j) → r ≤ pencilRayleigh C m c) := by
  classical
  let a := x.equivFun
  have hquot (c : I → ℝ) :
      pencilRayleigh C m c = (∑ j, ν j * a c j ^ 2) / ∑ j, a c j ^ 2 := by
    obtain ⟨hmass, henergy⟩ := hform (a c)
    rw [LinearEquiv.symm_apply_apply] at hmass henergy
    exact congrArg₂ (· / ·) henergy hmass
  have hpos (c : I → ℝ) (hc : c ≠ 0) : 0 < ∑ j, a c j ^ 2 := by
    simpa only [star_trivial, dotProduct, pow_two] using
      Matrix.dotProduct_star_self_pos_iff.mpr (a.map_eq_zero_iff.not.mpr hc)
  let w (c : I → ℝ) (j : Fin (Fintype.card I)) : ℝ := a c j ^ 2
  let s (c : I → ℝ) := Finset.univ.filter fun j => w c j ≠ 0
  have hmean (c : I → ℝ) : pencilRayleigh C m c = (s c).centerMass (w c) ν := by
    change _ = (Finset.univ.filter fun j => w c j ≠ 0).centerMass (w c) ν
    rw [Finset.centerMass_filter_ne_zero, hquot]
    simp only [Finset.centerMass, w, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hw (c : I → ℝ) (hc : c ≠ 0) : 0 < ∑ j ∈ s c, w c j := by
    rw [Finset.sum_subset (Finset.filter_subset _ _) (by
      intro j _ hj
      simpa [s] using hj)]
    exact hpos c hc
  have hs (c : I → ℝ) (j : Fin (Fintype.card I)) (hj : j ∈ s c) : a c j ≠ 0 := by
    intro hz
    exact (Finset.mem_filter.mp hj).2 (by simp [w, hz])
  have hupper (c : I → ℝ) (hc : c ≠ 0) (r : ℝ)
      (hr : ∀ j, a c j ≠ 0 → ν j ≤ r) : pencilRayleigh C m c ≤ r := by
    rw [hmean]
    exact (Finset.centerMass_le_sup (fun j _ => sq_nonneg (a c j)) (hw c hc)).trans
      (Finset.sup'_le _ _ fun j hj => hr j (hs c j hj))
  have hlower (c : I → ℝ) (hc : c ≠ 0) (r : ℝ)
      (hr : ∀ j, a c j ≠ 0 → r ≤ ν j) : r ≤ pencilRayleigh C m c := by
    rw [hmean]
    exact (Finset.le_inf' _ _ fun j hj => hr j (hs c j hj)).trans
      (Finset.inf_le_centerMass (fun j _ => sq_nonneg (a c j)) (hw c hc))
  exact ⟨hupper, hlower⟩

omit [DecidableEq I] in
private theorem pencil_extrema_of_basis
    (C : Matrix I I ℝ) (m : I → ℝ)
    (ν : Fin (Fintype.card I) → ℝ)
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ)) (hν : Monotone ν)
    (hform : ∀ a : Fin (Fintype.card I) → ℝ,
      (∑ i, m i * (x.equivFun.symm a i) ^ 2) = ∑ j, a j ^ 2 ∧
      dotProduct (x.equivFun.symm a) (C *ᵥ x.equivFun.symm a) = ∑ j, ν j * a j ^ 2)
    (k : Fin (Fintype.card I)) :
    pencilMinmax C m (k.val + 1) = ν k ∧ pencilMaxmin C m k.val = ν k ∧
    BddAbove (pencilInf C m '' {W : Submodule ℝ (I → ℝ) |
      Module.finrank ℝ W + k.val = Fintype.card I}) := by
  classical
  let a := x.equivFun
  obtain ⟨hupper, hlower⟩ := pencil_rayleigh_bounds_of_basis C m ν x hform
  have hcoords (s : Set (Fin (Fintype.card I))) (c : I → ℝ)
      (hc : c ∈ Submodule.span ℝ (x '' s)) (j : Fin (Fintype.card I))
      (hj : a c j ≠ 0) : j ∈ s :=
    x.mem_span_image.mp hc (Finsupp.mem_support_iff.mpr hj)
  let U := Submodule.span ℝ (x '' Set.Iic k)
  let V := Submodule.span ℝ (x '' Set.Ici k)
  have hU : Module.finrank ℝ U = k.val + 1 := by
    rw [x.linearIndependent.finrank_span_image]
    simpa only [← Finset.coe_Iic, Set.ncard_coe_finset] using Fin.card_Iic k
  have hV : Module.finrank ℝ V = Fintype.card I - k.val := by
    rw [x.linearIndependent.finrank_span_image]
    simpa only [← Finset.coe_Ici, Set.ncard_coe_finset] using Fin.card_Ici k
  have hVcodim : Module.finrank ℝ V + k.val = Fintype.card I := by
    rw [hV, Nat.sub_add_cancel k.isLt.le]
  constructor
  · have hbdd (W : Submodule ℝ (I → ℝ)) :
        BddAbove (pencilRayleigh C m '' {c | c ∈ W ∧ c ≠ 0}) := by
      let last : Fin (Fintype.card I) := ⟨Fintype.card I - 1, by have := k.isLt; omega⟩
      refine ⟨ν last, ?_⟩
      rintro _ ⟨c, ⟨_, hc⟩, rfl⟩
      apply hupper c hc _
      intro j _
      apply hν
      have := j.isLt
      change j.val ≤ last.val
      dsimp only [last]
      omega
    have hlow (W : Submodule ℝ (I → ℝ)) (hW : Module.finrank ℝ W = k.val + 1) :
        ν k ≤ pencilSup C m W := by
      have hinter : W ⊓ V ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by
        rw [Module.finrank_pi, hW, hV]
        have := k.isLt
        omega)
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
      exact (hlower c hc0 _ fun j hj => hν (hcoords _ c hc.2 j hj)).trans
        (le_csSup (hbdd W) ⟨c, ⟨hc.1, hc0⟩, rfl⟩)
    have hUne : (pencilRayleigh C m '' {c | c ∈ U ∧ c ≠ 0}).Nonempty :=
      ⟨pencilRayleigh C m (x k), x k, ⟨x.self_mem_span_image.mpr (Set.mem_Iic.mpr le_rfl),
        x.ne_zero k⟩, rfl⟩
    have hsup : pencilSup C m U ≤ ν k := by
      apply csSup_le hUne
      rintro _ ⟨c, ⟨hcU, hc0⟩, rfl⟩
      exact hupper c hc0 _ fun j hj => hν (hcoords _ c hcU j hj)
    have houter : (pencilSup C m '' {W : Submodule ℝ (I → ℝ) |
        Module.finrank ℝ W = k.val + 1}).Nonempty := ⟨_, U, hU, rfl⟩
    change sInf (pencilSup C m '' {W : Submodule ℝ (I → ℝ) |
      Module.finrank ℝ W = k.val + 1}) = ν k
    have houterbdd : BddBelow (pencilSup C m '' {W : Submodule ℝ (I → ℝ) |
        Module.finrank ℝ W = k.val + 1}) :=
      ⟨ν k, by rintro _ ⟨W, hW, rfl⟩; exact hlow W hW⟩
    apply le_antisymm
    · exact (csInf_le houterbdd ⟨U, hU, rfl⟩).trans hsup
    · exact le_csInf houter (by rintro _ ⟨W, hW, rfl⟩; exact hlow W hW)
  · have hbdd (W : Submodule ℝ (I → ℝ)) :
        BddBelow (pencilRayleigh C m '' {c | c ∈ W ∧ c ≠ 0}) := by
      let first : Fin (Fintype.card I) := ⟨0, by have := k.isLt; omega⟩
      refine ⟨ν first, ?_⟩
      rintro _ ⟨c, ⟨_, hc⟩, rfl⟩
      exact hlower c hc _ fun j _ => hν (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
    have hupp (W : Submodule ℝ (I → ℝ))
        (hW : Module.finrank ℝ W + k.val = Fintype.card I) : pencilInf C m W ≤ ν k := by
      have hinter : W ⊓ U ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by
        rw [Module.finrank_pi, hU]
        omega)
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
      exact (csInf_le (hbdd W) ⟨c, ⟨hc.1, hc0⟩, rfl⟩).trans
        (hupper c hc0 _ fun j hj => hν (hcoords _ c hc.2 j hj))
    have hVne : (pencilRayleigh C m '' {c | c ∈ V ∧ c ≠ 0}).Nonempty :=
      ⟨pencilRayleigh C m (x k), x k, ⟨x.self_mem_span_image.mpr (Set.mem_Ici.mpr le_rfl),
        x.ne_zero k⟩, rfl⟩
    have hinf : ν k ≤ pencilInf C m V := by
      apply le_csInf hVne
      rintro _ ⟨c, ⟨hcV, hc0⟩, rfl⟩
      exact hlower c hc0 _ fun j hj => hν (hcoords _ c hcV j hj)
    have houter : (pencilInf C m '' {W : Submodule ℝ (I → ℝ) |
        Module.finrank ℝ W + k.val = Fintype.card I}).Nonempty := ⟨_, V, hVcodim, rfl⟩
    have houterbdd : BddAbove (pencilInf C m '' {W : Submodule ℝ (I → ℝ) |
        Module.finrank ℝ W + k.val = Fintype.card I}) :=
      ⟨ν k, by rintro _ ⟨W, hW, rfl⟩; exact hupp W hW⟩
    refine ⟨?_, houterbdd⟩
    change sSup (pencilInf C m '' {W : Submodule ℝ (I → ℝ) |
      Module.finrank ℝ W + k.val = Fintype.card I}) = ν k
    apply le_antisymm
    · exact csSup_le houter (by rintro _ ⟨W, hW, rfl⟩; exact hupp W hW)
    · exact hinf.trans (le_csSup houterbdd ⟨V, hVcodim, rfl⟩)

set_option linter.unusedDecidableInType false in
private theorem courant_fischer_extrema {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i) :
    ∃ hroots : (pencilPolynomial C m).roots.card = Fintype.card I,
      ∀ k : Fin (Fintype.card I),
        pencilEigenvalue C m hC hm hroots k = pencilMinmax C m (k.val + 1) ∧
        pencilEigenvalue C m hC hm hroots k = pencilMaxmin C m k.val := by
  classical
  obtain ⟨ν, x, hν, hxe, _, hform⟩ := generalized_spectral_basis C m hC hm
  obtain ⟨hroots, hread⟩ := pencil_eigenvalue_eq_of_basis C m hC hm ν x hν hxe
  refine ⟨hroots, fun k => ?_⟩
  obtain ⟨hmin, hmax, _⟩ := pencil_extrema_of_basis C m ν x hν hform k
  exact ⟨(hread k).trans hmin.symm, (hread k).trans hmax.symm⟩

set_option linter.unusedDecidableInType false in
/-- The increasing determinant roots are the finite-dimensional diagonal-mass min–max values. -/
theorem courant_fischer_minmax {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i) :
    ∃ hroots : (pencilPolynomial C m).roots.card = Fintype.card I,
      ∀ k : Fin (Fintype.card I),
        pencilEigenvalue C m hC hm hroots k = pencilMinmax C m (k.val + 1) := by
  obtain ⟨hroots, h⟩ := courant_fischer_extrema C m hC hm
  exact ⟨hroots, fun k => (h k).1⟩

set_option linter.unusedDecidableInType false in
/-- The increasing determinant roots are the diagonal-mass max–min values at codimension `k`. -/
theorem courant_fischer_maxmin {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i) :
    ∃ hroots : (pencilPolynomial C m).roots.card = Fintype.card I,
      ∀ k : Fin (Fintype.card I),
        pencilEigenvalue C m hC hm hroots k = pencilMaxmin C m k.val := by
  obtain ⟨hroots, h⟩ := courant_fischer_extrema C m hC hm
  exact ⟨hroots, fun k => (h k).2⟩

/-- The subspace infima at a valid codimension are bounded above. -/
theorem pencilMaxmin_bddAbove {I : Type*} [Fintype I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (k : Fin (Fintype.card I)) :
    BddAbove (pencilInf C m '' {W : Submodule ℝ (I → ℝ) |
      Module.finrank ℝ W + k.val = Fintype.card I}) := by
  classical
  obtain ⟨ν, x, hν, _, _, hform⟩ := generalized_spectral_basis C m hC hm
  exact (pencil_extrema_of_basis C m ν x hν hform k).2.2

open Asymptotics Filter in
open scoped Topology in
/-- All-order power remainders on a positive interval determine the coefficients. -/
theorem asymptotic_coefficients_unique (a : ℝ) (ha : 0 < a) (f : Set.Ioc (0 : ℝ) a → ℝ)
    (b c : ℕ → ℝ)
    (hb : ∀ N : ℕ, ∃ B δ : ℝ, 0 < δ ∧ ∀ ε : Set.Ioc (0 : ℝ) a, (ε : ℝ) ≤ δ →
      |f ε - ∑ n ∈ Finset.range (N + 1), b n * (ε : ℝ) ^ n| ≤ B * (ε : ℝ) ^ (N + 1))
    (hc : ∀ N : ℕ, ∃ B δ : ℝ, 0 < δ ∧ ∀ ε : Set.Ioc (0 : ℝ) a, (ε : ℝ) ≤ δ →
      |f ε - ∑ n ∈ Finset.range (N + 1), c n * (ε : ℝ) ^ n| ≤ B * (ε : ℝ) ^ (N + 1)) :
    ∀ n, b n = c n := by
  let val : Set.Ioc (0 : ℝ) a → ℝ := Subtype.val
  let l := comap val (𝓝[>] (0 : ℝ))
  have hrange : Set.range val ∈ 𝓝[>] (0 : ℝ) := by
    change Set.range (Subtype.val : Set.Ioc (0 : ℝ) a → ℝ) ∈ 𝓝[>] (0 : ℝ)
    rw [Subtype.range_val]
    exact Ioc_mem_nhdsGT ha
  have : NeBot l := (nhdsGT_neBot (0 : ℝ)).comap_of_range_mem hrange
  have hval : Tendsto val l (𝓝 (0 : ℝ)) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hscale := isAsymptoticScale_pow hval
  have hexp (d : ℕ → ℝ)
      (hd : ∀ N : ℕ, ∃ B δ : ℝ, 0 < δ ∧ ∀ ε : Set.Ioc (0 : ℝ) a, (ε : ℝ) ≤ δ →
        |f ε - ∑ n ∈ Finset.range (N + 1), d n * (ε : ℝ) ^ n| ≤ B * (ε : ℝ) ^ (N + 1)) :
      HasAsymptoticExpansion l (fun n ε => val ε ^ n) d f := by
    apply HasAsymptoticExpansion.of_isLittleO
    intro N
    obtain ⟨B, δ, hδ, hbound⟩ := hd N
    have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ
    have hO : (fun ε => f ε - ∑ n ∈ Finset.range (N + 1), val ε ^ n • d n)
        =O[l] fun ε => val ε ^ (N + 1) := by
      refine IsBigO.of_bound B ((hsmall.comap val).mono fun ε hε => ?_)
      have hpos : 0 < val ε := ε.property.1
      simpa only [smul_eq_mul, mul_comm (val ε ^ _), Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hpos.le _)] using hbound ε hε.2
    exact hO.trans_isLittleO (hscale.isLittleO N)
  have hne (n : ℕ) : ∃ᶠ ε in l, val ε ^ n ≠ 0 :=
    (Eventually.of_forall fun ε => pow_ne_zero n (ne_of_gt ε.property.1)).frequently
  exact congrFun ((hexp b hb).unique hscale hne (hexp c hc))

end EyringKramer.Multiwell.Spectral

end
