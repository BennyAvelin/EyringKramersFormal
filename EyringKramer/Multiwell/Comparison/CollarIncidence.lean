/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs

import EyringKramer.Multiwell.Geometry.BoxGeometry
import EyringKramer.Setting.HessianTests
import EyringKramer.Lib.LinearAlgebra.Spectral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Incidence of the low-potential cutoff collar -/

public noncomputable section

open Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
  {A : MinimumBalls L} {h : ℝ} {z : HeightSaddle L}

/- The normalization calculation is adapted from `saddle_proj_eigenvector` and
`saddle_axis_canonical` in `Setting/SaddleSpectrum.lean` (Apache-2.0). Only unit
length and positivity are needed here; there is no two-well hypothesis. -/
private theorem collar_axis_data (z : HeightSaddle L) : ‖z.axis‖ = 1 ∧ 0 < z.lam := by
  classical
  let H := hessianMatrix U.U U.smooth z.val
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth z.val
  obtain ⟨O, ν, hOtO, _, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  have hindex := L.index_one z.val z.property.1 z.property.2
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hindex
  have hamem : a ∈ H.charpoly.roots.filter (fun r => r < 0) := by
    rw [ha]
    exact Multiset.mem_singleton_self a
  have haneg : a < 0 := (Multiset.mem_filter.mp hamem).2
  have hfilter : ((Finset.univ : Finset (Fin d)).val.filter
      (fun i => ν i < 0)).map ν = {a} := by
    rw [hroots, Multiset.filter_map] at ha
    exact ha
  have hcard : ((Finset.univ : Finset (Fin d)).val.filter (fun i => ν i < 0)).card = 1 :=
    by simpa only [Multiset.card_map, Multiset.card_singleton] using
      congrArg Multiset.card hfilter
  obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp hcard
  have hjν : ν j = a := by
    rw [hj, Multiset.map_singleton] at hfilter
    exact Multiset.singleton_inj.mp hfilter
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Oᵀ j)
  have he1 : ‖e‖ = 1 := by
    have ht := congrFun (congrFun hOtO j) j
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at ht
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    simpa only [e, WithLp.ofLp_toLp, Matrix.transpose_apply, sq] using ht
  have heig : H *ᵥ WithLp.ofLp e = a • WithLp.ofLp e := by
    have hHO : H * O = O * Matrix.diagonal ν := by rw [hdiag, Matrix.mul_assoc, hOtO, mul_one]
    change H *ᵥ (Oᵀ j) = a • (Oᵀ j)
    rw [show Oᵀ j = O *ᵥ Pi.single j 1 by rw [Matrix.mulVec_single_one]; rfl,
      Matrix.mulVec_mulVec, hHO, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, hjν]
    change O *ᵥ Pi.single j (a • (1 : ℝ)) = _
    rw [Pi.single_smul', Matrix.mulVec_smul]
  have hindicator : (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) ∘ ν = Pi.single j 1 := by
    funext i
    have hi : ν i < 0 ↔ i = j := by
      have ht := Multiset.mem_filter (a := i) (p := fun i => ν i < 0)
        (s := (Finset.univ : Finset (Fin d)).val)
      rw [hj, Multiset.mem_singleton] at ht
      simpa only [Finset.mem_val, Finset.mem_univ, true_and] using ht.symm
    simp only [Function.comp_apply, hi, Pi.single_apply]
  have hproj : z.proj = vecMulVec (WithLp.ofLp e) (WithLp.ofLp e) := by
    change cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H = _
    rw [hcfc, hindicator, Matrix.diagonal_single, Matrix.single_eq_single_vecMulVec_single,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
      Matrix.mulVec_single_one]
    rfl
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun i => z.proj i i =
    Finset.univ.sup' hd fun j => z.proj j j
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => z.proj j j
    exact ⟨j, by simp only [S, Finset.mem_filter, hj, hjeq, and_self]⟩
  let k := S.min' hS
  have hmax (i : Fin d) : z.proj i i ≤ z.proj k k := by
    rw [(Finset.mem_filter.mp (Finset.min'_mem S hS)).2]
    exact Finset.le_sup' (fun j => z.proj j j) (Finset.mem_univ i)
  have haxis : z.axis = (Real.sqrt (z.proj k k))⁻¹ •
      WithLp.toLp 2 (z.proj *ᵥ Pi.single k 1) := rfl
  have hpdiag (i : Fin d) : z.proj i i = e i ^ 2 := by
    rw [hproj, Matrix.vecMulVec_apply, sq]
  have he0 : e ≠ 0 := by
    intro he
    rw [he, norm_zero] at he1
    exact zero_ne_one he1
  have hkpos : 0 < z.proj k k := by
    by_contra! ht
    apply he0
    apply PiLp.ext
    intro i
    change e i = 0
    exact sq_eq_zero_iff.mp (le_antisymm (hpdiag i ▸ (hmax i).trans ht) (sq_nonneg _))
  have hsqrt : Real.sqrt (z.proj k k) = |e k| := by
    rw [hpdiag, sq, Real.sqrt_mul_self_eq_abs]
  let c : ℝ := (Real.sqrt (z.proj k k))⁻¹ * e k
  have hc : |c| = 1 := by
    have habs : 0 < |e k| := hsqrt ▸ Real.sqrt_pos.2 hkpos
    dsimp only [c]
    rw [hsqrt, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ habs.ne']
  have hsign : z.axis = c • e := by
    apply PiLp.ext
    intro i
    have hcol : (z.proj *ᵥ Pi.single k 1) i = e i * e k := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i k) hproj
    rw [haxis]
    change (Real.sqrt (z.proj k k))⁻¹ * (z.proj *ᵥ Pi.single k 1) i = c * e i
    dsimp only [c]
    rw [hcol, mul_comm (e i) (e k), ← mul_assoc]
  have hn : ‖z.axis‖ = 1 := by
    rw [hsign, norm_smul, Real.norm_eq_abs, hc, he1, one_mul]
  have haig : H *ᵥ WithLp.ofLp z.axis = a • WithLp.ofLp z.axis := by
    rw [hsign, WithLp.ofLp_smul, Matrix.mulVec_smul, heig, smul_comm c a]
  have hdot : WithLp.ofLp z.axis ⬝ᵥ WithLp.ofLp z.axis = 1 := by
    simpa only [dotProduct, sq, hn, one_mul] using
      (EuclideanSpace.real_norm_sq_eq z.axis).symm
  have hlam : z.lam = -a := by
    change -(WithLp.ofLp z.axis ⬝ᵥ H *ᵥ WithLp.ofLp z.axis) = -a
    rw [haig, dotProduct_smul, hdot, smul_eq_mul, mul_one]
  exact ⟨hn, hlam ▸ neg_pos.mpr haneg⟩

private theorem continuous_quadratics (z : HeightSaddle L) :
    Continuous (saddleQuadratics z) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) => ⟪x - z.val, z.axis⟫) :=
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (saddleQuadratics z) := by
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  exact hQ.continuous

private theorem collar_coordinates (z : HeightSaddle L)
    (y : EuclideanSpace ℝ (Fin d)) (hy : (⟪y, z.axis⟫ : ℝ) = 0) (s : ℝ) :
    (⟪z.val + s • z.axis + y - z.val, z.axis⟫ : ℝ) = s ∧
      saddleQuadratics z (z.val + s • z.axis + y) =
        (z.lam * s ^ 2 / 2, dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2) := by
  have he : (⟪z.axis, z.axis⟫ : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, (collar_axis_data z).1, one_pow]
  have hs : (⟪z.val + s • z.axis + y - z.val, z.axis⟫ : ℝ) = s := by
    rw [show z.val + s • z.axis + y - z.val = s • z.axis + y by abel,
      inner_add_left, real_inner_smul_left, he, hy,
      mul_one, add_zero]
  refine ⟨hs, ?_⟩
  simp only [saddleQuadratics, hs,
    show z.val + s • z.axis + y - z.val - s • z.axis = y by abel]

private theorem collar_coordinates_scale (z : HeightSaddle L)
    (y : EuclideanSpace ℝ (Fin d)) (hy : (⟪y, z.axis⟫ : ℝ) = 0) (s t : ℝ) :
    saddleQuadratics z (z.val + s • z.axis + t • y) =
      (z.lam * s ^ 2 / 2,
        t ^ 2 * (dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2)) := by
  rw [(collar_coordinates z (t • y) (by rw [real_inner_smul_left, hy, mul_zero]) s).2]
  simp only [WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

/-- The gradient of a box cutoff is supported in the inner collar. -/
theorem cutoff_gradient_support (B : SaddleBox z)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : LocalSaddle.IsBoxCutoff B χ) :
    tsupport (gradient χ) ⊆ LocalSaddle.innerCollar B := by
  have hsupp : tsupport (gradient χ) ⊆ tsupport χ :=
    (tsupport_comp_subset (g := InnerProductSpace.toDual ℝ _ |>.symm) (map_zero _) _).trans
      (tsupport_fderiv_subset ℝ)
  have hclosed : IsClosed {x | 2 * B.r ≤ (saddleQuadratics z x).1 ∨
      B.r / 2 ≤ (saddleQuadratics z x).2} :=
    (isClosed_le continuous_const (continuous_quadratics z).fst).union
      (isClosed_le continuous_const (continuous_quadratics z).snd)
  have houter : tsupport (gradient χ) ⊆ {x | 2 * B.r ≤ (saddleQuadratics z x).1 ∨
      B.r / 2 ≤ (saddleQuadratics z x).2} := by
    apply closure_minimal ?_ hclosed
    intro x hx
    by_contra hn
    change ¬ (2 * B.r ≤ (saddleQuadratics z x).1 ∨
      B.r / 2 ≤ (saddleQuadratics z x).2) at hn
    push Not at hn
    have hnb : ∀ᶠ y in 𝓝 x, χ y = 1 := by
      filter_upwards [((continuous_quadratics z).fst.tendsto x).eventually
        (gt_mem_nhds hn.1), ((continuous_quadratics z).snd.tendsto x).eventually
        (gt_mem_nhds hn.2)] with y hy₁ hy₂
      exact hχ.2.2.2.2.1 y hy₁.le hy₂.le
    have hz : gradient χ x = 0 := by
      have heq : χ =ᶠ[𝓝 x] fun _ => 1 := hnb
      rw [heq.gradient_eq, gradient_fun_const]
    exact hx hz
  exact fun x hx => ⟨hχ.2.2.1 (hsupp hx), houter hx⟩

private theorem low_cutoff_support (B : SaddleBox z)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : LocalSaddle.IsBoxCutoff B χ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ tsupport (gradient χ))
    (hU : U.U x ≤ L.H) : B.r / 256 ≤ (saddleQuadratics z x).1 := by
  obtain ⟨hbox, houter⟩ := cutoff_gradient_support B χ hχ hx
  have hlower := (abs_le.mp (B.taylor x hbox.1.le hbox.2.le)).1
  rcases houter with hg | hj
  · linarith only [hg, B.radius_pos]
  · linarith only [hlower, hU, hj, B.radius_pos]

private theorem cutoff_support_mem_cut (N : SaddleNeighborhoods A h)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : LocalSaddle.IsBoxCutoff (N.box z) χ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ tsupport (gradient χ))
    (hU : U.U x ≤ L.H) : x ∈ cutSublevel N := by
  obtain ⟨hbox, houter⟩ := cutoff_gradient_support (N.box z) χ hχ hx
  refine ⟨hU, ?_⟩
  intro hinner
  obtain ⟨w, hw⟩ := mem_iUnion.mp hinner
  by_cases hwz : w = z
  · subst w
    rcases houter with hg | hj
    · linarith only [hg, hw.1, (N.box z).radius_pos]
    · linarith only [hj, hw.2, (N.box z).radius_pos]
  · have hwbox : x ∈ (N.box w).domain :=
      ⟨by linarith only [hw.1, (N.box w).radius_pos],
        by linarith only [hw.2, (N.box w).radius_pos]⟩
    exact Set.disjoint_left.mp (N.disjoint hwz) (subset_closure hwbox)
      (subset_closure hbox)

private theorem signed_axial_descent (B : SaddleBox z) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (y : EuclideanSpace ℝ (Fin d))
    (hy : (⟪y, z.axis⟫ : ℝ) = 0) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hga : B.r / 256 ≤ z.lam * a ^ 2 / 2) (hgb : z.lam * b ^ 2 / 2 ≤ 4 * B.r)
    (hjy : dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2 ≤ B.r) :
    StrictAntiOn (fun t : ℝ => U.U (z.val + (σ * t) • z.axis + y)) (Icc a b) := by
  have hlam := (collar_axis_data z).2
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let f := fun t : ℝ => z.val + (σ * t) • z.axis + y
  have hf : Continuous f := by fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) (U.smooth.continuous.comp hf).continuousOn
  intro t ht
  have ht' : t ∈ Icc a b := interior_subset ht
  have htp : 0 < t := ha.trans_le ht'.1
  have hcoord := collar_coordinates z y hy (σ * t)
  have hgt : (saddleQuadratics z (f t)).1 = z.lam * t ^ 2 / 2 := by
    rw [hcoord.2, mul_pow, hσsq, one_mul]
  have hjt : (saddleQuadratics z (f t)).2 =
      dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2 :=
    congrArg Prod.snd hcoord.2
  have htlo : B.r / 256 ≤ (saddleQuadratics z (f t)).1 := by
    rw [hgt]
    exact hga.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le htp.le).mpr ht'.1) hlam.le)
      (by norm_num))
  have hthi : (saddleQuadratics z (f t)).1 ≤ 4 * B.r := by
    rw [hgt]
    apply le_trans ?_ hgb
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ htp.le (ha.trans_le hab).le).mpr ht'.2)
        hlam.le) (by norm_num)
  have hd := B.derivative (f t) htlo hthi (hjt ▸ hjy)
  have hsign : (SignType.sign (⟪f t - z.val, z.axis⟫ : ℝ) : ℝ) = σ := by
    rw [hcoord.1]
    rcases hσ with rfl | rfl
    · simp only [one_mul, sign_pos htp, SignType.coe_one]
    · simp only [neg_one_mul, sign_neg (neg_lt_zero.mpr htp), SignType.coe_neg,
        SignType.coe_one]
  change (SignType.sign (⟪f t - z.val, z.axis⟫ : ℝ) : ℝ) *
    fderiv ℝ U.U (f t) z.axis ≤ _ at hd
  rw [hsign, hcoord.1] at hd
  have habs : |σ * t| = t := by
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg, abs_of_pos htp]
  rw [habs] at hd
  have hdf : HasDerivAt f (σ • z.axis) t := by
    simpa only [f, mul_one, zero_add, Pi.add_apply, id_eq] using ((hasDerivAt_const t z.val).add
      (((hasDerivAt_id t).const_mul σ).smul_const z.axis)).add_const y
  have hDU := ((U.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := f t)).comp_hasDerivAt t hdf
  rw [hDU.deriv, map_smul, smul_eq_mul]
  have hp : 0 < (7 / 8 : ℝ) * z.lam * t :=
    mul_pos (mul_pos (by norm_num) hlam) htp
  exact lt_of_le_of_lt hd (by linarith only [hp])

private theorem cluster_contains_connected {v : Set (EuclideanSpace ℝ (Fin d))}
    (hv : IsCluster L v) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsPreconnected S) (hSU : S ⊆ {x | U.U x < L.H})
    {q : EuclideanSpace ℝ (Fin d)} (hqS : q ∈ S) (hqv : q ∈ v) : S ⊆ v := by
  obtain ⟨c, _, rfl⟩ := hv
  rw [connectedComponentIn_eq hqv]
  exact hS.subset_connectedComponentIn hqS hSU

private theorem signed_side_incidence (B : SaddleBox z) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (v : Set (EuclideanSpace ℝ (Fin d)))
    (hv : IsCluster L v)
    (hgerm : ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) δ,
      z.val + t • (σ • z.axis) ∈ v)
    (x : EuclideanSpace ℝ (Fin d)) (hbox : x ∈ B.domain)
    (hg : B.r / 256 ≤ (saddleQuadratics z x).1) (hU : U.U x ≤ L.H)
    (hside : 0 < σ * (⟪x - z.val, z.axis⟫ : ℝ)) :
    x ∈ closure v ∧ (U.U x < L.H → x ∈ v) := by
  let s : ℝ := ⟪x - z.val, z.axis⟫
  let a := σ * s
  let b := Real.sqrt (8 * B.r / z.lam)
  let y := x - z.val - s • z.axis
  have hlam := (collar_axis_data z).2
  have hn := (collar_axis_data z).1
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsa : σ * a = s := by
    dsimp only [a]
    rw [← mul_assoc, ← sq, hσsq, one_mul]
  have ha : 0 < a := hside
  have hy : (⟪y, z.axis⟫ : ℝ) = 0 := by
    dsimp only [y]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, sub_self]
  have hrepr : z.val + (σ * a) • z.axis + y = x := by rw [hsa]; dsimp only [y]; abel
  have hqa := (collar_coordinates z y hy (σ * a)).2
  rw [hrepr, mul_pow, hσsq, one_mul] at hqa
  have hga : (saddleQuadratics z x).1 = z.lam * a ^ 2 / 2 := congrArg Prod.fst hqa
  have hjy : dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2 < B.r := by
    have hc : (saddleQuadratics z x).2 < B.r := hbox.2
    rw [hqa] at hc
    exact hc
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) B.radius_pos) hlam)
  have hbsq : b ^ 2 = 8 * B.r / z.lam :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) B.radius_pos.le) hlam.le)
  have hgb : z.lam * b ^ 2 / 2 = 4 * B.r := by
    rw [hbsq]
    field_simp [hlam.ne']
    ring
  have hab : a < b := by
    have hga' : z.lam * a ^ 2 / 2 < 4 * B.r := hga ▸ hbox.1
    apply (sq_lt_sq₀ ha.le hb.le).mp
    apply (mul_lt_mul_iff_right₀ hlam).mp
    linarith only [hga', hgb]
  let f := fun t : ℝ => z.val + (σ * t) • z.axis + y
  let k := fun t : ℝ => z.val + (σ * b) • z.axis + t • y
  let l := fun t : ℝ => z.val + (σ * t) • z.axis
  have hf : Continuous f := by fun_prop
  have hk : Continuous k := by fun_prop
  have hl : Continuous l := by fun_prop
  have hanti : StrictAntiOn (fun t : ℝ => U.U (f t)) (Icc a b) :=
    signed_axial_descent B σ hσ y hy a b ha hab.le (hga ▸ hg) hgb.le hjy.le
  have hfU : f '' Ioc a b ⊆ {x | U.U x < L.H} := by
    rintro q ⟨t, ht, rfl⟩
    have hd := hanti ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    change U.U (f t) < U.U (f a) at hd
    rw [show f a = x from hrepr] at hd
    exact hd.trans_le hU
  have hkU : k '' Icc (0 : ℝ) 1 ⊆ {x | U.U x < L.H} := by
    rintro q ⟨t, ht, rfl⟩
    have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2]
    have hscaled : t ^ 2 *
        (dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2) ≤ B.r := by
      by_cases hj0 : 0 ≤ dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2
      · exact (mul_le_of_le_one_left hj0 ht2).trans hjy.le
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (le_of_not_ge hj0)).trans
          B.radius_pos.le
    apply (Geometry.box_face_and_cone B).1 (k t)
    · rw [(collar_coordinates_scale z y hy (σ * b) t), mul_pow, hσsq, one_mul, hgb]
    · rw [(collar_coordinates_scale z y hy (σ * b) t)]
      exact hscaled
  have hlU : l '' Ioc (0 : ℝ) b ⊆ {x | U.U x < L.H} := by
    rintro q ⟨t, ht, rfl⟩
    have hc := (collar_coordinates z 0 (by simp only [inner_zero_left]) (σ * t)).2
    simp only [add_zero, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, zero_div,
      mul_pow, hσsq, one_mul] at hc
    have hgtpos : 0 < z.lam * t ^ 2 / 2 :=
      div_pos (mul_pos hlam (sq_pos_of_pos ht.1)) (by norm_num)
    have hgtle : z.lam * t ^ 2 / 2 ≤ 4 * B.r := by
      rw [← hgb]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.1.le hb.le).mpr ht.2) hlam.le)
        (by norm_num)
    have he := (abs_le.mp (B.taylor (l t) (by rw [hc]; exact hgtle)
      (by rw [hc]; exact B.radius_pos.le))).2
    rw [hc] at he
    dsimp only at he
    change U.U (l t) < L.H
    linarith only [he, hgtpos]
  let S := (f '' Ioc a b ∪ k '' Icc (0 : ℝ) 1) ∪ l '' Ioc (0 : ℝ) b
  have hfk : f b = k 1 := by simp only [f, k, one_smul]
  have hkl : k 0 = l b := by simp only [k, l, zero_smul, add_zero]
  have hS : IsPreconnected S := by
    apply IsPreconnected.union (l b)
    · exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, hkl⟩
    · exact ⟨b, ⟨hb, le_rfl⟩, rfl⟩
    · apply IsPreconnected.union (f b)
      · exact ⟨b, ⟨hab, le_rfl⟩, rfl⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hfk.symm⟩
      · exact isPreconnected_Ioc.image f hf.continuousOn
      · exact isPreconnected_Icc.image k hk.continuousOn
    · exact isPreconnected_Ioc.image l hl.continuousOn
  have hSU : S ⊆ {x | U.U x < L.H} := union_subset (union_subset hfU hkU) hlU
  obtain ⟨δ, hδ, hδv⟩ := hgerm
  let t := min b δ / 2
  have htpos : 0 < t := half_pos (lt_min hb hδ)
  have htb : t < b := (half_lt_self (lt_min hb hδ)).trans_le (min_le_left _ _)
  have htδ : t < δ := (half_lt_self (lt_min hb hδ)).trans_le (min_le_right _ _)
  have htv : l t ∈ v := by
    have hv' := hδv t ⟨htpos, htδ⟩
    simpa only [l, smul_smul, mul_comm t σ] using hv'
  have htS : l t ∈ S := Or.inr ⟨t, ⟨htpos, htb.le⟩, rfl⟩
  have hSv : S ⊆ v := cluster_contains_connected hv hS hSU htS htv
  have hxcl : x ∈ closure S := by
    have haI : a ∈ closure (Ioc a b) := by rw [closure_Ioc hab.ne]; exact ⟨le_rfl, hab.le⟩
    have hxF := mem_closure_image hf.continuousAt haI
    rw [show f a = x from hrepr] at hxF
    exact closure_mono (fun q hq => Or.inl (Or.inl hq)) hxF
  refine ⟨closure_mono hSv hxcl, ?_⟩
  intro hxU
  have hT : IsPreconnected (insert x S) := hS.subset_closure (subset_insert x S)
    (insert_subset hxcl subset_closure)
  have hTU : insert x S ⊆ {q | U.U q < L.H} := insert_subset hxU hSU
  exact cluster_contains_connected hv hT hTU (mem_insert_of_mem x htS) htv
    (mem_insert x S)

/-- Below the saddle height, the derivative collar has the label of the axial germ
on its oriented side. At height `H` the same label holds in the cluster closure. -/
theorem mem_incident_piece_of_mem_cutoffDerivSupport {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (G : ClusterGraph L) (z : HeightSaddle L) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : LocalSaddle.IsBoxCutoff (N.box z) χ) :
    ∀ x ∈ tsupport (gradient χ), U.U x ≤ L.H →
      (N.box z).r / 256 ≤ (saddleQuadratics z x).1 ∧
        (((G.orientation z).val * ⟪x - z.val, z.axis⟫ < 0) ∧
          x ∈ labeledPiece N (G.tail z) ∨
        (0 < (G.orientation z).val * ⟪x - z.val, z.axis⟫) ∧
          x ∈ labeledPiece N (G.head z)) ∧
        (U.U x < L.H →
          (((G.orientation z).val * ⟪x - z.val, z.axis⟫ < 0) → x ∈ G.tail z) ∧
          ((0 < (G.orientation z).val * ⟪x - z.val, z.axis⟫) → x ∈ G.head z)) := by
  intro x hx hU
  have hg := low_cutoff_support (N.box z) χ hχ x hx hU
  have hbox := (cutoff_gradient_support (N.box z) χ hχ hx).1
  have hcut := cutoff_support_mem_cut N χ hχ x hx hU
  have hs : (⟪x - z.val, z.axis⟫ : ℝ) ≠ 0 := by
    intro hs
    have hgzero : (saddleQuadratics z x).1 = 0 := by
      simp only [saddleQuadratics, hs, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    rw [hgzero] at hg
    linarith only [hg, (N.box z).radius_pos]
  have ho : (G.orientation z).val ≠ 0 := by
    rcases (G.orientation z).property with he | he <;> rw [he] <;> norm_num
  obtain ⟨δ, hδ, hδs⟩ := G.sides z
  have hhead (hxside : 0 < (G.orientation z).val * ⟪x - z.val, z.axis⟫) :
      x ∈ closure (G.head z) ∧ (U.U x < L.H → x ∈ G.head z) :=
    signed_side_incidence (N.box z) (G.orientation z).val (G.orientation z).property
      (G.head z) (G.head_cluster z) ⟨δ, hδ, fun t ht => (hδs t ht).2⟩
      x hbox hg hU hxside
  have htail (hxside : (G.orientation z).val * ⟪x - z.val, z.axis⟫ < 0) :
      x ∈ closure (G.tail z) ∧ (U.U x < L.H → x ∈ G.tail z) := by
    apply signed_side_incidence (N.box z) (-(G.orientation z).val) ?_
      (G.tail z) (G.tail_cluster z) ?_ x hbox hg hU ?_
    · rcases (G.orientation z).property with he | he
      · exact Or.inr (by rw [he])
      · exact Or.inl (by rw [he, neg_neg])
    · refine ⟨δ, hδ, fun t ht => ?_⟩
      simpa only [neg_smul, smul_neg, sub_eq_add_neg] using (hδs t ht).1
    · rw [neg_mul]
      exact neg_pos.mpr hxside
  refine ⟨hg, ?_, fun hxU => ⟨fun ht => (htail ht).2 hxU,
    fun ht => (hhead ht).2 hxU⟩⟩
  rcases lt_or_gt_of_ne (mul_ne_zero ho hs) with ht | ht
  · exact Or.inl ⟨ht, hcut, (htail ht).1⟩
  · exact Or.inr ⟨ht, hcut, (hhead ht).1⟩

end EyringKramer.Multiwell.Comparison
