/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.DescendingField
public import EyringKramer.Passage.NeckScale
public import EyringKramer.Frozen.Defs.Terminals
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.SaddleBasin
import EyringKramer.Passage.DescendingFieldGeometry
import EyringKramer.Lib.ODE.SmoothFlow
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Calculus.SmoothTaylor
import TauCeti.Analysis.ODE.ExistUnique

/-! # Forward flow from the neck faces

The flow is axial up to the end of the constant-field corridor. A potential gap then
prevents a return to the closed neck.
Both faces reach the interiors of their designated terminals in a common finite time.
-/

public noncomputable section

open Set Filter Topology Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Scaling about the saddle scales both of its coordinates. -/
private theorem saddle_coords_dilate (V : EKPotential d) (x : Ambient d) (a : ℝ) :
    saddleS V (V.z + a • (x - V.z)) = a * saddleS V x ∧
      saddleY V (V.z + a • (x - V.z)) = a • saddleY V x := by
  have hs : saddleS V (V.z + a • (x - V.z)) = a * saddleS V x := by
    rw [saddleS, add_sub_cancel_left, inner_smul_right, ← saddleS]
  exact ⟨hs, by rw [saddleY, hs, add_sub_cancel_left, ← smul_smul, ← smul_sub, ← saddleY]⟩

/-- A fixed compact slab bounds the distance to the saddle after scaling. -/
private theorem exists_neck_slab_norm_bound (V : EKPotential d) :
    ∃ B > 0, ∀ r > 0, ∀ x : Ambient d, |saddleS V x| ≤ 2 * neckL V r →
      saddleTransQuad V (saddleY V x) ≤ r → ‖x - V.z‖ ≤ B * Real.sqrt r := by
  have hlam := (saddleAxis_spec V).1
  obtain ⟨R, hR, hcompact, _⟩ := exists_compact_saddle_slabs V
  let S := {x : Ambient d | saddleS V x ∈ Icc (-(2 * neckL V R)) (2 * neckL V R) ∧
    saddleTransQuad V (saddleY V x) ≤ R}
  have hS : IsCompact S := hcompact _ _ R le_rfl
  obtain ⟨M, hM, hnorm⟩ := (hS.image (continuous_id.sub continuous_const :
    Continuous (fun x : Ambient d => x - V.z))).isBounded.exists_pos_norm_le
  refine ⟨M / Real.sqrt R, div_pos hM (Real.sqrt_pos.2 hR), fun r hr x hs hG => ?_⟩
  let a := Real.sqrt R / Real.sqrt r
  let x' := V.z + a • (x - V.z)
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 hR) (Real.sqrt_pos.2 hr)
  have haL : a * neckL V r = neckL V R := by
    have hL (s : ℝ) : neckL V s = Real.sqrt s * Real.sqrt (8 / saddleLam V) := by
      unfold neckL
      rw [show 8 * s / saddleLam V = s * (8 / saddleLam V) by ring, Real.sqrt_mul']
      positivity
    rw [hL r, hL R, ← mul_assoc]
    congr 1
    dsimp only [a]
    exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hr)
  have haR : a ^ 2 * r = R := by
    rw [show a ^ 2 = R / r by
      dsimp only [a]
      rw [div_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hr.le], div_mul_cancel₀ _ hr.ne']
  have hcoords := saddle_coords_dilate V x a
  have hx' : x' ∈ S := by
    change saddleS V x' ∈ Icc (-(2 * neckL V R)) (2 * neckL V R) ∧
      saddleTransQuad V (saddleY V x') ≤ R
    rw [hcoords.1, hcoords.2]
    constructor
    · apply abs_le.mp
      rw [abs_mul, abs_of_pos ha, ← haL, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hs ha.le
    · calc
        saddleTransQuad V (a • saddleY V x) = a ^ 2 * saddleTransQuad V (saddleY V x) :=
          saddleTransQuad_smul V a (saddleY V x)
        _ ≤ a ^ 2 * r := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
        _ = R := haR
  have h := hnorm (x' - V.z) ⟨x', hx', rfl⟩
  rw [show x' - V.z = a • (x - V.z) by exact add_sub_cancel_left _ _,
    norm_smul, Real.norm_of_nonneg ha.le] at h
  calc
    ‖x - V.z‖ ≤ M / a := (le_div_iff₀ ha).2 (by rwa [mul_comm])
    _ = M / Real.sqrt R * Real.sqrt r := by
      dsimp only [a]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Write the ambient Taylor remainder in a saddle frame and bound its cubic jet. -/
private theorem exists_saddle_cubic_bound (V : EKPotential d) :
    (∀ x : Ambient d, 0 ≤ saddleTransQuad V (saddleY V x)) ∧
      ∃ δ > 0, ∃ A > 0, ∀ x : Ambient d, ‖x - V.z‖ ≤ δ →
        |saddleRemainder V x| ≤ A * ‖x - V.z‖ ^ 3 := by
  obtain ⟨⟨O, hO⟩, _, τ, hτ, K, hK, hTaylor⟩ := saddle_taylor V
  obtain ⟨hQ, hTaylor⟩ := hTaylor O 1 hO
  have hOe : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
    simpa only [one_smul] using hO.2
  have hframe (x : Ambient d) : ∃ y : EuclideanSpace ℝ (Fin (d - 1)),
      O (saddleS V x • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y) =
        x - V.z := by
    have hy : saddleY V x ∈ Set.range (frameTransverse O) := by
      rw [(saddle_model_integrals V O 1 hO).2.1]
      exact saddleY_mem_orthogonal V (saddleAxis_spec V).2.1 x
    obtain ⟨y, hy⟩ := hy
    refine ⟨y, ?_⟩
    rw [map_add, map_smul, hOe, show O (transverseInsert y) = saddleY V x from hy,
      eq_sub_iff_add_eq', ← add_assoc]
    exact (eq_add_saddleS_smul_add_saddleY V x).symm
  let D := (6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z
  have hD (v : Ambient d) : eval (WithLp.ofLp v) (jet V.U V.isEKPotential.smooth V.z 3) =
      D (fun _ => v) := by
    rw [eval_jet]
    norm_num [D, Nat.factorial, div_eq_inv_mul]
  refine ⟨?_, min τ 1, lt_min hτ one_pos, ‖D‖ + K, by positivity, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hframe x
    have heq := (hTaylor (saddleS V x) y).1
    rw [hy, add_sub_cancel] at heq
    have hG := hQ.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp y)
    rw [star_trivial] at hG
    unfold saddleRemainder at heq
    linarith only [heq, hG]
  · intro x hx
    obtain ⟨y, hy⟩ := hframe x
    let ξ := saddleS V x • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y
    have hξ : ‖ξ‖ = ‖x - V.z‖ := by rw [← O.norm_map ξ, show O ξ = _ from hy]
    have h := (hTaylor (saddleS V x) y).2 (hξ.trans_le (hx.trans (min_le_left _ _)))
    change |saddleRemainder V (V.z + O ξ) -
      eval (WithLp.ofLp (O ξ)) (jet V.U V.isEKPotential.smooth V.z 3)| ≤ K * ‖ξ‖ ^ 4 at h
    rw [show O ξ = _ from hy, add_sub_cancel, hD, hξ] at h
    have hjet : |D (fun _ => x - V.z)| ≤ ‖D‖ * ‖x - V.z‖ ^ 3 := by
      simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using D.le_opNorm (fun _ => x - V.z)
    have hfour : ‖x - V.z‖ ^ 4 ≤ ‖x - V.z‖ ^ 3 := by
      simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left
        (hx.trans (min_le_right _ _)) (pow_nonneg (norm_nonneg (x - V.z)) 3)
    calc
      _ ≤ |saddleRemainder V x - D (fun _ => x - V.z)| + |D (fun _ => x - V.z)| := by
        simpa only [sub_add_cancel] using
          abs_add_le (saddleRemainder V x - D (fun _ => x - V.z)) (D (fun _ => x - V.z))
      _ ≤ K * ‖x - V.z‖ ^ 4 + ‖D‖ * ‖x - V.z‖ ^ 3 := add_le_add h hjet
      _ ≤ K * ‖x - V.z‖ ^ 3 + ‖D‖ * ‖x - V.z‖ ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hfour hK.le) le_rfl
      _ = _ := by ring

/-- Translation along the unit saddle axis preserves the transverse coordinate. -/
private theorem saddle_coords_add_axis (V : EKPotential d) (x : Ambient d) (a : ℝ) :
    saddleS V (x + a • saddleAxis V) = saddleS V x + a ∧
      saddleY V (x + a • saddleAxis V) = saddleY V x := by
  have hee : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (saddleAxis_spec V).2.1, one_pow]
  have hs : saddleS V (x + a • saddleAxis V) = saddleS V x + a := by
    rw [saddleS, add_sub_right_comm, inner_add_right, inner_smul_right, hee, mul_one, ← saddleS]
  refine ⟨hs, ?_⟩
  rw [saddleY, hs, add_smul, saddleY]
  abel

/-- The forward trajectory from a neck face is a straight line along its corridor. -/
private theorem forwardSemiflow_neckFace_eq {V : EKPotential d} {r : ℝ}
    {X : Ambient d → Ambient d} (hX : IsDescendingField V r X)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Ambient d} (hx : x ∈ neckFace V r σ) :
    ∀ t ∈ Icc 0 (neckL V r),
      TauCeti.forwardSemiflow X univ t x = x + (σ * t) • saddleAxis V := by
  let γ := fun t : ℝ => x + (σ * t) • saddleAxis V
  have hderiv (t : ℝ) : HasDerivAt γ (σ • saddleAxis V) t := by
    simpa only [γ, id_eq, mul_one] using (((hasDerivAt_id t).const_mul σ).smul_const
      (saddleAxis V)).const_add x
  have hγX (t : ℝ) (ht : t ∈ Icc 0 (neckL V r)) : X (γ t) = σ • saddleAxis V := by
    obtain ⟨hs, hy⟩ := saddle_coords_add_axis V x (σ * t)
    change saddleS V (γ t) = saddleS V x + σ * t at hs
    change saddleY V (γ t) = saddleY V x at hy
    rw [hx.1, ← mul_add] at hs
    obtain ⟨ht₀, htL⟩ := ht
    rcases hσ with hσ | hσ
    · rw [hσ, one_smul]
      apply hX.eq_axis_right.self_of_nhdsSet
      rw [mem_ofPred_eq, hs, hy, hσ, one_mul]
      exact ⟨by linarith only [ht₀], by linarith only [htL], hx.2⟩
    · rw [hσ, neg_one_smul]
      apply hX.eq_axis_left.self_of_nhdsSet
      rw [mem_ofPred_eq, hs, hy, hσ, neg_one_mul]
      exact ⟨by linarith only [htL], by linarith only [ht₀], hx.2⟩
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hmem (t : ℝ) (ht : 0 ≤ t) : t ∈ TauCeti.forwardSemiflowInterval X univ x := by
    rw [(hX.forwardSemiflow_global x).2.1]
    exact ht
  have hzero : (0 : ℝ) ∈ Icc 0 (neckL V r) := ⟨le_rfl, Real.sqrt_nonneg _⟩
  have hsub : Icc 0 (neckL V r) ⊆ TauCeti.forwardSemiflowInterval X univ x :=
    fun t ht => hmem t ht.1
  have heq := hlip.eqOn_of_isPreconnected_of_hasDerivAt_interior
    (f := γ) (g := fun t => TauCeti.forwardSemiflow X univ t x) isPreconnected_Icc hzero
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [hγX t ht']
      exact hderiv t)
    (mapsTo_univ _ _)
    (fun t ht => ((hlip.hasDerivWithinAt_forwardSemiflow (hsub ht)).mono
      hsub).continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact hlip.hasDerivAt_forwardSemiflow (hmem t ht.1.le) ht.1)
    (mapsTo_univ _ _)
    (by simp only [γ, mul_zero, zero_smul, add_zero, TauCeti.forwardSemiflow_zero])
  exact fun t ht => (heq ht).symm

private theorem saddleLongQuad_mul_neckL (V : EKPotential d) {r σ : ℝ} (hr : 0 ≤ r)
    (hσ : σ ^ 2 = 1) : saddleLongQuad V (σ * neckL V r) = 4 * r := by
  have hlam := (saddleAxis_spec V).1
  have hLsq : neckL V r ^ 2 = 8 * r / saddleLam V := Real.sq_sqrt (by positivity)
  rw [saddleLongQuad, mul_pow, hσ, one_mul, hLsq]
  field_simp
  ring

private theorem neckFace_potential_le {V : EKPotential d} {r σ : ℝ} (hr : IsNeckScale V r)
    (hσ : σ ^ 2 = 1) {x : Ambient d} (hx : x ∈ neckFace V r σ) :
    V.U x ≤ V.U V.z - 2 * r := by
  have hg : saddleLongQuad V (saddleS V x) = 4 * r := by
    rw [hx.1, saddleLongQuad_mul_neckL V hr.pos.le hσ]
  obtain ⟨r', hr', hbounds⟩ := hr.potential_bounds
  have hrpos := hr.pos
  have hG := hx.2
  have hbox : x ∈ neckBox V r' :=
    ⟨by linarith only [hg, hr', hrpos], by linarith only [hG, hr', hrpos]⟩
  have hU := (hbounds x hbox).2
  linarith only [hU, hg, hG, hrpos]

/-- At every sufficiently small neck scale, the neck faces lie below the saddle.
For any descending field, their forward trajectories run axially along the corridors
and leave the closed neck for every positive time, with an energy gap at the corridor exit. -/
theorem exists_neckFace_flow_exit {d : ℕ} (V : EKPotential d) :
    ∃ C : ℝ, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, IsNeckScale V r →
      ∀ X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), IsDescendingField V r X →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ x ∈ neckFace V r σ,
      V.U x ≤ V.U V.z - 2 * r ∧
      (∀ t ∈ Icc 0 (neckL V r),
        TauCeti.forwardSemiflow X univ t x = x + (σ * t) • saddleAxis V) ∧
      (∀ t, 0 < t → TauCeti.forwardSemiflow X univ t x ∉ closure (neck V r)) ∧
      V.U (TauCeti.forwardSemiflow X univ (neckL V r) x) ≤
        V.U V.z - 15 * r + C * r ^ (3 / 2 : ℝ) ∧
      ∀ y ∈ closure (neck V r),
        V.U (TauCeti.forwardSemiflow X univ (neckL V r) x) < V.U y := by
  have hlam := (saddleAxis_spec V).1
  obtain ⟨B, hB, hnorm⟩ := exists_neck_slab_norm_bound V
  obtain ⟨hG, δ, hδ, A, hA, hTaylor⟩ := exists_saddle_cubic_bound V
  let C := A * B ^ 3
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, (min (δ / B) (1 / C)) ^ 2, by positivity, ?_⟩
  intro r hr hscale X hX σ hσ x hx
  have hrpos : 0 < r := hr.1
  have hsqrt : Real.sqrt r ≤ min (δ / B) (1 / C) :=
    Real.sqrt_le_left (by positivity) |>.2 hr.2
  have hnormδ : B * Real.sqrt r ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ hB]
    exact hsqrt.trans (min_le_left _ _)
  have hpow : r ^ (3 / 2 : ℝ) = Real.sqrt r ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have herr : C * r ^ (3 / 2 : ℝ) ≤ r := by
    have hsmall : C * Real.sqrt r ≤ 1 := by
      rw [mul_comm, ← le_div_iff₀ hC]
      exact hsqrt.trans (min_le_right _ _)
    rw [hpow, pow_succ', ← mul_assoc, Real.sq_sqrt hrpos.le]
    exact (mul_le_mul_of_nonneg_right hsmall hrpos.le).trans_eq (one_mul _)
  let L := neckL V r
  have hLpos : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hlong : saddleLongQuad V L = 4 * r := by
    simpa only [one_mul] using saddleLongQuad_mul_neckL V hrpos.le (one_pow 2)
  have hsign : σ ^ 2 = 1 := by rcases hσ with h | h <;> norm_num [h]
  have habs : |σ| = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hlong_scale (s : ℝ) : saddleLongQuad V (σ * s) = saddleLongQuad V s := by
    rw [saddleLongQuad, saddleLongQuad, mul_pow, hsign, one_mul]
  obtain ⟨r', hr', hbounds⟩ := hscale.potential_bounds
  have hbox (z : Ambient d) (hs : saddleLongQuad V (saddleS V z) ≤ 4 * r)
      (hy : saddleTransQuad V (saddleY V z) ≤ r) : z ∈ neckBox V r' := by
    exact ⟨by linarith only [hs, hr', hrpos], by linarith only [hy, hr', hrpos]⟩
  have hface := neckFace_potential_le hscale hsign hx
  have hclosed : closure (neck V r) ⊆
      {z | saddleS V z ∈ Icc (-L) L ∧ saddleTransQuad V (saddleY V z) ≤ r} := by
    have hscont := continuous_saddleS V
    have hGcont := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
    apply closure_minimal _ ((isClosed_Icc.preimage hscont).inter
      (isClosed_le hGcont continuous_const))
    intro z hz
    have hs : saddleS V z ∈ neckI V r := hz.1
    rw [neckI_eq_Ioo V hlam] at hs
    exact ⟨Ioo_subset_Icc_self hs, hz.2.le⟩
  have hneck (y : Ambient d) (hy : y ∈ closure (neck V r)) :
      V.U V.z - 9 / 2 * r ≤ V.U y := by
    obtain ⟨hs, hGy⟩ := hclosed hy
    have hgy : saddleLongQuad V (saddleS V y) ≤ 4 * r := by
      rw [← hlong, saddleLongQuad, saddleLongQuad, ← sq_abs (saddleS V y)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) 2) (half_pos hlam).le
    have hb := (hbounds y (hbox y hgy hGy)).1
    linarith only [hb, hgy, hG y]
  have hflow := forwardSemiflow_neckFace_eq hX hσ hx
  have hcoords (t : ℝ) :
      saddleS V (x + (σ * t) • saddleAxis V) = σ * (L + t) ∧
      saddleY V (x + (σ * t) • saddleAxis V) = saddleY V x := by
    obtain ⟨hs, hy⟩ := saddle_coords_add_axis V x (σ * t)
    rw [hx.1, ← mul_add] at hs
    exact ⟨hs, hy⟩
  let p := TauCeti.forwardSemiflow X univ L x
  have hp := hflow L ⟨hLpos.le, le_rfl⟩
  have hps : saddleS V p = σ * (2 * L) := by
    change saddleS V (TauCeti.forwardSemiflow X univ L x) = _
    rw [hp, (hcoords L).1, two_mul]
  have hpG : saddleTransQuad V (saddleY V p) ≤ r := by
    change saddleTransQuad V (saddleY V (TauCeti.forwardSemiflow X univ L x)) ≤ r
    rw [hp, (hcoords L).2]
    exact hx.2
  have hpg : saddleLongQuad V (saddleS V p) = 16 * r := by
    rw [hps, hlong_scale]
    calc
      saddleLongQuad V (2 * L) = 4 * saddleLongQuad V L := by simp only [saddleLongQuad]; ring
      _ = 16 * r := by rw [hlong]; ring
  have hpdist : ‖p - V.z‖ ≤ B * Real.sqrt r := by
    apply hnorm r hrpos p _ hpG
    rw [hps, abs_mul, habs, one_mul, abs_of_nonneg (by positivity)]
  have hpR : |saddleRemainder V p| ≤ C * r ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ A * ‖p - V.z‖ ^ 3 := hTaylor p (hpdist.trans hnormδ)
      _ ≤ A * (B * Real.sqrt r) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpdist 3) hA.le
      _ = _ := by rw [hpow, mul_pow, ← mul_assoc]
  have hpend : V.U p ≤ V.U V.z - 15 * r + C * r ^ (3 / 2 : ℝ) := by
    have h := (le_abs_self (saddleRemainder V p)).trans hpR
    rw [saddleRemainder, hpg] at h
    linarith only [h, hpG]
  have hsep (y : Ambient d) (hy : y ∈ closure (neck V r)) : V.U p < V.U y := by
    linarith only [hpend, herr, hneck y hy, hrpos]
  refine ⟨hface, hflow, ?_, hpend, hsep⟩
  intro t ht hy
  by_cases htL : t ≤ L
  · have hs : saddleS V (TauCeti.forwardSemiflow X univ t x) = σ * (L + t) := by
      rw [hflow t ⟨ht.le, htL⟩, (hcoords t).1]
    have ha := abs_le.mpr (hclosed hy).1
    rw [hs, abs_mul, habs, one_mul, abs_of_nonneg (add_nonneg hLpos.le ht.le)] at ha
    linarith only [ht, ha]
  · have hlip : LocallyLipschitzOn univ X :=
      (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
    have ht' : 0 ≤ t - L := sub_nonneg.mpr (le_of_not_ge htL)
    have hLmem : L ∈ TauCeti.forwardSemiflowInterval X univ x := by
      rw [(hX.forwardSemiflow_global x).2.1]
      exact hLpos.le
    have hshift : t - L ∈ TauCeti.forwardSemiflowInterval X univ p := by
      rw [(hX.forwardSemiflow_global p).2.1]
      exact ht'
    have hcocycle := hlip.forwardSemiflow_add hLmem hshift
    rw [sub_add_cancel] at hcocycle
    have hdesc := (hX.forwardSemiflow_global p).2.2 (t - L) ht'
    rw [← hcocycle] at hdesc
    exact (not_lt_of_ge hdesc) (hsep _ hy)

/-- A compact subset of a minimum's basin eventually stays in any neighborhood of the minimum. -/
private theorem exists_uniform_entry_of_subset_flowBasin {V : EKPotential d} {r : ℝ}
    {X : Ambient d → Ambient d} (hX : IsDescendingField V r X) {m : Ambient d}
    (hm : m = V.mA ∨ m = V.mB) {K O : Set (Ambient d)} (hK : IsCompact K)
    (hbasin : K ⊆ flowBasin X m) (hO : O ∈ 𝓝 m) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ K, TauCeti.forwardSemiflow X univ t x ∈ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hO
  obtain ⟨a, hma, hclosure, hinvariant, _⟩ :=
    (hX.minimum_invariant_nhds_isOpen_flowBasin hm).1 ρ hρ
  let C := connectedComponentIn {x | V.U x < a} m
  have hC : IsOpen C :=
    (isOpen_lt (potential_assumptions V).smooth.continuous continuous_const).connectedComponentIn
  have hmC : C ∈ 𝓝 m := hC.mem_nhds (mem_connectedComponentIn hma)
  have hCO : C ⊆ O := subset_closure.trans (hclosure.trans hball)
  have hmem (x : Ambient d) {t : ℝ} (ht : 0 ≤ t) :
      t ∈ TauCeti.forwardSemiflowInterval X univ x := by
    rw [(hX.forwardSemiflow_global x).2.1]
    exact ht
  have hcontinuous {t : ℝ} (ht : 0 ≤ t) :
      Continuous (TauCeti.forwardSemiflow X univ t) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨L, hL⟩ :=
      ((forwardSemiflow_smooth_flow isOpen_univ hX.contDiff.contDiffOn).2.2.2.2
        x t (hmem x ht)).2.2
    exact hL.continuousAt
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hstay {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : Ambient d}
      (hx : TauCeti.forwardSemiflow X univ s x ∈ C) :
      TauCeti.forwardSemiflow X univ t x ∈ C := by
    have hshift := hlip.forwardSemiflow_add (hmem x hs) (hmem _ (sub_nonneg.mpr hst))
    rw [sub_add_cancel] at hshift
    rw [hshift]
    exact hinvariant _ hx _ (sub_nonneg.mpr hst)
  let U (t : Ici (0 : ℝ)) := TauCeti.forwardSemiflow X univ t.val ⁻¹' C
  have hUopen (t : Ici (0 : ℝ)) : IsOpen (U t) := hC.preimage (hcontinuous t.property)
  have hUmono : Monotone U := fun s _ hst _ hx => hstay s.property hst hx
  have hcover : K ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨t, ht, htC⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and ((hbasin hx).eventually hmC)).exists
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, htC⟩
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨T, hT⟩ := hK.elim_directed_cover U hUopen hcover hUmono.directed_le
  exact ⟨T.val, T.property, fun _ ht _ hx => hCO (hstay T.property ht (hT hx))⟩

/-- The two neck faces lie in their designated basins and reach their terminal interiors
throughout a common time collar. -/
theorem IsDescendingField.exists_neckFace_flow_mem_terminals {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) {r : ℝ} (hr : IsNeckScale V r)
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) {ς : ℝ} (hς : IsFlowOrientation V X ς) :
    neckFace V r (-ς) ⊆ flowBasin X V.mA ∧ neckFace V r ς ⊆ flowBasin X V.mB ∧
      ∃ T > 0, ∃ c ∈ Ioo 0 T, ∀ t ∈ Icc (T - c) T,
        (∀ x ∈ neckFace V r (-ς), TauCeti.forwardSemiflow X univ t x ∈ interior Tm.A) ∧
        ∀ x ∈ neckFace V r ς, TauCeti.forwardSemiflow X univ t x ∈ interior Tm.B := by
  obtain ⟨h, hh, hside⟩ := hX.exists_isFlowOrientation hr
  obtain ⟨ς', hς', hlabel⟩ := (hside h ⟨hh, le_rfl⟩).2
  have hsame : ς' = ς := by
    by_contra hne
    have hsigns : ς' = ς ∨ ς' = -ς := by
      rcases hς.1 with h₁ | h₁ <;> rcases hς'.1 with h₂ | h₂ <;> norm_num [h₁, h₂]
    have hneg := hsigns.resolve_left hne
    obtain ⟨a, ha, haxis⟩ := hς.2
    obtain ⟨b, hb, haxis'⟩ := hς'.2
    have hab := lt_min ha hb
    let t := min a b / 2
    have ht : 0 < t := half_pos hab
    have hxB := (haxis t ⟨ht, (half_lt_self hab).trans_le (min_le_left _ _)⟩).2
    have hxA : V.z + (t * ς) • saddleAxis V ∈ flowBasin X V.mA := by
      simpa only [hneg, mul_neg, neg_smul, sub_neg_eq_add] using
        (haxis' t ⟨ht, (half_lt_self hab).trans_le (min_le_right _ _)⟩).1
    exact V.isEKPotential.mA_ne_mB (tendsto_nhds_unique hxA hxB)
  subst ς'
  have hsign : ς ^ 2 = 1 := by rcases hς.1 with hs | hs <;> norm_num [hs]
  have hsignNeg : (-ς) ^ 2 = 1 := (neg_sq ς).trans hsign
  have hL : 0 < neckL V r := by
    have hlam := (saddleAxis_spec V).1
    have hrpos := hr.pos
    exact Real.sqrt_pos.mpr (by positivity)
  have henergy {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Ambient d} (hx : x ∈ neckFace V r σ) :
      V.U x ≤ V.U V.z := by
    have hrpos := hr.pos
    have hface : V.U x ≤ V.U V.z - 2 * r := by
      obtain ⟨_, r₀, _, hexit⟩ := exists_neckFace_flow_exit V
      by_cases hrsmall : r ≤ r₀
      · exact (hexit r ⟨hrpos, hrsmall⟩ hr X hX σ (sq_eq_one_iff.mp hσ) x hx).1
      · exact neckFace_potential_le hr hσ hx
    linarith only [hface, hrpos]
  have hA : neckFace V r (-ς) ⊆ flowBasin X V.mA := by
    intro x hx
    have hg : saddleLongQuad V (saddleS V x) = 4 * r := by
      rw [hx.1, saddleLongQuad_mul_neckL V hr.pos.le hsignNeg]
    apply (hlabel x hg.le hx.2 ((henergy hsignNeg hx).trans hh.le)).1
    rw [hx.1, ← mul_assoc, mul_neg, ← pow_two, hsign, neg_one_mul]
    exact neg_neg_of_pos hL
  have hB : neckFace V r ς ⊆ flowBasin X V.mB := by
    intro x hx
    have hg : saddleLongQuad V (saddleS V x) = 4 * r := by
      rw [hx.1, saddleLongQuad_mul_neckL V hr.pos.le hsign]
    apply (hlabel x hg.le hx.2 ((henergy hsign hx).trans hh.le)).2
    rwa [hx.1, ← mul_assoc, ← pow_two, hsign, one_mul]
  have hcompact {σ : ℝ} (hσ : σ ^ 2 = 1) : IsCompact (neckFace V r σ) := by
    have hs := continuous_saddleS V
    have hG := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
    exact (hX.forwardSemiflow_global V.z).1.of_isClosed_subset
      ((isClosed_eq hs continuous_const).inter (isClosed_le hG continuous_const))
      (fun _ hx => henergy hσ hx)
  obtain ⟨_, _, _, hmA, _, hmB, _, _⟩ := terminals_assumptions Tm
  obtain ⟨TA, hTA, hentryA⟩ := exists_uniform_entry_of_subset_flowBasin hX (Or.inl rfl)
    (hcompact hsignNeg) hA (isOpen_interior.mem_nhds hmA)
  obtain ⟨TB, _, hentryB⟩ := exists_uniform_entry_of_subset_flowBasin hX (Or.inr rfl)
    (hcompact hsign) hB (isOpen_interior.mem_nhds hmB)
  have hmax : 0 ≤ max TA TB := hTA.trans (le_max_left _ _)
  refine ⟨hA, hB, max TA TB + 2, by linarith only [hmax], 1,
    ⟨zero_lt_one, by linarith only [hmax]⟩, fun t ht => ?_⟩
  have ht' : max TA TB ≤ t := by linarith only [ht.1]
  exact ⟨hentryA t ((le_max_left _ _).trans ht'), hentryB t ((le_max_right _ _).trans ht')⟩

end EyringKramer

end
