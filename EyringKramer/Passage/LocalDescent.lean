/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.SaddleCoordinates
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleSpectrum
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Passage.NeckScaleChoice
import EyringKramer.Lib.Calculus.FiniteTaylor
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-! # Local saddle descent and the signs on the two corridors

The scalar finite Taylor theorem is applied to the derivatives along an orthonormal basis.
Summing the coordinate bounds gives one constant for every direction, including the reflected
radial field and the longitudinal axis. The neck remainder bound and strict transverse
convexity exclude null transverse directions, giving the coercivity needed for strict descent.
-/

public noncomputable section

open Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Scalar Taylor bounds along an orthonormal basis control every direction uniformly. -/
private theorem exists_saddle_derivative_remainder (V : EKPotential d) :
    ∃ δ > 0, ∃ K > 0, ∀ x : Ambient d, ‖x - V.z‖ ≤ δ → ∀ v : Ambient d,
      |fderiv ℝ V.U x v - fderiv ℝ (fderiv ℝ V.U) V.z (x - V.z) v| ≤
        K * ‖x - V.z‖ ^ 2 * ‖v‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let f (i : Fin d) : Ambient d → ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (b i) ∘ fderiv ℝ V.U
  have hf (i : Fin d) : ContDiff ℝ 2 (f i) :=
    (V.isEKPotential.smooth.fderiv_right (m := 2) (by simp)).clm_apply contDiff_const
  have hbounded (i : Fin d) : ∃ C > 0, ∀ x ∈ Metric.closedBall V.z 1,
      |f i x - taylorValue (f i) V.z 1 (x - V.z)| ≤ C * ‖x - V.z‖ ^ 2 :=
    finite_taylor_bound_and_lagrange.1 (f i) 1 univ isOpen_univ (hf i).contDiffOn
      V.z (Metric.closedBall V.z 1) (mem_univ _) (isCompact_closedBall _ _) (subset_univ _)
  choose C hC hbound using hbounded
  have hz : fderiv ℝ V.U V.z = 0 :=
    ((potential_assumptions V).fderiv_eq_zero_iff V.z).2 (Or.inr (Or.inr rfl))
  have hd : DifferentiableAt ℝ (fderiv ℝ V.U) V.z :=
    (V.isEKPotential.smooth.fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt one_ne_zero
  have hpoly (i : Fin d) (h : Ambient d) :
      taylorValue (f i) V.z 1 h = fderiv ℝ (fderiv ℝ V.U) V.z h (b i) := by
    have hfi : f i V.z = 0 := by
      change fderiv ℝ V.U V.z (b i) = 0
      rw [hz, zero_apply]
    have hdi := (ContinuousLinearMap.apply ℝ ℝ (b i)).fderiv_comp_left hd
    change fderiv ℝ (f i) V.z = _ at hdi
    simp only [taylorValue, Finset.sum_range_succ, Finset.sum_range_zero,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, zero_add, hfi, hdi]
    rfl
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨1, one_pos, (∑ i, C i) + 1, by positivity, fun x hx v => ?_⟩
  let R := fderiv ℝ V.U x - fderiv ℝ (fderiv ℝ V.U) V.z (x - V.z)
  have hcoord (i : Fin d) : |R (b i)| ≤ C i * ‖x - V.z‖ ^ 2 := by
    have h := hbound i x (by rwa [Metric.mem_closedBall, dist_eq_norm])
    rw [hpoly] at h
    exact h
  have hcoeff (i : Fin d) : |⟪b i, v⟫| ≤ ‖v‖ := by
    simpa only [b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) v
  change |R v| ≤ _
  calc
    |R v| = |∑ i, ⟪b i, v⟫ * R (b i)| := by
      conv_lhs => rw [← b.sum_repr' v, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ ≤ ∑ i, |⟪b i, v⟫ * R (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v‖ * (C i * ‖x - V.z‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hcoeff i) (hcoord i) (abs_nonneg _) (norm_nonneg v)
    _ = (∑ i, C i) * ‖x - V.z‖ ^ 2 * ‖v‖ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ ((∑ i, C i) + 1) * ‖x - V.z‖ ^ 2 * ‖v‖ := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one

/-- Orthogonal coordinates and the linear part of each directional derivative. -/
private theorem saddle_descent_linearization (V : EKPotential d) (x : Ambient d) :
    ‖x - V.z‖ ^ 2 = saddleS V x ^ 2 + ‖saddleY V x‖ ^ 2 ∧
    ‖saddleS V x • saddleAxis V - saddleY V x‖ = ‖x - V.z‖ ∧
    fderiv ℝ (fderiv ℝ V.U) V.z (x - V.z) (saddleAxis V) =
      -saddleLam V * saddleS V x ∧
    fderiv ℝ (fderiv ℝ V.U) V.z (x - V.z)
        (saddleS V x • saddleAxis V - saddleY V x) =
      -(saddleLam V * saddleS V x ^ 2 + 2 * saddleTransQuad V (saddleY V x)) := by
  obtain ⟨_, _, _, _, _, he, _, _, _, _, heig, _, _⟩ := saddle_axis_canonical V
  let B := fderiv ℝ (fderiv ℝ V.U) V.z
  let e := saddleAxis V
  let y := saddleY V x
  let s := saddleS V x
  have hsym (v w : Ambient d) : B v w = B w v :=
    V.isEKPotential.smooth.contDiffAt.isSymmSndFDerivAt (by simp) v w
  have horth : ⟪e, y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (saddleY_mem_orthogonal V he x)
  have hxy : x - V.z = s • e + y := by
    calc
      x - V.z = (V.z + s • e + y) - V.z :=
        congrArg (fun w => w - V.z) (eq_add_saddleS_smul_add_saddleY V x)
      _ = s • e + y := by abel
  have hnorm : ‖s • e‖ ^ 2 = s ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have horth' : ⟪s • e, y⟫ = 0 := by rw [inner_smul_left, horth, mul_zero]
  have hsq : ‖x - V.z‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
    rw [hxy, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth', ← sq, ← sq, hnorm]
  have hfield : ‖s • e - y‖ = ‖x - V.z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq, norm_sub_sq_eq_norm_sq_add_norm_sq_real horth', ← sq, ← sq, hnorm, hsq]
  have hBe (v : Ambient d) : B v e = -saddleLam V * ⟪e, v⟫ := by
    rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth,
      heig, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hee : B e e = -saddleLam V := by
    rw [hBe, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hye : B y e = 0 := by rw [hBe, horth, mul_zero]
  have hey : B e y = 0 := (hsym _ _).trans hye
  have hyy : B y y = 2 * saddleTransQuad V y := by
    rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth,
      saddleTransQuad]
    ring
  refine ⟨hsq, hfield, hBe _, ?_⟩
  change B (x - V.z) (s • e - y) = _
  rw [hxy]
  simp only [map_add, map_sub, map_smul, add_apply, smul_apply, smul_eq_mul,
    hee, hye, hey, hyy]
  ring

/-- The linear saddle field strictly descends near the saddle; the two axial fields descend
on neighborhoods of the closed corridors at every sufficiently small positive scale. -/
theorem exists_saddle_descent_estimates {d : ℕ} (V : EKPotential d) :
    ∃ W ∈ 𝓝 V.z, ∃ C : ℝ, ∃ r₁ > 0,
      (∀ x ∈ W, |fderiv ℝ V.U x (saddleS V x • saddleAxis V - saddleY V x) +
        (saddleLam V * saddleS V x ^ 2 + 2 * saddleTransQuad V (saddleY V x))| ≤
          C * ‖x - V.z‖ ^ 3) ∧
      (∀ x ∈ W, x ≠ V.z →
        fderiv ℝ V.U x (saddleS V x • saddleAxis V - saddleY V x) < 0) ∧
      (∀ x ∈ W, |fderiv ℝ V.U x (saddleAxis V) + saddleLam V * saddleS V x| ≤
        C * (saddleS V x ^ 2 + ‖saddleY V x‖ ^ 2)) ∧
      ∀ r ∈ Ioc 0 r₁,
        (∀ᶠ x in 𝓝ˢ {x | neckL V r ≤ saddleS V x ∧ saddleS V x ≤ 2 * neckL V r ∧
          saddleTransQuad V (saddleY V x) ≤ r}, fderiv ℝ V.U x (saddleAxis V) < 0) ∧
        ∀ᶠ x in 𝓝ˢ {x | -(2 * neckL V r) ≤ saddleS V x ∧ saddleS V x ≤ -neckL V r ∧
          saddleTransQuad V (saddleY V x) ≤ r}, 0 < fderiv ℝ V.U x (saddleAxis V) := by
  obtain ⟨_, _, _, _, _, he, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  obtain ⟨δ, hδ, K, hK, hR⟩ := exists_saddle_derivative_remainder V
  let T := (ℝ ∙ saddleAxis V)ᗮ
  have htrans_coords (w : Ambient d) (hw : w ∈ T) :
      saddleS V (V.z + w) = 0 ∧ saddleY V (V.z + w) = w := by
    have hs : saddleS V (V.z + w) = 0 := by
      simpa only [saddleS, add_sub_cancel_left] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    exact ⟨hs, by rw [saddleY, hs, zero_smul, sub_zero, add_sub_cancel_left]⟩
  let B := fderiv ℝ (fderiv ℝ V.U) V.z
  have hquad (y : Ambient d) : saddleTransQuad V y = 1 / 2 * B y y := by
    rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth,
      saddleTransQuad]
  -- Transfer transverse nonnegativity from the saddle Taylor theorem.
  obtain ⟨⟨O, hO⟩, _, τ, hτ, A, hA, ht⟩ := saddle_taylor V
  have hframe := ht O 1 hO
  have hOe : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
    simpa only [one_smul] using hO.2
  have hnonneg (w : Ambient d) (hw : w ∈ T) : 0 ≤ saddleTransQuad V w := by
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    let v := O.symm w
    let u : EuclideanSpace ℝ (Fin (d - 1)) :=
      WithLp.toLp 2 (fun j => v (transverseIdx j))
    have hv₀ : v (saddleIdx V) = 0 := by
      have hi := O.inner_map_map (EuclideanSpace.single (saddleIdx V) 1) v
      rw [hOe, O.apply_symm_apply, horth] at hi
      simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hi.symm
    have hwu : O (transverseInsert u) = w := by
      have hv := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
      have hv' : transverseInsert u = v := by
        cases d with
        | zero => exact Fin.elim0 (saddleIdx V)
        | succ n =>
          rw [Fin.sum_univ_succ] at hv
          change (∑ j : Fin n, v j.succ • EuclideanSpace.single j.succ 1) = v
          have hvz : v 0 = 0 := hv₀
          simpa only [hvz, zero_smul, zero_add] using hv
      rw [hv', O.apply_symm_apply]
    have hp := hframe.1.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp u)
    rw [star_trivial] at hp
    obtain ⟨hS, hY⟩ := htrans_coords w hw
    have ht' := (hframe.2 0 u).1
    simp only [zero_smul, zero_add, hwu, saddleRemainder, hS, hY, saddleLongQuad,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at ht'
    linarith only [ht', hp]
  -- The neck remainder bound and strict transverse convexity exclude null directions.
  obtain ⟨r₀, hr₀, hneck⟩ := exists_isNeckScale V
  obtain ⟨r', hr', hrem, hconv⟩ := (hneck r₀ ⟨hr₀, le_rfl⟩).exists_box
  have hr'pos : 0 < r' := hr₀.trans hr'
  have hgzero : saddleLongQuad V 0 = 0 := by
    simp only [saddleLongQuad, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have hnull_energy (w : Ambient d) (hw : w ∈ T) (hG : saddleTransQuad V w = 0) :
      V.U (V.z + w) = V.U V.z := by
    obtain ⟨hS, hY⟩ := htrans_coords w hw
    have hmem : V.z + w ∈ neckBox V r' := by
      change saddleLongQuad V (saddleS V (V.z + w)) < 5 * r' ∧
        saddleTransQuad V (saddleY V (V.z + w)) < 2 * r'
      rw [hS, hY, hgzero, hG]
      exact ⟨by positivity, by positivity⟩
    have hb := hrem (V.z + w) hmem
    rw [saddleRemainder, hS, hY, hgzero, hG] at hb
    simp only [add_zero, sub_zero, zero_div] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)
  have hpositive (w : Ambient d) (hw : w ∈ T) (hw₀ : w ≠ 0) :
      0 < saddleTransQuad V w := by
    by_contra hnot
    have hG : saddleTransQuad V w = 0 := le_antisymm (not_lt.mp hnot) (hnonneg w hw)
    have hGneg : saddleTransQuad V (-w) = 0 := by
      rw [hquad]
      simp only [map_neg, neg_apply, neg_neg]
      rw [← hquad, hG]
    have hne : w ≠ -w := by
      intro h
      apply hw₀
      have htwo : (2 : ℝ) • w = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    have hm := (hconv 0 (by rw [hgzero]; positivity)).2
      (show w ∈ {y : Ambient d | y ∈ T ∧ saddleTransQuad V y < 2 * r'} from
        ⟨hw, by rw [hG]; positivity⟩)
      (show -w ∈ {y : Ambient d | y ∈ T ∧ saddleTransQuad V y < 2 * r'} from
        ⟨T.neg_mem hw, by rw [hGneg]; positivity⟩)
      hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_neg, add_neg_cancel, zero_smul, add_zero, smul_eq_mul] at hm
    rw [hnull_energy w hw hG, hnull_energy (-w) (T.neg_mem hw) hGneg] at hm
    linarith only [hm]
  let Q := (1 / 2 : ℝ) • B.bilinearComp T.subtypeL T.subtypeL
  obtain ⟨c, hc, hcoercive⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ => Q) continuousOn_const (fun _ _ w hw => by
      have hw₀ : (w : Ambient d) ≠ 0 := fun h => hw (Subtype.ext h)
      change 0 < 1 / 2 * B w w
      rw [← hquad]
      exact hpositive w w.property hw₀)
  have hcoerc (w : Ambient d) (hw : w ∈ T) : c * ‖w‖ ^ 2 ≤ saddleTransQuad V w := by
    rw [hquad]
    exact hcoercive () (mem_singleton ()) ⟨w, hw⟩
  let a := min (saddleLam V) (2 * c)
  have ha : 0 < a := lt_min hlam (by positivity)
  let ρ := min δ (a / (2 * K))
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρK : K * ρ ≤ a / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (min_le_right δ (a / (2 * K)))
    linarith only [h]
  have hfirst (x : Ambient d) (hx : ‖x - V.z‖ ≤ δ) :
      |fderiv ℝ V.U x (saddleS V x • saddleAxis V - saddleY V x) +
        (saddleLam V * saddleS V x ^ 2 + 2 * saddleTransQuad V (saddleY V x))| ≤
        K * ‖x - V.z‖ ^ 3 := by
    obtain ⟨_, hn, _, hlin⟩ := saddle_descent_linearization V x
    have h := hR x hx (saddleS V x • saddleAxis V - saddleY V x)
    rw [hlin, sub_neg_eq_add, hn] at h
    convert h using 1
    ring
  have haxis (x : Ambient d) (hx : ‖x - V.z‖ ≤ δ) :
      |fderiv ℝ V.U x (saddleAxis V) + saddleLam V * saddleS V x| ≤
        K * (saddleS V x ^ 2 + ‖saddleY V x‖ ^ 2) := by
    obtain ⟨hsq, _, hlin, _⟩ := saddle_descent_linearization V x
    have h := hR x hx (saddleAxis V)
    rwa [hlin, neg_mul, sub_neg_eq_add, he, mul_one, hsq] at h
  let M := 32 / saddleLam V + 1 / c
  have hM : 0 < M := by dsimp only [M]; positivity
  let t := 1 / (K * M + 1)
  have htpos : 0 < t := by dsimp only [t]; positivity
  let r₁ := min (ρ ^ 2 / (2 * M)) (saddleLam V / 8 * t ^ 2)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  refine ⟨Metric.ball V.z ρ, Metric.ball_mem_nhds _ hρ, K, r₁, hr₁, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hfirst x ((Metric.mem_ball.mp hx).le.trans hρδ)
  · intro x hx hxz
    have hd : ‖x - V.z‖ ≤ ρ := (Metric.mem_ball.mp hx).le
    have hs := (saddle_descent_linearization V x).1
    have hq := hcoerc (saddleY V x) (saddleY_mem_orthogonal V he x)
    have hrad : a * ‖x - V.z‖ ^ 2 ≤
        saddleLam V * saddleS V x ^ 2 + 2 * saddleTransQuad V (saddleY V x) := by
      rw [hs, mul_add]
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (saddleLam V) (2 * c))
        (sq_nonneg (saddleS V x))
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right (saddleLam V) (2 * c))
        (sq_nonneg ‖saddleY V x‖)
      linarith only [h₁, h₂, hq]
    have heps : K * ‖x - V.z‖ ≤ a / 2 :=
      (mul_le_mul_of_nonneg_left hd hK.le).trans hρK
    have hsmall : K * ‖x - V.z‖ ^ 3 ≤ a / 2 * ‖x - V.z‖ ^ 2 := by
      calc
        _ = (K * ‖x - V.z‖) * ‖x - V.z‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right heps (sq_nonneg _)
    have hnormpos : 0 < ‖x - V.z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)) 2
    have hstrict : a / 2 * ‖x - V.z‖ ^ 2 < a * ‖x - V.z‖ ^ 2 :=
      mul_lt_mul_of_pos_right (half_lt_self ha) hnormpos
    have hbound := (abs_le.mp (hfirst x (hd.trans hρδ))).2
    linarith only [hbound, hsmall, hstrict, hrad]
  · intro x hx
    exact haxis x ((Metric.mem_ball.mp hx).le.trans hρδ)
  · intro r hr
    have hrpos : 0 < r := hr.1
    have hL : 0 < neckL V r := Real.sqrt_pos.mpr (by positivity)
    have hLsq : neckL V r ^ 2 = 8 * r / saddleLam V :=
      Real.sq_sqrt (by positivity)
    have hrL : r = saddleLam V / 8 * neckL V r ^ 2 := by
      rw [hLsq]
      field_simp
    have hLt : neckL V r ≤ t := by
      apply (sq_le_sq₀ hL.le htpos.le).mp
      have h := hr.2.trans (min_le_right _ _)
      rw [hrL] at h
      exact (mul_le_mul_iff_right₀ (div_pos hlam (by norm_num))).mp h
    have hKML : K * M * neckL V r ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < K * M + 1 by positivity)).mp hLt
      nlinarith only [h, hL.le]
    have herr : K * M * r < saddleLam V * neckL V r := by
      have h : K * M * r ≤ saddleLam V * neckL V r / 8 := by
        calc
          _ = (K * M * neckL V r) * (saddleLam V * neckL V r / 8) := by
            conv_lhs => rw [hrL]
            ring
          _ ≤ 1 * (saddleLam V * neckL V r / 8) :=
            mul_le_mul_of_nonneg_right hKML (by positivity)
          _ = _ := one_mul _
      have hp := mul_pos hlam hL
      linarith only [h, hp]
    have hnear (x : Ambient d) (hs : |saddleS V x| ≤ 2 * neckL V r)
        (hy : saddleTransQuad V (saddleY V x) ≤ r) :
        ‖x - V.z‖ ≤ δ ∧ K * (saddleS V x ^ 2 + ‖saddleY V x‖ ^ 2) ≤ K * M * r := by
      have hsq := (saddle_descent_linearization V x).1
      have hysq := hcoerc (saddleY V x) (saddleY_mem_orthogonal V he x)
      have hs2 : saddleS V x ^ 2 ≤ 4 * neckL V r ^ 2 := by
        nlinarith only [sq_abs (saddleS V x), sq_le_sq₀ (abs_nonneg (saddleS V x))
          (show 0 ≤ 2 * neckL V r by positivity) |>.mpr hs]
      have hy2 : ‖saddleY V x‖ ^ 2 ≤ r / c := (le_div_iff₀ hc).mpr (by
        nlinarith only [hysq, hy])
      have hdist : ‖x - V.z‖ ^ 2 ≤ M * r := by
        rw [hsq]
        calc
          _ ≤ 4 * neckL V r ^ 2 + r / c := add_le_add hs2 hy2
          _ = M * r := by rw [hLsq]; dsimp only [M]; ring
      have hd : ‖x - V.z‖ ≤ ρ := by
        apply (sq_le_sq₀ (norm_nonneg _) hρ.le).mp
        have hrr := hr.2.trans (min_le_left _ _)
        have hmr := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hrr
        nlinarith only [hdist, hmr, sq_nonneg ρ]
      refine ⟨hd.trans hρδ, ?_⟩
      rw [← hsq, mul_assoc K M r]
      exact mul_le_mul_of_nonneg_left hdist hK.le
    have hcont : Continuous fun x : Ambient d => fderiv ℝ V.U x (saddleAxis V) :=
      V.isEKPotential.smooth.continuous_fderiv (by simp) |>.clm_apply continuous_const
    constructor
    · apply (isOpen_lt hcont continuous_const).mem_nhdsSet.mpr
      intro x hx
      obtain ⟨hxd, hbd⟩ := hnear x (abs_le.mpr ⟨by linarith only [hx.1, hL.le], hx.2.1⟩) hx.2.2
      have hb := (abs_le.mp (haxis x hxd)).2.trans hbd
      have hls := mul_le_mul_of_nonneg_left hx.1 hlam.le
      change fderiv ℝ V.U x (saddleAxis V) < 0
      linarith only [hb, herr, hls]
    · apply (isOpen_lt continuous_const hcont).mem_nhdsSet.mpr
      intro x hx
      obtain ⟨hxd, hbd⟩ := hnear x (abs_le.mpr ⟨hx.1, by linarith only [hx.2.1, hL.le]⟩) hx.2.2
      have hb := (abs_le.mp (haxis x hxd)).1
      have hls := mul_le_mul_of_nonneg_left hx.2.1 hlam.le
      change 0 < fderiv ℝ V.U x (saddleAxis V)
      linarith only [hb, hbd, herr, hls]

end EyringKramer

end
