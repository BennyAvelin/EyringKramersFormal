/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.NeckScale
public import EyringKramer.Frozen.Defs.Terminals
import EyringKramer.Setting.SaddleSpectrum
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-! # Existence of the neck scale
-/

public noncomputable section

open Set Filter Topology Matrix MvPolynomial
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Split the coordinates of the inverse frame at the longitudinal coordinate. -/
private theorem exists_saddle_frame_vector (V : EKPotential d)
    {O : Ambient d ≃ₗᵢ[ℝ] Ambient d} (hO : IsSaddleFrame V O 1) (w : Ambient d) :
    ∃ y : EuclideanSpace ℝ (Fin (d - 1)),
      O (⟪saddleAxis V, w⟫ • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y) =
        w := by
  have he : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
    simpa only [one_smul] using hO.2
  have hs : ⟪saddleAxis V, w⟫ = (O.symm w) (saddleIdx V) := by
    calc
      ⟪saddleAxis V, w⟫ =
          ⟪O (EuclideanSpace.single (saddleIdx V) 1), O (O.symm w)⟫ := by
        rw [he, O.apply_symm_apply]
      _ = _ := by
        rw [O.inner_map_map, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hs]
  set v := O.symm w
  refine ⟨WithLp.toLp 2 (fun j => v (transverseIdx j)), ?_⟩
  calc
    O _ = O v := congrArg O ?_
    _ = w := O.apply_symm_apply w
  change v (saddleIdx V) • EuclideanSpace.single (saddleIdx V) 1 +
    (∑ j : Fin (d - 1), v (transverseIdx j) • EuclideanSpace.single (transverseIdx j) 1) = v
  have hv := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
  cases d with
  | zero => exact Fin.elim0 (saddleIdx V)
  | succ n =>
    rw [Fin.sum_univ_succ] at hv
    exact hv

/-- Orthogonal saddle coordinates split the squared distance to the saddle. -/
private theorem saddle_dist_sq (V : EKPotential d) (he : ‖saddleAxis V‖ = 1)
    (s : ℝ) {y : Ambient d} (hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ) :
    dist (V.z + s • saddleAxis V + y) V.z ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  have hinner := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  have horth : ⟪s • saddleAxis V, y⟫ = 0 := by
    rw [inner_smul_left, hinner, mul_zero]
  rw [dist_eq_norm, add_assoc, add_sub_cancel_left, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real
    horth, norm_smul, he, mul_one, Real.norm_eq_abs, ← sq, sq_abs, ← sq]

/-- Transfer positive definiteness in a saddle frame to the transverse ambient form. -/
private theorem saddleTransQuad_pos (V : EKPotential d) (w : Ambient d)
    (hw : w ∈ (ℝ ∙ saddleAxis V)ᗮ) (hw₀ : w ≠ 0) : 0 < saddleTransQuad V w := by
  obtain ⟨⟨O, hO⟩, _, _, _, _, _, hTaylor⟩ := saddle_taylor V
  have hframe := hTaylor O 1 hO
  obtain ⟨y, hy⟩ := exists_saddle_frame_vector V hO w
  have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  rw [horth, zero_smul, zero_add] at hy
  have hS : saddleS V (V.z + w) = 0 := by
    rw [saddleS, add_sub_cancel_left, horth]
  have hY : saddleY V (V.z + w) = w := by
    rw [saddleY, hS, zero_smul, sub_zero, add_sub_cancel_left]
  have hy₀ : WithLp.ofLp y ≠ 0 := by
    intro hz
    have hyz := (WithLp.ofLp_eq_zero 2).mp hz
    subst y
    apply hw₀
    simpa only [transverseInsert, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, map_zero]
      using hy.symm
  have hpositive := hframe.1.dotProduct_mulVec_pos hy₀
  rw [star_trivial] at hpositive
  have ht := (hframe.2 0 y).1
  simp only [zero_smul, zero_add, hy, saddleRemainder, hS, hY, saddleLongQuad, zero_pow
    (by decide : (2 : ℕ) ≠ 0), mul_zero] at ht
  linarith only [ht, hpositive]

/-- For every sufficiently small positive scale, a larger box still satisfies the
remainder bound and transverse strict convexity. -/
theorem exists_isNeckScale {d : ℕ} (V : EKPotential d) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, IsNeckScale V r := by
  obtain ⟨⟨O, hO⟩, hhom, τ, hτ, C, hC, hTaylor⟩ := saddle_taylor V
  have hframe := hTaylor O 1 hO
  obtain ⟨_, _, _, _, _, he, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  let W := (ℝ ∙ saddleAxis V)ᗮ
  let H := fderiv ℝ (fderiv ℝ V.U)
  have hquad (y : Ambient d) : saddleTransQuad V y = 1 / 2 * H V.z y y := by
    exact congrArg (fun q => 1 / 2 * q)
      (fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth V.z y y).symm
  have htrans := saddleTransQuad_pos V
  let A := (H V.z).bilinearComp W.subtypeL W.subtypeL
  obtain ⟨c, hc, hcoercive⟩ := (isCompact_singleton (x := V.z)).exists_pos_forall_mul_norm_sq_le
    (b := fun _ => A) continuousOn_const (fun _ _ w hw => by
      have hw₀ : (w : Ambient d) ≠ 0 := fun h => hw (Subtype.ext h)
      have h := htrans w w.property hw₀
      rw [hquad] at h
      change 0 < H V.z w w
      linarith only [h])
  have hH₀ (w : Ambient d) (hw : w ∈ W) : c * ‖w‖ ^ 2 ≤ H V.z w w :=
    hcoercive V.z (mem_singleton V.z) ⟨w, hw⟩
  have hHcont : Continuous H :=
    (V.isEKPotential.smooth.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hHcont.continuousAt (c / 2)
    (half_pos hc)
  have hHpos (x : Ambient d) (hx : dist x V.z < δ) (w : Ambient d) (hw : w ∈ W)
      (hw₀ : w ≠ 0) : 0 < H x w w := by
    have hclose' := hclose hx
    rw [dist_eq_norm] at hclose'
    have hnorm : |H x w w - H V.z w w| ≤ ‖H x - H V.z‖ * ‖w‖ ^ 2 := by
      simpa only [sub_apply, Real.norm_eq_abs, pow_two, mul_assoc] using
        (H x - H V.z).le_opNorm₂ w w
    have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw₀) 2
    have hdiff := (abs_le.mp hnorm).1
    have hsmall := mul_lt_mul_of_pos_right hclose' hwpos
    have hhalf := mul_lt_mul_of_pos_right (half_lt_self hc) hwpos
    linarith only [hdiff, hsmall, hhalf, hH₀ w hw]
  -- Homogeneity and compactness of the unit sphere bound the cubic jet.
  let P := fun w : Ambient d => eval (WithLp.ofLp w) (jet V.U V.isEKPotential.smooth V.z 3)
  have hP : Continuous P :=
    (MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp _ _)
  obtain ⟨B, hB, hbound⟩ :=
    ((isCompact_sphere (0 : Ambient d) 1).image hP).isBounded.exists_pos_norm_le
  have hcubic (w : Ambient d) : |P w| ≤ B * ‖w‖ ^ 3 := by
    rcases eq_or_ne w 0 with rfl | hw
    · have hzero : P ((0 : ℝ) • (0 : Ambient d)) = 0 ^ 3 * P 0 := hhom 0 0
      norm_num only [zero_smul, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] at hzero
      simp only [hzero, abs_zero, norm_zero, zero_pow (by decide : (3 : ℕ) ≠ 0),
        mul_zero, le_refl]
    · let u := ‖w‖⁻¹ • w
      have hun : u ∈ Metric.sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hwu : ‖w‖ • u = w := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      have hscale : P (‖w‖ • u) = ‖w‖ ^ 3 * P u := hhom ‖w‖ u
      rw [hwu] at hscale
      rw [hscale, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖w‖ ^ 3), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound (P u) ⟨u, hun, rfl⟩) (by positivity)
  have hrem (x : Ambient d) (hx : dist x V.z ≤ τ) :
      |saddleRemainder V x - P (x - V.z)| ≤ C * dist x V.z ^ 4 := by
    obtain ⟨y, hy⟩ := exists_saddle_frame_vector V hO (x - V.z)
    let ξ := saddleS V x • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert y
    have hξ : O ξ = x - V.z := hy
    have hnorm : ‖ξ‖ = dist x V.z := by
      rw [← O.norm_map ξ, hξ, dist_eq_norm]
    have hx' : V.z + O ξ = x := by rw [hξ, add_sub_cancel]
    have ht := (hframe.2 (saddleS V x) y).2 (hnorm.trans_le hx)
    change |saddleRemainder V (V.z + O ξ) - P (O ξ)| ≤ C * ‖ξ‖ ^ 4 at ht
    rwa [hx', hξ, hnorm] at ht
  -- Use one ball for both the Taylor bound and transverse Hessian positivity.
  let a := min (saddleLam V / 2) (c / 2)
  have ha : 0 < a := lt_min (half_pos hlam) (half_pos hc)
  let ρ := min δ (min τ (min 1 (a / (8 * (B + C)))))
  have hρ : 0 < ρ := lt_min hδ (lt_min hτ (lt_min one_pos (by positivity)))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρτ : ρ ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hρone : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρsmall : ρ ≤ a / (8 * (B + C)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let r' := a * ρ ^ 2 / 7
  have hr' : 0 < r' := by positivity
  have hcontrol (s : ℝ) (y : Ambient d) (hy : y ∈ W) :
      a * dist (V.z + s • saddleAxis V + y) V.z ^ 2 ≤
        saddleLongQuad V s + saddleTransQuad V y := by
    rw [saddle_dist_sq V he s hy, mul_add, saddleLongQuad, hquad]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (calc
        a * ‖y‖ ^ 2 ≤ (c / 2) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = 1 / 2 * (c * ‖y‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hH₀ y hy) (by norm_num))
  have hnear (s : ℝ) (hs : saddleLongQuad V s < 5 * r') (y : Ambient d) (hy : y ∈ W)
      (hG : saddleTransQuad V y < 2 * r') : dist (V.z + s • saddleAxis V + y) V.z < ρ := by
    have h := (hcontrol s y hy).trans_lt (add_lt_add hs hG)
    apply lt_of_pow_lt_pow_left₀ 2 hρ.le
    apply lt_of_mul_lt_mul_left _ ha.le
    dsimp only [r'] at h
    linarith only [h]
  refine ⟨r' / 2, half_pos hr', ?_⟩
  intro r hr
  refine ⟨hr.1, r', hr.2.trans_lt (half_lt_self hr'), ?_, ?_⟩
  · intro x hx
    have hy := saddleY_mem_orthogonal V he x
    have hcoords := eq_add_saddleS_smul_add_saddleY V x
    have hd : dist x V.z ≤ ρ := by
      rw [hcoords]
      exact (hnear _ hx.1 _ hy hx.2).le
    have hq : a * dist x V.z ^ 2 ≤
        saddleLongQuad V (saddleS V x) + saddleTransQuad V (saddleY V x) := by
      simpa only [← hcoords] using hcontrol (saddleS V x) (saddleY V x) hy
    let D := dist x V.z
    have hfourth : C * D ^ 4 ≤ C * D ^ 3 := by
      calc
        C * D ^ 4 = (C * D ^ 3) * D := by ring
        _ ≤ (C * D ^ 3) * 1 := mul_le_mul_of_nonneg_left (hd.trans hρone) (by positivity)
        _ = _ := mul_one _
    have hsmall : (B + C) * D ≤ a / 8 := by
      have h := (le_div_iff₀ (show 0 < 8 * (B + C) by positivity)).1 (hd.trans hρsmall)
      linarith only [h]
    have hsum : |saddleRemainder V x| ≤ C * D ^ 4 + B * D ^ 3 := by
      have h := abs_add_le (saddleRemainder V x - P (x - V.z)) (P (x - V.z))
      rw [sub_add_cancel] at h
      exact h.trans (add_le_add (hrem x (hd.trans hρτ))
        (by simpa only [D, dist_eq_norm] using hcubic (x - V.z)))
    calc
      _ ≤ C * D ^ 4 + B * D ^ 3 := hsum
      _ ≤ C * D ^ 3 + B * D ^ 3 := add_le_add hfourth le_rfl
      _ = ((B + C) * D) * D ^ 2 := by ring
      _ ≤ (a / 8) * D ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ ≤ _ := by linarith only [show a * D ^ 2 ≤ _ from hq]
  · intro s hs
    let S := {y : Ambient d | y ∈ W ∧ saddleTransQuad V y < 2 * r'}
    have hQ : ConvexOn ℝ (W : Set (Ambient d)) (saddleTransQuad V) := by
      let F : Ambient d →ₗ⋆[ℝ] Ambient d →ₗ[ℝ] ℝ := (H V.z).toBilinForm
      have hF := LinearMap.convexOn_re_apply_self_of_sub_nonneg (a := F) W.convex
        (fun y hy w hw => show 0 ≤ H V.z (y - w) (y - w) from
          (mul_nonneg hc.le (sq_nonneg _)).trans (hH₀ _ (W.sub_mem hy hw)))
      convert hF.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
      funext y
      exact hquad y
    have hS : Convex ℝ S := hQ.convex_lt _
    refine ⟨hS, ?_⟩
    intro y hy w hw hyw α β hα hβ hab
    let base := V.z + s • saddleAxis V
    let f := fun t : ℝ => V.U ((base + y) + t • (w - y))
    have hsegment (t : ℝ) (ht : t ∈ Icc 0 1) : y + t • (w - y) ∈ S := by
      rw [add_comm, ← AffineMap.lineMap_apply_module']
      exact hS.segment_subset hy hw (lineMap_mem_segment ℝ y w ht)
    have hconv : StrictConvexOn ℝ (Icc 0 1) f := by
      have hf : Continuous f := V.isEKPotential.smooth.continuous.comp (by fun_prop)
      apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) hf.continuousOn
      intro t ht
      have hmem := hsegment t (interior_subset ht)
      have hd : dist ((base + y) + t • (w - y)) V.z < δ := by
        rw [add_assoc]
        exact (hnear s hs _ hmem.1 hmem.2).trans_le hρδ
      change 0 < deriv (deriv f) t
      rw [show deriv (deriv f) t = H ((base + y) + t • (w - y)) (w - y) (w - y) from
        ContDiffAt.deriv_deriv_comp_add_smul
          (V.isEKPotential.smooth.contDiffAt.of_le (by simp))]
      exact hHpos _ hd _ (W.sub_mem hw.1 hy.1) (sub_ne_zero.mpr hyw.symm)
    have hi := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_ne_one hα hβ hab
    have hline : y + β • (w - y) = α • y + β • w := by
      rw [add_comm, ← AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module,
        sub_eq_of_eq_add (hab.symm)]
    simpa only [f, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, one_smul, add_zero,
      add_assoc base, add_sub_cancel, hline] using hi

/-- The closure of every sufficiently small neck misses both terminals. -/
theorem exists_closure_neck_disjoint_terminals {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B) := by
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, hDb, hB⟩, _, hmA, hAw, _, hBw, _⟩ :=
    terminals_assumptions Tm
  have hcompact : IsCompact (Tm.A ∪ Tm.B) := by
    rw [hA, hB]
    exact hDa.2.2.1.isCompact_closure.union hDb.2.2.1.isCompact_closure
  have hbelow (x : Ambient d) (hx : x ∈ Tm.A ∪ Tm.B) : V.U x < V.U V.z := by
    rcases hx with hx | hx
    · exact connectedComponentIn_subset _ _ (hAw hx)
    · exact connectedComponentIn_subset _ _ (hBw hx)
  obtain ⟨x₀, hx₀, hmax⟩ := hcompact.exists_isMaxOn
    ⟨V.mA, Or.inl (interior_subset hmA)⟩ V.isEKPotential.smooth.continuous.continuousOn
  have hgap : 0 < V.U V.z - V.U x₀ := sub_pos.mpr (hbelow x₀ hx₀)
  obtain ⟨ρ, hρ, hscale⟩ := exists_isNeckScale V
  refine ⟨min ρ ((V.U V.z - V.U x₀) / 9), lt_min hρ (by positivity), ?_⟩
  intro r hr
  have hrρ : r ≤ ρ := hr.2.trans (min_le_left _ _)
  have hrgap : r ≤ (V.U V.z - V.U x₀) / 9 := hr.2.trans (min_le_right _ _)
  obtain ⟨r', hr', hpotential⟩ := (hscale r ⟨hr.1, hrρ⟩).potential_bounds
  have hgcont := (continuous_saddleLongQuad V).comp (continuous_saddleS V)
  have hGcont := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
  have hclosed : closure (neck V r) ⊆
      {x | saddleLongQuad V (saddleS V x) ≤ 4 * r ∧
        saddleTransQuad V (saddleY V x) ≤ r} :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le hgcont continuous_const).inter (isClosed_le hGcont continuous_const))
  obtain ⟨_, _, _, _, _, he, _, _, _, _, _, _, _⟩ := saddle_axis_canonical V
  apply Set.disjoint_left.mpr
  intro x hx hterminal
  obtain ⟨hg, hG⟩ := hclosed hx
  have hbox : x ∈ neckBox V r' := by
    constructor <;> linarith only [hg, hG, hr', hr.1]
  have hGnonneg : 0 ≤ saddleTransQuad V (saddleY V x) := by
    by_cases hy : saddleY V x = 0
    · simp only [hy, saddleTransQuad, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
        mul_zero, le_refl]
    · exact (saddleTransQuad_pos V _ (saddleY_mem_orthogonal V he x) hy).le
  have hlower := (hpotential x hbox).1
  have hupper : V.U x ≤ V.U x₀ := hmax hterminal
  linarith only [hlower, hupper, hg, hGnonneg, hrgap, hgap]

end EyringKramer

end
