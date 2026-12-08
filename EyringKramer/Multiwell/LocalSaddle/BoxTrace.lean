/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import TauCeti.Analysis.Sobolev.W1p.Extension

import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # The zero-trace space on the product box -/

noncomputable section

open AffineMap Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.LocalSaddle

private abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem precisionQuadratic_eq_quadraticPhase {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (x : X d) :
    precisionQuadratic S x = quadraticPhase S x := by
  simp only [precisionQuadratic, quadraticPhase, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc]

private def axialQuadratic {d : ℕ} (a e : X d) (lam : ℝ) (x : X d) : ℝ :=
  lam * ⟪x - a, e⟫ ^ 2 / 2

private def transverseQuadratic {d : ℕ} (a e : X d) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : X d) : ℝ :=
  quadraticPhase S (x - a - ⟪x - a, e⟫ • e)

private theorem continuous_axialQuadratic {d : ℕ} (a e : X d) (lam : ℝ) :
    Continuous (axialQuadratic a e lam) := by
  unfold axialQuadratic
  fun_prop

private theorem continuous_transverseQuadratic {d : ℕ} (a e : X d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (transverseQuadratic a e S) := by
  refine (continuous_quadraticPhase S).comp ?_
  fun_prop

private theorem isOpen_productBox {d : ℕ} (a e : X d) (lam : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    IsOpen (productBox a e lam S r) := by
  have hbox : productBox a e lam S r =
      {x | axialQuadratic a e lam x < 4 * r} ∩ {x | transverseQuadratic a e S x < r} := by
    ext x
    simp only [productBox, mem_ofPred_eq, mem_inter_iff, precisionQuadratic_eq_quadraticPhase,
      axialQuadratic, transverseQuadratic]
  rw [hbox]
  exact (isOpen_lt (continuous_axialQuadratic a e lam) continuous_const).inter
    (isOpen_lt (continuous_transverseQuadratic a e S) continuous_const)

private theorem axialQuadratic_homothety {d : ℕ} (a e : X d) (lam t : ℝ) (x : X d) :
    axialQuadratic a e lam (homothety a t x) = t ^ 2 * axialQuadratic a e lam x := by
  have hsub : homothety a t x - a = t • (x - a) := by
    rw [homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  rw [axialQuadratic, hsub, real_inner_smul_left, axialQuadratic]
  ring

private theorem transverseQuadratic_homothety {d : ℕ} (a e : X d)
    (S : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : X d) :
    transverseQuadratic a e S (homothety a t x) =
      t ^ 2 * transverseQuadratic a e S x := by
  have hsub : homothety a t x - a = t • (x - a) := by
    rw [homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  rw [transverseQuadratic, hsub, real_inner_smul_left, ← smul_smul, ← smul_sub,
    quadraticPhase_smul, transverseQuadratic]

private theorem isCompact_closedProductBox {d : ℕ} (a e : X d) (he : ‖e‖ = 1) (lam : ℝ)
    (hlam : 0 < lam) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) (r : ℝ) (hr : 0 < r) :
    IsCompact {x | axialQuadratic a e lam x ≤ 4 * r ∧ transverseQuadratic a e S x ≤ r} := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticPhase S hS
  have hclosed : IsClosed
      {x | axialQuadratic a e lam x ≤ 4 * r ∧ transverseQuadratic a e S x ≤ r} :=
    (isClosed_le (continuous_axialQuadratic a e lam) continuous_const).inter
      (isClosed_le (continuous_transverseQuadratic a e S) continuous_const)
  apply (isCompact_closedBall a (Real.sqrt (8 * r / lam) + Real.sqrt (r / c))).of_isClosed_subset
    hclosed
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hx
  let s := ⟪x - a, e⟫
  let y := x - a - s • e
  have hs : |s| ≤ Real.sqrt (8 * r / lam) := by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
    rw [sq_abs, le_div_iff₀ hlam]
    change lam * s ^ 2 / 2 ≤ 4 * r at hx₁
    linarith
  have hy : ‖y‖ ≤ Real.sqrt (r / c) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    rw [le_div_iff₀ hc, mul_comm]
    exact (hcoerc y).trans hx₂
  rw [mem_closedBall, dist_eq_norm, show x - a = s • e + y by dsimp [y]; abel]
  calc
    ‖s • e + y‖ ≤ ‖s • e‖ + ‖y‖ := norm_add_le _ _
    _ ≤ _ := by simpa only [norm_smul, Real.norm_eq_abs, he, mul_one] using add_le_add hs hy

private theorem hasFDerivAt_homothety {d : ℕ} (a : X d) (t : ℝ) (x : X d) :
    HasFDerivAt (homothety a t) (t • ContinuousLinearMap.id ℝ (X d)) x := by
  exact (((hasFDerivAt_id x).sub_const a).const_smul t).add_const a

private abbrev H1 {d : ℕ} (Ω : Opens (X d)) := W1p (volume : Measure (X d)) Ω 2

private theorem differentiable_homothety {d : ℕ} (a : X d) (t : ℝ) :
    Differentiable ℝ (homothety a t) :=
  fun x => (hasFDerivAt_homothety a t x).differentiableAt

private theorem norm_fderiv_homothety_le {d : ℕ} (a : X d) {t : ℝ} (ht : 1 ≤ t)
    (ht' : t ≤ 2) (x : X d) :
    ‖fderiv ℝ (homothety a t) x‖ ≤ 2 := by
  rw [(hasFDerivAt_homothety a t x).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ t)]
  exact (mul_le_of_le_one_right (by linarith) (ContinuousLinearMap.norm_id_le)).trans ht'

private theorem one_le_abs_det_fderiv_homothety {d : ℕ} (a : X d) {t : ℝ} (ht : 1 ≤ t)
    (x : X d) :
    1 ≤ |(fderiv ℝ (homothety a t) x).det| := by
  rw [(hasFDerivAt_homothety a t x).fderiv]
  change 1 ≤ |LinearMap.det (t • LinearMap.id : X d →ₗ[ℝ] X d)|
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow,
    abs_of_nonneg (by linarith : 0 ≤ t)]
  exact one_le_pow₀ ht

private def dilateRestrict {d : ℕ} (Ω : Opens (X d)) (a : X d) {t : ℝ} (ht : 1 ≤ t)
    (ht' : t ≤ 2) : H1 (⊤ : Opens (X d)) →L[ℝ] H1 Ω :=
  W1p.compL (homothety a t) ENNReal.ofNat_ne_top
    (differentiable_homothety a t).differentiableOn
    (homothety_injective a (by linarith)).injOn (fun _ _ => trivial)
    (fun x _ => norm_fderiv_homothety_le a ht ht' x) one_pos
    (fun x _ => one_le_abs_det_fderiv_homothety a ht x)

private theorem norm_dilateRestrict_le {d : ℕ} (Ω : Opens (X d)) (a : X d) {t : ℝ}
    (ht : 1 ≤ t) (ht' : t ≤ 2) : ‖dilateRestrict Ω a ht ht'‖ ≤ 2 := by
  simpa only [dilateRestrict, inv_one, Real.one_rpow, mul_one, max_eq_right (by norm_num :
    (1 : ℝ) ≤ 2)] using W1p.opNorm_compL_le (mu := (volume : Measure (X d))) (p := 2)
      (U := Ω) (V := ⊤) (homothety a t) ENNReal.ofNat_ne_top
      (differentiable_homothety a t).differentiableOn
      (homothety_injective a (by linarith)).injOn (fun _ _ => trivial)
      (fun x _ => norm_fderiv_homothety_le a ht ht' x) one_pos
      (fun x _ => one_le_abs_det_fderiv_homothety a ht x)

private theorem ae_homothety {d : ℕ} (Ω : Opens (X d)) (a : X d) {t : ℝ} (ht : 1 ≤ t)
    {P : X d → Prop} (h : ∀ᵐ x ∂(volume : Measure (X d)), P x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (X d)), P (homothety a t x) := by
  have hqm : QuasiMeasurePreserving (homothety a t) volume volume :=
    ⟨(differentiable_homothety a t).continuous.measurable.aemeasurable, by
      rw [Measure.map_addHaar_homothety volume a (show t ≠ 0 by linarith)]
      exact Measure.smul_absolutelyContinuous⟩
  exact ae_restrict_of_ae (hqm.ae h)

private theorem value_dilateRestrict_ae {d : ℕ} {Ω : Opens (X d)} (a : X d) {t : ℝ}
    (ht : 1 ≤ t) (ht' : t ≤ 2) (u : H1 (⊤ : Opens (X d))) :
    W1p.value (dilateRestrict Ω a ht ht' u) =ᵐ[volume.restrict (Ω : Set (X d))]
      fun x => W1p.value u (homothety a t x) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

private theorem gradient_dilateRestrict_ae {d : ℕ} {Ω : Opens (X d)} (a : X d) {t : ℝ}
    (ht : 1 ≤ t) (ht' : t ≤ 2) (u : H1 (⊤ : Opens (X d))) :
    W1p.gradient (dilateRestrict Ω a ht ht' u) =ᵐ[volume.restrict (Ω : Set (X d))]
      fun x => t • W1p.gradient u (homothety a t x) := by
  have h := W1p.gradient_compL_ae (mu := volume) (U := Ω) (V := ⊤) (p := 2)
    (homothety a t) ENNReal.ofNat_ne_top (differentiable_homothety a t).differentiableOn
    (homothety_injective a (by linarith)).injOn (fun _ _ => trivial)
    (fun x _ => norm_fderiv_homothety_le a ht ht' x) one_pos
    (fun x _ => one_le_abs_det_fderiv_homothety a ht x) u
  filter_upwards [h] with x hx
  simpa only [dilateRestrict, (hasFDerivAt_homothety a t x).fderiv, map_smulₛₗ,
    ContinuousLinearMap.adjoint_id, conj_trivial, smul_apply,
    ContinuousLinearMap.id_apply] using hx

private theorem tendsto_Lp_of_uniform_bound {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} [IsFiniteMeasure μ]
    {u : ℕ → Lp F 2 μ} {v : Lp F 2 μ} {g : ℕ → E → F} {f : E → F}
    (hu : ∀ n, u n =ᵐ[μ] g n) (hv : v =ᵐ[μ] f) {C : ℝ}
    (hC : ∀ n x, ‖g n x‖ ≤ C) (hCf : ∀ x, ‖f x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto u atTop (𝓝 v) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
    (.of_forall fun n => (Lp.aestronglyMeasurable (u n)).congr (hu n))
    (memLp_const (2 * C : ℝ)) (.of_forall fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ hlim)).congr fun n => eLpNorm_congr_ae ((hu n).sub hv).symm
  rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (calc
    ‖g n x - f x‖ ≤ ‖g n x‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ 2 * C := by linarith [hC n x, hCf x]
    _ ≤ ‖2 * C‖ := le_abs_self _)

private theorem tendsto_dilateRestrict {d : ℕ} (Ω : Opens (X d))
    (hΩ : Bornology.IsBounded (Ω : Set (X d))) (a : X d) {t : ℕ → ℝ}
    (ht : ∀ n, 1 ≤ t n) (ht' : ∀ n, t n ≤ 2) (htlim : Tendsto t atTop (𝓝 1))
    (u : H1 (⊤ : Opens (X d))) :
    Tendsto (fun n => dilateRestrict Ω a (ht n) (ht' n) u) atTop
      (𝓝 (W1p.restrictL le_top u : H1 Ω)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (X d))) :=
    isFiniteMeasure_restrict.2 (hΩ.measure_lt_top).ne
  refine ContinuousLinearMap.tendsto_apply_of_dense
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top)
    (C := 2) (f := fun n => dilateRestrict Ω a (ht n) (ht' n))
    (g := W1p.restrictL le_top)
    (.of_forall fun n => norm_dilateRestrict_le Ω a (ht n) (ht' n)) ?_ u
  rintro _ ⟨φ, rfl⟩
  let w : H1 (⊤ : Opens (X d)) := W1p.ofTestFunctionₗ volume ⊤ 2 φ
  have hv := W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  have hg := W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  have hx (x : X d) : Tendsto (fun n => homothety a (t n) x) atTop (𝓝 x) := by
    simpa only [homothety_apply, vsub_eq_sub, vadd_eq_add, one_smul, sub_add_cancel] using
      (htlim.smul (tendsto_const_nhds (x := x - a))).add_const a
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hgrad : Continuous (gradient (φ : X d → ℝ)) :=
    φ.contDiff.continuous_gradient (by simp)
  have hcgrad : HasCompactSupport (gradient (φ : X d → ℝ)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (X d)).symm)
  obtain ⟨B, hB⟩ := hcgrad.exists_bound_of_continuous hgrad
  apply W1p.tendsto_iff_value_gradient.2
  constructor
  · exact tendsto_Lp_of_uniform_bound (g := fun n x => φ (homothety a (t n) x))
      (fun n => (value_dilateRestrict_ae a (ht n) (ht' n) w).trans (ae_homothety Ω a (ht n) hv))
      ((W1p.value_restrictL_ae le_top w).trans (ae_restrict_of_ae hv))
      (fun n x => hM _) hM (fun x => (φ.continuous.tendsto x).comp (hx x))
  · refine tendsto_Lp_of_uniform_bound
      (g := fun n x => t n • gradient (φ : X d → ℝ) (homothety a (t n) x))
      (fun n => (gradient_dilateRestrict_ae a (ht n) (ht' n) w).trans ?_)
      ((W1p.gradient_restrictL_ae le_top w).trans (ae_restrict_of_ae hg))
      (C := 2 * B) ?_ ?_ ?_
    · filter_upwards [ae_homothety Ω a (ht n) hg] with x hx
      rw [hx]
    · intro n x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht n] : 0 ≤ t n)]
      exact (mul_le_mul_of_nonneg_left (hB _) (by linarith [ht n])).trans
        (mul_le_mul_of_nonneg_right (ht' n) ((norm_nonneg _).trans (hB 0)))
    · intro x
      linarith [hB x, norm_nonneg (gradient (φ : X d → ℝ) x)]
    · intro x
      simpa only [Function.comp_apply, one_smul] using
        htlim.smul ((hgrad.tendsto x).comp (hx x))

private theorem restrict_mem_w1p0_of_vanishes {d : ℕ} (a e : X d) (he : ‖e‖ = 1)
    (lam : ℝ) (hlam : 0 < lam) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (r : ℝ) (hr : 0 < r) (u : H1 (⊤ : Opens (X d)))
    (hu : ∀ᵐ x ∂volume, x ∉ productBox a e lam S r → W1p.value u x = 0) :
    let Ω : Opens (X d) := ⟨productBox a e lam S r, isOpen_productBox a e lam S r⟩
    W1p.restrictL (le_top : Ω ≤ ⊤) u ∈ w1p0Submodule volume Ω 2 := by
  let Ω : Opens (X d) := ⟨productBox a e lam S r, isOpen_productBox a e lam S r⟩
  let K := {x | axialQuadratic a e lam x ≤ 4 * r ∧ transverseQuadratic a e S x ≤ r}
  have hK : IsCompact K := isCompact_closedProductBox a e he lam hlam S hS r hr
  have hΩK : (Ω : Set (X d)) ⊆ K := by
    intro x hx
    change axialQuadratic a e lam x < 4 * r ∧
      precisionQuadratic S (x - a - ⟪x - a, e⟫ • e) < r at hx
    rw [precisionQuadratic_eq_quadraticPhase] at hx
    exact ⟨hx.1.le, hx.2.le⟩
  let t (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 1 < t n := lt_add_of_pos_right _ (by positivity)
  have ht' (n : ℕ) : t n ≤ 2 := by
    have := div_le_one_of_le₀ (by simp : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
    dsimp [t]
    linarith
  have htlim : Tendsto t atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  refine (w1p0Submodule volume Ω 2).isClosed.mem_of_tendsto
    (tendsto_dilateRestrict Ω (hK.isBounded.subset hΩK) a (fun n => (ht n).le) ht' htlim u)
    (.of_forall fun n => ?_)
  -- The inverse homothety sends the compact closed box strictly inside the open box.
  let K' := homothety a (t n) ⁻¹' K
  have htn : t n ≠ 0 := by linarith [ht n]
  have hK' : IsCompact K' := by
    have heq : K' = homothety a (t n)⁻¹ '' K := by
      ext x
      constructor
      · intro hx
        exact ⟨homothety a (t n) x, hx,
          (homothety_eq_iff_of_mul_eq_one (mul_inv_cancel₀ htn)).1 rfl⟩
      · rintro ⟨y, hy, hxy⟩
        change homothety a (t n) x ∈ K
        rwa [(homothety_eq_iff_of_mul_eq_one (mul_inv_cancel₀ htn)).2 hxy]
    rw [heq]
    exact hK.image (differentiable_homothety a (t n)⁻¹).continuous
  refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK' ?_ ?_
  · intro x hx
    change axialQuadratic a e lam (homothety a (t n) x) ≤ 4 * r ∧
      transverseQuadratic a e S (homothety a (t n) x) ≤ r at hx
    rw [axialQuadratic_homothety, transverseQuadratic_homothety] at hx
    change axialQuadratic a e lam x < 4 * r ∧
      precisionQuadratic S (x - a - ⟪x - a, e⟫ • e) < r
    rw [precisionQuadratic_eq_quadraticPhase]
    have hsq : 1 < t n ^ 2 := one_lt_pow₀ (ht n) (by norm_num)
    have hlt {q b : ℝ} (hb : 0 < b) (hq : t n ^ 2 * q ≤ b) : q < b :=
      ((le_div_iff₀ (zero_lt_one.trans hsq)).2 (mul_comm (t n ^ 2) q ▸ hq)).trans_lt
        (div_lt_self hb hsq)
    exact ⟨hlt (by positivity) hx.1, hlt hr hx.2⟩
  · filter_upwards [value_dilateRestrict_ae (Ω := Ω) a (ht n).le (ht' n) u,
      ae_homothety Ω a (ht n).le hu] with x hv hzero hx
    rw [hv]
    exact hzero fun hmem => hx (hΩK hmem)

private theorem extension_supported {d : ℕ} {Ω : Opens (X d)}
    (w : W1p0 (volume : Measure (X d)) Ω 2) :
    ∃ v g, MemSupportedH1 (Ω : Set (X d)) v g ∧
      v =ᵐ[volume] (Ω : Set (X d)).indicator (W1p.value (w : H1 Ω)) ∧
      g =ᵐ[volume] (Ω : Set (X d)).indicator (W1p.gradient (w : H1 Ω)) := by
  let u : H1 (⊤ : Opens (X d)) := W1p0.extendByZeroL le_top w
  have hv := W1p0.value_extendByZeroL_top_ae w
  have hg := W1p0.gradient_extendByZeroL_top_ae w
  have hweak := EyringKramer.Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.2
    (W1p.hasWeakFDerivOn u)
  refine ⟨W1p.value u, W1p.gradient u, ⟨hweak, ?_, ?_, ?_⟩, hv, hg⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u)
  · simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
  · filter_upwards [hv] with x hx hnot
    exact hx.trans (indicator_of_notMem hnot _)

private theorem exists_wholeSpaceJet {d : ℕ} {v : X d → ℝ} {g : X d → X d}
    (hweak : IsWeakGradient v g) (hv : MemLp v 2 volume) (hg : MemLp g 2 volume) :
    ∃ u : H1 (⊤ : Opens (X d)),
      W1p.value u =ᵐ[volume] v ∧ W1p.gradient u =ᵐ[volume] g := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
      (mu := volume) (Omega := ⊤) (p := 2)
      (by simpa using hv) (by simpa using hg)
      (EyringKramer.Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.1 hweak))

private theorem ae_eq_of_indicator_ae_eq {d : ℕ} {F : Type*} [Zero F] {Ω : Opens (X d)}
    {u v : X d → F} (h : u =ᵐ[volume] (Ω : Set (X d)).indicator v) :
    u =ᵐ[volume.restrict (Ω : Set (X d))] v := by
  have hi : (Ω : Set (X d)).indicator v =ᵐ[volume.restrict (Ω : Set (X d))] v :=
    indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet
  exact Filter.EventuallyEq.trans (ae_restrict_of_ae h) hi

public section

/-- Supported whole-space Sobolev jets correspond uniquely to zero-trace jets on the box. -/
theorem supported_variations_eq_h1zero {d : ℕ} (a e : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (lam : ℝ) (hlam : 0 < lam) (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (r : ℝ) (hr : 0 < r) :
    ∃ hN : IsOpen (productBox a e lam S r),
      let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨productBox a e lam S r, hN⟩
      (∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemSupportedH1 (productBox a e lam S r) v g ↔
          ∃! w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
            v =ᵐ[volume] (productBox a e lam S r).indicator
              (W1p.value (w : W1p volume Ω 2)) ∧
            g =ᵐ[volume] (productBox a e lam S r).indicator
              (W1p.gradient (w : W1p volume Ω 2))) ∧
      (∀ w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
        ∃ v g, MemSupportedH1 (productBox a e lam S r) v g ∧
          v =ᵐ[volume.restrict (productBox a e lam S r)] W1p.value (w : W1p volume Ω 2) ∧
          g =ᵐ[volume.restrict (productBox a e lam S r)] W1p.gradient (w : W1p volume Ω 2)) := by
  let Ω : Opens (X d) := ⟨productBox a e lam S r, isOpen_productBox a e lam S r⟩
  refine ⟨Ω.isOpen, ?_, ?_⟩
  · intro v g
    constructor
    · rintro ⟨hweak, hv, hg, hs⟩
      obtain ⟨u, huv, hug⟩ := exists_wholeSpaceJet hweak hv hg
      have hsu : ∀ᵐ x ∂volume, x ∉ (Ω : Set (X d)) → W1p.value u x = 0 := by
        filter_upwards [huv, hs] with x hx hzero hnot
        exact hx.trans (hzero hnot)
      let w : W1p0 (volume : Measure (X d)) Ω 2 :=
        ⟨W1p.restrictL le_top u, restrict_mem_w1p0_of_vanishes a e he lam hlam S hS r hr u hsu⟩
      have hwv : W1p.value (w : H1 Ω) =ᵐ[volume.restrict (Ω : Set (X d))] v :=
        (W1p.value_restrictL_ae le_top u).trans (ae_restrict_of_ae huv)
      have hvi : v =ᵐ[volume] (Ω : Set (X d)).indicator (W1p.value (w : H1 Ω)) := by
        have hmeas := Ω.isOpen.measurableSet
        have hI := (ae_eq_restrict_iff_indicator_ae_eq hmeas).1 hwv.symm
        have hzero : v =ᵐ[volume.restrict (Ω : Set (X d))ᶜ] 0 :=
          (ae_restrict_iff' hmeas.compl).2 hs
        exact (indicator_ae_eq_of_restrict_compl_ae_eq_zero hmeas hzero).symm.trans hI
      let z : H1 (⊤ : Opens (X d)) := W1p0.extendByZeroL le_top w
      have hzu : z = u := by
        apply W1p.ext_value
        apply Lp.ext
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          (W1p0.value_extendByZeroL_top_ae w).trans (hvi.symm.trans huv.symm)
      refine ⟨w, ⟨hvi, ?_⟩, ?_⟩
      · exact hug.symm.trans (hzu ▸ W1p0.gradient_extendByZeroL_top_ae w)
      · intro w' hw'
        apply Subtype.ext
        exact W1p.ext_value (Lp.ext
          ((ae_eq_of_indicator_ae_eq hw'.1).symm.trans hwv.symm))
    · rintro ⟨w, ⟨hv, hg⟩, _⟩
      obtain ⟨v', g', h, hv', hg'⟩ := extension_supported w
      obtain ⟨hweak, hV, hG, hs⟩ := h
      have hval := hv'.trans hv.symm
      have hgrad := hg'.trans hg.symm
      exact ⟨hweak.congr_ae hval hgrad, hV.ae_eq hval, hG.ae_eq hgrad, by
        filter_upwards [hval, hs] with x hx hzero hnot
        exact hx.symm.trans (hzero hnot)⟩
  · intro w
    obtain ⟨v, g, h, hv, hg⟩ := extension_supported w
    exact ⟨v, g, h, ae_eq_of_indicator_ae_eq hv, ae_eq_of_indicator_ae_eq hg⟩

/-- The local Dirichlet class is the prescribed lifting plus the zero-trace space,
and its attained energy minimum is the saddle conductance. -/
theorem affine_trace_class {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    ∃ hN : IsOpen N.domain,
      let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
      (∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVariation N v g ↔
          ∃! w : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
            v =ᵐ[volume] N.domain.indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) ∧
            g =ᵐ[volume] N.domain.indicator
              (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))) ∧
      (∀ w : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
        ∃ v g, MemVariation N v g ∧
          v =ᵐ[volume.restrict N.domain] TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) ∧
          g =ᵐ[volume.restrict N.domain] TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)) ∧
      (∀ (ε : Ioc (0 : ℝ) 1) (κ : ℝ),
        IsSaddleConductance N ε κ ↔
          (∃ (v : EuclideanSpace ℝ (Fin d) → ℝ)
              (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            MemVariation N v g ∧
            κ = gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
              (fun x => gradient (lifting N) x + g x)) ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
              (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            MemVariation N v g →
            κ ≤ gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
              (fun x => gradient (lifting N) x + g x)) := by
  obtain ⟨hlam, haxis, _, _, _, _, hprecision, _⟩ := z.axis_spec
  obtain ⟨hN, hclass, hrepresentative⟩ :=
    supported_variations_eq_h1zero z.val z.axis haxis z.lam hlam z.precision hprecision
      N.r N.radius_pos
  refine ⟨hN, hclass, hrepresentative, ?_⟩
  intro ε κ
  have hmeas : MeasurableSet N.domain := hN.measurableSet
  have henergy (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
      gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
          (fun x => gradient (lifting N) x + g x) =
        (ε : ℝ) * ∫ x in N.domain,
          ‖gradient (lifting N) x + g x‖ ^ 2 * Real.exp (-U.U x / ε) := by
    rw [gibbsEnergyOn, gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hmeas]
    simp only [real_inner_self_eq_norm_sq, gibbsDensity,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]
  simp only [henergy]
  rfl

end
end EyringKramer.Multiwell.LocalSaddle
