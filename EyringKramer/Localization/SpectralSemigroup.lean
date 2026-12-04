/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-! # Heat semigroups of nonnegative self-adjoint operators

The construction uses the Lumer--Phillips theorem and the Yosida approximations
from Tau Ceti. The generator is identified on its entire domain.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal InnerProductSpace RealInnerProductSpace
open TauCeti.Semigroups

namespace EyringKramer.Localization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem quotient_tendsto_iff (S : StronglyContinuousSemigroup H) (x y : H) :
    Tendsto (fun t : ℝ => t⁻¹ • (S.realOperator t x - x)) (𝓝[>] 0) (𝓝 y) ↔
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S t x - x)) (𝓝[>] 0) (𝓝 y) := by
  rw [← NNReal.coe_zero, ← NNReal.map_coe_nhdsGT, tendsto_map'_iff]
  simp only [Function.comp_def, S.realOperator_coe]

omit [CompleteSpace H] in
private theorem generator_graph_iff (S : StronglyContinuousSemigroup H) (x y : H) :
    (x, y) ∈ S.generator.graph ↔
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S t x - x)) (𝓝[>] 0) (𝓝 y) := by
  rw [S.mem_graph_generator_iff_tendsto]
  simpa only [one_div] using quotient_tendsto_iff S x y

private def heatBundle (A : H →ₗ.[ℝ] H) (P : ℝ≥0 → H →L[ℝ] H)
    (hP : IsHeatSemigroup A P) : StronglyContinuousSemigroup H where
  toFun := P
  map_zero' := hP.1
  map_add' := hP.2.1
  continuousAt_zero' x := (hP.2.2.1 x).continuousAt

omit [CompleteSpace H] in
private theorem neg_graph_iff (A : H →ₗ.[ℝ] H) (x y : H) :
    (x, y) ∈ (-A).graph ↔ (x, -y) ∈ A.graph := by
  simp only [← LinearPMap.exists_apply_eq_iff_mem_graph, LinearPMap.neg_domain,
    LinearPMap.neg_apply, neg_eq_iff_eq_neg]

omit [CompleteSpace H] in
private theorem heatBundle_generator (A : H →ₗ.[ℝ] H) (P : ℝ≥0 → H →L[ℝ] H)
    (hP : IsHeatSemigroup A P) : (heatBundle A P hP).generator = -A := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x, y⟩
  rw [generator_graph_iff, neg_graph_iff, hP.2.2.2]
  simp only [neg_neg]
  rfl

private theorem isHeatSemigroup_of_generator (A : H →ₗ.[ℝ] H)
    (S : StronglyContinuousSemigroup H) (hS : S.generator = -A) :
    IsHeatSemigroup A (fun t => S t) := by
  refine ⟨S.map_zero, S.map_add, ?_, ?_⟩
  · intro x
    have h := (S.continuous_realOperator_apply x).comp NNReal.continuous_coe
    dsimp only [Function.comp_def] at h
    simpa only [S.realOperator_coe] using h
  · intro x y
    rw [← generator_graph_iff, hS, neg_graph_iff, neg_neg]

private theorem heatSemigroup_unique (A : H →ₗ.[ℝ] H)
    (P Q : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P)
    (hQ : IsHeatSemigroup A Q) : P = Q := by
  have h := StronglyContinuousSemigroup.eq_of_generator_eq
    ((heatBundle_generator A P hP).trans (heatBundle_generator A Q hQ).symm)
  exact congrArg StronglyContinuousSemigroup.toFun h

private theorem shifted_neg_isMDissipative (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (γ : ℝ) (hgap : ∀ u : A.domain, γ * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), A u⟫) :
    IsMDissipative (LinearPMap.subScalar (-A) (-γ)) := by
  have hd : IsDissipative (LinearPMap.subScalar (-A) (-γ)) :=
    (isDissipative_iff_real_inner_nonpos _).mpr fun x => by
      rw [LinearPMap.subScalar_apply, LinearPMap.neg_apply, inner_sub_left,
        inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h := hgap ⟨x, by simpa only [LinearPMap.subScalar_domain,
        LinearPMap.neg_domain] using x.property⟩
      rw [real_inner_comm] at h
      linarith only [h]
  apply hd.isMDissipative one_pos
  have hb : ∀ x : A.domain,
      (1 : ℝ) * ‖(x : H)‖ ≤ ‖(γ - 1) • (x : H) - A x‖ := by
    intro x
    have h := LinearPMap.sub_mul_norm_le_norm_smul_sub (A := A) (γ := γ)
      (by simpa only [RCLike.re_to_real, real_inner_comm] using hgap) (γ - 1) x
    simpa only [sub_sub_cancel, RCLike.ofReal_real_eq_id, id_eq] using h
  intro y
  obtain ⟨x, hx⟩ := hA.smul_sub_surjective_of_norm_le one_pos hb (-y)
  refine ⟨⟨x, by simpa only [LinearPMap.subScalar_domain, LinearPMap.neg_domain]
    using x.property⟩, ?_⟩
  dsimp only at hx ⊢
  rw [LinearPMap.subScalar_apply, LinearPMap.neg_apply, one_smul]
  calc
    (x : H) - (-A x - (-γ) • (x : H)) = -((γ - 1) • (x : H) - A x) := by module
    _ = y := by rw [hx, neg_neg]

private theorem neg_isMDissipative (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) : IsMDissipative (-A) := by
  have hgap : ∀ u : A.domain, (0 : ℝ) * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), A u⟫ := by
    simpa only [zero_mul] using hnonneg
  simpa only [neg_zero, LinearPMap.subScalar_zero] using
    shifted_neg_isMDissipative A hA 0 hgap

private theorem heatSemigroup_existsUnique (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) :
    ∃! P : ℝ≥0 → H →L[ℝ] H, IsHeatSemigroup A P := by
  have hdense : Dense ((-A).domain : Set H) := hA.dense_domain
  obtain ⟨S, hS⟩ := IsMDissipative.exists_contractionSemigroup_generator_eq
    (neg_isMDissipative A hA hnonneg) hdense
  refine ⟨fun t => S t, isHeatSemigroup_of_generator A _ hS, ?_⟩
  intro Q hQ
  exact heatSemigroup_unique A Q _ hQ (isHeatSemigroup_of_generator A _ hS)

private theorem heatSemigroup_decay (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) (γ : ℝ)
    (hgap : ∀ u : A.domain, γ * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), A u⟫) :
    ∀ t : ℝ≥0, ‖P t‖ ≤ Real.exp (-γ * (t : ℝ)) := by
  have hdense : Dense ((LinearPMap.subScalar (-A) (-γ)).domain : Set H) := by
    simpa only [LinearPMap.subScalar_domain, LinearPMap.neg_domain] using hA.dense_domain
  obtain ⟨S, hS⟩ := IsMDissipative.exists_contractionSemigroup_generator_eq
    (shifted_neg_isMDissipative A hA γ hgap) hdense
  have hgen : (S.toStronglyContinuousSemigroup.expShift γ).generator = -A := by
    rw [StronglyContinuousSemigroup.generator_expShift, hS, LinearPMap.subScalar_subScalar,
      neg_add_cancel, LinearPMap.subScalar_zero]
  have heq := heatSemigroup_unique A P _ hP (isHeatSemigroup_of_generator A _ hgen)
  intro t
  have hcontract : ‖S.toStronglyContinuousSemigroup t‖ ≤ 1 := by
    simpa only [StronglyContinuousSemigroup.realOperator_coe] using S.contracting_real t
  rw [heq]
  dsimp only
  rw [StronglyContinuousSemigroup.expShift_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simpa only [neg_mul, mul_one] using
    mul_le_mul_of_nonneg_left hcontract (Real.exp_nonneg (-(γ * (t : ℝ))))

private theorem symmetric_resolvent (B : H →ₗ.[ℝ] H) (hB : B.IsFormalAdjoint B)
    (lambda : ℝ) (hlambda : lambda ∈ B.resolventSet) : IsSelfAdjoint (B.resolvent lambda) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hconj : (starRingEnd ℝ) lambda = lambda := by
    simp only [starRingEnd_apply, star_trivial]
  simpa only [hconj] using hB.adjoint_resolvent_eq hlambda (hconj.symm ▸ hlambda)

private theorem heatSemigroup_selfAdjoint (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) :
    ∀ t, IsSelfAdjoint (P t) := by
  have hd := neg_isMDissipative A hA hnonneg
  have hdense : Dense ((-A).domain : Set H) := hA.dense_domain
  let S := hd.yosidaLimitSemigroup hdense
  have hS : S.toStronglyContinuousSemigroup.generator = -A :=
    hd.yosidaLimitSemigroup_generator hdense
  have heq := heatSemigroup_unique A P _ hP (isHeatSemigroup_of_generator A _ hS)
  have hformal : (-A).IsFormalAdjoint (-A) := by
    intro x y
    simp only [LinearPMap.neg_apply, inner_neg_left, inner_neg_right, hA.isFormalAdjoint x y]
  intro t
  rw [heq]
  simp only [ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  have hlimx := hd.tendsto_yosidaLimitSemigroup hdense t x
  have hlimy := hd.tendsto_yosidaLimitSemigroup hdense t y
  have hsym : ∀ᶠ lambda : ℝ in atTop,
      IsSelfAdjoint (NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation (-A) lambda)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlambda
    have hR := symmetric_resolvent (-A) hformal lambda (hd.mem_resolventSet hlambda)
    have hY : IsSelfAdjoint (LinearPMap.yosidaApproximation (-A) lambda) := by
      rw [LinearPMap.yosidaApproximation_def]
      exact ((IsSelfAdjoint.all _).smul hR).sub
        ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
    exact ((IsSelfAdjoint.all _).smul hY).exp
  have hleft := hlimx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  have hright := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) hlimy
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [hsym] with lambda hlambda
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hlambda x y).symm

private theorem heatSemigroup_inverse_integral (A : H →ₗ.[ℝ] H)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) (γ : ℝ) (hγ : 0 < γ)
    (hdecay : ∀ t : ℝ≥0, ‖P t‖ ≤ Real.exp (-γ * (t : ℝ))) (x : H) :
    Integrable (fun t : ℝ => P (Real.toNNReal t) x) (volume.restrict (Ici 0)) ∧
      ∃ hx : (∫ t in Ici (0 : ℝ), P (Real.toNNReal t) x) ∈ A.domain,
        A ⟨(∫ t in Ici (0 : ℝ), P (Real.toNNReal t) x), hx⟩ = x := by
  let S := heatBundle A P hP
  have hOrbit (t : ℝ) : S.realOperator t x = P (Real.toNNReal t) x := by
    rw [S.realOperator_def]
    rfl
  have hb : S.HasGrowthBound (-γ) 1 :=
    StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht => by
      rw [S.realOperator_def]
      change ‖P t.toNNReal‖ ≤ 1 * Real.exp (-γ * t)
      simpa only [one_mul, Real.coe_toNNReal t ht] using hdecay t.toNNReal
  have hγ' : -γ < 0 := neg_neg_of_pos hγ
  have hi := S.integrableOn_resolvent_integrand hb 0 hγ' x
  have hi' : IntegrableOn (fun t : ℝ => P (Real.toNNReal t) x) (Ioi 0) := by
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_smul, hOrbit] using hi
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi', ?_⟩
  have hR : S.resolvent hb 0 hγ' x = ∫ t in Ici (0 : ℝ), P (Real.toNNReal t) x := by
    rw [S.resolvent_apply]
    simp only [zero_mul, neg_zero, Real.exp_zero, one_smul, hOrbit]
    exact integral_Ici_eq_integral_Ioi.symm
  have hg : ((∫ t in Ici (0 : ℝ), P (Real.toNNReal t) x), -x) ∈ S.generator.graph := by
    rw [← hR]
    apply (LinearPMap.mem_graph_iff _).mpr
    refine ⟨⟨_, ?_⟩, rfl, ?_⟩
    · rw [S.generator_domain]
      exact S.resolvent_mem_domain hb 0 hγ' x
    · simpa only [zero_smul, zero_sub, neg_eq_iff_eq_neg] using
        S.resolventRightInv hb 0 hγ' x
  rw [heatBundle_generator, neg_graph_iff, neg_neg] at hg
  exact (LinearPMap.exists_apply_eq_iff_mem_graph A).mpr hg

/-- A nonnegative self-adjoint operator generates a unique symmetric heat semigroup. Every
quadratic-form lower bound gives the corresponding exponential decay, and a positive lower bound
identifies the inverse with the integral of the orbit. -/
theorem nonnegative_selfAdjoint_heat_semigroup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) :
    (∃! P : ℝ≥0 → H →L[ℝ] H, IsHeatSemigroup A P) ∧
      ∀ (P : ℝ≥0 → H →L[ℝ] H), IsHeatSemigroup A P →
        (∀ t, IsSelfAdjoint (P t)) ∧ ∀ γ : ℝ, 0 ≤ γ →
          (∀ u : A.domain, γ * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), A u⟫) →
            (∀ t : ℝ≥0, ‖P t‖ ≤ Real.exp (-γ * (t : ℝ))) ∧
              (0 < γ → ∀ x : H,
                Integrable (fun t : ℝ => P (Real.toNNReal t) x) (volume.restrict (Ici 0)) ∧
                  ∃ hx : (∫ t in Ici (0 : ℝ), P (Real.toNNReal t) x) ∈ A.domain,
                    A ⟨(∫ t in Ici (0 : ℝ), P (Real.toNNReal t) x), hx⟩ = x) := by
  refine ⟨heatSemigroup_existsUnique A hA hnonneg, ?_⟩
  intro P hP
  refine ⟨heatSemigroup_selfAdjoint A hA hnonneg P hP, ?_⟩
  intro γ _ hgap
  have hdecay := heatSemigroup_decay A hA P hP γ hgap
  exact ⟨hdecay, fun hγ x => heatSemigroup_inverse_integral A P hP γ hγ hdecay x⟩

end EyringKramer.Localization

end
