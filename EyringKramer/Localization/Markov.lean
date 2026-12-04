/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Localization.EulerApproximation
import EyringKramer.Localization.KilledOperator
import EyringKramer.Localization.LpDuality
import EyringKramer.Localization.ScalarCutoff
import EyringKramer.Localization.SobolevCalculus
import EyringKramer.Localization.SpectralSemigroup
import EyringKramer.Localization.Sublevels
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Sobolev
import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-! # Markov bounds for the killed heat semigroup

Testing the resolvent equation with the positive excess over a nonnegative constant
gives the upper bound. Iteration and the strong Euler limit pass it to the heat
semigroup. Linearity gives positivity and the two-sided bound, and symmetry gives the
compatible contraction on L¹.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Localization

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem resolvent_ae_le {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1}
    {A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε)}
    (hA : IsDirichletOperator Tm ε A) {δ : ℝ} (hδ : 0 ≤ δ)
    {f y : Lp ℝ 2 (killedGibbs Tm ε)} (hy : y ∈ A.domain)
    (heq : y + δ • A ⟨y, hy⟩ = f) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂killedGibbs Tm ε, f x ≤ M) :
    ∀ᵐ x ∂killedGibbs Tm ε, y x ≤ M := by
  let μ := killedGibbs Tm ε
  obtain ⟨u, g, hu, hyu, hform⟩ := (hA y (A ⟨y, hy⟩)).mp
    ((LinearPMap.mem_graph_iff _).mpr ⟨⟨y, hy⟩, rfl, rfl⟩)
  let F : ℝ → ℝ := fun s => max (s - M) 0
  let w : 𝓔 → 𝓔 := fun x => deriv F (u x) • g x
  have hshift : LipschitzWith 1 (fun s : ℝ => s - M) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_sub_right, NNReal.coe_one, one_mul]
  have hF : LipschitzWith 1 F := hshift.max_const 0
  have hF0 : F 0 = 0 := max_eq_right (sub_nonpos.mpr hM)
  have hloc : Poisson.MemH1LocOn ⊤ u g :=
    Poisson.memH1LocOn_of_memWeightedH1 hu.1 ⊤
  have hchain := (sobolev_chain_and_truncation (one_le_two.trans V.isEKPotential.two_le_dim)).1
    ⊤ u g hloc F 1 hF
  have hw : MemVD Tm ε (fun x => F (u x)) w := by
    have hd := (hasWeakDifferentialOn_iff_hasWeakFDerivOn isOpen_univ).2 hchain.1
    refine ⟨⟨⟨locallyIntegrableOn_univ.mp hd.1,
      locallyIntegrableOn_univ.mp hchain.1.locallyIntegrableOn_gradient, ?_⟩,
      hF.comp_memLp hF0 hu.1.2.1, ?_⟩, ?_, ?_⟩
    · intro φ hφ hc v
      simpa only [setIntegral_univ, innerSL_apply_apply] using hd.2.2 φ hφ hc (subset_univ _) v
    · refine MemLp.of_le hu.1.2.2 ?_ (Eventually.of_forall fun x => ?_)
      · exact ((measurable_deriv F).comp_aemeasurable hu.1.2.1.aemeasurable
          |>.aestronglyMeasurable).smul hu.1.2.2.aestronglyMeasurable
      · change ‖deriv F (u x) • g x‖ ≤ ‖g x‖
        rw [norm_smul]
        simpa only [NNReal.coe_one, one_mul] using
          mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hF) (norm_nonneg _)
    · exact hu.2.1.mono fun x hx hxA => (congrArg F (hx hxA)).trans hF0
    · exact hu.2.2.mono fun x hx hxB => (congrArg F (hx hxB)).trans hF0
  have hmon : Monotone F := fun _ _ hab => max_le_max (sub_le_sub_right hab M) le_rfl
  have henergy : 0 ≤ energyForm V ε g w := by
    refine mul_nonneg (noise_pos ε).le (integral_nonneg fun x => ?_)
    change 0 ≤ ⟪g x, deriv F (u x) • g x⟫
    rw [real_inner_smul_right]
    exact mul_nonneg hmon.deriv_nonneg real_inner_self_nonneg
  have heq_ae : ∀ᵐ x ∂μ, u x - f x = -δ * A ⟨y, hy⟩ x := by
    have hadd := Lp.coeFn_add y (δ • A ⟨y, hy⟩)
    rw [heq] at hadd
    filter_upwards [hadd, Lp.coeFn_smul δ (A ⟨y, hy⟩), hyu] with x ha hs hx
    rw [Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hx] at ha
    linarith only [ha]
  have hnonneg : 0 ≤ᵐ[μ] fun x => (u x - f x) * F (u x) := by
    filter_upwards [hf] with x hx
    change 0 ≤ (u x - f x) * max (u x - M) 0
    by_cases h : u x ≤ M
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (hx.trans (le_of_not_ge h))) (le_max_right _ _)
  have htest : (∫ x, (u x - f x) * F (u x) ∂μ) = -δ * energyForm V ε g w := by
    calc
      _ = ∫ x, -δ * (A ⟨y, hy⟩ x * F (u x)) ∂μ :=
        integral_congr_ae (heq_ae.mono fun x hx => by rw [hx, mul_assoc])
      _ = _ := by
        rw [integral_const_mul, hform _ _ hw]
  have huLp : MemLp u 2 μ := (Lp.memLp y).ae_eq hyu
  have hint : Integrable (fun x => (u x - f x) * F (u x)) μ :=
    memLp_one_iff_integrable.mp ((huLp.sub (Lp.memLp f)).fun_mul (hF.comp_memLp hF0 huLp))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp
    (le_antisymm (htest.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) henergy))
      (integral_nonneg_of_ae hnonneg))
  filter_upwards [hzero, hf, hyu] with x hz hfx hxy
  rw [hxy]
  by_contra! h
  have hpos : 0 < (u x - f x) * F (u x) :=
    mul_pos (sub_pos.mpr (hfx.trans_lt h)) ((sub_pos.mpr h).trans_le (le_max_left _ _))
  exact hpos.ne' hz

/-- The killed heat semigroup is positive, preserves essential bounds, and extends to an L¹
contraction. -/
theorem killed_semigroup_markov (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
    (hA : IsDirichletOperator Tm ε A) :
    (∃! P : ℝ≥0 → Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε),
      IsHeatSemigroup A P) ∧
    ∀ (P : ℝ≥0 → Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
      (_hP : IsHeatSemigroup A P), ∀ t : ℝ≥0,
      (∀ u : Lp ℝ 2 (killedGibbs Tm ε), (∀ᵐ x ∂killedGibbs Tm ε, 0 ≤ u x) →
        ∀ᵐ x ∂killedGibbs Tm ε, 0 ≤ P t u x) ∧
      (∀ (u : Lp ℝ 2 (killedGibbs Tm ε)) (M : ℝ), 0 ≤ M →
        (∀ᵐ x ∂killedGibbs Tm ε, |u x| ≤ M) → ∀ᵐ x ∂killedGibbs Tm ε, |P t u x| ≤ M) ∧
      ∃ R : Lp ℝ 1 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 1 (killedGibbs Tm ε),
        ‖R‖ ≤ 1 ∧ ∀ (u : Lp ℝ 2 (killedGibbs Tm ε)) (v : Lp ℝ 1 (killedGibbs Tm ε)),
          (u : 𝓔 → ℝ) =ᵐ[killedGibbs Tm ε] v →
            (P t u : 𝓔 → ℝ) =ᵐ[killedGibbs Tm ε] R v := by
  let μ := killedGibbs Tm ε
  have hself : IsSelfAdjoint A := by
    obtain ⟨b, c, hbc⟩ := (exists_localization_levels V Tm).1
    obtain ⟨θ, hθ⟩ := exists_scalar_cutoff b c hbc.2.1
    obtain ⟨B, ⟨hB, hgraph⟩, _⟩ :=
      (committor_cutoff_operator_equation V Tm b c hbc θ hθ ε).1
    have heq : A = B := by
      apply LinearPMap.eq_of_eq_graph
      ext ⟨u, v⟩
      exact (hA u v).trans (hgraph u v).symm
    exact heq ▸ hB
  have hnonneg (y : A.domain) : 0 ≤ ⟪(y : Lp ℝ 2 μ), A y⟫ := by
    obtain ⟨u, g, hu, hyu, hform⟩ := (hA y (A y)).mp
      ((LinearPMap.mem_graph_iff _).mpr ⟨y, rfl, rfl⟩)
    have henergy : 0 ≤ energyForm V ε g g :=
      mul_nonneg (noise_pos ε).le (integral_nonneg fun _ => real_inner_self_nonneg)
    calc
      0 ≤ energyForm V ε g g := henergy
      _ = ∫ x, A y x * u x ∂μ := hform u g hu
      _ = ⟪(y : Lp ℝ 2 μ), A y⟫ := by
        simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
        exact integral_congr_ae (hyu.mono fun x hx => congrArg (fun z => z * A y x) hx.symm)
  obtain ⟨hex, hspec⟩ := nonnegative_selfAdjoint_heat_semigroup A hself hnonneg
  refine ⟨hex, fun P hP t => ?_⟩
  let instFiniteGibbs : IsFiniteMeasure (gibbs V ε) := ⟨Poisson.gibbs_mass_finite V ε⟩
  let instFiniteKilledGibbs : IsFiniteMeasure μ :=
    isFiniteMeasure_of_le (gibbs V ε) Measure.restrict_le_self
  have hupper (u : Lp ℝ 2 μ) (M : ℝ) (hM : 0 ≤ M) (hu : ∀ᵐ x ∂μ, u x ≤ M) :
      ∀ᵐ x ∂μ, P t u x ≤ M := by
    obtain ⟨R, hR, hR0, hlim⟩ := heat_semigroup_euler_limit A hself hnonneg P hP t
    have hstep (n : ℕ) (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, f x ≤ M) :
        ∀ᵐ x ∂μ, R n f x ≤ M := by
      rcases eq_or_lt_of_le t.coe_nonneg with ht | ht
      · simpa only [hR0 ht.symm n, ContinuousLinearMap.id_apply] using hf
      · obtain ⟨hy, heq⟩ := hR n f ht
        exact resolvent_ae_le hA (by positivity) hy heq hM hf
    have hpow (n k : ℕ) : ∀ᵐ x ∂μ, ((R n) ^ k) u x ≤ M := by
      induction k with
      | zero => simpa only [pow_zero, one_apply_eq_self] using hu
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hstep n _ ih
    have hconst := Lp.coeFn_const (p := 2) (μ := μ) M
    have hle (n : ℕ) : ((R n) ^ (n + 1)) u ≤ Lp.const 2 μ M :=
      (Lp.coeFn_le _ _).mp (EventuallyLE.trans_eq (hpow n (n + 1)) hconst.symm)
    exact ((Lp.coeFn_le _ _).mpr (le_of_tendsto' (hlim u) hle)).trans_eq hconst
  have hneg (u : Lp ℝ 2 μ) (M : ℝ) (hM : 0 ≤ M) (hu : ∀ᵐ x ∂μ, -u x ≤ M) :
      ∀ᵐ x ∂μ, -P t u x ≤ M := by
    have hu' : ∀ᵐ x ∂μ, (-u) x ≤ M := (Lp.coeFn_neg u).trans_le hu
    have h := hupper (-u) M hM hu'
    rw [map_neg] at h
    exact (Lp.coeFn_neg (P t u)).symm.trans_le h
  have hbound (u : Lp ℝ 2 μ) (M : ℝ) (hM : 0 ≤ M) (hu : ∀ᵐ x ∂μ, |u x| ≤ M) :
      ∀ᵐ x ∂μ, |P t u x| ≤ M := by
    have hlo := hneg u M hM (hu.mono fun _ hx => neg_le.mp (abs_le.mp hx).1)
    have hhi := hupper u M hM (hu.mono fun _ hx => (abs_le.mp hx).2)
    filter_upwards [hlo, hhi] with x hl hh
    exact abs_le.mpr ⟨neg_le.mp hl, hh⟩
  refine ⟨?_, hbound, (selfAdjoint_l1_contraction μ (P t) ((hspec P hP).1 t) hbound).2⟩
  intro u hu
  exact (hneg u 0 le_rfl (hu.mono fun _ hx => neg_nonpos.mpr hx)).mono
    fun _ hx => neg_nonpos.mp hx

end EyringKramer.Localization

end
