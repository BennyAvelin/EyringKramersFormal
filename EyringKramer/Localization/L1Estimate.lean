/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.Forcing
import EyringKramer.Localization.KilledOperator
import EyringKramer.Localization.Markov
import EyringKramer.Localization.ResolventIntegral
import EyringKramer.Localization.SpectralDecay
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.RegularityGeometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-! # The L¹ estimate for the committor error
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Laplacian RealInnerProductSpace

namespace EyringKramer.Localization

/-- The committor error is bounded in L¹ by the integral of the minimum of the Markov bound and the
bound from spectral decay. -/
theorem committor_error_l1_minimum {d : ℕ} (V : EKPotential d) (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z)
    (θ : ℝ → ℝ) (hθ : IsScalarCutoff b c θ) (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_hh : IsCommittor Tm ε h g),
      (∫ x, |h x - wellCutoff V c θ x| ∂gibbs V ε) ≤
        ∫ t in Ici (0 : ℝ), min (∫ x, |ekGenerator V ε (wellCutoff V c θ) x| ∂gibbs V ε)
          (Real.sqrt ((gibbs V ε) univ).toReal *
            (eLpNorm (ekGenerator V ε (wellCutoff V c θ)) 2 (gibbs V ε)).toReal *
            Real.exp (-t / (C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ))))) ∧
      ∀ (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
        (_hA : IsDirichletOperator Tm ε A)
        (P : ℝ≥0 → Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
        (_hP : IsHeatSemigroup A P), ∀ t : ℝ≥0,
        ‖P t‖ ≤
          Real.exp (-(t : ℝ) / (C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)))) := by
  obtain ⟨C, hC, hdecay⟩ := killed_semigroup_decay V Tm η hη
  refine ⟨C, hC, fun ε h g hh => ⟨?_, hdecay ε⟩⟩
  let μ := gibbs V ε
  let ν := killedGibbs Tm ε
  let f := wellCutoff V c θ
  let F := ekGenerator V ε f
  let M := C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ))
  have hM : 0 < M := mul_pos (mul_pos hC (inv_pos.mpr (noise_pos ε))) (Real.exp_pos _)
  let instFiniteGibbs : IsFiniteMeasure μ := ⟨Poisson.gibbs_mass_finite V ε⟩
  let instFiniteKilledGibbs : IsFiniteMeasure ν := isFiniteMeasureRestrict _ _
  have hνμ : ν ≤ μ := Measure.restrict_le_self
  obtain ⟨hf, hfc, _, _, _, _⟩ := (exists_localization_cutoff V Tm b c hlevels).2 θ hθ
  have hF : MemLp F 2 μ := memLp_ekGenerator ε hf hfc
  have hF₁ : MemLp F 1 μ := hF.mono_exponent one_le_two
  have hFν : MemLp F 2 ν := hF.restrict _
  let q := hFν.toLp F
  let q₁ := (hF₁.restrict (Tm.A ∪ Tm.B)ᶜ).toLp F
  have hq : (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν] F := hFν.coeFn_toLp
  have hq₁ : (q₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν] F := MemLp.coeFn_toLp _
  let B₁ := ∫ x, |F x| ∂μ
  let B₂ := (eLpNorm F 2 μ).toReal
  let S := Real.sqrt (μ univ).toReal
  have hq₁norm : ‖q₁‖ ≤ B₁ := by
    rw [L1.norm_eq_integral_norm]
    calc
      _ = ∫ x, |F x| ∂ν :=
        integral_congr_ae (hq₁.mono fun x hx => by
          simpa only [Real.norm_eq_abs] using congrArg (abs : ℝ → ℝ) hx)
      _ ≤ B₁ := setIntegral_le_integral (memLp_one_iff_integrable.mp hF₁).abs
        (.of_forall fun x => abs_nonneg (F x))
  have hqnorm : ‖q‖ ≤ B₂ :=
    (Lp.norm_toLp F hFν).trans_le
      (ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_mono_measure F hνμ))
  have hmass : Real.sqrt (ν univ).toReal ≤ S :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top μ _) (hνμ _))
  obtain ⟨⟨A, ⟨_, hA⟩, _⟩, hoperator⟩ :=
    committor_cutoff_operator_equation V Tm b c hlevels θ hθ ε
  have herror := (hoperator A hA h g hh).1
  obtain ⟨⟨P, hP, _⟩, hmarkov⟩ := killed_semigroup_markov V Tm ε A hA
  obtain ⟨_, _, _, _, v, hv, hvi, e₁, he₁, herr⟩ :=
    committor_error_resolvent_integral V Tm b c hlevels θ hθ ε A hA P hP h g hh q hq
  -- The error vanishes on the terminal interiors and their frontiers are null.
  have hfull : (∫ x, |h x - f x| ∂μ) = ‖e₁‖ := by
    have hinterior (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsSmoothBoundedDomain D) :
        interior (closure D) =ᵐ[volume] closure D :=
      interior_ae_eq_of_null_frontier
        (measure_mono_null frontier_closure_subset (Poisson.smooth_domain_frontier_volume_zero hD))
    obtain ⟨Da, hDa, hDaA⟩ := Tm.exists_domain_A
    obtain ⟨Db, hDb, hDbB⟩ := Tm.exists_domain_B
    have hIntA : interior Tm.A =ᵐ[volume] Tm.A := hDaA ▸ hinterior Da hDa
    have hIntB : interior Tm.B =ᵐ[volume] Tm.B := hDbB ▸ hinterior Db hDb
    have hz : ∀ᵐ x ∂μ, x ∉ (Tm.A ∪ Tm.B)ᶜ → |h x - f x| = 0 := by
      apply (ae_gibbs_iff V ε).2
      filter_upwards [herror.2.1, herror.2.2, hIntA, hIntB] with x ha hb hxa hxb hx
      rcases not_not.mp hx with hxA | hxB
      · exact abs_eq_zero.mpr (ha (hxa.mpr hxA))
      · exact abs_eq_zero.mpr (hb (hxb.mpr hxB))
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz, L1.norm_eq_integral_norm]
    exact integral_congr_ae (herr.mono fun x hx => by
      simpa only [Real.norm_eq_abs] using congrArg (abs : ℝ → ℝ) hx.symm)
  have horbit (t : ℝ) (ht : 0 ≤ t) :
      ‖v t‖ ≤ min B₁ (S * B₂ * Real.exp (-t / M)) := by
    let u := P (Real.toNNReal t) q
    have hvu : (v t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν] u := hv t ht
    apply le_min
    · obtain ⟨R, hR, hcompat⟩ := (hmarkov P hP (Real.toNNReal t)).2.2
      have hR_eq : v t = R q₁ := Lp.ext (hvu.trans (hcompat q q₁ (hq.trans hq₁.symm)))
      rw [hR_eq]
      calc
        ‖R q₁‖ ≤ ‖R‖ * ‖q₁‖ := R.le_opNorm q₁
        _ ≤ 1 * B₁ := mul_le_mul hR hq₁norm (norm_nonneg _) zero_le_one
        _ = B₁ := one_mul _
    · have hCS := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 ν
        (fun _ => (1 : ℝ)) u (memLp_const 1) (Lp.memLp u)).2
      simp only [RCLike.inner_apply, conj_trivial, mul_one, norm_one, one_pow, integral_const,
        smul_eq_mul, Real.norm_eq_abs, sq_abs] at hCS
      rw [← L2.norm_sq_eq_integral_sq_of_ae_eq (Filter.EventuallyEq.rfl (f := ⇑u)),
        Real.sqrt_sq (norm_nonneg u)] at hCS
      have hnorm : ‖u‖ ≤ Real.exp (-t / M) * B₂ := by
        have hPnorm := hdecay ε A hA P hP (Real.toNNReal t)
        rw [Real.coe_toNNReal _ ht] at hPnorm
        exact (P (Real.toNNReal t)).le_opNorm q |>.trans
          (mul_le_mul hPnorm hqnorm (norm_nonneg _) (Real.exp_nonneg _))
      calc
        ‖v t‖ = ∫ x, |u x| ∂ν := by
          rw [L1.norm_eq_integral_norm]
          exact integral_congr_ae (hvu.mono fun x hx => by
            simpa only [Real.norm_eq_abs] using congrArg (abs : ℝ → ℝ) hx)
        _ ≤ Real.sqrt (ν univ).toReal * ‖u‖ := hCS
        _ ≤ S * (Real.exp (-t / M) * B₂) :=
          mul_le_mul hmass hnorm (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = S * B₂ * Real.exp (-t / M) := by ac_rfl
  have hexp : Continuous (fun t : ℝ => S * B₂ * Real.exp (-t / M)) := by fun_prop
  have hexp_integrable : IntegrableOn (fun t : ℝ => S * B₂ * Real.exp (-t / M)) (Ici 0) := by
    apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    have hrate : -(M⁻¹) < 0 := neg_neg_of_pos (inv_pos.mpr hM)
    have harg (t : ℝ) : -(M⁻¹) * t = -t / M := by ring
    have htail := (integrableOn_exp_mul_Ioi hrate 0).const_mul (S * B₂)
    simp_rw [harg] at htail
    exact htail
  have hmin_integrable :
      IntegrableOn (fun t : ℝ => min B₁ (S * B₂ * Real.exp (-t / M))) (Ici 0) := by
    refine hexp_integrable.mono' (continuous_const.min hexp).aestronglyMeasurable
      (.of_forall fun t => ?_)
    have hB₁ : 0 ≤ B₁ := integral_nonneg fun x => abs_nonneg (F x)
    have hB₂ : 0 ≤ B₂ := ENNReal.toReal_nonneg
    have hpos := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (μ univ).toReal) hB₂)
      (Real.exp_nonneg (-t / M))
    rw [Real.norm_of_nonneg (le_min hB₁ hpos)]
    exact min_le_right _ _
  rw [hfull, he₁]
  exact (norm_integral_le_integral_norm v).trans
    (integral_mono_ae hvi.norm hmin_integrable
      ((ae_restrict_iff' measurableSet_Ici).mpr (.of_forall horbit)))

private theorem integral_min_const_mul_exp_le {a k M T : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hM : 0 < M) (hT : 0 ≤ T) :
    (∫ t in Ici (0 : ℝ), min a (k * Real.exp (-t / M))) ≤
      T * a + k * M * Real.exp (-T / M) := by
  let f : ℝ → ℝ := fun t => min a (k * Real.exp (-t / M))
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hrate : -(M⁻¹) < 0 := neg_lt_zero.mpr (inv_pos.mpr hM)
  have hexponent (t : ℝ) : -M⁻¹ * t = -t / M := by ring
  have htail : IntegrableOn (fun t => k * Real.exp (-t / M)) (Ioi T) := by
    have h := (integrableOn_exp_mul_Ioi hrate T).const_mul k
    simp_rw [hexponent] at h
    exact h
  have hftail : IntegrableOn f (Ioi T) := by
    refine htail.mono' hf.aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (le_min ha (mul_nonneg hk (Real.exp_nonneg _)))]
    exact min_le_right _ _
  have hfhead : IntegrableOn f (Icc 0 T) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hdisjoint : Disjoint (Icc (0 : ℝ) T) (Ioi T) :=
    Set.disjoint_left.mpr fun _ ht => not_lt_of_ge ht.2
  change (∫ t in Ici (0 : ℝ), f t) ≤ _
  rw [← Icc_union_Ioi_eq_Ici hT, setIntegral_union hdisjoint measurableSet_Ioi hfhead hftail]
  apply add_le_add
  · calc
      (∫ t in Icc (0 : ℝ) T, f t) ≤ ∫ _ in Icc (0 : ℝ) T, a :=
        setIntegral_mono_on hfhead (continuous_const.continuousOn.integrableOn_compact
          isCompact_Icc) measurableSet_Icc (fun _ _ => min_le_left _ _)
      _ = T * a := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul]
  · calc
      (∫ t in Ioi T, f t) ≤ ∫ t in Ioi T, k * Real.exp (-t / M) :=
        setIntegral_mono_on hftail htail measurableSet_Ioi (fun _ _ => min_le_right _ _)
      _ = k * M * Real.exp (-T / M) := by
        simp_rw [← hexponent]
        rw [integral_const_mul, integral_exp_mul_Ioi hrate, neg_div_neg_eq, div_inv_eq_mul]
        ring

/-- Integrating the two time bounds gives the uniform L¹ error at the localization scale and
preserves the decay bound with the same time constant. -/
theorem integrated_minimum_error {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (hU : ∀ x, 0 ≤ V.U x) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z)
    (θ : ℝ → ℝ) (hθ : IsScalarCutoff b c θ) (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∃ D > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_hh : IsCommittor Tm ε h g),
      (∫ t in Ici (0 : ℝ), min (∫ x, |ekGenerator V ε (wellCutoff V c θ) x| ∂gibbs V ε)
        (Real.sqrt ((gibbs V ε) univ).toReal *
          (eLpNorm (ekGenerator V ε (wellCutoff V c θ)) 2 (gibbs V ε)).toReal *
          Real.exp (-t / (C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)))))) ≤
        D * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) ∧
      (∫ x, |h x - wellCutoff V c θ x| ∂gibbs V ε) ≤
        D * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) ∧
      ∀ (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
        (_hA : IsDirichletOperator Tm ε A)
        (P : ℝ≥0 → Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
        (_hP : IsHeatSemigroup A P), ∀ t : ℝ≥0,
        ‖P t‖ ≤ Real.exp (-(t : ℝ) / (C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ)))) := by
  obtain ⟨C, hC, hminimum⟩ := committor_error_l1_minimum V Tm b c hlevels θ hθ η hη
  obtain ⟨_, _, _, K, hK, hforcing⟩ := cutoff_forcing_bounds V Tm hU b c hlevels θ hθ
  refine ⟨C, hC, K * C * (|b| + 1), by positivity, ?_⟩
  intro ε h g hh
  obtain ⟨herror, hdecay⟩ := hminimum ε h g hh
  let F := ekGenerator V ε (wellCutoff V c θ)
  let a := ∫ x, |F x| ∂gibbs V ε
  let k :=
    Real.sqrt ((gibbs V ε) univ).toReal * (eLpNorm F 2 (gibbs V ε)).toReal
  let M := C * (ε : ℝ)⁻¹ * Real.exp (η / (ε : ℝ))
  let T := M * (|b| / (ε : ℝ))
  have hε := noise_pos ε
  have hM : 0 < M := mul_pos (mul_pos hC (inv_pos.mpr hε)) (Real.exp_pos _)
  have hT : 0 ≤ T := mul_nonneg hM.le (div_nonneg (abs_nonneg _) hε.le)
  have ha : 0 ≤ a := integral_nonneg fun x => abs_nonneg (F x)
  have hk : 0 ≤ k := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨_, _, _, ha_le, hk_le⟩ := hforcing ε
  have htail : Real.exp (-T / M) ≤ Real.exp (-b / (ε : ℝ)) := by
    have harg : -T / M = -|b| / (ε : ℝ) := by
      dsimp only [T]
      field_simp [hM.ne', hε.ne']
    rw [harg, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg (le_abs_self b)) hε.le
  have htime : |b| / (ε : ℝ) + 1 ≤ (|b| + 1) * (ε : ℝ)⁻¹ := by
    rw [add_mul, one_mul, div_eq_mul_inv]
    exact add_le_add le_rfl ((one_le_inv₀ hε).2 (noise_le_one ε))
  have hbound :
      (∫ t in Ici (0 : ℝ), min a (k * Real.exp (-t / M))) ≤
        K * C * (|b| + 1) * (ε : ℝ)⁻¹ ^ 2 * Real.exp (-(b - η) / (ε : ℝ)) := by
    calc
      _ ≤ T * a + k * M * Real.exp (-T / M) := integral_min_const_mul_exp_le ha hk hM hT
      _ ≤ T * (K * Real.exp (-b / (ε : ℝ))) + K * M * Real.exp (-b / (ε : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left ha_le hT)
          (mul_le_mul (mul_le_mul_of_nonneg_right hk_le hM.le) htail
            (Real.exp_nonneg _) (mul_nonneg hK.le hM.le))
      _ = K * M * (|b| / (ε : ℝ) + 1) * Real.exp (-b / (ε : ℝ)) := by
        dsimp only [T]
        ring
      _ ≤ K * M * ((|b| + 1) * (ε : ℝ)⁻¹) * Real.exp (-b / (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htime (mul_nonneg hK.le hM.le)) (Real.exp_nonneg _)
      _ = _ := by
        dsimp only [M]
        rw [show -(b - η) / (ε : ℝ) = η / (ε : ℝ) + (-b / (ε : ℝ)) by ring, Real.exp_add]
        ring
  exact ⟨hbound, herror.trans hbound, hdecay⟩

end EyringKramer.Localization

end
