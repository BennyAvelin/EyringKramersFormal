/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects

import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.Jensen
import EyringKramer.Localization.Poincare
import EyringKramer.Localization.Reciprocal
import EyringKramer.Localization.RegularSublevels
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Regularity
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Logarithmic normalization in the starting well
-/

public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace EyringKramer.Localization

local notation "𝓔(" d ")" => EuclideanSpace ℝ (Fin d)

/-- The regularized Poisson logarithm is close to its Lebesgue average on the starting sublevel, and
the inverse of its exponential scale is exponentially small. -/
theorem poisson_log_normalization {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (T : C(EuclideanSpace ℝ (Fin d), ℝ))
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (_hT : IsWeakPoissonSolution Tm ε T g), ∀ δ > 0,
          (∫ x in wellSublevel V h₀,
            |poissonLog T δ x - Real.log (poissonLogScale (wellSublevel V h₀) T δ)|) ≤
              C * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) ∧
          (poissonLogScale (wellSublevel V h₀) T δ)⁻¹ ≤
            C * (ε : ℝ) * Real.exp (-(b₁ - h₀) / (ε : ℝ)) := by
  let Q := wellSublevel V h₀
  obtain ⟨⟨θ, hθ⟩, hcutoff⟩ := exists_flatness_cutoff V Tm K hK hKA h₀ b₁ b₂ b₃
    hlevels hreg hKQ
  let χ := wellCutoff V b₃ θ
  obtain ⟨hχ, hχc, hχsep, hχone, _⟩ := hcutoff θ hθ
  change ∀ x ∈ Q, χ x = 1 at hχone
  have hQχ : Q ⊆ tsupport χ := fun x hx =>
    subset_tsupport χ (show χ x ≠ 0 by rw [hχone x hx]; exact one_ne_zero)
  have hQclχ : closure Q ⊆ tsupport χ := closure_minimal hQχ (isClosed_tsupport χ)
  have hχB : tsupport χ ⊆ Tm.Bᶜ := fun _ hx hxB => disjoint_left.mp hχsep hx hxB
  have hU := V.isEKPotential.smooth
  have hsub : Q ⊆ {x | V.U x < h₀} := connectedComponentIn_subset _ _
  have hmA : V.mA ∈ Q := hKQ (hKA (Or.inr (mem_singleton _)))
  have hQ : IsSmoothBoundedDomain Q :=
    ((regular_sublevel_component_domain V.U hU h₀ (hreg h₀ (by simp))).2.2
      V.mA (hsub hmA) (hχc.isBounded.subset hQχ)).1
  have hQcl : IsCompact (closure Q) := hQ.2.2.1.isCompact_closure
  have hQm := hQ.1.measurableSet
  have hQpos : volume Q ≠ 0 := (hQ.1.measure_pos volume ⟨V.mA, hmA⟩).ne'
  have hQfin : volume Q ≠ ∞ := hQ.2.2.1.measure_lt_top.ne
  obtain ⟨Cp, hCp, _, hpoincare⟩ :=
    smooth_domain_poincare_l1_l2 ((by decide : 1 ≤ 2).trans V.isEKPotential.two_le_dim) Q hQ
  obtain ⟨Cr, hCr, hreciprocal⟩ :=
    poisson_reciprocal_estimate V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ θ hθ
  let A := Cp * Real.sqrt (2 * Cr)
  let D := (volume.real Q)⁻¹ * Cr
  refine ⟨max A D, lt_of_lt_of_le (show 0 < A by dsimp [A]; positivity) (le_max_left _ _), ?_⟩
  intro ε T g hT δ hδ
  have hε := noise_pos ε
  obtain ⟨S, hST, _, hS⟩ := Poisson.weak_poisson_classical_representative V Tm ε T g hT
  have hEq : (S : 𝓔(d) → ℝ) = T :=
    (Continuous.ae_eq_iff_eq volume S.continuous T.continuous).mp hST
  obtain ⟨_, _, hTs, _, hTnonneg⟩ := (isNonnegPoissonSolution_iff Tm ε T).mp (hEq ▸ hS)
  obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
  have hBo : IsOpen Tm.Bᶜ := (hB ▸ isClosed_closure).isOpen_compl
  let v := poissonLog T δ
  let r : 𝓔(d) → ℝ := fun x => (T x + δ)⁻¹
  have hden (x : 𝓔(d)) : 0 < T x + δ := add_pos_of_nonneg_of_pos (hTnonneg x) hδ
  have hr : Continuous r := (T.continuous.add continuous_const).inv₀ (fun x => (hden x).ne')
  have hvs : ContDiffOn ℝ 2 v Tm.Bᶜ :=
    (hTs.add contDiffOn_const).log (fun x _ => (hden x).ne')
  have hgv : ContinuousOn (gradient v) Tm.Bᶜ :=
    (InnerProductSpace.toDual ℝ 𝓔(d)).symm.continuous.comp_continuousOn
      ((hvs.fderiv_of_isOpen hBo (m := 0) (by decide)).continuousOn)
  have hvLp : MemLp v 2 (volume.restrict Q) :=
    (hvs.continuousOn.mono (hQclχ.trans hχB)).memLp_restrict_of_subset_isCompact
      hQcl hQm subset_closure 2
  have hgvLp : MemLp (gradient v) 2 (volume.restrict Q) :=
    (hgv.mono (hQclχ.trans hχB)).memLp_restrict_of_subset_isCompact
      hQcl hQm subset_closure 2
  have hvLoc : Poisson.MemH1LocOn ⟨Q, hQ.1⟩ v (gradient v) := by
    refine ⟨TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      ((hvs.of_le (by decide)).mono (hQχ.trans hχB)), ?_⟩
    intro L _ hLQ
    exact ⟨hvLp.mono_measure (Measure.restrict_mono hLQ le_rfl),
      hgvLp.mono_measure (Measure.restrict_mono hLQ le_rfl)⟩
  -- The Gibbs density on Q is at least exp (-h₀ / ε).
  let weight := Real.exp (h₀ / (ε : ℝ))
  have hmeasure : volume.restrict Q ≤ ENNReal.ofReal weight • gibbs V ε := by
    rw [← withDensity_indicator_one hQm, gibbs_eq_withDensity,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal weight * ENNReal.ofReal (gibbsDensity V ε x)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), gibbsDensity, ← Real.exp_add, ← add_div,
        ENNReal.one_le_ofReal, ← sub_eq_add_neg]
      have hxU : V.U x < h₀ := hsub hx
      exact Real.one_le_exp (div_nonneg (sub_nonneg.mpr hxU.le) hε.le)
    · rw [indicator_of_notMem hx]
      exact bot_le
  let instFiniteGibbs : IsFiniteMeasure (gibbs V ε) := ⟨Poisson.gibbs_mass_finite V ε⟩
  have hχsqB : tsupport (fun x => χ x ^ 2) ⊆ Tm.Bᶜ :=
    (tsupport_comp_subset (g := fun y : ℝ => y ^ 2) (by simp) χ).trans hχB
  have hχsqc : HasCompactSupport (fun x => χ x ^ 2) :=
    hχc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hcompare (f : 𝓔(d) → ℝ) (hf : ContinuousOn f Tm.Bᶜ) (hfn : ∀ x, 0 ≤ f x) :
      (∫ x in Q, f x) ≤ weight * ∫ x, χ x ^ 2 * f x ∂gibbs V ε := by
    have hχsq : Continuous (fun x => χ x ^ 2) := hχ.continuous.pow 2
    have hfi : Integrable (fun x => χ x ^ 2 * f x) (gibbs V ε) := by
      simpa only [smul_eq_mul, mul_comm] using
        hχsq.integrable_smul_of_continuousOn hχsqc hχsqB hf (μ := gibbs V ε)
    calc
      (∫ x in Q, f x) = ∫ x in Q, χ x ^ 2 * f x := by
        apply setIntegral_congr_fun hQm
        intro x hx
        change f x = χ x ^ 2 * f x
        rw [hχone x hx, one_pow, one_mul]
      _ ≤ weight * ∫ x, χ x ^ 2 * f x ∂gibbs V ε := by
        have hw : 0 ≤ weight := Real.exp_nonneg _
        simpa only [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul]
          using integral_mono_measure hmeasure
            (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hfn x))
            (hfi.smul_measure ENNReal.ofReal_ne_top)
  let R := ∫ x, χ x ^ 2 * r x ∂gibbs V ε
  let G := ∫ x, χ x ^ 2 * ‖gradient v x‖ ^ 2 ∂gibbs V ε
  obtain ⟨_, htest, hcost⟩ := hreciprocal ε T g hT δ hδ
  have henergy : R + (ε : ℝ) / 2 * G ≤ Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) := by
    simpa only [R, G, χ, v, r, div_eq_mul_inv] using htest.trans hcost
  have hRnonneg : 0 ≤ R := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden x).le)
  have hGnonneg : 0 ≤ G := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR : R ≤ Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hGnonneg)).trans henergy
  have hG : G ≤ 2 * Cr * Real.exp (-b₁ / (ε : ℝ)) := by
    apply le_of_mul_le_mul_left _ (show 0 < (ε : ℝ) / 2 by positivity)
    calc
      (ε : ℝ) / 2 * G ≤ Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) :=
        (le_add_of_nonneg_left hRnonneg).trans henergy
      _ = _ := by ring
  have hweight : weight * Real.exp (-b₁ / (ε : ℝ)) =
      Real.exp (-(b₁ - h₀) / (ε : ℝ)) := by
    dsimp only [weight]
    rw [← Real.exp_add, ← add_div]
    congr 1
    ring
  have hgradBound : (∫ x in Q, ‖gradient v x‖ ^ 2) ≤
      2 * Cr * Real.exp (-(b₁ - h₀) / (ε : ℝ)) := by
    calc
      (∫ x in Q, ‖gradient v x‖ ^ 2) ≤ weight * G :=
        hcompare _ (hgv.norm.pow 2) (fun _ => sq_nonneg _)
      _ ≤ weight * (2 * Cr * Real.exp (-b₁ / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left hG (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm weight (2 * Cr), hweight]
  have hroot : Real.sqrt (Real.exp (-(b₁ - h₀) / (ε : ℝ))) =
      Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (-(b₁ - h₀) / (2 * (ε : ℝ)))), pow_two]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [poissonLogScale, Real.log_exp]
    refine (hpoincare v (gradient v) hvLoc hvLp hgvLp).trans ?_
    calc
      Cp * Real.sqrt (∫ x in Q, ‖gradient v x‖ ^ 2) ≤
          Cp * Real.sqrt (2 * Cr * Real.exp (-(b₁ - h₀) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgradBound) hCp.le
      _ = A * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), hroot, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · let ν := ProbabilityTheory.cond (volume : Measure 𝓔(d)) Q
    let instConditionalProbability : IsProbabilityMeasure ν :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      hQpos hQfin
    let instFiniteSublevelVolume : IsFiniteMeasure (volume.restrict Q : Measure 𝓔(d)) :=
      isFiniteMeasure_restrict.mpr hQfin
    have hvint : Integrable (fun x => -v x) ν :=
      hvLp.integrable (by norm_num) |>.neg.smul_measure (ENNReal.inv_ne_top.mpr hQpos)
    have hrint : Integrable r ν :=
      ((hr.continuousOn.integrableOn_compact hQcl).mono_set subset_closure).smul_measure
        (ENNReal.inv_ne_top.mpr hQpos)
    have hexp (x : 𝓔(d)) : Real.exp (-v x) = r x := by
      change Real.exp (-(Real.log (T x + δ))) = (T x + δ)⁻¹
      rw [Real.exp_neg, Real.exp_log (hden x)]
    have hjensen := exponential_jensen ν (fun x => -v x) hvint
      (by simpa only [hexp] using hrint)
    simp only [hexp, integral_neg, Real.exp_neg] at hjensen
    change (Real.exp (∫ x, v x ∂((volume Q)⁻¹ • volume.restrict Q)))⁻¹ ≤
      ∫ x, r x ∂((volume Q)⁻¹ • volume.restrict Q) at hjensen
    rw [← setAverage_eq' volume v Q, ← setAverage_eq' volume r Q,
      setAverage_eq volume r Q, smul_eq_mul] at hjensen
    change (poissonLogScale Q T δ)⁻¹ ≤ (volume.real Q)⁻¹ * (∫ x in Q, r x) at hjensen
    refine hjensen.trans ?_
    have hrecBound : (∫ x in Q, r x) ≤
        Cr * (ε : ℝ) * Real.exp (-(b₁ - h₀) / (ε : ℝ)) := by
      calc
        (∫ x in Q, r x) ≤ weight * R :=
          hcompare r hr.continuousOn (fun x => inv_nonneg.mpr (hden x).le)
        _ ≤ weight * (Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ))) :=
          mul_le_mul_of_nonneg_left hR (Real.exp_nonneg _)
        _ = _ := by rw [mul_left_comm weight (Cr * (ε : ℝ)), hweight]
    calc
      (volume.real Q)⁻¹ * (∫ x in Q, r x) ≤
          (volume.real Q)⁻¹ * (Cr * (ε : ℝ) * Real.exp (-(b₁ - h₀) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left hrecBound (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = D * (ε : ℝ) * Real.exp (-(b₁ - h₀) / (ε : ℝ)) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le) (Real.exp_nonneg _)

end EyringKramer.Localization

end
