/-
Copyright (c) 2026 Benny Avelin and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, the Tau Ceti contributors
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
import EyringKramer.Multiwell.Analytic.DimensionOneLift
import EyringKramer.Localization.WeakEstimates
import EyringKramer.Localization.SobolevCalculus
import TauCeti.Analysis.Calculus.FDeriv.Clamp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.LowerOrder
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocalBoundsOnBalls
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-! # Local upper estimates for the rescaled drift equation

The bundled weak formulations here use the Sobolev-value and gradient adapters from
`EyringKramer.Localization.WeakEstimates`. -/

public noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal NNReal InnerProductSpace ContDiff Distributions Topology

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}


private def openBall (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball y r, Metric.isOpen_ball⟩

private theorem finiteMeasure_ball (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (openBall y r : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- Bundle the restrictions of a local weak jet to an open set lying in a compact subset. -/
private theorem exists_jet_of_subset_compact {W Ω : Opens (EuclideanSpace ℝ (Fin d))} {w :
    EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))}
    (hw : Poisson.MemH1LocOn W w g) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hKW : K ⊆ W) :
    ∃ v : W1p volume Ω 2,
      W1p.value v =ᵐ[volume.restrict Ω] w ∧ W1p.gradient v =ᵐ[volume.restrict Ω] g := by
  obtain ⟨hv, hg⟩ := hw.2 K hK hKW
  have hmono : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ volume.restrict K :=
    Measure.restrict_mono hΩ le_rfl
  exact W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    (hv.mono_measure hmono) (hg.mono_measure hmono) (hw.1.mono (hΩ.trans hKW))

/-- The drift form with identity principal matrix and constant mass, evaluated on raw jets. -/
private theorem energyIntegrand_one (b g k : EuclideanSpace ℝ (Fin d)) (c u v : ℝ) :
    energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) b c (u, g) (v, k) =
      ⟪g, k⟫_ℝ + (⟪b, g⟫_ℝ + c * u) * v := by
  simp only [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.one_mulVec,
    driftForm_apply, massForm_apply]
  rw [real_inner_comm k g, EuclideanSpace.inner_eq_star_dotProduct k g]
  simp only [star_trivial]
  rw [dotProduct_comm k.ofLp g.ofLp]
  ring

private theorem memLp_drift_mass {Ω : Opens (EuclideanSpace ℝ (Fin d))} {b : EuclideanSpace ℝ (Fin
    d) → (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict Ω)) (u : W1p volume Ω 2) :
    MemLp (fun x => ⟪b x, W1p.gradient u x⟫_ℝ + c * W1p.value u x) 2
      (volume.restrict Ω) :=
  (memLp_inner_gradient hb u).add ((Lp.memLp (W1p.value u)).const_mul c)

private theorem energyFormH1_one {Ω : Opens (EuclideanSpace ℝ (Fin d))} {b : EuclideanSpace ℝ (Fin
    d) → (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict Ω)) (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ => 1) b (fun _ => c) u v =
      (∫ x in Ω, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
      (∫ x in Ω, (⟪b x, W1p.gradient u x⟫_ℝ + c * W1p.value u x) * W1p.value v x) := by
  rw [energyFormH1_def]
  simp only [jetField_apply, energyIntegrand_one]
  exact integral_add ((Lp.memLp _).integrable_inner (Lp.memLp _))
    ((memLp_drift_mass (c := c) hb u).integrable_mul (Lp.memLp _))

/-- On tests supported in a set, the zeroth order pairing can be taken over the whole space. -/
private theorem setIntegral_mul_test_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Ω, ℝ))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : tsupport (φ :
        EuclideanSpace ℝ (Fin d) → ℝ) ⊆ s) :
    (∫ x in s, h x * φ x) = ∫ x, h x * φ x := by
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hs hm)), mul_zero]

/-- Evaluate the bundled form on a smooth test using the specified gradient representative. -/
private theorem energyFormH1_one_test {Ω : Opens (EuclideanSpace ℝ (Fin d))} {b g : EuclideanSpace ℝ
    (Fin d) → (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict Ω)) {u : W1p volume Ω 2}
    (hw : W1p.value u =ᵐ[volume.restrict Ω] w)
    (hg : W1p.gradient u =ᵐ[volume.restrict Ω] g) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => 1) b (fun _ => c) u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x, ⟪g x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) +
      (∫ x, (⟪b x, g x⟫_ℝ + c * w x) * φ x) := by
  rw [energyFormH1_one hb, ← φ.setIntegral_inner_gradient_eq_integral_inner_gradient
    (μ := volume) g φ.tsupport_subset, ← setIntegral_mul_test_eq φ _ φ.tsupport_subset]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [hg, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx hφ
    rw [W1p.gradient_ofTestFunctionₗ, hx, hφ]
  · filter_upwards [hw, hg, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
      with x hwx hgx hφ
    rw [hwx, hgx, hφ]

private def ramp (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * t)

private theorem contDiff_ramp (n : ℕ) : ContDiff ℝ ∞ (ramp n) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem ramp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ ramp n t := Real.smoothTransition.nonneg _

private theorem ramp_le_one (n : ℕ) (t : ℝ) : ramp n t ≤ 1 := Real.smoothTransition.le_one _

private theorem deriv_ramp (n : ℕ) (t : ℝ) :
    deriv (ramp n) t =
      deriv Real.smoothTransition (((n : ℝ) + 1) * t) * ((n : ℝ) + 1) :=
  by
    change deriv (Real.smoothTransition ∘ fun s : ℝ => ((n : ℝ) + 1) * s) t = _
    have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    simpa only [mul_one] using
      (((hc.differentiable one_ne_zero) (((n : ℝ) + 1) * t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul ((n : ℝ) + 1))).deriv

private theorem deriv_ramp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ deriv (ramp n) t := by
  rw [deriv_ramp]
  exact mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (by positivity)

private theorem ramp_tendsto (t : ℝ) :
    Tendsto (fun n => ramp n t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  simpa only [ramp, id_eq, sub_zero, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using
    Real.smoothTransition.tendsto_indicator id 0 t

private def smoothPos (n : ℕ) (t : ℝ) : ℝ := t * ramp n t

private theorem contDiff_smoothPos (n : ℕ) : ContDiff ℝ ∞ (smoothPos n) :=
  contDiff_id.mul (contDiff_ramp n)

private theorem deriv_smoothPos (n : ℕ) (t : ℝ) :
    deriv (smoothPos n) t = ramp n t + t * deriv (ramp n) t := by
  have hc : ContDiff ℝ 1 (ramp n) := (contDiff_ramp n).of_le (by simp)
  change deriv (id * ramp n) t = _
  simpa only [id_eq, one_mul] using
    ((hasDerivAt_id t).mul ((hc.differentiable one_ne_zero t).hasDerivAt)).deriv

private theorem smoothPos_nonneg (n : ℕ) (t : ℝ) : 0 ≤ smoothPos n t := by
  rcases le_or_gt 0 t with ht | ht
  · exact mul_nonneg ht (ramp_nonneg n t)
  · have hs : ((n : ℝ) + 1) * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le
    rw [smoothPos, ramp, Real.smoothTransition.zero_of_nonpos hs, mul_zero]

private theorem deriv_smoothPos_bound {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C) (n : ℕ) (t : ℝ) :
    ‖deriv (smoothPos n) t‖ ≤ 1 + C := by
  rw [deriv_smoothPos, deriv_ramp]
  calc
    _ ≤ ‖ramp n t‖ + ‖t * (deriv Real.smoothTransition (((n : ℝ) + 1) * t) *
        ((n : ℝ) + 1))‖ := norm_add_le _ _
    _ ≤ 1 + C := by
      apply add_le_add ((Real.norm_of_nonneg (ramp_nonneg n t)).trans_le (ramp_le_one n t))
      have h := Real.smoothTransition.abs_deriv_mul_mul_le
        (a := (n : ℝ) + 1) (t := t) (y := t) (C := 1) hbound zero_le_one
        (by simp only [one_mul, le_refl])
      rw [mul_one] at h
      simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

private theorem deriv_smoothPos_tendsto (t : ℝ) :
    Tendsto (fun n => deriv (smoothPos n) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  have h := Real.smoothTransition.tendsto_add_mul_add_deriv_mul
    (t := t) (d := 0) (e := 1) (k := t)
  have heq : (if t ≤ 0 then (0 : ℝ) else 0 + 1) = if 0 < t then 1 else 0 := by
    by_cases ht : 0 < t
    · rw [ite_eq_right (not_le.mpr ht), ite_eq_left ht, zero_add]
    · rw [ite_eq_left (le_of_not_gt ht), ite_eq_right ht]
  rw [heq] at h
  convert h using 1
  funext n
  rw [deriv_smoothPos, deriv_ramp]
  dsimp only [ramp]
  ring

private theorem tendsto_integral_mul_of_bound {μ : Measure (EuclideanSpace ℝ (Fin d))} {g :
    EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g μ) {a : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {a₀ : EuclideanSpace ℝ (Fin d) →
        ℝ} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n x, ‖a n x‖ ≤ C)
    (ht : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (a₀ x))) :
    Tendsto (fun n => ∫ x, a n x * g x ∂μ) atTop (𝓝 (∫ x, a₀ x * g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖g x‖)
    (fun n => (ha n).mul hg.aestronglyMeasurable) (hg.norm.const_mul C)
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => (ht x).mul_const (g x))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)

private theorem memLp_energy_one {Ω : Opens (EuclideanSpace ℝ (Fin d))} {b : EuclideanSpace ℝ (Fin
    d) → (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict Ω)) :
    MemLp (fun x => energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (b x) c)
      ⊤ (volume.restrict Ω) :=
  memLp_energyIntegrand_of_memLp_top (Lam := 1) zero_le_one
    aestronglyMeasurable_const
    (fun x _ eta xi => by
      simpa only [Matrix.one_mulVec, one_mul, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, mul_comm] using (abs_real_inner_le_norm xi eta))
    hb (memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (.of_forall fun _ => le_rfl))

/-- Smooth nonnegative tests suffice for the one-sided bundled energy inequality. -/
private theorem energy_nonpos_of_nonneg_test {Ω : Opens (EuclideanSpace ℝ (Fin d))} {b :
    EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict Ω)) {u : W1p volume Ω 2}
    (htest : ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
      energyFormH1 (fun _ => 1) b (fun _ => c) u (W1p.ofTestFunctionₗ volume Ω 2 φ) ≤ 0)
    (v : W1p0 volume Ω 2) (hv : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value v.val x) :
    energyFormH1 (fun _ => 1) b (fun _ => c) u v.val ≤ 0 := by
  have hclosed : IsClosed {v : W1p volume Ω 2 |
      energyFormH1 (fun _ => 1) b (fun _ => c) u (W1p.posPart ENNReal.ofNat_ne_top v) ≤ 0} := by
    refine isClosed_le ?_ continuous_const
    simp_rw [← energyFormH1L_apply (memLp_energy_one hb)]
    exact (energyFormH1L (memLp_energy_one hb) u).continuous.comp
      (W1p.continuous_posPart ENNReal.ofNat_ne_top)
  rw [← W1p.posPart_eq_self_of_ae_nonneg ENNReal.ofNat_ne_top hv]
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ => ?_) v.property
  let ψ : ℕ → 𝓓(Ω, ℝ) := fun n =>
    ⟨smoothPos n ∘ φ, (contDiff_smoothPos n).comp φ.contDiff,
      φ.hasCompactSupport.comp_left (by simp [smoothPos]),
      (tsupport_comp_subset (g := smoothPos n) (by simp [smoothPos]) (φ : EuclideanSpace ℝ (Fin d) →
          ℝ)).trans
        φ.tsupport_subset⟩
  let gradTerm := fun x => ⟪W1p.gradient u x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ
  let massTerm := fun x => (⟪b x, W1p.gradient u x⟫_ℝ + c * W1p.value u x) * φ x
  have hφjet := jetField_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
  have hgφ := memLp_gradient_testFunction (mu := volume) 2 φ
  have hvφ := memLp_testFunction (mu := volume) 2 φ
  have hgradTerm : Integrable gradTerm (volume.restrict Ω) :=
    (Lp.memLp _).integrable_inner hgφ
  have hmassTerm : Integrable massTerm (volume.restrict Ω) :=
    (memLp_drift_mass (c := c) hb u).integrable_mul hvφ
  obtain ⟨C, hbound⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  have hgrad := tendsto_integral_mul_of_bound hgradTerm
    (a := fun n x => deriv (smoothPos n) (φ x))
    (fun n => by
      have hn : ContDiff ℝ 1 (smoothPos n) := (contDiff_smoothPos n).of_le (by simp)
      exact (hn.continuous_deriv_one.comp φ.contDiff.continuous).aestronglyMeasurable)
    (fun n x => deriv_smoothPos_bound hC hbound n (φ x)) (fun x => deriv_smoothPos_tendsto (φ x))
  have hmass := tendsto_integral_mul_of_bound hmassTerm (a := fun n x => ramp n (φ x))
    (fun n => ((contDiff_ramp n).continuous.comp φ.contDiff.continuous).aestronglyMeasurable)
    (fun n x => (Real.norm_of_nonneg (ramp_nonneg n (φ x))).trans_le (ramp_le_one n (φ x)))
    (fun x => ramp_tendsto (φ x))
  have hlim := hgrad.add hmass
  refine (le_of_tendsto' hlim fun n => ?_).trans_eq' ?_
  · have hn := htest (ψ n) (fun x => smoothPos_nonneg n (φ x))
    rw [energyFormH1_one hb] at hn
    convert hn using 1
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [jetField_ofTestFunctionₗ_ae (mu := volume) (p := 2) (ψ n)] with x hx
      have h := congrArg Prod.snd hx
      simp only [jetField_apply] at h
      rw [h]
      have hφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      have hF : ContDiff ℝ 1 (smoothPos n) := (contDiff_smoothPos n).of_le (by simp)
      have hd := (hF.differentiable one_ne_zero (φ x)).hasDerivAt.comp_hasFDerivAt x hφ
      change deriv (smoothPos n) (φ x) * gradTerm x = ⟪_, gradient (smoothPos n ∘ φ) x⟫_ℝ
      rw [gradient, hd.fderiv, map_smul, ← gradient, inner_smul_right]
    · refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (ψ n)] with x hx
      rw [hx]
      change _ = _ * (φ x * ramp n (φ x))
      dsimp only [massTerm]
      ring
  · symm
    rw [energyFormH1_one hb]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hφjet, W1p.gradient_posPart_ae ENNReal.ofNat_ne_top
        (W1p.ofTestFunctionₗ volume Ω 2 φ)] with x hx hx'
      simp only [jetField_apply, Prod.mk.injEq] at hx
      simp only [hx', indicator_apply, mem_ofPred_eq, hx.1, hx.2]
      by_cases h : 0 < φ x <;> simp [h, gradTerm]
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx hx'
      rw [W1p.value_posPart, hx, hx']
      dsimp only [massTerm]
      by_cases h : 0 < φ x
      · rw [ite_eq_left h, max_eq_left h.le, one_mul]
      · rw [ite_eq_right h, max_eq_right (le_of_not_gt h), zero_mul, mul_zero]

/-- A nonnegative weak subsolution becomes homogeneous with mass coefficient `-1` after
adding the forcing bound. -/
private theorem exists_shifted_ball_jet
    {W : Opens (EuclideanSpace ℝ (Fin d))} {b g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin
        d))} {f w : EuclideanSpace ℝ (Fin d) → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hw : IsWeakDriftSubsolution W b f w g)
    (hfw : ∀ᵐ x ∂volume.restrict W, f x ≤ A)
    (hww : ∀ᵐ x ∂volume.restrict W, 0 ≤ w x)
    {r : ℝ} (hr : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ W)
    (hb : MemLp b ⊤ (volume.restrict (Metric.ball 0 r))) :
    ∃ u : W1p volume (openBall (0 : EuclideanSpace ℝ (Fin d)) r) 2,
      W1p.value u =ᵐ[volume.restrict (Metric.ball 0 r)] (fun x => w x + A) ∧
      ∀ v : W1p0 volume (openBall (0 : EuclideanSpace ℝ (Fin d)) r) 2,
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 r), 0 ≤ W1p.value v.val x) →
          energyFormH1 (fun _ => 1) b (fun _ => -1) u v.val ≤ 0 := by
  let Ω := openBall (0 : EuclideanSpace ℝ (Fin d)) r
  let _ := finiteMeasure_ball (0 : EuclideanSpace ℝ (Fin d)) r
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ W := Metric.ball_subset_closedBall.trans hr
  obtain ⟨v, hv, hg⟩ := exists_jet_of_subset_compact (Ω := Ω) hw.1
    (isCompact_closedBall 0 r) Metric.ball_subset_closedBall hr
  let u := v + W1p.const A
  have hu : W1p.value u =ᵐ[volume.restrict Ω] (fun x => w x + A) := by
    filter_upwards [W1p.value_add_const_ae v A, hv] with x hx hx'
    exact hx.trans (congrArg (· + A) hx')
  refine ⟨u, hu, energy_nonpos_of_nonneg_test hb ?_⟩
  intro φ hφ
  have hφW := φ.tsupport_subset.trans hsub
  have hle := hw.2 φ φ.contDiff φ.hasCompactSupport hφW hφ
  rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient g hφW,
    setIntegral_mul_test_eq φ (fun x => ⟪b x, g x⟫_ℝ) hφW,
    setIntegral_mul_test_eq φ f hφW,
    ← setIntegral_mul_test_eq φ f φ.tsupport_subset] at hle
  have hφLp := memLp_testFunction (mu := volume) 2 φ
  have hInt : Integrable (fun x => (w x + A) * φ x) (volume.restrict Ω) :=
    ((Lp.memLp (W1p.value u)).ae_eq hu).integrable_mul hφLp
  have hff : (∫ x in Ω, f x * φ x) ≤ ∫ x in Ω, (w x + A) * φ x := by
    have hnonneg := ae_restrict_of_ae_restrict_of_subset hsub hww
    by_cases h : Integrable (fun x => f x * φ x) (volume.restrict Ω)
    · refine integral_mono_ae h hInt ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfw, hnonneg] with x hx hwx
      exact mul_le_mul_of_nonneg_right (hx.trans (le_add_of_nonneg_left hwx)) (hφ x)
    · rw [integral_undef h]
      exact integral_nonneg_of_ae (hnonneg.mono fun x hx =>
        mul_nonneg (add_nonneg hx hA) (hφ x))
  have hug : W1p.gradient u =ᵐ[volume.restrict Ω] g := by
    change W1p.gradient (v + W1p.const A) =ᵐ[volume.restrict Ω] g
    rwa [W1p.gradient_add_const]
  rw [energyFormH1_one_test hb hu hug,
    ← setIntegral_mul_test_eq φ _ φ.tsupport_subset]
  have h1 : Integrable (fun x => ⟪b x, g x⟫_ℝ * φ x) (volume.restrict Ω) := by
    have hi : MemLp (fun x => ⟪b x, g x⟫_ℝ) 2 (volume.restrict Ω) :=
      (memLp_inner_gradient (Omega := Ω) hb v).ae_eq
        (hg.mono fun x hx => congrArg (fun z => ⟪b x, z⟫_ℝ) hx)
    exact hi.integrable_mul hφLp
  have hre : (∫ x in Ω, (⟪b x, g x⟫_ℝ + (-1 : ℝ) * (w x + A)) * φ x) =
      (∫ x in Ω, ⟪b x, g x⟫_ℝ * φ x) - ∫ x in Ω, (w x + A) * φ x := by
    simp_rw [neg_mul, one_mul, ← sub_eq_add_neg, sub_mul]
    exact integral_sub h1 hInt
  rw [hre, setIntegral_mul_test_eq φ (fun x => ⟪b x, g x⟫_ℝ) φ.tsupport_subset,
    ← add_sub_assoc]
  exact sub_nonpos.mpr (hle.trans hff)

/-- At fixed radius, Hölder's inequality and the triangle inequality bound the shifted norm. -/
private theorem lpNorm_two_add_const_le {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {p A : ℝ} (hp : 2 ≤ p) (hA : 0 ≤ A) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) μ) :
    lpNorm (fun x => w x + A) 2 μ ≤
      (1 + (μ univ ^ (1 / 2 - 1 / p)).toReal + (μ.real univ) ^ (2 : ℝ)⁻¹) *
        (lpNorm w (ENNReal.ofReal p) μ + A) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have hw2 := hw.mono_exponent h2p
  have hpow : 0 ≤ 1 / 2 - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hp)
  have hfinite := ENNReal.mul_ne_top hw.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ univ))
  have hcomp := ENNReal.toReal_mono hfinite
    (by simpa only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) h2p hw.aestronglyMeasurable)
  have hconst : lpNorm (fun _ : EuclideanSpace ℝ (Fin d) => A) 2 μ = A * (μ.real univ) ^ (2 : ℝ)⁻¹
      := by
    rw [lpNorm_const' two_ne_zero ENNReal.ofNat_ne_top,
      Real.norm_of_nonneg hA, ENNReal.toReal_ofNat]
  have htriangle := lpNorm_add_le hw2 one_le_two (g := fun _ => A)
  rw [hconst] at htriangle
  refine htriangle.trans ?_
  simp only [lpNorm, ENNReal.toReal_mul] at hcomp ⊢
  have hB := ENNReal.toReal_nonneg (a := μ univ ^ (1 / 2 - 1 / p))
  have hK := Real.rpow_nonneg ENNReal.toReal_nonneg (2 : ℝ)⁻¹ (x := μ.real univ)
  have hN := ENNReal.toReal_nonneg (a := eLpNorm w (ENNReal.ofReal p) μ)
  nlinarith only [hcomp, hA, hN, mul_nonneg hB hA, mul_nonneg hK hN]

private theorem weak_drift_subsolution_local_upper (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (f w : EuclideanSpace ℝ
        (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (A : ℝ),
      0 ≤ A →
      AEStronglyMeasurable b (volume.restrict (Metric.ball 0 2)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2), ‖b x‖ ≤ M) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2), f x ≤ A) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2), 0 ≤ w x) →
      IsWeakDriftSubsolution (openBall 0 2) b f w g →
      MemLp w (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 2)) →
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        w x ≤ C * ((eLpNorm w (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 2))).toReal +
          A) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨D, hD, hmain⟩ :=
    exists_ae_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (ι := Fin d) (mu := volume) (lam := 1) (Lam := 1)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball 0 2)
  let _ : IsFiniteMeasure μ := finiteMeasure_ball 0 2
  let L := D * (1 + (M * (1 / 2)) ^ 2 + 1 / 4) ^ d *
    (1 / 2 : ℝ) ^ (-(d : ℝ) / 2)
  let K := 1 + (μ univ ^ (1 / 2 - 1 / p)).toReal + (μ.real univ) ^ (2 : ℝ)⁻¹
  have hL : 0 < L := by dsimp only [L]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨L * K, mul_pos hL hK, ?_⟩
  intro b f w g A hA hb hbb hf hw0 hsub hw
  let Ω := openBall (0 : EuclideanSpace ℝ (Fin d)) (3 / 2)
  have hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 2 := Metric.ball_subset_ball (by
      norm_num)
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  have hbΩ := (memLp_top_of_bound hb M hbb).mono_measure (Measure.restrict_mono hΩ le_rfl)
  let b' := fun x => if ‖b x‖ ≤ M then b x else 0
  have hclip : b' =ᵐ[μΩ] b :=
    (ae_restrict_of_ae_restrict_of_subset hΩ hbb).mono fun x hx => ite_eq_left hx
  have hb' : AEStronglyMeasurable b' μΩ := hbΩ.aestronglyMeasurable.congr hclip.symm
  have hb'M (x : EuclideanSpace ℝ (Fin d)) : ‖b' x‖ ≤ M := by
    dsimp only [b']
    split_ifs with hx
    · exact hx
    · simpa only [norm_zero] using hM
  obtain ⟨u, hu, henergy⟩ := exists_shifted_ball_jet hA hsub hf hw0
    (Metric.closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2)) hbΩ
  have henergy' (v : W1p0 volume Ω 2)
      (hv : ∀ᵐ x ∂μΩ, 0 ≤ W1p.value v.val x) :
      energyFormH1 (fun _ => 1) b' (fun _ => -1) u v.val ≤ 0 := by
    rw [energyFormH1_congr_ae (EventuallyEq.rfl) hclip (EventuallyEq.rfl)]
    exact henergy v hv
  have hshift2 : MemLp (fun x => w x + A) 2 μ := by
    apply (hw.mono_exponent _).add (memLp_const A)
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  refine ae_restrict_of_subset_iUnion_isOpen
    (t := fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 => Metric.ball (y : EuclideanSpace ℝ
        (Fin d)) (1 / 4))
    (fun _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by norm_num)⟩) ?_
  intro y
  have hy : Metric.ball (y : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin
      d))) :=
    Metric.ball_subset_ball' (by linarith only [Metric.mem_ball.mp y.property])
  have hy2 := hy.trans hΩ
  have hhalf : Metric.ball (y : EuclideanSpace ℝ (Fin d)) (1 / 4) ⊆ Metric.ball (y : EuclideanSpace
      ℝ (Fin d)) (1 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  have hest := hmain (x₀ := (y : EuclideanSpace ℝ (Fin d))) (R := 1 / 2) (c := fun _ => -1)
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hb'
    aestronglyMeasurable_const (fun x _ => hb'M x)
    (gamma := 1) (fun _ _ => by norm_num) henergy' hy
  have heq : (∫ x in Metric.ball (y : EuclideanSpace ℝ (Fin d)) (1 / 2), max (W1p.value u x) 0 ^ 2)
      =
      ∫ x in Metric.ball (y : EuclideanSpace ℝ (Fin d)) (1 / 2), (w x + A) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hy hu,
      ae_restrict_of_ae_restrict_of_subset hy2 hw0] with x hx hwx
    rw [hx, max_eq_left (add_nonneg hwx hA)]
  have hsqrt : √(∫ x in Metric.ball (y : EuclideanSpace ℝ (Fin d)) (1 / 2), (w x + A) ^ 2) ≤
      lpNorm (fun x => w x + A) 2 μ := by
    rw [lpNorm_two_eq_sqrt_integral_norm_sq hshift2.aestronglyMeasurable]
    apply Real.sqrt_le_sqrt
    simpa only [Real.norm_eq_abs, sq_abs] using
      setIntegral_mono_set hshift2.integrable_sq (.of_forall fun x => sq_nonneg (w x + A))
        hy2.eventuallySubset
  rw [heq] at hest
  norm_num only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, div_one, one_mul,
    Fintype.card_fin] at hest
  filter_upwards [hest, ae_restrict_of_ae_restrict_of_subset (hhalf.trans hy) hu] with x hx hux
  rw [hux] at hx
  change w x + A ≤ L * _ at hx
  exact (le_add_of_nonneg_right hA).trans (hx.trans
    ((mul_le_mul_of_nonneg_left (hsqrt.trans (lpNorm_two_add_const_le hp hA hw)) hL.le).trans_eq
      (mul_assoc _ _ _).symm))

/-- The Sobolev positive part has the original gradient on the strictly positive set. -/
private theorem memH1LocOn_posPart (hd : 1 ≤ d) {W : Opens (EuclideanSpace ℝ (Fin d))} {w :
    EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))}
    (hw : Poisson.MemH1LocOn W w g) :
    Poisson.MemH1LocOn W (fun x => max (w x) 0) (fun x => if 0 < w x then g x else 0) := by
  have hL : LipschitzWith 1 (fun t : ℝ => max t 0) := by
    simpa only [sub_zero] using lipschitzWith_max_sub_const_zero 0
  have h := (Localization.sobolev_chain_and_truncation hd).1 W w g hw _ 1 hL
  convert h using 1
  funext x
  have hderiv : deriv (fun t : ℝ => max t 0) (w x) = if 0 < w x then 1 else 0 := by
    rw [deriv]
    change fderiv ℝ (fun t : ℝ => max (id t) 0) (w x) 1 = _
    rw [fderiv_max_const_eq_indicator id 0]
    by_cases hpos : 0 < w x
    · have hmem : w x ∈ id ⁻¹' Ioi (0 : ℝ) := hpos
      rw [indicator_of_mem hmem, ite_eq_left hpos, fderiv_id, ContinuousLinearMap.id_apply]
    · have hmem : w x ∉ id ⁻¹' Ioi (0 : ℝ) := hpos
      rw [indicator_of_notMem hmem, ite_eq_right hpos, zero_apply]
  rw [hderiv]
  split_ifs <;> simp

private theorem weakDriftSolution_neg {W : Opens (EuclideanSpace ℝ (Fin d))} {b g : EuclideanSpace ℝ
    (Fin d) → (EuclideanSpace ℝ (Fin d))} {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Localization.IsWeakDriftSolution W b f w g) :
    Localization.IsWeakDriftSolution W b (-f) (-w) (-g) := by
  refine ⟨⟨?_, fun K hK hKW => ⟨(hw.1.2 K hK hKW).1.neg, (hw.1.2 K hK hKW).2.neg⟩⟩, ?_⟩
  · convert hw.1.1.neg using 1
    ext x y
    simp
  · intro φ hφ hc hts
    simp only [Pi.neg_apply, inner_neg_left, inner_neg_right, neg_mul, integral_neg,
      ← neg_add, neg_inj]
    exact hw.2 φ hφ hc hts

/-- The smooth test `φ` can be multiplied by an increasing approximation to the indicator
of the positive set. The additional derivative term in the energy is nonnegative. -/
private theorem posPart_energy_le {Ω : Opens (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {b : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        {A : ℝ} (hA : 0 ≤ A)
    (hb : MemLp b ⊤ (volume.restrict Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    (hfA : ∀ᵐ x ∂volume.restrict Ω, f x ≤ A)
    {u : W1p volume Ω 2}
    (hweak : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ => 1) b (fun _ => 0) u v.val =
        ∫ x in Ω, f x * W1p.value v.val x)
    (φ : 𝓓(Ω, ℝ)) (hφ : ∀ x, 0 ≤ φ x) :
    energyFormH1 (fun _ => 1) b (fun _ => 0) (W1p.posPart ENNReal.ofNat_ne_top u)
      (W1p.ofTestFunctionₗ volume Ω 2 φ) ≤ ∫ x in Ω, A * φ x := by
  let G := fun x => W1p.gradient u x
  let P := fun x => ⟪G x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ
  let Q := fun x => ⟪b x, G x⟫_ℝ * φ x
  have hφjet := jetField_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
  have hφv := memLp_testFunction (mu := volume) 2 φ
  have hφg := memLp_gradient_testFunction (mu := volume) 2 φ
  have hP : Integrable P (volume.restrict Ω) := (Lp.memLp _).integrable_inner hφg
  have hQ : Integrable Q (volume.restrict Ω) :=
    (memLp_inner_gradient hb u).integrable_mul hφv
  have hAφ : Integrable (fun x => A * φ x) (volume.restrict Ω) :=
    (memLp_const (p := 2) A).integrable_mul hφv
  let F := fun x => P x + Q x
  let U := fun n x => ramp n (W1p.value u x)
  have hU (n : ℕ) : AEStronglyMeasurable (U n) (volume.restrict Ω) :=
    (contDiff_ramp n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hUn (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖U n x‖ ≤ 1 :=
    (Real.norm_of_nonneg (ramp_nonneg n _)).trans_le (ramp_le_one n _)
  have hlim := tendsto_integral_mul_of_bound (hP.add hQ) hU hUn
    (fun x => ramp_tendsto (W1p.value u x))
  have hle : (∫ x in Ω, (if 0 < W1p.value u x then 1 else 0) * F x) ≤
      ∫ x in Ω, A * φ x := by
    refine le_of_tendsto' hlim fun n => ?_
    obtain ⟨C, hbound⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
    have hr : ContDiff ℝ 1 (ramp n) := (contDiff_ramp n).of_le (by simp)
    let N : ℝ≥0 := ⟨C * ((n : ℝ) + 1), by positivity⟩
    have hN (t : ℝ) : ‖deriv (ramp n) t‖₊ ≤ N := by
      apply NNReal.coe_le_coe.mp
      change ‖deriv (ramp n) t‖ ≤ C * ((n : ℝ) + 1)
      rw [deriv_ramp, norm_mul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_right (hbound _) (by positivity)
    let T := W1p.testFunctionSMulComp ENNReal.ofNat_ne_top φ hr hN u
    have hTm := W1p.testFunctionSMulComp_mem_w1p0Submodule ENNReal.ofNat_ne_top φ hr hN u
    have hval : ∀ᵐ x ∂volume.restrict Ω, W1p.value T x = φ x * ramp n (W1p.value u x) :=
      W1p.value_testFunctionSMulComp_ae ENNReal.ofNat_ne_top φ hr hN u
    have hgrad : ∀ᵐ x ∂volume.restrict Ω, W1p.gradient T x =
        (φ x * deriv (ramp n) (W1p.value u x)) • W1p.gradient u x +
          ramp n (W1p.value u x) • gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      W1p.gradient_testFunctionSMulComp_ae ENNReal.ofNat_ne_top φ hr hN u
    have henergy := hweak ⟨T, hTm⟩
    change energyFormH1 (fun _ => 1) b (fun _ => 0) u T =
      ∫ x in Ω, f x * W1p.value T x at henergy
    calc
      (∫ x in Ω, U n x * F x) ≤ energyFormH1 (fun _ => 1) b (fun _ => 0) u T := by
        rw [energyFormH1_def]
        refine integral_mono_ae ((hP.add hQ).bdd_mul (hU n) (.of_forall (hUn n))) ?_ ?_
        · exact integrable_energyIntegrand_jetField (memLp_energy_one hb) u T
        · filter_upwards [hval, hgrad] with x hx hx'
          simp only [energyIntegrand_one, jetField_apply, hx, hx', zero_mul, add_zero,
            inner_add_right, inner_smul_right]
          dsimp only [U, F, P, Q, G]
          have hn := mul_nonneg (mul_nonneg (hφ x) (deriv_ramp_nonneg n (W1p.value u x)))
            (real_inner_self_nonneg (x := W1p.gradient u x))
          linear_combination hn
      _ = ∫ x in Ω, f x * W1p.value T x := henergy
      _ ≤ ∫ x in Ω, A * φ x := by
        refine integral_mono_ae (hf.integrable_mul (Lp.memLp (W1p.value T))) hAφ ?_
        filter_upwards [hval, hfA] with x hx hx'
        rw [hx, ← mul_assoc, mul_right_comm (f x)]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hx' (ramp_nonneg n _)).trans
            (mul_le_of_le_one_right hA (ramp_le_one n _))) (hφ x)
  rw [energyFormH1_def]
  refine le_of_eq_of_le (integral_congr_ae ?_) hle
  filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top u, hφjet] with x hx hx'
  simp only [jetField_apply, Prod.mk.injEq] at hx'
  simp only [energyIntegrand_one, jetField_apply, hx'.1, hx'.2, hx, zero_mul, add_zero,
    indicator_apply, mem_ofPred_eq]
  by_cases h : 0 < W1p.value u x <;> simp [h, F, P, Q, G]

/-- Restrict a solution to a ball containing the support of a fixed test, then apply the
positive-part inequality. -/
private theorem isWeakDriftSubsolution_posPart (hd : 1 ≤ d)
    {b g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))} {f w : EuclideanSpace ℝ (Fin d) →
        ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hb : MemLp b ⊤ (volume.restrict (Metric.ball 0 4)))
    (hf : MemLp f 2 (volume.restrict (Metric.ball 0 4)))
    (hfA : ∀ᵐ x ∂volume.restrict (Metric.ball 0 4), f x ≤ A)
    (hw : Localization.IsWeakDriftSolution (openBall 0 4) b f w g) :
    IsWeakDriftSubsolution (openBall 0 4) b (fun _ => A) (fun x => max (w x) 0)
      (fun x => if 0 < w x then g x else 0) := by
  classical
  refine ⟨memH1LocOn_posPart hd hw.1, fun φ hφ hc hts hφ0 => ?_⟩
  obtain ⟨r, hr, htsr⟩ := exists_lt_subset_ball hc.isCompact.isClosed hts
  let Ω := openBall (0 : EuclideanSpace ℝ (Fin d)) r
  let _ := finiteMeasure_ball (0 : EuclideanSpace ℝ (Fin d)) r
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hc, htsr⟩
  have hrsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Metric.ball 0 4 :=
    Metric.closedBall_subset_ball hr
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 4 :=
      Metric.ball_subset_closedBall.trans hrsub
  have hmono : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ volume.restrict (Metric.ball 0
      4) :=
    Measure.restrict_mono hsub le_rfl
  have hb' := hb.mono_measure hmono
  have hf' := hf.mono_measure hmono
  obtain ⟨u, hu, hg⟩ := exists_jet_of_subset_compact (Ω := Ω) hw.1
    (isCompact_closedBall 0 r) Metric.ball_subset_closedBall hrsub
  have hweak (v : W1p0 volume Ω 2) :
      energyFormH1 (fun _ => 1) b (fun _ => 0) u v.val =
        ∫ x in Ω, f x * W1p.value v.val x := by
    refine (((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (memLp_energy_one hb') (hf'.toLp f) u).2 fun ζ => ?_) v).trans
        (integral_congr_ae (hf'.coeFn_toLp.mono fun x hx =>
          congrArg (· * W1p.value v.val x) hx))
    have hζsub : tsupport (ζ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ (openBall (0 : EuclideanSpace ℝ (Fin
        d)) 4 : Set (EuclideanSpace ℝ (Fin d))) :=
      ζ.tsupport_subset.trans hsub
    have hζ := hw.2 ζ ζ.contDiff ζ.hasCompactSupport hζsub
    rw [ζ.setIntegral_inner_gradient_eq_integral_inner_gradient g hζsub,
      setIntegral_mul_test_eq ζ (fun x => ⟪b x, g x⟫_ℝ) hζsub,
      setIntegral_mul_test_eq ζ f hζsub] at hζ
    rw [energyFormH1_one_test hb' hu hg]
    simp only [zero_mul, add_zero]
    rw [hζ, ← setIntegral_mul_test_eq ζ _ ζ.tsupport_subset]
    exact integral_congr_ae (hf'.coeFn_toLp.mono fun x hx => congrArg (· * ζ x) hx.symm)
  have hlocal := posPart_energy_le hA hb' hf'
    (ae_restrict_of_ae_restrict_of_subset hsub hfA) hweak ψ hφ0
  have hv : W1p.value (W1p.posPart ENNReal.ofNat_ne_top u) =ᵐ[volume.restrict Ω]
      (fun x => max (w x) 0) := by
    filter_upwards [Lp.coeFn_posPart (W1p.value u), hu] with x hx hux
    rw [W1p.value_posPart, hx, hux]
  have hk : W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top u) =ᵐ[volume.restrict Ω]
      (fun x => if 0 < w x then g x else 0) := by
    filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top u, hu, hg] with x hx hux hgx
    simp only [hx, indicator_apply, mem_ofPred_eq, hux, hgx]
  rw [energyFormH1_one_test hb' hv hk,
    setIntegral_mul_test_eq ψ (fun _ => A) ψ.tsupport_subset] at hlocal
  simp only [zero_mul, add_zero] at hlocal
  change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, ⟪_, gradient (ψ : EuclideanSpace ℝ
      (Fin d) → ℝ) x⟫_ℝ) +
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, _ * ψ x) ≤ ∫ x in Metric.ball (0 :
        EuclideanSpace ℝ (Fin d)) 4, A * ψ x
  rw [ψ.setIntegral_inner_gradient_eq_integral_inner_gradient _
    (ψ.tsupport_subset.trans hsub), setIntegral_mul_test_eq ψ _ (ψ.tsupport_subset.trans hsub),
    setIntegral_mul_test_eq ψ _ (ψ.tsupport_subset.trans hsub)]
  exact hlocal

/-- Local upper bounds for the rescaled weak drift operator, including the signed positive
parts used in the flatness estimate. -/
theorem weak_drift_local_upper_bounds (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    (∀ (p : ℝ), 2 ≤ p → ∃ C > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (f w
        : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d)))
        (A : ℝ),
      0 ≤ A →
      AEStronglyMeasurable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) →
      AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2), ‖b x‖ ≤ M) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2), f x ≤ A) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2), 0 ≤ w x) →
      IsWeakDriftSubsolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, Metric.isOpen_ball⟩ b f
          w g →
      MemLp w (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) →
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        w x ≤ C * ((eLpNorm w (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ
            (Fin d)) 2))).toReal +
          A)) ∧
    (∀ (p : ℝ), 1 < p → ∃ C > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (f w
        : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d)))
        (A : ℝ),
      0 ≤ A →
      AEStronglyMeasurable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) →
      AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), ‖b x‖ ≤ M) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), |f x| ≤ A) →
      Localization.IsWeakDriftSolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          Metric.isOpen_ball⟩ b f w g →
      MemLp (fun x => max (w x) 0) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 :
          EuclideanSpace ℝ (Fin d)) 2)) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        (fun y => max (w y) 0) x ≤ C *
          ((eLpNorm (fun y => max (w y) 0) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal + A)) ∧
    ∃ C > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (f w : EuclideanSpace ℝ
        (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (A : ℝ),
      0 ≤ A →
      AEStronglyMeasurable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) →
      AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), ‖b x‖ ≤ M) →
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), |f x| ≤ A) →
      Localization.IsWeakDriftSolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          Metric.isOpen_ball⟩ b f w g →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ k : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d)),
        IsWeakDriftSubsolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, Metric.isOpen_ball⟩ b
            (fun _ => A)
          (fun x => max (σ * w x) 0) k ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
          (fun y => max (σ * w y) 0) x ≤ C *
            ((eLpNorm (fun y => max (σ * w y) 0) (ENNReal.ofReal (2 : ℝ))
              (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal + A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨C, hC, hupper⟩ := weak_drift_subsolution_local_upper hd M hM p hp
    exact ⟨C, hC, fun b f w g A hA hb _ hbb hf hw0 hw hwp =>
      hupper b f w g A hA hb hbb hf hw0 hw hwp⟩
  · intro p hp
    obtain ⟨C, hC, hupper⟩ := Localization.weak_drift_local_upper hd p M hp hM
    exact ⟨C, hC, fun b f w g A hA hb hf hbb hff hw =>
      hupper b f w g A hA hb hbb hf hff hw⟩
  · obtain ⟨C, hC, hupper⟩ := Localization.weak_drift_local_upper hd 2 M one_lt_two hM
    refine ⟨C, hC, ?_⟩
    intro b f w g A hA hb hf hbb hff hw σ hσ
    let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hb' := memLp_top_of_bound hb M hbb
    have hone (v : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ
        (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ)
        (hq : AEStronglyMeasurable q (volume.restrict (Metric.ball 0 4)))
        (hqA : ∀ᵐ x ∂volume.restrict (Metric.ball 0 4), |q x| ≤ A)
        (hv : Localization.IsWeakDriftSolution (openBall 0 4) b q v k) :
        IsWeakDriftSubsolution (openBall 0 4) b (fun _ => A) (fun x => max (v x) 0)
          (fun x => if 0 < v x then k x else 0) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
          max (v x) 0 ≤ C * ((eLpNorm (fun y => max (v y) 0) (ENNReal.ofReal (2 : ℝ))
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal + A) :=
      ⟨isWeakDriftSubsolution_posPart hd hA hb'
          (MemLp.of_bound hq A (hqA.mono fun x hx => by rwa [Real.norm_eq_abs]))
          (hqA.mono fun x hx => (le_abs_self (q x)).trans hx) hv,
        (hupper b q v k A hA hb hbb hq hqA hv).2⟩
    rcases hσ with rfl | rfl
    · exact ⟨fun x => if 0 < w x then g x else 0, by
        simpa only [one_mul, openBall] using hone w g f hf hff hw⟩
    · have hqA : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), |(-f) x| ≤ A
        := by
        simpa only [Pi.neg_apply, abs_neg] using hff
      refine ⟨fun x => if 0 < -w x then -g x else 0, ?_⟩
      simpa only [neg_one_mul, Pi.neg_apply, openBall] using
        hone (-w) (-g) (-f) hf.neg hqA (weakDriftSolution_neg hw)

/-- Weak Harnack for nonnegative solutions of the rescaled weak drift equation. -/
theorem weak_drift_weak_harnack (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ p : ℝ, 1 < p ∧ ∃ C > 0,
      ∀ (b : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (f w : EuclideanSpace ℝ (Fin d)
          → ℝ) (g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d))) (A : ℝ),
        0 ≤ A →
        AEStronglyMeasurable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) →
        AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)) →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), ‖b x‖ ≤ M) →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), |f x| ≤ A) →
        Localization.IsWeakDriftSolution
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, Metric.isOpen_ball⟩ b f w g →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4), 0 ≤ w x) →
        MemLp w (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))
            ∧
          (eLpNorm w (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
              2))).toReal ≤
            C * (essInf w (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) + A) :=
                by
  obtain ⟨p, hp, C, hC, h⟩ := Localization.weak_drift_weak_harnack hd M hM
  exact ⟨p, hp, C, hC, fun b f w g A hA hb hf hbb hff hw hw0 =>
    h b f w g A hA hb hbb hf hff hw hw0⟩

section DimensionOne


/-- Constant extension from an interval preserves weak drift solutions and subsolutions.
The disk norms are bounded above by the enclosing rectangle and below by the inner rectangle. -/
theorem weak_drift_lift_one_to_two (R : ℝ) (_hR : 0 < R)
    (b : EuclideanSpace ℝ (Fin 1) → (EuclideanSpace ℝ (Fin 1))) (f w : EuclideanSpace ℝ (Fin 1) → ℝ)
        (g : EuclideanSpace ℝ (Fin 1) → (EuclideanSpace ℝ (Fin 1)))
    (hb : AEStronglyMeasurable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)))
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)))
    (hw : AEStronglyMeasurable w (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)))
    (M A : ℝ)
    (hM : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R), ‖b x‖ ≤ M)
    (hA : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R), |f x| ≤ A) :
    let π := fun x : EuclideanSpace ℝ (Fin 2) => WithLp.toLp 2 (fun _ : Fin 1 => x 0)
    let e := fun y : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 2) (y 0)
    (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R),
      ‖e (b (π x))‖ ≤ M ∧ |f (π x)| ≤ A) ∧
    (Localization.IsWeakDriftSolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R,
        Metric.isOpen_ball⟩ b f w g →
      Localization.IsWeakDriftSolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          Metric.isOpen_ball⟩
        (e ∘ b ∘ π) (f ∘ π) (w ∘ π) (e ∘ g ∘ π)) ∧
    (IsWeakDriftSubsolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R, Metric.isOpen_ball⟩ b f w
        g →
      IsWeakDriftSubsolution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩
        (e ∘ b ∘ π) (f ∘ π) (w ∘ π) (e ∘ g ∘ π)) ∧
    ∀ r : ℝ, 0 < r → r ≤ R → ∀ p : ℝ, 0 < p →
      (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal (|w (π x)| ^ p)) ≤
          ENNReal.ofReal (2 * r) *
            (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r, ENNReal.ofReal (|w y| ^ p)) ∧
        ENNReal.ofReal r *
            (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (r / 2), ENNReal.ofReal (|w y| ^ p))
                ≤
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal (|w (π x)| ^ p)) :=
              by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbounds := DimensionOneLift.projection_quasiMeasurePreserving.ae (hM.and hA)
    filter_upwards [hbounds] with x hx
    have hb' : ‖DimensionOneLift.inclusion (b (DimensionOneLift.projection x))‖ ≤ M := by
      rw [DimensionOneLift.norm_inclusion]
      exact hx.1
    simpa only [DimensionOneLift.inclusion_apply, DimensionOneLift.projection_apply]
      using And.intro hb' hx.2
  · intro h
    simpa only [DimensionOneLift.inclusion_apply, DimensionOneLift.projection_apply,
      Function.comp_def] using DimensionOneLift.solution_lift hb hf hM hA h
  · intro h
    simpa only [DimensionOneLift.inclusion_apply, DimensionOneLift.projection_apply,
      Function.comp_def] using DimensionOneLift.subsolution_lift hb hf hM hA h
  · intro r hr hrR p hp
    have hpow : AEMeasurable (fun y : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (|w y| ^ p))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)) :=
      (hw.aemeasurable.abs.pow_const p).ennreal_ofReal
    simpa only [DimensionOneLift.projection_apply] using
      DimensionOneLift.lintegral_comparison hr hrR hpow

end DimensionOne

end EyringKramer.Multiwell.Analytic

end
