/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Frozen.Defs.Multiwell.EdgeDifference
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Multiwell.Spectral.Energy.GroundedExtension
import EyringKramer.Foundations.WeakGradient
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Comparison.ReferenceMeanBounds
import EyringKramer.Multiwell.Comparison.Orientation
import all EyringKramer.Multiwell.Comparison.GlobalPairing
import EyringKramer.Multiwell.Comparison.TrialEstimates
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import all EyringKramer.Multiwell.Comparison.PairingEstimates
import EyringKramer.Multiwell.Spectral.Analytic.Constants
import EyringKramer.Multiwell.Spectral.Local.BoxChains
import EyringKramer.Multiwell.Spectral.Local.CollarRates
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Spectral.Local.Trial
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Cutoff testing for arbitrary weighted Sobolev functions

The compactly supported interpolation error is an admissible box variation.
Testing stationarity gives the oriented identity without boundary data on the box for `f`.
The local integral argument is adapted from `Comparison.LocalPairing`.
The signed trial gradient also gives the global pairing split for arbitrary admissible tests.
The cutoff error uses box chains on the full derivative support and the sharp collar rate.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral.Energy

/-- Choose one minimizing profile and identify every attained-conductance profile with it. -/
private theorem cutoff_minimizer_profile {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) :
    ∃ (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation B v vg ∧
      (∀ (w : Point d → ℝ) (wg : Point d → Point d), LocalSaddle.MemVariation B w wg →
        gibbsEnergyOn U.U ε B.domain
            (fun x => gradient (LocalSaddle.lifting B) x + vg x)
            (fun x => gradient (LocalSaddle.lifting B) x + vg x) ≤
          gibbsEnergyOn U.U ε B.domain
            (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x)) ∧
      ∀ (w : Point d → ℝ) (wg : Point d → Point d) (κ : ℝ),
        (LocalSaddle.MemVariation B w wg ∧ IsSaddleConductance B ε κ ∧
          gibbsEnergyOn U.U ε B.domain
            (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x) = κ) →
        (fun x => LocalSaddle.lifting B x + w x) =ᵐ[volume]
          (fun x => LocalSaddle.lifting B x + v x) := by
  obtain ⟨v, vg, hv, hmin, _, huniq⟩ := LocalSaddle.box_minimizer_exists_unique B ε
  refine ⟨v, vg, hv, hmin, ?_⟩
  intro w wg κ hw
  have heq := le_antisymm
    (saddleConductance_attains_minimum B ε hw.2.1 hw.2.2 v vg hv) (hmin w wg hw.1)
  exact ((huniq w wg hw.1 heq).1).mono fun x hx =>
    congrArg (LocalSaddle.lifting B x + ·) hx

private theorem cutoff_energy_scale {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (ε : Noise) (s : ℝ) :
    Real.exp (-(L.H + s) / ε) =
      (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-s / ε) * LocalSaddle.energyScale d L.H ε := by
  have hε := ε.property.1
  rw [energy_scale_eq (L := L), neg_add, add_div, Real.exp_add]
  calc
    _ = ((ε : ℝ) ^ (-(d : ℝ) / 2) * (ε : ℝ) ^ ((d : ℝ) / 2)) *
        Real.exp (-s / ε) * Real.exp (-L.H / ε) := by
      rw [← Real.rpow_add hε, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul, mul_comm]
    _ = _ := by ring

private theorem cutoff_energy_scale_sqrt {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (ε : Noise) (s : ℝ) :
    Real.sqrt (Real.exp (-(L.H + s) / ε)) =
      (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-s / (2 * ε)) *
        Real.sqrt (LocalSaddle.energyScale d L.H ε) := by
  have hε := ε.property.1
  rw [cutoff_energy_scale (L := L),
    Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le),
    Real.sqrt_mul (Real.rpow_nonneg hε.le _), ← Real.exp_half, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hε.le]
  rw [show (-(d : ℝ) / 2) * (1 / 2) = -(d : ℝ) / 4 by ring,
    div_div, mul_comm (ε : ℝ) 2]

open Classical in
private theorem cutoff_min_collar_rate_le {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} (N : SaddleNeighborhoods A 0)
    (z : HeightSaddle L) :
    (if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => (439 / 2048 : ℝ) * (N.box z).r)) else 1) ≤
        collarRate (N.box z) := by
  change collarRateMin N ≤ _
  rw [collarRateMin_eq_minCollarRate]
  exact (collar_rates_spec N).2.2.1 z

set_option linter.unusedVariables.funArgs false in
/-- The compact cutoff error is an admissible test and yields the box pairing identity. -/
theorem box_test_identity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r)
    (ε : Noise) (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
    (κ : ↥G.E → ℝ)
    (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
      IsSaddleConductance (N.box e.val) ε (κ e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e)
    (f : Point d → ℝ) (gf : Point d → Point d)
    (hf : MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf) (e : ↥G.E) :
    let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
    let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
    let cf : FreeVector G D := WithLp.toLp 2
      (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
    let c := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => cf v)
    let a := edgeDifference G D e (fun v => cf v)
    let p := EyringKramer.Multiwell.Comparison.localInterpolation G c e.val (qz e)
    let u := fun x => EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)
    LocalSaddle.MemVariation (N.box e.val) (fun x => χ e.val x * (f x - p x))
        (fun x => χ e.val x • (gf x - a • u x) + (f x - p x) • gradient (χ e.val) x) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u x) gf =
        a * gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u x) u -
          (ε : ℝ) * ∫ x in (N.box e.val).domain,
            (f x - p x) * ⟪u x, gradient (χ e.val) x⟫ ∂gibbs U.U ε := by
  classical
  intro qz gz cf c a p u
  let z := e.val
  let χe := χ z
  have hχe := hχ z
  let we := w e
  let gwe := gw e
  let ke := κ e
  have he := hw e
  let qe := qz e
  have ha : EyringKramer.Multiwell.Comparison.clusterDifference G c z = a :=
    clusterDifference_extendGrounded G D (fun v => cf v) e
  let B := N.box z
  let Ω := B.domain
  let K := closure Ω
  let μ := gibbs U.U ε
  let g := gz e
  let pe := fun x => EyringKramer.Multiwell.Comparison.orientProfile G z (qe x)
  let tail := fun _ : Point d =>
    EyringKramer.Multiwell.Comparison.clusterValue G c (G.tail z)
  have hinterp : p = tail + a • pe := by
    funext x
    change EyringKramer.Multiwell.Comparison.clusterValue G c (G.tail z) +
      EyringKramer.Multiwell.Comparison.clusterDifference G c z *
        EyringKramer.Multiwell.Comparison.orientProfile G z (qe x) = _
    rw [ha]
    rfl
  let r := f - p
  let gr := gf - a • u
  let t := fun x => χe x * r x
  let gt := fun x => χe x • gr x + r x • gradient χe x
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class B
  have hK : IsCompact K :=
    (Geometry.isCompact_sublevel U (L.H + 2 * B.r)).of_isClosed_subset isClosed_closure
      (closure_minimal (LocalSaddle.box_subset_potential_sublevel B)
        (isClosed_le U.smooth.continuous continuous_const))
  have hlift := LocalSaddle.lifting_contDiff_one B
  have hχc := hχe.2.2.2.1
  have hχgrad := (hχe.1.of_le (by simp) : ContDiff ℝ 1 χe).continuous_gradient one_ne_zero
  have hQe : IsWeakGradient p (a • u) := by
    have horient : IsWeakGradient pe u :=
      (EyringKramer.Multiwell.Comparison.oriented_interpolation_energy z B c ε we gwe ke he).1
    have htail : IsWeakGradient tail 0 := by
      have hsmooth : ContDiff ℝ 1 tail := contDiff_const
      have hgrad : gradient tail = 0 := gradient_fun_const' _
      rw [← hgrad]
      exact Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hsmooth.contDiffOn)
    rw [hinterp]
    simpa only [zero_add] using htail.add (horient.const_smul a)
  have htgrad : IsWeakGradient t gt :=
    Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.HasWeakFDerivOn.contDiff_smul_gradient
        (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hf.1.1.sub hQe)) hχe.1)
  have hprofile {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure ν]
      (hv : MemLp we 2 ν) (hg : MemLp gwe 2 ν) :
      MemLp p 2 (ν.restrict K) ∧ MemLp u 2 (ν.restrict K) := by
    have hqz : MemLp qe 2 (ν.restrict K) :=
      (hlift.continuous.continuousOn.memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2).add (hv.restrict K)
    have hgz : MemLp g 2 (ν.restrict K) :=
      ((hlift.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2).add (hg.restrict K)
    have hconst (b : ℝ) : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => b) 2 (ν.restrict K) :=
      continuous_const.continuousOn.memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2
    have hp : MemLp pe 2 (ν.restrict K) := by
      rcases (G.orientation z).property with hs | hs
      · simpa only [pe, EyringKramer.Multiwell.Comparison.orientProfile, hs, ite_true] using hqz
      · simp only [pe, EyringKramer.Multiwell.Comparison.orientProfile, hs,
          show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
        exact (hconst 1).sub hqz
    rw [hinterp]
    exact ⟨(hconst _).add (hp.const_smul a), hgz.const_smul (G.orientation z).val⟩
  have hfLocal := (Interfaces.weighted_H1_local U.U U.smooth (ε : ℝ)
    ε.property.1 f gf hf.1.1 hf.1.2.1 hf.1.2.2).2 K hK
  obtain ⟨hQev, huv⟩ := hprofile he.1.2.1 he.1.2.2.1
  have hqLp : MemLp f 2 μ := hf.1.2.1
  have hgqLp : MemLp gf 2 μ := hf.1.2.2
  have hr := hfLocal.1.sub hQev
  have hgr := hfLocal.2.sub (huv.const_smul a)
  have hzero (x) (hx : x ∉ tsupport χe) : χe x = 0 ∧ gradient χe x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
  have hvariation : LocalSaddle.MemVariation B t gt := by
    have hχK : tsupport χe ⊆ K := hχe.2.2.1.trans subset_closure
    have htK : K.indicator t = t := indicator_eq_self.2 (Function.support_subset_iff'.2
      fun x hx => by simp only [t, (hzero x (fun h => hx (hχK h))).1, zero_mul])
    have hgtK : K.indicator gt = gt := indicator_eq_self.2 (Function.support_subset_iff'.2
      fun x hx => by
        obtain ⟨hχx, hgχx⟩ := hzero x (fun h => hx (hχK h))
        simp only [gt, hχx, hgχx, zero_smul, smul_zero, add_zero])
    have htLp : MemLp t 2 (volume.restrict K) :=
      (hχe.1.continuous.memLp_top_of_hasCompactSupport hχc _).mul hr
    have hgtLp : MemLp gt 2 (volume.restrict K) :=
      ((hχe.1.continuous.memLp_top_of_hasCompactSupport hχc _).smul hgr).add
        (hr.smul (hχgrad.memLp_top_of_hasCompactSupport hχc.gradient _))
    refine ⟨htgrad, ?_, ?_, ae_of_all _ fun x hx => ?_⟩
    · rw [← htK, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
      exact htLp
    · rw [← hgtK, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
      exact hgtLp
    · simp only [t, (hzero x (fun h => hx (hχe.2.2.1 h))).1, zero_mul]
  refine ⟨hvariation, ?_⟩
  have hkmin := ((hconductance ε ke).mp he.2.1).2
  have hwmin (v : Point d → ℝ) (gv : Point d → Point d)
      (hv : LocalSaddle.MemVariation B v gv) :
      gibbsEnergyOn U.U ε Ω g g ≤
        gibbsEnergyOn U.U ε Ω (fun x => gradient (LocalSaddle.lifting B) x + gv x)
          (fun x => gradient (LocalSaddle.lifting B) x + gv x) :=
    he.2.2.trans_le (hkmin v gv hv)
  have hstat : gibbsEnergyOn U.U ε Ω g gt = 0 :=
    (local_minimizer_range_stationary B ε we gwe he.1 hwmin).2 t gt hvariation
  have htest : gibbsEnergyOn U.U ε Ω u gt = 0 := by
    have hu : gibbsEnergyOn U.U ε Ω u gt =
        (G.orientation z).val * gibbsEnergyOn U.U ε Ω g gt := by
      simp only [gibbsEnergyOn, u, EyringKramer.Multiwell.Comparison.orientGradient, g,
        real_inner_smul_left, integral_const_mul]
      ring
    rw [hu, hstat, mul_zero]
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  obtain ⟨hQeμ, huμ⟩ := hprofile
    (EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume (U := U) ε he.1.2.1)
    (EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume (U := U) ε he.1.2.2.1)
  have huD := huμ.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hrD := ((hqLp.restrict K).sub hQeμ).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hχu : MemLp (fun x => χe x • u x) 2 (μ.restrict Ω) :=
    (hχe.1.continuous.memLp_top_of_hasCompactSupport hχc _).smul huD
  have hleft := hχu.integrable_inner (𝕜 := ℝ) (hgqLp.restrict Ω)
  have hdiag := (hχu.integrable_inner (𝕜 := ℝ) huD).const_mul a
  have hcut : MemLp (fun x => r x • gradient χe x) 2 (μ.restrict Ω) :=
    hrD.smul (hχgrad.memLp_top_of_hasCompactSupport hχc.gradient _)
  have hcross : Integrable (fun x => r x * ⟪u x, gradient χe x⟫) (μ.restrict Ω) := by
    simpa only [real_inner_smul_right] using huD.integrable_inner (𝕜 := ℝ) hcut
  have hsplit (x) :
      ⟪u x, gt x⟫ = ⟪χe x • u x, gf x⟫ - a * ⟪χe x • u x, u x⟫ +
        r x * ⟪u x, gradient χe x⟫ := by
    simp only [gt, gr, Pi.sub_apply, Pi.smul_apply, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [gibbsEnergyOn, hsplit] at htest
  have hdiff : Integrable (fun x => ⟪χe x • u x, gf x⟫ - a * ⟪χe x • u x, u x⟫)
      (μ.restrict Ω) := hleft.sub hdiag
  change (ε : ℝ) * (∫ x in Ω,
    ⟪χe x • u x, gf x⟫ - a * ⟪χe x • u x, u x⟫ + r x * ⟪u x, gradient χe x⟫ ∂μ) = 0 at htest
  rw [integral_add hdiff hcross, integral_sub hleft hdiag, integral_const_mul] at htest
  change (ε : ℝ) * (∫ x in Ω, ⟪χe x • u x, gf x⟫ ∂μ) =
    a * ((ε : ℝ) * ∫ x in Ω, ⟪χe x • u x, u x⟫ ∂μ) -
      (ε : ℝ) * ∫ x in Ω, r x * ⟪u x, gradient χe x⟫ ∂μ
  linarith only [htest]

set_option linter.unusedVariables.funArgs false in
/-- The signed trial belongs to weighted H¹ and pairs with any admissible test box by box. -/
theorem pairing_split {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r)
    (ε : Noise) (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
    (κ : ↥G.E → ℝ)
    (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
      IsSaddleConductance (N.box e.val) ε (κ e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e)
    (f : Point d → ℝ) (gf : Point d → Point d)
    (hf : MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf) (b : FreeVector G D) :
    let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
    let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
    let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)
    let Fb := EyringKramer.Multiwell.Comparison.exteriorLift Bump G cb
    let Φb := EyringKramer.Multiwell.Comparison.gluedTrial N Bump G cb χ qz
    let bg := fun x => gradient Fb x + ∑ᶠ z : HeightSaddle L, (N.box z).domain.indicator
      (fun y => (-χ z y) • gradient Fb y +
        (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
          gradient (χ z) y) x
    let tg := fun x => (∑ e : ↥G.E,
      (χ e.val x * edgeDifference G D e (fun v => b v)) •
        EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) + bg x
    MemWeightedH1 U.U ε Φb tg ∧
      gibbsEnergy U.U ε tg gf = (∑ e : ↥G.E, edgeDifference G D e (fun v => b v) *
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => χ e.val x •
            EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) gf) +
        gibbsEnergy U.U ε bg gf := by
  classical
  intro qz gz cb Fb Φb bg tg
  have hH1 : MemWeightedH1 U.U ε Φb (trialGradient N Bump G χ qz gz cb) :=
    ((trial_data_at_noise G N Bump χ hχ ε w gw κ hw).2 cb).1
  have ha := clusterDifference_extendGrounded G D (fun v => b v)
  have hzero (z : HeightSaddle L) (x : Point d) (hx : x ∉ (N.box z).domain) :
      χ z x = 0 ∧ gradient (χ z) x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport
      (fun hs => hx ((hχ z).2.2.1 hs))
  have hlead : trialLeading N G χ gz cb = fun x => ∑ e : ↥G.E,
      (χ e.val x * edgeDifference G D e (fun v => b v)) •
        EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x) := by
    funext x
    unfold trialLeading
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ha e]
    by_cases hx : x ∈ (N.box e.val).domain
    · exact indicator_of_mem hx _
    · simp only [indicator_of_notMem hx, (hzero e.val x hx).1, zero_mul, zero_smul]
  have hrem : trialRemainder N Bump G χ qz cb = bg := by
    have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
      (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
    let : Fintype (HeightSaddle L) := hfinite.fintype
    funext x
    have hpatch (z : HeightSaddle L) :
        (N.box z).domain.indicator (fun y => (-χ z y) • gradient Fb y +
          (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
            gradient (χ z) y) x =
        (-χ z x) • gradient Fb x +
          (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z x - Fb x) •
            gradient (χ z) x := by
      by_cases hx : x ∈ (N.box z).domain
      · exact indicator_of_mem hx _
      · simp only [indicator_of_notMem hx, (hzero z x hx).1, (hzero z x hx).2,
          neg_zero, zero_smul, smul_zero, add_zero]
    dsimp only [trialRemainder, bg]
    simp only [hpatch, finsum_eq_sum_of_fintype]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_smul,
      sub_smul, one_smul, neg_smul]
    abel
  have hgrad : trialGradient N Bump G χ qz gz cb = tg := by
    funext x
    exact congrFun (congrArg₂ (· + ·) hlead hrem) x
  rw [hgrad] at hH1
  refine ⟨hH1, ?_⟩
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hcut (e : ↥G.E) : MemLp (fun x => χ e.val x •
      EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) 2 μ := by
    let o : ℝ := (G.orientation e.val).val
    let l : Point d → Point d := gradient (LocalSaddle.lifting (N.box e.val))
    have hχc : Continuous (χ e.val) := (hχ e.val).1.continuous
    have hχs : HasCompactSupport (χ e.val) := (hχ e.val).2.2.2.1
    have hlc : Continuous l :=
      (LocalSaddle.lifting_contDiff_one (N.box e.val)).continuous_gradient one_ne_zero
    have hoc : Continuous (fun x => o • l x) := hlc.const_smul o
    have hLift : MemLp (fun x => χ e.val x • (o • l x)) 2 μ :=
      (hχc.smul hoc).memLp_of_hasCompactSupport hχs.smul_right
    have hgw : MemLp (gw e) 2 μ :=
      EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume (U := U) ε
        (hw e).1.2.2.1
    have hVar : MemLp (fun x => χ e.val x • (o • gw e x)) 2 μ :=
      (hχc.memLp_top_of_hasCompactSupport hχs μ).smul (hgw.const_smul o)
    have hEq : (fun x => χ e.val x •
        EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) =
        (fun x => χ e.val x • (o • l x)) + (fun x => χ e.val x • (o • gw e x)) := by
      funext x
      simp only [gz, o, l, EyringKramer.Multiwell.Comparison.orientGradient,
        Pi.add_apply, smul_add]
    rw [hEq]
    exact hLift.add hVar
  exact (EyringKramer.Multiwell.Comparison.pair_trial_gradient N G χ hχ ε
    (fun e => edgeDifference G D e (fun v => b v))
    (fun e x => EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x))
    hf.1.2.2 hcut hH1.1 hH1).2

private theorem cutoff_edge_difference_le {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (a : FreeVector G D) (e : ↥G.E) :
    |edgeDifference G D e (fun v => a v)| ≤ 2 * ‖a‖ := by
  classical
  have hcoord (a : FreeVector G D) (v : ↥G.V) :
      |∑ j : FreeVertex G D, if j.val.val = v.val then a j else 0| ≤ ‖a‖ := by
    rw [extendGrounded_coordinate]
    by_cases hv : v.val ∉ D
    · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_left hv]
      exact PiLp.norm_apply_le a ⟨v, hv⟩
    · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_right hv, abs_zero]
      exact norm_nonneg _
  obtain ⟨ht, hh⟩ := G.endpoints_mem e.val e.property
  unfold edgeDifference
  rw [sub_eq_add_neg, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hcoord a ⟨_, hh⟩)
    ((abs_neg _).le.trans (hcoord a ⟨_, ht⟩)))

/-- Share the oriented cutoff field, its collar bound, and its exact diagonal loss. -/
private theorem cutoff_diagonal_loss {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (B : SaddleBox z) (G : ClusterGraph L)
    {χ : Point d → ℝ} (hχ : LocalSaddle.IsBoxCutoff B χ) (ε : Noise)
    (gw : Point d → Point d) (hgw : MemLp gw 2 volume) :
    let gz := fun x => gradient (LocalSaddle.lifting B) x + gw x
    let u := fun x => EyringKramer.Multiwell.Comparison.orientGradient G z (gz x)
    let v := fun x => χ x • u x
    MemLp v 2 (gibbs U.U ε) ∧
      |gibbsEnergyOn U.U ε B.domain v u - gibbsEnergyOn U.U ε B.domain u u| ≤
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) u u ∧
      gibbsEnergyOn U.U ε B.domain u u - gibbsEnergyOn U.U ε B.domain v u =
        (ε : ℝ) * ∫ x in B.domain, (1 - χ x) * ‖u x‖ ^ 2 ∂gibbs U.U ε := by
  intro gz u v
  let S := {x | U.U x ≤ L.H + 2 * B.r}
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hS : IsCompact S := Geometry.isCompact_sublevel U _
  have hlift := (LocalSaddle.lifting_contDiff_one B).continuous_gradient one_ne_zero
  have hB := (LocalSaddle.affine_trace_class B).choose.measurableSet
  have hgz : MemLp gz 2 (μ.restrict B.domain) :=
    (hlift.continuousOn.memLp_restrict_of_subset_isCompact hS hB
      (LocalSaddle.box_subset_potential_sublevel B) 2).add
      ((EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume (U := U) ε hgw).restrict _)
  have hu : MemLp u 2 (μ.restrict B.domain) := hgz.const_smul (G.orientation z).val
  obtain ⟨hv, hLoss⟩ := EyringKramer.Multiwell.Comparison.cutoff_pairing_loss B hχ ε hu
  refine ⟨hv, hLoss, ?_⟩
  have hvD := hv.restrict B.domain
  simp only [gibbsEnergyOn, ← mul_sub]
  rw [← integral_sub (hu.integrable_inner (𝕜 := ℝ) hu) (hvD.integrable_inner (𝕜 := ℝ) hu)]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, sub_mul, one_mul]
  rfl

open Classical in
set_option linter.unusedVariables false in
/-- The diagonal collar loss and the gluing pairing have homogeneous exponential bounds. -/
theorem collar_glue_errors {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    ∃ σ0 C : ℝ, 0 < σ0 ∧ 0 < C ∧
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf → ∀ b : FreeVector G D,
          let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
          let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)
          let Fb := EyringKramer.Multiwell.Comparison.exteriorLift Bump G cb
          let Φb := EyringKramer.Multiwell.Comparison.gluedTrial N Bump G cb χ qz
          let bg := fun x => gradient Fb x + ∑ᶠ z : HeightSaddle L, (N.box z).domain.indicator
            (fun y => (-χ z y) • gradient Fb y +
              (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
                gradient (χ z) y) x
          let tg := fun x => (∑ e : ↥G.E, (χ e.val x * edgeDifference G D e (fun v => b v)) •
            EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) + bg x
          let K := LocalSaddle.energyScale d L.H ε
          let T1 := -(∑ e : ↥G.E, edgeDifference G D e (fun v => b v) *
            edgeDifference G D e (fun v => cf v) * ((ε : ℝ) * ∫ x in (N.box e.val).domain,
              (1 - χ e.val x) *
                ‖EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)‖ ^ 2
                  ∂gibbs U.U ε))
          let T3 := gibbsEnergy U.U ε bg gf
          |T1| ≤ C * (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-σmin / ε) * K * ‖b‖ * ‖cf‖ ∧
            |T3| ≤ C * (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-σ0 / (2 * ε)) * Real.sqrt K *
              ‖b‖ * Real.sqrt (gibbsEnergy U.U ε gf gf) := by
  classical
  intro σ σmin
  -- Fix one minimizing family before choosing the uniform constants.
  choose w₀ g₀ hv₀ hm₀ hq₀ using fun (ε : Noise) (e : ↥G.E) =>
    cutoff_minimizer_profile (N.box e.val) ε
  obtain ⟨σ0, Cgl, hσ0, hgl, _⟩ :=
    (signed_trial_estimates G N Bump χ hχ w₀ g₀ hv₀ hm₀).2.2
  obtain ⟨Ccol, hcol⟩ := collar_estimate_sharp N
  let C1 : ℝ := 4 * (Fintype.card ↥G.E : ℝ) * max Ccol 0
  let C3 := Real.sqrt (max Cgl 0)
  let C := C1 + C3 + 1
  have hC1 : 0 ≤ C1 := mul_nonneg (by positivity) (le_max_right _ _)
  have hC3 : 0 ≤ C3 := Real.sqrt_nonneg _
  have hC1C : C1 ≤ C := by dsimp only [C]; linarith only [hC3]
  have hC3C : C3 ≤ C := by dsimp only [C]; linarith only [hC1]
  have hC : 0 < C := by dsimp only [C]; linarith only [hC1, hC3]
  refine ⟨σ0, C, hσ0, hC, ?_⟩
  intro ε w gw κ hw f gf hf b qz gz cf cb Fb Φb bg tg K T1 T3
  have hε := ε.property.1
  have hscale := cutoff_energy_scale (L := L) ε
  have hminRate := cutoff_min_collar_rate_le N
  have hmin (e : ↥G.E) :=
    saddleConductance_attains_minimum (N.box e.val) ε (hw e).2.1 (hw e).2.2
  let u (e : ↥G.E) (x : Point d) :=
    EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)
  let J (e : ↥G.E) := (ε : ℝ) * ∫ x in (N.box e.val).domain,
    (1 - χ e.val x) * ‖u e x‖ ^ 2 ∂gibbs U.U ε
  have hJ0 (e : ↥G.E) : 0 ≤ J e :=
    mul_nonneg hε.le (integral_nonneg fun x =>
      mul_nonneg (sub_nonneg.mpr ((hχ e.val).2.1 x).2) (sq_nonneg _))
  have hnorm (e : ↥G.E) (x : Point d) : ‖u e x‖ = ‖gz e x‖ := by
    rcases (G.orientation e.val).property with hs | hs
    · simp only [u, EyringKramer.Multiwell.Comparison.orientGradient, hs, one_smul]
    · simp only [u, EyringKramer.Multiwell.Comparison.orientGradient, hs, neg_one_smul, norm_neg]
  have hcut (e : ↥G.E) :
      MemLp (fun x => χ e.val x • u e x) 2 (gibbs U.U ε) ∧
        J e ≤ max Ccol 0 * Real.exp (-(L.H + σmin) / ε) := by
    let B := N.box e.val
    obtain ⟨hv, hLoss, hdiag⟩ :=
      cutoff_diagonal_loss B G (hχ e.val) ε (gw e) (hw e).1.2.2.1
    have hinner : gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) (gz e) (gz e) ≤
        Ccol * Real.exp (-(L.H + collarRate B) / ε) :=
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
        (hcol e.val ε (w e) (gw e) (hw e).1 (hmin e))
    rw [abs_sub_comm, hdiag, abs_of_nonneg (hJ0 e)] at hLoss
    have horient : gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) (u e) (u e) =
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) (gz e) (gz e) := by
      simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq, hnorm]
    refine ⟨hv, hLoss.trans (horient.le.trans (hinner.trans ?_))⟩
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add_right (hminRate e.val) L.H)) hε.le)) (le_max_right _ _))
  have hδ := cutoff_edge_difference_le G D
  constructor
  · change |-(∑ e, edgeDifference G D e (fun v => b v) *
      edgeDifference G D e (fun v => cf v) * J e)| ≤ _
    rw [abs_neg]
    calc
      _ ≤ ∑ e, |edgeDifference G D e (fun v => b v) *
          edgeDifference G D e (fun v => cf v) * J e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : ↥G.E, (2 * ‖b‖) * (2 * ‖cf‖) *
          (max Ccol 0 * Real.exp (-(L.H + σmin) / ε)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hJ0 e)]
        gcongr
        · exact hJ0 e
        · exact hδ b e
        · exact hδ cf e
        · exact (hcut e).2
      _ = C1 * Real.exp (-(L.H + σmin) / ε) * ‖b‖ * ‖cf‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C1]
        ring
      _ ≤ C * Real.exp (-(L.H + σmin) / ε) * ‖b‖ * ‖cf‖ := by gcongr
      _ = _ := by rw [hscale]; ring
  · let q₀ (e : ↥G.E) (x : Point d) := LocalSaddle.lifting (N.box e.val) x + w₀ ε e x
    have hq (e : ↥G.E) : qz e =ᵐ[volume] q₀ e := hq₀ ε e (w e) (gw e) (κ e) (hw e)
    have hrem : bg =ᵐ[gibbs U.U ε] trialRemainder N Bump G χ q₀ cb := by
      apply gibbs_absolutelyContinuous U.U ε
      have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
        (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
      let : Fintype (HeightSaddle L) := hfinite.fintype
      filter_upwards [ae_all_iff.2 hq] with x hx
      have hpatch (z : HeightSaddle L) :
          (N.box z).domain.indicator (fun y => (-χ z y) • gradient Fb y +
            (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
              gradient (χ z) y) x =
          (-χ z x) • gradient Fb x +
            (EyringKramer.Multiwell.Comparison.boxInterpolation G cb q₀ z x - Fb x) •
              gradient (χ z) x := by
        by_cases hbox : x ∈ (N.box z).domain
        · rw [indicator_of_mem hbox]
          by_cases hz : z ∈ G.E
          · simp only [EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_left hz,
              EyringKramer.Multiwell.Comparison.localInterpolation, hx ⟨z, hz⟩]
          · simp only [EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_right hz]
        · obtain ⟨hzero, hgrad⟩ := TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport
            (fun hs => hbox ((hχ z).2.2.1 hs))
          simp only [indicator_of_notMem hbox, hzero, hgrad, neg_zero, zero_smul, smul_zero,
            add_zero]
      change bg x = _
      simp only [bg, trialRemainder, hpatch, finsum_eq_sum_of_fintype]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_smul,
        sub_smul, one_smul, neg_smul]
      abel
    have ht : MemLp tg 2 (gibbs U.U ε) :=
      (pairing_split G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap ε w gw κ hw f gf hf b).1.2.2
    have hleading : MemLp (fun x => ∑ e : ↥G.E,
        (χ e.val x * edgeDifference G D e (fun v => b v)) • u e x) 2 (gibbs U.U ε) :=
      memLp_finsetSum _ fun e _ => by
        simpa only [Pi.smul_def, smul_smul, mul_comm (edgeDifference G D e _)] using
          ((hcut e).1.const_smul (edgeDifference G D e (fun v => b v)))
    have hbg : MemLp bg 2 (gibbs U.U ε) :=
      (ht.sub hleading).ae_eq (ae_of_all _ fun x => by
        simp only [tg, u, Pi.sub_apply, add_sub_cancel_left])
    have hcb : ‖(WithLp.toLp 2 cb : EuclideanSpace ℝ ↥G.V)‖ = ‖b‖ :=
      extendGrounded_norm G D b
    have henergy : gibbsEnergy U.U ε bg bg ≤ max Cgl 0 * ‖b‖ ^ 2 *
        Real.exp (-(L.H + σ0) / ε) := by
      have heq : gibbsEnergy U.U ε bg bg =
          gibbsEnergy U.U ε (trialRemainder N Bump G χ q₀ cb)
            (trialRemainder N Bump G χ q₀ cb) :=
        congrArg ((ε : ℝ) * ·) (integral_congr_ae (hrem.mono fun _ hx =>
          congrArg₂ (inner ℝ) hx hx))
      have hbound := hgl ε cb
      rw [hcb] at hbound
      exact heq.le.trans (hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Real.exp_pos _).le))
    have hscaleSqrt : Real.sqrt (Real.exp (-(L.H + σ0) / ε)) =
        (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-σ0 / (2 * ε)) * Real.sqrt K :=
      cutoff_energy_scale_sqrt (L := L) ε σ0
    change |gibbsEnergy U.U ε bg gf| ≤ _
    calc
      _ ≤ Real.sqrt (gibbsEnergy U.U ε bg bg) * Real.sqrt (gibbsEnergy U.U ε gf gf) :=
        EyringKramer.Multiwell.Comparison.abs_remainder_pairing_le ε hbg hf.1.2.2
      _ ≤ Real.sqrt (max Cgl 0 * ‖b‖ ^ 2 * Real.exp (-(L.H + σ0) / ε)) *
          Real.sqrt (gibbsEnergy U.U ε gf gf) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _)
      _ = C3 * (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-σ0 / (2 * ε)) * Real.sqrt K *
          ‖b‖ * Real.sqrt (gibbsEnergy U.U ε gf gf) := by
        rw [Real.sqrt_mul (mul_nonneg (le_max_right _ _) (sq_nonneg _)),
          Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq (norm_nonneg _), hscaleSqrt]
        dsimp only [C3]
        ring
      _ ≤ _ := by gcongr

open Classical in
set_option linter.unusedVariables false in
/-- The cutoff pairing error has the explicit box-chain and collar decay rates. -/
theorem cutoff_error {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    let θ := fun z : HeightSaddle L => (193 / 1024 : ℝ) * (N.box z).r
    let δb := if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf → ∀ b : FreeVector G D,
          let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
          let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)
          let Fb := EyringKramer.Multiwell.Comparison.exteriorLift Bump G cb
          let Φb := EyringKramer.Multiwell.Comparison.gluedTrial N Bump G cb χ qz
          let bg := fun x => gradient Fb x + ∑ᶠ z : HeightSaddle L, (N.box z).domain.indicator
            (fun y => (-χ z y) • gradient Fb y +
              (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
                gradient (χ z) y) x
          let tg := fun x => (∑ e : ↥G.E, (χ e.val x * edgeDifference G D e (fun v => b v)) •
            EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) + bg x
          let K := LocalSaddle.energyScale d L.H ε
          let T2 := -(∑ e : ↥G.E, edgeDifference G D e (fun v => b v) *
            ((ε : ℝ) * ∫ x in (N.box e.val).domain,
              (f x - EyringKramer.Multiwell.Comparison.localInterpolation G
                (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => cf v))
                  e.val (qz e) x) *
                ⟪EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x),
                  gradient (χ e.val) x⟫ ∂gibbs U.U ε))
          |T2| ≤ C * ‖b‖ *
            ((ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-δb / (2 * ε)) * Real.sqrt K *
              Real.sqrt (gibbsEnergy U.U ε gf gf) +
            (ε : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (-σmin / ε) * K * ‖cf‖) := by
  classical
  intro σ σmin θ δb
  choose w₀ g₀ hv₀ hm₀ hq₀ using fun (ε : Noise) (e : ↥G.E) =>
    cutoff_minimizer_profile (N.box e.val) ε
  obtain ⟨Cp, hp⟩ := box_chain_profile_side G N χ hχ w₀ g₀ hv₀ hm₀
  obtain ⟨Ca, ha⟩ :=
    box_chain_anchor_estimate_of_cluster_minimum G N χ hχ ref ηa hηa Q η hη
  obtain ⟨Cc, hc⟩ := collar_estimate_sharp N
  have hχc (e : ↥G.E) : Continuous (gradient (χ e.val)) :=
    ((hχ e.val).1.of_le (by simp) : ContDiff ℝ 1 (χ e.val)).continuous_gradient one_ne_zero
  choose M hM using fun e : ↥G.E =>
    (hχ e.val).2.2.2.1.gradient.exists_bound_of_continuous (hχc e)
  let A₀ := max Ca 0
  let P₀ := max Cp 0
  let C₀ := max Cc 0
  let J := 1 + ∑ e : ↥G.E, M e ^ 2 * C₀ * (2 * A₀ + 8 * P₀)
  have hA₀ : 0 ≤ A₀ := le_max_right _ _
  have hP₀ : 0 ≤ P₀ := le_max_right _ _
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hcoef0 (e : ↥G.E) : 0 ≤ M e ^ 2 * C₀ * (2 * A₀ + 8 * P₀) := by positivity
  have hJ : 0 < J := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun e _ => hcoef0 e)
  have hcoef (e : ↥G.E) : M e ^ 2 * C₀ * (2 * A₀ + 8 * P₀) ≤ J :=
    (Finset.single_le_sum (fun e _ => hcoef0 e) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left zero_le_one)
  let C := 2 * (Fintype.card ↥G.E : ℝ) * Real.sqrt J + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε w gw κ hw f gf hf b qz gz cf cb Fb Φb bg tg K T2
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hε := ε.property.1
  have henergy := gibbsEnergy_self_nonneg U ε gf
  let a := Real.exp (-(L.H + δb) / (2 * ε)) * Real.sqrt (gibbsEnergy U.U ε gf gf)
  let t := Real.sqrt (ε : ℝ) * Real.exp (-(L.H + σmin) / ε) * ‖cf‖
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ha2 : a ^ 2 = Real.exp (-(L.H + δb) / ε) * gibbsEnergy U.U ε gf gf := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt henergy, pow_two, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have ht2 : t ^ 2 = (ε : ℝ) * Real.exp (-(L.H + σmin) / ε) ^ 2 * ‖cf‖ ^ 2 := by
    dsimp only [t]
    rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Finite (HeightSaddle L) := hfinite
  have hσ (e : ↥G.E) : σmin ≤ collarRate (N.box e.val) :=
    cutoff_min_collar_rate_le N e.val
  have hδ (e : ↥G.E) : δb ≤ collarRate (N.box e.val) - boxClimb (N.box e.val) - η := by
    have hs : Nonempty (HeightSaddle L) := ⟨e.val⟩
    change (if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1) ≤ _
    rw [ite_eq_left hs]
    convert csInf_le (Set.finite_range (fun z => σ z - θ z - η)).bddBelow
      (Set.mem_range_self e.val) using 1
    dsimp only [σ, θ, collarRate, boxClimb]
    ring
  have hmin (e : ↥G.E) :=
    saddleConductance_attains_minimum (N.box e.val) ε (hw e).2.1 (hw e).2.2
  let c := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => cf v)
  have hcmean (v : ↥G.V) : c v =
      EyringKramer.Multiwell.Comparison.referenceMean (Q v).cube.set f := by
    by_cases hv : v.val ∉ D
    · simp only [c, EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_left hv, cf]
    · rw [show c v = 0 from dite_eq_right hv]
      symm
      apply EyringKramer.Multiwell.Comparison.reference_mean_eq_of_ae_const (Q v) f 0
      filter_upwards [hf.2] with x hx hxQ
      apply hx
      exact (mem_targetSet A D x).mpr ⟨(ref v).val,
        ⟨v.val, not_not.mp hv, (ref v).property⟩, (Q v).inside_ball (subset_closure hxQ)⟩
  have hdiff := clusterDifference_extendGrounded G D (fun v => cf v)
  let p (e : ↥G.E) := EyringKramer.Multiwell.Comparison.localInterpolation G c e.val (qz e)
  let u (e : ↥G.E) (x : Point d) :=
    EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)
  let R (e : ↥G.E) := (ε : ℝ) * ∫ x in (N.box e.val).domain,
    (f x - p e x) * ⟪u e x, gradient (χ e.val) x⟫ ∂μ
  have hR (e : ↥G.E) : |R e| ≤ Real.sqrt J * (a + t) := by
    let B := N.box e.val
    let S := tsupport (gradient (χ e.val))
    have hS := box_chain_support G N χ hχ e
    let : IsFiniteMeasure (μ.restrict S) :=
      isFiniteMeasure_restrict.mpr hS.1.measure_lt_top.ne
    have hlift := LocalSaddle.lifting_contDiff_one B
    have hwLp := EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume
      (U := U) ε (hw e).1.2.1
    have hgwLp := EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume
      (U := U) ε (hw e).1.2.2.1
    have hqS : MemLp (qz e) 2 (μ.restrict S) :=
      (hlift.continuous.continuousOn.memLp_restrict_of_subset_isCompact
        hS.1 hS.1.measurableSet Subset.rfl 2).add (hwLp.restrict S)
    let oq (x : Point d) := EyringKramer.Multiwell.Comparison.orientProfile G e.val (qz e x)
    have hoqS : MemLp oq 2 (μ.restrict S) := by
      by_cases ho : (G.orientation e.val).val = 1
      · simpa only [oq, EyringKramer.Multiwell.Comparison.orientProfile, ho, ite_true] using hqS
      · simpa only [oq, EyringKramer.Multiwell.Comparison.orientProfile, ho, ite_false,
          Pi.sub_def] using (memLp_const (1 : ℝ)).sub hqS
    have hpS : MemLp (p e) 2 (μ.restrict S) := by
      change MemLp ((fun _ : Point d => EyringKramer.Multiwell.Comparison.clusterValue
        G c (G.tail e.val)) + (fun x =>
          EyringKramer.Multiwell.Comparison.clusterDifference G c e.val * oq x)) 2 (μ.restrict S)
      exact (memLp_const _).add (hoqS.const_mul _)
    have hfS : MemLp (fun x => f x - p e x) 2 (μ.restrict S) :=
      (hf.1.2.1.restrict S).sub hpS
    let step (x : Point d) : ℝ := if 0 < orientedCoordinate G e.val x then 1 else 0
    have hstep : MemLp step 2 (μ.restrict S) := by
      have hm : MeasurableSet {x | 0 < orientedCoordinate G e.val x} :=
        (isOpen_lt continuous_const (by unfold orientedCoordinate; fun_prop)).measurableSet
      exact (memLp_const (1 : ℝ)).indicator hm.nullMeasurableSet
    have hprofS : MemLp (fun x => oq x - step x) 2 (μ.restrict S) := hoqS.sub hstep
    have hqeq : qz e =ᵐ[volume]
        (fun x => LocalSaddle.lifting B x + w₀ ε e x) :=
      hq₀ ε e (w e) (gw e) (κ e) (hw e)
    have hprof : (∫ x in S, (oq x - step x) ^ 2 ∂μ) ≤
        P₀ * Real.exp (-(L.H + collarRate B) / ε) := by
      have heq : (∫ x in S, (oq x - step x) ^ 2 ∂μ) =
          ∫ x in S, (EyringKramer.Multiwell.Comparison.orientProfile G e.val
            (LocalSaddle.lifting B x + w₀ ε e x) - step x) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (gibbs_absolutelyContinuous U.U ε hqeq)] with x hx
        rw [show oq x = EyringKramer.Multiwell.Comparison.orientProfile G e.val
          (LocalSaddle.lifting B x + w₀ ε e x) from
            congrArg (EyringKramer.Multiwell.Comparison.orientProfile G e.val) hx]
      exact heq.le.trans ((hp ε e).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    let side := sideAnchor G ref Q e f
    have hside (x : Point d) : p e x - side x =
        edgeDifference G D e (fun v => cf v) * (oq x - step x) := by
      obtain ⟨ht, hh⟩ := G.endpoints_mem e.val e.property
      have hhead := hcmean ⟨G.head e.val, hh⟩
      have htail := hcmean ⟨G.tail e.val, ht⟩
      have hclHead : EyringKramer.Multiwell.Comparison.clusterValue G c (G.head e.val) =
          c ⟨G.head e.val, hh⟩ := dite_eq_left hh
      have hclTail : EyringKramer.Multiwell.Comparison.clusterValue G c (G.tail e.val) =
          c ⟨G.tail e.val, ht⟩ := dite_eq_left ht
      dsimp only [p, EyringKramer.Multiwell.Comparison.localInterpolation]
      rw [hdiff]
      dsimp only [side, sideAnchor, step]
      split_ifs with hs
      · rw [hclTail, ← hhead]
        have hd := hdiff e
        rw [EyringKramer.Multiwell.Comparison.clusterDifference, hclHead, hclTail] at hd
        dsimp only [oq]
        rw [← hd]
        ring
      · rw [hclTail, ← htail]
        dsimp only [oq]
        ring
    have hsideS : MemLp (fun x => f x - side x) 2 (μ.restrict S) := by
      have heq : (fun x => f x - side x) =
          (fun x => f x - p e x) + (fun x =>
            edgeDifference G D e (fun v => cf v) * (oq x - step x)) := by
        funext x
        simp only [Pi.add_apply, ← hside]
        ring
      rw [heq]
      exact hfS.add (hprofS.const_mul _)
    have hsplit : (∫ x in S, (f x - p e x) ^ 2 ∂μ) ≤
        2 * (∫ x in S, (f x - side x) ^ 2 ∂μ) +
          2 * edgeDifference G D e (fun v => cf v) ^ 2 *
            (∫ x in S, (oq x - step x) ^ 2 ∂μ) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (hsideS.integrable_sq.const_mul _) (hprofS.integrable_sq.const_mul _)]
      apply integral_mono hfS.integrable_sq
        ((hsideS.integrable_sq.const_mul _).add (hprofS.integrable_sq.const_mul _))
      intro x
      change (f x - p e x) ^ 2 ≤ 2 * (f x - side x) ^ 2 +
        2 * edgeDifference G D e (fun v => cf v) ^ 2 * (oq x - step x) ^ 2
      have heq : f x - p e x = (f x - side x) -
          edgeDifference G D e (fun v => cf v) * (oq x - step x) := by
        linarith only [hside x]
      rw [heq]
      nlinarith only [sq_nonneg ((f x - side x) +
        edgeDifference G D e (fun v => cf v) * (oq x - step x))]
    have hdiffSq : edgeDifference G D e (fun v => cf v) ^ 2 ≤ 4 * ‖cf‖ ^ 2 := by
      have hd := cutoff_edge_difference_le G D cf e
      have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * ‖cf‖)).mpr hd
      simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hs
    have hI : (∫ x in S, |f x - p e x| ^ 2 ∂μ) ≤
        2 * A₀ * (ε : ℝ)⁻¹ * Real.exp ((boxClimb B + η) / ε) *
          gibbsEnergy U.U ε gf gf +
        8 * P₀ * Real.exp (-(L.H + collarRate B) / ε) * ‖cf‖ ^ 2 := by
      simp only [sq_abs]
      have hanchor := (ha e ε f gf hf.1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Ca 0) (inv_nonneg.mpr hε.le))
          (Real.exp_pos _).le) henergy)
      calc
        _ ≤ _ := hsplit
        _ ≤ 2 * (A₀ * (ε : ℝ)⁻¹ * Real.exp ((boxClimb B + η) / ε) *
            gibbsEnergy U.U ε gf gf) +
            2 * (4 * ‖cf‖ ^ 2) * (P₀ * Real.exp (-(L.H + collarRate B) / ε)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hanchor (by norm_num))
            (mul_le_mul (mul_le_mul_of_nonneg_left hdiffSq (by norm_num)) hprof
              (integral_nonneg fun _ => sq_nonneg _) (by positivity))
        _ = _ := by ring
    have hK : IsCompact {x | U.U x ≤ L.H + 2 * B.r} :=
      Geometry.isCompact_sublevel U _
    have hgz : MemLp (gz e) 2 (μ.restrict B.domain) :=
      ((hlift.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact
        hK (LocalSaddle.affine_trace_class B).1.measurableSet
        (LocalSaddle.box_subset_potential_sublevel B) 2).add (hgwLp.restrict _)
    have hu : MemLp (u e) 2 (μ.restrict B.domain) :=
      hgz.const_smul (G.orientation e.val).val
    have hnorm (x : Point d) : ‖u e x‖ = ‖gz e x‖ := by
      rcases (G.orientation e.val).property with hs | hs
      · simp only [u, EyringKramer.Multiwell.Comparison.orientGradient, hs, one_smul]
      · simp only [u, EyringKramer.Multiwell.Comparison.orientGradient, hs,
          neg_one_smul, norm_neg]
    have hE : gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) (u e) (u e) ≤
        C₀ * Real.exp (-(L.H + collarRate B) / ε) := by
      simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq, hnorm]
      have hb := (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
        (hc e.val ε (w e) (gw e) (hw e).1 (hmin e))
      have hb' : gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) (gz e) (gz e) ≤
          C₀ * Real.exp (-(L.H + collarRate B) / ε) :=
        hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      simpa only [gibbsEnergyOn, real_inner_self_eq_norm_sq] using hb'
    have hExpA : Real.exp ((boxClimb B + η) / ε) *
        Real.exp (-(L.H + collarRate B) / ε) ≤ Real.exp (-(L.H + δb) / ε) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hδ e]) hε.le
    have hExpT : Real.exp (-(L.H + collarRate B) / ε) ^ 2 ≤
        Real.exp (-(L.H + σmin) / ε) ^ 2 := by
      gcongr
      exact hσ e
    have hweighted : (ε : ℝ) *
        (∫ x in S, |f x - p e x| ^ 2 ∂μ) * Real.exp (-(L.H + collarRate B) / ε) ≤
          2 * A₀ * a ^ 2 + 8 * P₀ * t ^ 2 := by
      calc
        _ ≤ (ε : ℝ) * (2 * A₀ * (ε : ℝ)⁻¹ *
            Real.exp ((boxClimb B + η) / ε) * gibbsEnergy U.U ε gf gf +
            8 * P₀ * Real.exp (-(L.H + collarRate B) / ε) * ‖cf‖ ^ 2) *
              Real.exp (-(L.H + collarRate B) / ε) := by gcongr
        _ = 2 * A₀ * (Real.exp ((boxClimb B + η) / ε) *
            Real.exp (-(L.H + collarRate B) / ε)) * gibbsEnergy U.U ε gf gf +
            8 * P₀ * ((ε : ℝ) * Real.exp (-(L.H + collarRate B) / ε) ^ 2 * ‖cf‖ ^ 2) := by
          field_simp
        _ ≤ 2 * A₀ * Real.exp (-(L.H + δb) / ε) * gibbsEnergy U.U ε gf gf +
            8 * P₀ * ((ε : ℝ) * Real.exp (-(L.H + σmin) / ε) ^ 2 * ‖cf‖ ^ 2) := by
          gcongr
        _ = _ := by rw [ha2, ht2]; ring
    have hcs := EyringKramer.Multiwell.Comparison.cross_error_cauchy_schwarz B (hχ e.val)
      ε (fun x => f x - p e x) (u e) hfS hu (M e) (hM e)
    have hR2 : R e ^ 2 ≤ M e ^ 2 * C₀ * (2 * A₀ * a ^ 2 + 8 * P₀ * t ^ 2) := by
      calc
        _ ≤ (ε : ℝ) * M e ^ 2 * (∫ x in S, |f x - p e x| ^ 2 ∂μ) *
            (C₀ * Real.exp (-(L.H + collarRate B) / ε)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hE (by positivity))
        _ = M e ^ 2 * C₀ * ((ε : ℝ) *
            (∫ x in S, |f x - p e x| ^ 2 ∂μ) *
              Real.exp (-(L.H + collarRate B) / ε)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (mul_nonneg (sq_nonneg _) hC₀)
    have hsquares : 2 * A₀ * a ^ 2 + 8 * P₀ * t ^ 2 ≤
        (2 * A₀ + 8 * P₀) * (a + t) ^ 2 := by
      have hasq : a ^ 2 ≤ (a + t) ^ 2 := pow_le_pow_left₀ ha0 (le_add_of_nonneg_right ht0) 2
      have htsq : t ^ 2 ≤ (a + t) ^ 2 := pow_le_pow_left₀ ht0 (le_add_of_nonneg_left ha0) 2
      calc
        _ ≤ 2 * A₀ * (a + t) ^ 2 + 8 * P₀ * (a + t) ^ 2 := by gcongr
        _ = _ := by ring
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ha0 ht0))).mp
    rw [sq_abs, mul_pow (Real.sqrt J) (a + t), Real.sq_sqrt hJ.le]
    exact hR2.trans ((mul_le_mul_of_nonneg_left hsquares
      (mul_nonneg (sq_nonneg _) hC₀)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcoef e) (sq_nonneg _)))
  have hsum : |T2| ≤ (2 * (Fintype.card ↥G.E : ℝ) * Real.sqrt J) * ‖b‖ * (a + t) := by
    change |-(∑ e : ↥G.E, edgeDifference G D e (fun v => b v) * R e)| ≤ _
    rw [abs_neg]
    calc
      _ ≤ ∑ e : ↥G.E, |edgeDifference G D e (fun v => b v) * R e| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : ↥G.E, (2 * ‖b‖) * (Real.sqrt J * (a + t)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul]
        exact mul_le_mul (cutoff_edge_difference_le G D b e) (hR e)
          (abs_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hscale := cutoff_energy_scale (L := L) ε
  have hscaleSqrt : Real.exp (-(L.H + δb) / (2 * ε)) =
      (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-δb / (2 * ε)) * Real.sqrt K := by
    convert cutoff_energy_scale_sqrt (L := L) ε δb using 1
    rw [← Real.exp_half]
    congr 1
    field_simp
  have hscaleT : Real.sqrt (ε : ℝ) * Real.exp (-(L.H + σmin) / ε) =
      (ε : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (-σmin / ε) * K := by
    rw [hscale, Real.sqrt_eq_rpow, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hε]
    congr 3
    ring
  have hfinal : a + t =
      (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-δb / (2 * ε)) * Real.sqrt K *
        Real.sqrt (gibbsEnergy U.U ε gf gf) +
      (ε : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (-σmin / ε) * K * ‖cf‖ := by
    dsimp only [a, t]
    rw [hscaleSqrt, hscaleT]
  rw [← hfinal]
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _))
    (add_nonneg ha0 ht0))

open Classical in
set_option linter.unusedVariables false in
/-- Assemble the three errors, absorbing noise powers into the strict rate margins. -/
theorem pairing_assembly {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    let θ := fun z : HeightSaddle L => (193 / 1024 : ℝ) * (N.box z).r
    let δb := if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c2 : ℝ, 0 < c2 → c2 < δb / 2 → c2 < σ0 / 2 →
      ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf → ∀ b : FreeVector G D,
          let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
          let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)
          let Fb := EyringKramer.Multiwell.Comparison.exteriorLift Bump G cb
          let Φb := EyringKramer.Multiwell.Comparison.gluedTrial N Bump G cb χ qz
          let bg := fun x => gradient Fb x + ∑ᶠ z : HeightSaddle L, (N.box z).domain.indicator
            (fun y => (-χ z y) • gradient Fb y +
              (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
                gradient (χ z) y) x
          let tg := fun x => (∑ e : ↥G.E, (χ e.val x * edgeDifference G D e (fun v => b v)) •
            EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) + bg x
          let K := LocalSaddle.energyScale d L.H ε
          |gibbsEnergy U.U ε tg gf -
              groundedEdgeForm G D κ (fun v => b v) (fun v => cf v)| ≤
            C * Real.exp (-c2 / ε) * Real.sqrt (K * ‖b‖ ^ 2) *
              Real.sqrt (K * ‖cf‖ ^ 2 + gibbsEnergy U.U ε gf gf) := by
  classical
  intro σ σmin θ δb
  obtain ⟨s0, Cg, hs0, hCg, hglue⟩ :=
    collar_glue_errors G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
  obtain ⟨Cc, hCc, hcut⟩ :=
    cutoff_error G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
  have hσ : 0 < σmin := by
    change 0 < collarRateMin N
    rw [collarRateMin_eq_minCollarRate]
    exact (collar_rates_spec N).2.1
  refine ⟨min s0 σmin, lt_min hs0 hσ, ?_⟩
  intro c2 hc2 hcb hcg
  have hcs : c2 < σmin :=
    (hcg.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))).trans
      (half_lt_self hσ)
  have hcs0 : c2 < s0 / 2 :=
    hcg.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have absorb (r : ℝ) (hr : c2 < r) :
      ∃ Z > 0, ∀ ε : Noise,
        (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-r / ε) ≤ Z * Real.exp (-c2 / ε) := by
    obtain ⟨Z, hZ, hb⟩ := Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity)
      (r - c2) (sub_pos.mpr hr)
    refine ⟨Z, hZ, fun ε => ?_⟩
    simpa only [neg_div] using (hb ε).2 r c2 rfl
  obtain ⟨Z1, hZ1, hz1⟩ := absorb σmin hcs
  obtain ⟨Z2, hZ2, hz2⟩ := absorb (δb / 2) hcb
  obtain ⟨Z3, hZ3, hz3⟩ := absorb (s0 / 2) hcs0
  let C := Cg * Z1 + Cc * (Z2 + Z1) + Cg * Z3
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ε w gw κ hw f gf hf b qz gz cf cb Fb Φb bg tg K
  let u (e : ↥G.E) (x : Point d) :=
    EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)
  let J (e : ↥G.E) := (ε : ℝ) * ∫ x in (N.box e.val).domain,
    (1 - χ e.val x) * ‖u e x‖ ^ 2 ∂gibbs U.U ε
  let R (e : ↥G.E) := (ε : ℝ) * ∫ x in (N.box e.val).domain,
    (f x - EyringKramer.Multiwell.Comparison.localInterpolation G
      (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => cf v))
        e.val (qz e) x) * ⟪u e x, gradient (χ e.val) x⟫ ∂gibbs U.U ε
  let T1 := -(∑ e : ↥G.E,
    edgeDifference G D e (fun v => b v) * edgeDifference G D e (fun v => cf v) * J e)
  let T2 := -(∑ e : ↥G.E, edgeDifference G D e (fun v => b v) * R e)
  let T3 := gibbsEnergy U.U ε bg gf
  have hsplit :=
    (pairing_split G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
      ε w gw κ hw f gf hf b).2
  have hdiag (e : ↥G.E) :
      gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u e x) (u e) =
        κ e - J e := by
    let B := N.box e.val
    have hloss := (cutoff_diagonal_loss B G (hχ e.val) ε (gw e) (hw e).1.2.2.1).2.2
    have heq : gibbsEnergyOn U.U ε B.domain (u e) (u e) = κ e := by
      have horient : gibbsEnergyOn U.U ε B.domain (u e) (u e) =
          gibbsEnergyOn U.U ε B.domain (gz e) (gz e) := by
        rcases (G.orientation e.val).property with hs | hs <;>
          simp only [u, EyringKramer.Multiwell.Comparison.orientGradient, hs, one_smul,
            neg_one_smul, gibbsEnergyOn, inner_neg_left, inner_neg_right, neg_neg]
      exact horient.trans (hw e).2.2
    rw [heq] at hloss
    linarith only [hloss]
  have hid : gibbsEnergy U.U ε tg gf -
      groundedEdgeForm G D κ (fun v => b v) (fun v => cf v) = T1 + T2 + T3 := by
    rw [hsplit, (network_bilinear_eq G D κ cb cb (fun v => b v) (fun v => cf v)).2.1]
    have hbox (e : ↥G.E) :
        gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u e x) gf =
          edgeDifference G D e (fun v => cf v) *
            gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u e x) (u e) -
              R e :=
      (box_test_identity G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
        ε w gw κ hw f gf hf e).2
    change (∑ e : ↥G.E, edgeDifference G D e (fun v => b v) *
      gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u e x) gf) +
      T3 - _ = _
    simp_rw [hbox, hdiag]
    have he (e : ↥G.E) :
        edgeDifference G D e (fun v => b v) *
            (edgeDifference G D e (fun v => cf v) * (κ e - J e) - R e) =
          κ e * edgeDifference G D e (fun v => b v) * edgeDifference G D e (fun v => cf v) -
            edgeDifference G D e (fun v => b v) * edgeDifference G D e (fun v => cf v) * J e -
            edgeDifference G D e (fun v => b v) * R e := by ring
    simp_rw [he]
    simp only [Finset.sum_sub_distrib]
    dsimp only [T1, T2]
    ring
  have hg := hglue ε w gw κ hw f gf hf b
  have hc := hcut ε w gw κ hw f gf hf b
  change |T1| ≤ _ ∧ |T3| ≤ _ at hg
  change |T2| ≤ _ at hc
  have hK : 0 ≤ K := (energy_scale_pos d L.H ε).le
  have hE := gibbsEnergy_self_nonneg U ε gf
  let t := Real.exp (-c2 / ε)
  let P := Real.sqrt (K * ‖b‖ ^ 2) *
    Real.sqrt (K * ‖cf‖ ^ 2 + gibbsEnergy U.U ε gf gf)
  have hp4 : (ε : ℝ) ^ (-(d : ℝ) / 4) ≤ (ε : ℝ) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ε.property.1 ε.property.2
      (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hp1 : (ε : ℝ) ^ ((1 - (d : ℝ)) / 2) ≤ (ε : ℝ) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ε.property.1 ε.property.2 (by linarith)
  have hz4 (r : ℝ) :
      (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-r / (2 * ε)) ≤
        (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-(r / 2) / ε) := by
    rw [show -r / (2 * (ε : ℝ)) = -(r / 2) / ε by ring]
    exact mul_le_mul_of_nonneg_right hp4 (Real.exp_pos _).le
  have hsqrt (a : FreeVector G D) : Real.sqrt (K * ‖a‖ ^ 2) = Real.sqrt K * ‖a‖ := by
    rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg a)]
  have hx : K * ‖b‖ * ‖cf‖ ≤ P := by
    have hh : Real.sqrt K * ‖cf‖ ≤
        Real.sqrt (K * ‖cf‖ ^ 2 + gibbsEnergy U.U ε gf gf) := by
      rw [← hsqrt cf]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hE)
    calc
      _ = Real.sqrt (K * ‖b‖ ^ 2) * (Real.sqrt K * ‖cf‖) := by
        rw [hsqrt b]
        calc
          _ = (Real.sqrt K * Real.sqrt K) * ‖b‖ * ‖cf‖ := by
            rw [Real.mul_self_sqrt hK]
          _ = _ := by ring
      _ ≤ P := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
  have hy : Real.sqrt K * ‖b‖ * Real.sqrt (gibbsEnergy U.U ε gf gf) ≤ P := by
    rw [← hsqrt b]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hK (sq_nonneg _))))
      (Real.sqrt_nonneg _)
  have hb1 : |T1| ≤ (Cg * Z1) * t * P := by
    calc
      _ ≤ Cg * (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-σmin / ε) * K * ‖b‖ * ‖cf‖ := hg.1
      _ = Cg * ((ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-σmin / ε)) *
          (K * ‖b‖ * ‖cf‖) := by ring
      _ ≤ Cg * (Z1 * t) * P := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hz1 ε) hCg.le) hx
          (by positivity) (by positivity)
      _ = _ := by ring
  have hb3 : |T3| ≤ (Cg * Z3) * t * P := by
    calc
      _ ≤ Cg * (ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-s0 / (2 * ε)) * Real.sqrt K *
          ‖b‖ * Real.sqrt (gibbsEnergy U.U ε gf gf) := hg.2
      _ = Cg * ((ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-s0 / (2 * ε))) *
          (Real.sqrt K * ‖b‖ * Real.sqrt (gibbsEnergy U.U ε gf gf)) := by ring
      _ ≤ Cg * (Z3 * t) * P := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left ((hz4 s0).trans (hz3 ε)) hCg.le) hy
          (by positivity) (by positivity)
      _ = _ := by ring
  have hb2 : |T2| ≤ (Cc * (Z2 + Z1)) * t * P := by
    calc
      _ ≤ Cc * ‖b‖ *
          ((ε : ℝ) ^ (-(d : ℝ) / 4) * Real.exp (-δb / (2 * ε)) * Real.sqrt K *
            Real.sqrt (gibbsEnergy U.U ε gf gf) +
          (ε : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (-σmin / ε) * K * ‖cf‖) := hc
      _ ≤ Cc * ‖b‖ * ((Z2 * t) * Real.sqrt K *
          Real.sqrt (gibbsEnergy U.U ε gf gf) + (Z1 * t) * K * ‖cf‖) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCc.le (norm_nonneg _))
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((hz4 δb).trans (hz2 ε)) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right hp1 (Real.exp_pos _).le).trans (hz1 ε)) hK)
            (norm_nonneg _)
      _ = (Cc * Z2) * t * (Real.sqrt K * ‖b‖ * Real.sqrt (gibbsEnergy U.U ε gf gf)) +
          (Cc * Z1) * t * (K * ‖b‖ * ‖cf‖) := by ring
      _ ≤ (Cc * Z2) * t * P + (Cc * Z1) * t * P :=
        add_le_add (mul_le_mul_of_nonneg_left hy (by dsimp only [t]; positivity))
          (mul_le_mul_of_nonneg_left hx (by dsimp only [t]; positivity))
      _ = _ := by ring
  rw [hid]
  calc
    _ ≤ |T1| + |T2| + |T3| := (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Cg * Z1) * t * P + (Cc * (Z2 + Z1)) * t * P + (Cg * Z3) * t * P :=
      add_le_add (add_le_add hb1 hb2) hb3
    _ = _ := by dsimp only [C, P, t]; ring

open Classical in
set_option linter.unusedVariables false in
/-- The trial gradient pairs with any admissible function up to the uniform network error. -/
theorem network_pairing {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    let θ := fun z : HeightSaddle L => (193 / 1024 : ℝ) * (N.box z).r
    let δb := if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c2 : ℝ, 0 < c2 → c2 < δb / 2 → c2 < σ0 / 2 →
      ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf → ∀ b : FreeVector G D,
          let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
          let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)
          let Fb := EyringKramer.Multiwell.Comparison.exteriorLift Bump G cb
          let Φb := EyringKramer.Multiwell.Comparison.gluedTrial N Bump G cb χ qz
          let bg := fun x => gradient Fb x + ∑ᶠ z : HeightSaddle L, (N.box z).domain.indicator
            (fun y => (-χ z y) • gradient Fb y +
              (EyringKramer.Multiwell.Comparison.boxInterpolation G cb qz z y - Fb y) •
                gradient (χ z) y) x
          let tg := fun x => (∑ e : ↥G.E, (χ e.val x * edgeDifference G D e (fun v => b v)) •
            EyringKramer.Multiwell.Comparison.orientGradient G e.val (gz e x)) + bg x
          let K := LocalSaddle.energyScale d L.H ε
          |gibbsEnergy U.U ε tg gf -
              groundedEdgeForm G D κ (fun v => b v) (fun v => cf v)| ≤
            C * Real.exp (-c2 / ε) * Real.sqrt (K * ‖b‖ ^ 2) *
              Real.sqrt (K * ‖cf‖ ^ 2 + gibbsEnergy U.U ε gf gf) :=
  pairing_assembly G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap

end EyringKramer.Multiwell.Spectral.Energy
