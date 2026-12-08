/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Foundations.WeakGradient
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Comparison.Orientation
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Cutoff pairing in a saddle box -/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

/-- Testing the local minimizer with the cutoff times the interpolation error gives
the oriented pairing identity. -/
theorem local_cutoff_pairing_identity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (η : ℝ) (Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η) (e : ↥G.E)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : LocalSaddle.IsBoxCutoff (N.box e.val) χ)
    (ε : Ioc (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) q gq)
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (hw : (LocalSaddle.MemVariation (N.box e.val) w gw) ∧
      IsSaddleConductance (N.box e.val) ε k ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x) = k) :
    let z := e.val
    let qz := fun x => LocalSaddle.lifting (N.box z) x + w x
    let u := fun x => orientGradient G z (gradient (LocalSaddle.lifting (N.box z)) x + gw x)
    let c := fun v : ↥G.V => referenceMean (Q v).cube.set q
    let Qe := localInterpolation G c z qz
    gibbsEnergyOn U.U ε (N.box z).domain (fun x => χ x • u x) gq =
      clusterDifference G c z * gibbsEnergyOn U.U ε (N.box z).domain (fun x => χ x • u x) u -
        ((ε : ℝ) * ∫ x in (N.box z).domain,
          (q x - Qe x) * ⟪u x, gradient χ x⟫ ∂(gibbs U.U ε)) := by
  intro z qz u c Qe
  let B := N.box z
  let D := B.domain
  let K := closure D
  let μ := gibbs U.U ε
  let a := clusterDifference G c z
  let gz := fun x => gradient (LocalSaddle.lifting B) x + gw x
  let p := fun x => orientProfile G z (qz x)
  let tail := fun _ : EuclideanSpace ℝ (Fin d) => clusterValue G c (G.tail z)
  have hinterp : Qe = tail + a • p := rfl
  let r := q - Qe
  let gr := gq - a • u
  let t := fun x => χ x * r x
  let gt := fun x => χ x • gr x + r x • gradient χ x
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class B
  have hK : IsCompact K :=
    (Geometry.isCompact_sublevel U (L.H + 2 * B.r)).of_isClosed_subset isClosed_closure
      (closure_minimal (LocalSaddle.box_subset_potential_sublevel B)
        (isClosed_le U.smooth.continuous continuous_const))
  have hlift := LocalSaddle.lifting_contDiff_one B
  have hχc := hχ.2.2.2.1
  have hχgrad := (hχ.1.of_le (by simp) : ContDiff ℝ 1 χ).continuous_gradient one_ne_zero
  have hQe : IsWeakGradient Qe (a • u) := by
    have horient : IsWeakGradient p u := (oriented_interpolation_energy z B c ε w gw k hw).1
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
        (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hq.1.1.1.sub hQe)) hχ.1)
  have hprofile {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure ν]
      (hv : MemLp w 2 ν) (hg : MemLp gw 2 ν) :
      MemLp Qe 2 (ν.restrict K) ∧ MemLp u 2 (ν.restrict K) := by
    have hqz : MemLp qz 2 (ν.restrict K) :=
      (hlift.continuous.continuousOn.memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2).add (hv.restrict K)
    have hgz : MemLp gz 2 (ν.restrict K) :=
      ((hlift.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2).add (hg.restrict K)
    have hconst (b : ℝ) : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => b) 2 (ν.restrict K) :=
      continuous_const.continuousOn.memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2
    have hp : MemLp p 2 (ν.restrict K) := by
      rcases (G.orientation z).property with hs | hs
      · simpa only [p, orientProfile, hs, ite_true] using hqz
      · simp only [p, orientProfile, hs, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
        exact (hconst 1).sub hqz
    rw [hinterp]
    exact ⟨(hconst _).add (hp.const_smul a), hgz.const_smul (G.orientation z).val⟩
  have hlocal {F : Type} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
      (hf : MemLp f 2 μ) : MemLp f 2 (volume.restrict K) :=
    memLp_restrict_of_memLp_withDensity hK
      (continuous_gibbsDensity U.smooth.continuous ε).continuousOn
      (fun x _ => gibbsDensity_pos U.U ε x) hf
  obtain ⟨hQev, huv⟩ := hprofile hw.1.2.1 hw.1.2.2.1
  have hqLp : MemLp q 2 μ := hq.1.1.2.1
  have hgqLp : MemLp gq 2 μ := hq.1.1.2.2
  have hr := (hlocal hqLp).sub hQev
  have hgr := (hlocal hgqLp).sub (huv.const_smul a)
  have hzero (x) (hx : x ∉ tsupport χ) : χ x = 0 ∧ gradient χ x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
  have hvariation : LocalSaddle.MemVariation B t gt := by
    have hχK : tsupport χ ⊆ K := hχ.2.2.1.trans subset_closure
    have htK : K.indicator t = t := indicator_eq_self.2 (Function.support_subset_iff'.2
      fun x hx => by simp only [t, (hzero x (fun h => hx (hχK h))).1, zero_mul])
    have hgtK : K.indicator gt = gt := indicator_eq_self.2 (Function.support_subset_iff'.2
      fun x hx => by
        obtain ⟨hχx, hgχx⟩ := hzero x (fun h => hx (hχK h))
        simp only [gt, hχx, hgχx, zero_smul, smul_zero, add_zero])
    have htLp : MemLp t 2 (volume.restrict K) :=
      (hχ.1.continuous.memLp_top_of_hasCompactSupport hχc _).mul hr
    have hgtLp : MemLp gt 2 (volume.restrict K) :=
      ((hχ.1.continuous.memLp_top_of_hasCompactSupport hχc _).smul hgr).add
        (hr.smul (hχgrad.memLp_top_of_hasCompactSupport hχc.gradient _))
    refine ⟨htgrad, ?_, ?_, ae_of_all _ fun x hx => ?_⟩
    · rw [← htK, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
      exact htLp
    · rw [← hgtK, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
      exact hgtLp
    · simp only [t, (hzero x (fun h => hx (hχ.2.2.1 h))).1, zero_mul]
  -- Transfer stationarity from the unique minimizing variation to the given attainer.
  obtain ⟨v, gv, hv, hmin, hstationary, hunique⟩ := LocalSaddle.box_minimizer_exists_unique B ε
  have hkmin := ((hconductance ε k).mp hw.2.1).2
  obtain ⟨_, hgw⟩ := hunique w gw hw.1
    (le_antisymm (hw.2.2.trans_le (hkmin v gv hv)) (hmin w gw hw.1))
  have hstat : gibbsEnergyOn U.U ε D gz gt = 0 := by
    rw [← hstationary t gt hvariation]
    unfold gibbsEnergyOn
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (gibbs_absolutelyContinuous U.U ε hgw)] with x hx
    simp only [gz, hx]
  have htest : gibbsEnergyOn U.U ε D u gt = 0 := by
    have hu : gibbsEnergyOn U.U ε D u gt =
        (G.orientation z).val * gibbsEnergyOn U.U ε D gz gt := by
      simp only [gibbsEnergyOn, u, orientGradient, gz, real_inner_smul_left, integral_const_mul]
      ring
    rw [hu, hstat, mul_zero]
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  obtain ⟨b, hb, C, hC⟩ := U.quadratic_lower
  have hμ : μ ≤ ENNReal.ofReal (Real.exp (C / ε)) • volume := by
    change gibbs U.U ε ≤ _
    rw [gibbs, ← withDensity_const]
    apply withDensity_mono
    apply ae_of_all
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right ε.property.1).mpr
    linarith only [hC x, mul_nonneg hb.le (sq_nonneg ‖x‖)]
  obtain ⟨hQeμ, huμ⟩ := hprofile
    (hw.1.2.1.of_measure_le_smul ENNReal.ofReal_ne_top hμ)
    (hw.1.2.2.1.of_measure_le_smul ENNReal.ofReal_ne_top hμ)
  have huD := huμ.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hrD := ((hqLp.restrict K).sub hQeμ).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hχu : MemLp (fun x => χ x • u x) 2 (μ.restrict D) :=
    (hχ.1.continuous.memLp_top_of_hasCompactSupport hχc _).smul huD
  have hleft := hχu.integrable_inner (𝕜 := ℝ) (hgqLp.restrict D)
  have hdiag := (hχu.integrable_inner (𝕜 := ℝ) huD).const_mul a
  have hcut : MemLp (fun x => r x • gradient χ x) 2 (μ.restrict D) :=
    hrD.smul (hχgrad.memLp_top_of_hasCompactSupport hχc.gradient _)
  have hcross : Integrable (fun x => r x * ⟪u x, gradient χ x⟫) (μ.restrict D) := by
    simpa only [real_inner_smul_right] using huD.integrable_inner (𝕜 := ℝ) hcut
  have hsplit (x) :
      ⟪u x, gt x⟫ = ⟪χ x • u x, gq x⟫ - a * ⟪χ x • u x, u x⟫ +
        r x * ⟪u x, gradient χ x⟫ := by
    simp only [gt, gr, Pi.sub_apply, Pi.smul_apply, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [gibbsEnergyOn, hsplit] at htest
  have hdiff : Integrable (fun x => ⟪χ x • u x, gq x⟫ - a * ⟪χ x • u x, u x⟫)
      (μ.restrict D) := hleft.sub hdiag
  change (ε : ℝ) * (∫ x in D,
    ⟪χ x • u x, gq x⟫ - a * ⟪χ x • u x, u x⟫ + r x * ⟪u x, gradient χ x⟫ ∂μ) = 0 at htest
  rw [integral_add hdiff hcross, integral_sub hleft hdiag, integral_const_mul] at htest
  change (ε : ℝ) * (∫ x in D, ⟪χ x • u x, gq x⟫ ∂μ) =
    a * ((ε : ℝ) * ∫ x in D, ⟪χ x • u x, u x⟫ ∂μ) -
      (ε : ℝ) * ∫ x in D, r x * ⟪u x, gradient χ x⟫ ∂μ
  linarith only [htest]

end EyringKramer.Multiwell.Comparison
