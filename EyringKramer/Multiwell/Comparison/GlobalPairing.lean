/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs

import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Comparison.CapacityUpper
import EyringKramer.Multiwell.Comparison.LocalPairing
import EyringKramer.Multiwell.Comparison.PairingEstimates
import EyringKramer.Multiwell.Comparison.References
import EyringKramer.Multiwell.Comparison.TrialEnergy
import EyringKramer.Multiwell.Comparison.TrialEstimates
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.Collar
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Poisson.Sobolev
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # The global pairing of the glued trial with the continuum committor -/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

local notation "X[" d "]" => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- With one cutoff factor, the lost diagonal energy is bounded by the inner collar energy. -/
private theorem cutoff_pairing_loss {z : HeightSaddle L} (N : SaddleBox z)
    {χ : X[d] → ℝ} (hχ : LocalSaddle.IsBoxCutoff N χ) (ε : Ioc (0 : ℝ) 1)
    {f : X[d] → X[d]} (hf : MemLp f 2 ((gibbs U.U ε).restrict N.domain)) :
    let v := fun x => χ x • f x
    MemLp v 2 (gibbs U.U ε) ∧
      |gibbsEnergyOn U.U ε N.domain v f - gibbsEnergyOn U.U ε N.domain f f| ≤
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar N) f f := by
  intro v
  obtain ⟨hN, _, _, _⟩ := LocalSaddle.affine_trace_class N
  have hvD : MemLp v 2 ((gibbs U.U ε).restrict N.domain) :=
    (hχ.1.continuous.memLp_top_of_hasCompactSupport hχ.2.2.2.1 _).smul hf
  have hv : MemLp v 2 (gibbs U.U ε) := by
    have hsupport : Function.support v ⊆ N.domain :=
      Function.support_subset_iff'.mpr fun x hx => by
        change χ x • f x = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2.1 h)), zero_smul]
    rw [← indicator_eq_self.mpr hsupport]
    exact (memLp_indicator_iff_restrict hN.measurableSet.nullMeasurableSet).mpr hvD
  let loss : X[d] → ℝ := fun x => (1 - χ x) * ‖f x‖ ^ 2
  have hpoint (x) : ⟪f x, f x⟫ - ⟪v x, f x⟫ = loss x := by
    simp only [v, loss, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_mul, one_mul]
  have hff := hf.integrable_inner (𝕜 := ℝ) hf
  have hvf := hvD.integrable_inner (𝕜 := ℝ) hf
  have hfI : IntegrableOn (fun x => ‖f x‖ ^ 2) N.domain (gibbs U.U ε) :=
    hf.norm.integrable_sq
  have hloss : IntegrableOn loss N.domain (gibbs U.U ε) :=
    (hff.sub hvf).congr (ae_of_all _ hpoint)
  have heq : gibbsEnergyOn U.U ε N.domain f f - gibbsEnergyOn U.U ε N.domain v f =
      (ε : ℝ) * ∫ x in N.domain, loss x ∂gibbs U.U ε := by
    rw [gibbsEnergyOn, gibbsEnergyOn, ← mul_sub, ← integral_sub hff hvf]
    simp only [hpoint]
  have hnonneg (x) : 0 ≤ loss x := mul_nonneg (sub_nonneg.mpr (hχ.2.1 x).2) (sq_nonneg _)
  have hcut : (∫ x in N.domain, loss x ∂gibbs U.U ε) =
      ∫ x in LocalSaddle.innerCollar N, loss x ∂gibbs U.U ε := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hN.measurableSet inter_subset_left
    intro x hx
    have hg : (saddleQuadratics z x).1 < 2 * N.r :=
      lt_of_not_ge fun h => hx.2 ⟨hx.1, Or.inl h⟩
    have hj : (saddleQuadratics z x).2 < N.r / 2 :=
      lt_of_not_ge fun h => hx.2 ⟨hx.1, Or.inr h⟩
    simp only [loss, hχ.2.2.2.2.1 x hg.le hj.le, sub_self, zero_mul]
  refine ⟨hv, ?_⟩
  rw [abs_sub_comm, heq, abs_of_nonneg (mul_nonneg ε.property.1.le (integral_nonneg hnonneg)),
    hcut, gibbsEnergyOn]
  simp only [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (hloss.mono_set inter_subset_left) (hfI.mono_set inter_subset_left)
      (fun x => mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (hχ.2.1 x).1)))
    ε.property.1.le

/-- Pair the saddle part of the trial with the continuum gradient box by box. -/
private theorem pair_trial_gradient {A : MinimumBalls L} {h : ℝ}
    (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (χ : HeightSaddle L → X[d] → ℝ) (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ε : Ioc (0 : ℝ) 1) (a : ↥G.E → ℝ) (u : ↥G.E → X[d] → X[d])
    {b g : X[d] → X[d]} (hg : MemLp g 2 (gibbs U.U ε))
    (hu : ∀ e : ↥G.E, MemLp (fun x => χ e.val x • u e x) 2 (gibbs U.U ε))
    {Φ : X[d] → ℝ} {gΦ : X[d] → X[d]} (hΦ : IsWeakGradient Φ gΦ)
    (hdecomp : MemWeightedH1 U.U ε Φ
      (fun x => (∑ e : ↥G.E, (χ e.val x * a e) • u e x) + b x)) :
    MemLp b 2 (gibbs U.U ε) ∧
      gibbsEnergy U.U ε gΦ g =
        (∑ e : ↥G.E, a e *
          gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u e x) g) +
          gibbsEnergy U.U ε b g := by
  classical
  let v (e : ↥G.E) (x : X[d]) := a e • (χ e.val x • u e x)
  have hv (e) : MemLp (v e) 2 (gibbs U.U ε) := (hu e).const_smul (a e)
  have hsum : MemLp (fun x => ∑ e, v e x) 2 (gibbs U.U ε) :=
    memLp_finsetSum Finset.univ fun e _ => hv e
  have hpoint (x) : (∑ e : ↥G.E, (χ e.val x * a e) • u e x) = ∑ e, v e x := by
    simp only [v, smul_smul, mul_comm (a _)]
  have hb : MemLp b 2 (gibbs U.U ε) :=
    (hdecomp.2.2.sub hsum).ae_eq (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, hpoint, add_sub_cancel_left])
  refine ⟨hb, ?_⟩
  have heq := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hΦ).ae_eq
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hdecomp.1)
  rw [Opens.coe_top, Measure.restrict_univ] at heq
  have hae : gΦ =ᵐ[gibbs U.U ε] (fun x =>
      (∑ e : ↥G.E, (χ e.val x * a e) • u e x) + b x) :=
    gibbs_absolutelyContinuous U.U ε (heq.mono fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx)
  have hi (e) : Integrable (fun x => ⟪v e x, g x⟫) (gibbs U.U ε) :=
    (hv e).integrable_inner (𝕜 := ℝ) hg
  have hparts (x) :
      ⟪(∑ e : ↥G.E, (χ e.val x * a e) • u e x) + b x, g x⟫ =
        (∑ e, ⟪v e x, g x⟫) + ⟪b x, g x⟫ := by
    rw [hpoint, inner_add_left, sum_inner]
  have hbox (e : ↥G.E) : gibbsEnergy U.U ε (v e) g =
      a e * gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => χ e.val x • u e x) g := by
    simp only [gibbsEnergy, gibbsEnergyOn, v, real_inner_smul_left, integral_const_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx ((hχ e.val).2.2.1 hx')),
        zero_mul])]
    ring
  calc
    _ = (ε : ℝ) * ∫ x, ((∑ e, ⟪v e x, g x⟫) + ⟪b x, g x⟫) ∂gibbs U.U ε := by
      rw [gibbsEnergy]
      exact congrArg ((ε : ℝ) * ·) (integral_congr_ae (hae.mono fun x hx =>
        (congrArg (fun y => ⟪y, g x⟫) hx).trans (hparts x)))
    _ = (∑ e, gibbsEnergy U.U ε (v e) g) + gibbsEnergy U.U ε b g := by
      have hbg := hb.integrable_inner (𝕜 := ℝ) hg
      rw [integral_add (integrable_finsetSum _ fun e _ => hi e) hbg,
        integral_finsetSum _ (fun e _ => hi e), mul_add, Finset.mul_sum]
      rfl
    _ = _ := by simp only [hbox]

/-- Cauchy–Schwarz for pairing the gradient remainder with the committor gradient. -/
private theorem abs_remainder_pairing_le (ε : Ioc (0 : ℝ) 1) {b g : X[d] → X[d]}
    (hb : MemLp b 2 (gibbs U.U ε)) (hg : MemLp g 2 (gibbs U.U ε)) :
    |gibbsEnergy U.U ε b g| ≤
      Real.sqrt (gibbsEnergy U.U ε b b) * Real.sqrt (gibbsEnergy U.U ε g g) := by
  have h := (abs_integral_le_integral_abs (f := fun x => ⟪b x, g x⟫)).trans
    (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U.U ε) b g hb hg).2
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq, abs_mul, abs_of_pos ε.property.1,
    Real.sqrt_mul ε.property.1.le]
  calc
    _ ≤ (ε : ℝ) * (Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂gibbs U.U ε) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε)) :=
      mul_le_mul_of_nonneg_left h ε.property.1.le
    _ = Real.sqrt (ε : ℝ) ^ 2 * (Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂gibbs U.U ε) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε)) := by rw [Real.sq_sqrt ε.property.1.le]
    _ = _ := by ring

-- The statement retains the local gradient abbreviation for use in the proof.
set_option linter.unusedVariables false in
/-- The glued-trial pairing with the continuum committor agrees with the grounded network
energy of its reference averages up to an exponential error. -/
theorem glued_trial_committor_pairing {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (B : ClusterBumps N)
    (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (hminRef : ∀ v (m : ClusterMinimum A v.val), U.U (ref v).val.val ≤ U.U m.val.val)
    (hstart : (ref P.u.val).val = P.m)
    (w : Ioc (0 : ℝ) 1 → ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : Ioc (0 : ℝ) 1 → ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hw : ∀ ε (e : ↥G.E), (LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e)) ∧
      IsSaddleConductance (N.box e.val) ε (k ε e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + (gw ε e) x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + (gw ε e) x) = (k ε e))
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε)) :
    let qz := fun ε (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let gz := fun ε (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η,
      ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ∀ (gΦ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsWeakGradient (gluedTrial N B G (fun v : ↥G.V => referenceMean ((Q v).cube.set) (q ε))
        χ (qz ε)) gΦ →
      |gibbsEnergy U.U ε gΦ (gq ε) - networkEnergy G P.D (k ε)
        (fun v : {v : ↥G.V // v.val ∉ P.D} => referenceMean ((Q v.val).cube.set) (q ε))| ≤
        C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) * Real.exp (-δ / ε) := by
  classical
  intro qz gz
  obtain ⟨σ, hσ, hcross⟩ :=
    local_pairing_cross_error P N ref hminRef hstart χ hχ w gw k hw q gq hq
  refine ⟨σ / 4, div_pos hσ (by norm_num), ?_⟩
  intro η hη hησ Q
  have hmargin : 0 < min (σ / 4) (L.H - N.s) :=
    lt_min (div_pos hσ (by norm_num)) (sub_pos.mpr N.below_H)
  obtain ⟨α, hα, hαlt⟩ := exists_between hmargin
  obtain ⟨Ccross, δcross, εcross, hCcross, hδcross, hεcross, hcross⟩ :=
    hcross η hη hησ Q α hα hαlt
  obtain ⟨Cb, δb, εb, hCb, hδb, hεb, hglue⟩ := glued_trial_gradient_remainder N G B χ hχ
  have hk (ε) (e : ↥G.E) := (hw ε e).2.1
  choose cstar hcstar using fun ε : Ioc (0 : ℝ) 1 =>
    Network.exists_unique_network_committor G P.D P.targets_subset P.targets_nonempty P.u (k ε)
      (fun e => LocalSaddle.saddle_conductance_pos (N.box e.val) ε (k ε e) (hk ε e))
  obtain ⟨F, _, εcap, hF, _, hεcap, hcap⟩ :=
    capacity_le_network_capacity P N k hk q gq hq cstar
      (fun ε => (hcstar ε).1) (fun ε => (hcstar ε).2.1)
  choose D ρ hD hρ hcollar using fun e : ↥G.E => LocalSaddle.collar_estimate (N.box e.val)
  -- Include the remainder rate so this minimum is defined even with no active edges.
  let rates := insert δb (Finset.univ.image ρ)
  have hne : rates.Nonempty := Finset.insert_nonempty _ _
  let τ := rates.min' hne
  have hτ : 0 < τ := by
    change 0 < rates.min' hne
    rcases Finset.mem_insert.mp (rates.min'_mem hne) with heq | hm
    · exact heq.symm ▸ hδb
    · obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
      exact heq ▸ hρ e
  have hτb : τ ≤ δb := rates.min'_le _ (Finset.mem_insert_self _ _)
  have hτρ (e : ↥G.E) : τ ≤ ρ e := rates.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ρ (Finset.mem_univ e)))
  -- Reserve half the common gap for the noise power and half the rest for Cauchy–Schwarz.
  let δ := min δcross (τ / 4)
  have hδ : 0 < δ := lt_min hδcross (div_pos hτ (by norm_num))
  obtain ⟨Z, hZ, habsorb⟩ := Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity)
    (τ / 2) (div_pos hτ (by norm_num))
  let C := (∑ e : ↥G.E, (D e * Z + Ccross)) + Real.sqrt (Cb * Z) * Real.sqrt F + 1
  refine ⟨C, δ, min εcross (min εb εcap), ?_, hδ, lt_min hεcross (lt_min hεb hεcap), ?_⟩
  · have hs : 0 ≤ ∑ e : ↥G.E, (D e * Z + Ccross) :=
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hD e).le hZ.le) hCcross.le
    exact add_pos_of_nonneg_of_pos
      (add_nonneg hs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) zero_lt_one
  intro ε hε gΦ hΦ
  let c (v : ↥G.V) := referenceMean ((Q v).cube.set) (q ε)
  let a (e : ↥G.E) := clusterDifference G c e.val
  let u (e : ↥G.E) (x : X[d]) := orientGradient G e.val (gz ε e x)
  let v (e : ↥G.E) (x : X[d]) := χ e.val x • u e x
  let E (e : ↥G.E) := gibbsEnergyOn U.U ε (N.box e.val).domain (v e) (gq ε)
  let K := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
  let t := Real.exp (-δ / ε)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
  have ht : 0 < t := Real.exp_pos _
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hδ.le) ε.property.1.le)
  have hrate {r s : ℝ} (hrs : r ≤ s) : Real.exp (-s / ε) ≤ Real.exp (-r / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hrs) ε.property.1.le)
  have hraw {r : ℝ} (hr : τ ≤ r) : Real.exp (-(L.H + r) / ε) ≤ Z * (K * t ^ 2) := by
    have hs := (habsorb ε).2 (L.H + τ) (L.H + τ / 2) (by ring)
    have hpow : (ε : ℝ) ^ ((d : ℝ) / 2) * (ε : ℝ) ^ (-((d : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add ε.property.1]
      simp only [add_neg_cancel, Real.rpow_zero]
    have hδτ : 2 * δ ≤ τ / 2 := by linarith only [min_le_right δcross (τ / 4)]
    have hexp : Real.exp (-(L.H + 2 * δ) / ε) = Real.exp (-L.H / ε) * t ^ 2 := by
      dsimp only [t]
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ Real.exp (-(L.H + τ) / ε) := hrate (add_le_add le_rfl hr)
      _ ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * (Z * Real.exp (-(L.H + τ / 2) / ε)) := by
        simpa only [← mul_assoc, hpow, one_mul] using
          mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg ε.property.1.le ((d : ℝ) / 2))
      _ ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * (Z * Real.exp (-(L.H + 2 * δ) / ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrate (add_le_add le_rfl hδτ)) hZ.le)
          (Real.rpow_nonneg ε.property.1.le _)
      _ = _ := by rw [hexp]; dsimp only [K]; ring
  obtain ⟨hc, _, hc0⟩ :=
    reference_means_mem_Icc_and_terminals P ref hstart η Q ε (q ε) (gq ε) (hq ε)
  change ∀ v, v.val ∈ P.D → c v = 0 at hc0
  have ha (e : ↥G.E) : |a e| ≤ 1 := by
    simpa only [a, clusterDifference, ← Real.dist_eq] using Real.dist_le_of_mem_Icc_01
      (clusterValue_mem_Icc G c hc (G.head e.val)) (clusterValue_mem_Icc G c hc (G.tail e.val))
  have hnet : networkEnergy G P.D (k ε) (fun v => c v.val) = ∑ e, k ε e * a e ^ 2 := by
    have hcoord (i : ↥G.V) :
        (∑ j : {v : ↥G.V // v.val ∉ P.D}, if j.val.val = i.val then c j.val else 0) =
          c i := by
      by_cases hi : i.val ∈ P.D
      · rw [hc0 i hi]
        apply Finset.sum_eq_zero
        intro j _
        exact ite_eq_right fun (hj : j.val.val = i.val) => j.property (hj.symm ▸ hi)
      · rw [Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _)]
        · exact ite_eq_left rfl
        · intro j _ hj
          exact ite_eq_right fun h => hj (Subtype.ext (Subtype.ext h))
    rw [Network.exact_network_energy_eq_sum N P.D ε (k ε) (hk ε)]
    apply Finset.sum_congr rfl
    intro e _
    obtain ⟨htail, hhead⟩ := G.endpoints_mem e.val e.property
    rw [edgeDifference, hcoord ⟨G.head e.val, hhead⟩, hcoord ⟨G.tail e.val, htail⟩]
    simp only [a, clusterDifference, clusterValue, dite_eq_left hhead, dite_eq_left htail]
  have hedge (e : ↥G.E) : MemLp (v e) 2 (gibbs U.U ε) ∧
      |a e * E e - k ε e * a e ^ 2| ≤ (D e * Z + Ccross) * (K * t) := by
    let μ := gibbs U.U ε
    let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
    let S := {x | U.U x ≤ L.H + 2 * (N.box e.val).r}
    have hS : IsCompact S := Geometry.isCompact_sublevel U _
    have hlift := (LocalSaddle.lifting_contDiff_one (N.box e.val)).continuous_gradient one_ne_zero
    obtain ⟨hN, _, _, hclass⟩ := LocalSaddle.affine_trace_class (N.box e.val)
    have hbox : (N.box e.val).domain ⊆ S := LocalSaddle.box_subset_potential_sublevel _
    have hgz : MemLp (gz ε e) 2 (μ.restrict (N.box e.val).domain) :=
      (hlift.continuousOn.memLp_restrict_of_subset_isCompact hS hN.measurableSet hbox 2).add
        ((memLp_two_gibbs_of_volume (U := U) ε (hw ε e).1.2.2.1).restrict _)
    have hu : MemLp (u e) 2 (μ.restrict (N.box e.val).domain) :=
      hgz.const_smul (G.orientation e.val).val
    have horient (s : Set X[d]) :
        gibbsEnergyOn U.U ε s (u e) (u e) = gibbsEnergyOn U.U ε s (gz ε e) (gz ε e) := by
      rcases (G.orientation e.val).property with hs | hs <;>
        simp only [u, orientGradient, hs, one_smul, neg_one_smul,
          gibbsEnergyOn, inner_neg_left, inner_neg_right, neg_neg]
    obtain ⟨hv, hdiag⟩ := cutoff_pairing_loss (N.box e.val) (hχ e.val) ε hu
    change |gibbsEnergyOn U.U ε (N.box e.val).domain (v e) (u e) -
        gibbsEnergyOn U.U ε (N.box e.val).domain (u e) (u e)| ≤ _ at hdiag
    rw [horient, (hw ε e).2.2, horient] at hdiag
    refine ⟨hv, ?_⟩
    have hmin := ((hclass ε (k ε e)).mp (hk ε e)).2
    have hcol := hcollar e ε (w ε e) (gw ε e) (hw ε e).1
      (fun f gf hf => (hw ε e).2.2.trans_le (hmin f gf hf))
    let J := gibbsEnergyOn U.U ε (N.box e.val).domain (v e) (u e)
    let R := (ε : ℝ) * ∫ x in (N.box e.val).domain,
      (q ε x - localInterpolation G c e.val (qz ε e) x) *
        ⟪u e x, gradient (χ e.val) x⟫ ∂μ
    have hJ : |J - k ε e| ≤ D e * Z * (K * t) := by
      apply hdiag.trans ((le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
        (hcol.trans ?_))
      calc
        _ ≤ D e * (Z * (K * t ^ 2)) := mul_le_mul_of_nonneg_left (hraw (hτρ e)) (hD e).le
        _ = (D e * Z * (K * t)) * t := by ring
        _ ≤ _ := mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (hD e).le hZ.le) (mul_nonneg hK ht.le)) ht₁
    have hR : |R| ≤ Ccross * (K * t) := by
      have hcross' : |R| ≤ Ccross * K * Real.exp (-δcross / ε) :=
        (hcross ε (hε.trans (min_le_left _ _)) e).2
      rw [← mul_assoc]
      exact hcross'.trans (mul_le_mul_of_nonneg_left
        (hrate (min_le_left δcross (τ / 4))) (mul_nonneg hCcross.le hK))
    have hid : E e = a e * J - R :=
      local_cutoff_pairing_identity P N ref η Q e (χ e.val) (hχ e.val) ε (q ε) (gq ε) (hq ε)
        (w ε e) (gw ε e) (k ε e) (hw ε e)
    have hsquare : a e ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (ha e)
    rw [hid, show a e * (a e * J - R) - k ε e * a e ^ 2 =
      a e ^ 2 * (J - k ε e) - a e * R by ring]
    calc
      _ ≤ |a e ^ 2 * (J - k ε e)| + |a e * R| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a e ^ 2 * (J - k ε e)) (-(a e * R))
      _ ≤ |J - k ε e| + |R| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (a e))]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hsquare)
          (mul_le_of_le_one_left (abs_nonneg _) (ha e))
      _ ≤ _ := by rw [add_mul]; exact add_le_add hJ hR
  obtain ⟨b, hb, hbenergy⟩ :=
    hglue c hc ε (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (w ε) (gw ε) (k ε) (hw ε)
  have hg := (hq ε).1.1.2.2
  obtain ⟨hbLp, hpair⟩ := pair_trial_gradient N G χ hχ ε a u hg
    (fun e => (hedge e).1) hΦ hb
  have hbenergy' : gibbsEnergy U.U ε b b ≤ (Cb * Z) * (K * t ^ 2) := by
    simpa only [mul_assoc] using hbenergy.trans (mul_le_mul_of_nonneg_left (hraw hτb) hCb.le)
  have hgenergy := (hcap ε (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))).2
  have hbpair : |gibbsEnergy U.U ε b (gq ε)| ≤
      (Real.sqrt (Cb * Z) * Real.sqrt F) * (K * t) := by
    calc
      _ ≤ Real.sqrt (gibbsEnergy U.U ε b b) * Real.sqrt (gibbsEnergy U.U ε (gq ε) (gq ε)) :=
        abs_remainder_pairing_le ε hbLp hg
      _ ≤ Real.sqrt ((Cb * Z) * (K * t ^ 2)) * Real.sqrt (F * K) :=
        mul_le_mul (Real.sqrt_le_sqrt hbenergy') (Real.sqrt_le_sqrt hgenergy)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg hCb.le hZ.le), Real.sqrt_mul hK,
          Real.sqrt_sq ht.le, Real.sqrt_mul hF.le]
        calc
          _ = (Real.sqrt (Cb * Z) * Real.sqrt F) * (Real.sqrt K ^ 2 * t) := by ring
          _ = _ := by rw [Real.sq_sqrt hK]
  change |gibbsEnergy U.U ε gΦ (gq ε) - networkEnergy G P.D (k ε) (fun v => c v.val)| ≤
    C * K * t
  rw [hpair, hnet, add_sub_right_comm, ← Finset.sum_sub_distrib]
  change |(∑ e : ↥G.E, (a e * E e - k ε e * a e ^ 2)) + gibbsEnergy U.U ε b (gq ε)| ≤
    C * K * t
  calc
    _ ≤ (∑ e : ↥G.E, |a e * E e - k ε e * a e ^ 2|) + |gibbsEnergy U.U ε b (gq ε)| :=
      (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ e : ↥G.E, (D e * Z + Ccross) * (K * t)) +
        (Real.sqrt (Cb * Z) * Real.sqrt F) * (K * t) :=
      add_le_add (Finset.sum_le_sum fun e _ => (hedge e).2) hbpair
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← add_mul, mul_assoc C K t]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hK ht.le)

end EyringKramer.Multiwell.Comparison
