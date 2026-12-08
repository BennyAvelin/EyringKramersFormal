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

import EyringKramer.Multiwell.Comparison.GlobalPairing
import EyringKramer.Multiwell.Comparison.References
import EyringKramer.Multiwell.Comparison.TrialEnergy
import EyringKramer.Poisson.Sobolev

/-! # The grounded network lower bound for continuum capacity -/

public section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

-- The statement retains the local gradient abbreviation.
set_option linter.unusedVariables false in
/-- The continuum committor energy bounds the polarized trial energy, which bounds the
grounded network energy of the committor's reference means up to an exponential error. -/
theorem network_energy_le_capacity_add_error {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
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
      gibbsEnergy U.U ε (gq ε) (gq ε) ≥
        2 * gibbsEnergy U.U ε (gq ε) gΦ - gibbsEnergy U.U ε gΦ gΦ ∧
      2 * gibbsEnergy U.U ε (gq ε) gΦ - gibbsEnergy U.U ε gΦ gΦ ≥
        networkEnergy G P.D (k ε)
          (fun v : {v : ↥G.V // v.val ∉ P.D} => referenceMean ((Q v.val).cube.set) (q ε)) -
          C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) * Real.exp (-δ / ε) := by
  classical
  intro qz _
  obtain ⟨η₀, hη₀, hpair⟩ :=
    glued_trial_committor_pairing P N B χ hχ ref hminRef hstart w gw k hw q gq hq
  obtain ⟨Ce, δe, εe, hCe, hδe, hεe, henergy⟩ := glued_trial_energy_error N G B χ hχ
  refine ⟨η₀, hη₀, fun η hη hηlt Q => ?_⟩
  obtain ⟨Cp, δp, εp, hCp, hδp, hεp, hpair⟩ := hpair η hη hηlt Q
  let δ := min δp δe
  refine ⟨2 * Cp + Ce, δ, min εp εe, add_pos (mul_pos (by norm_num) hCp) hCe,
    lt_min hδp hδe, lt_min hεp hεe, ?_⟩
  intro ε hε gΦ hΦ
  let c (v : ↥G.V) := referenceMean ((Q v).cube.set) (q ε)
  obtain ⟨hc, _, hc0⟩ :=
    reference_means_mem_Icc_and_terminals P ref hstart η Q ε (q ε) (gq ε) (hq ε)
  have hcomm := gibbsEnergy_comm U.U ε gΦ (gq ε)
  constructor
  · obtain ⟨g, hg⟩ :=
      (glued_trial_memWeightedH1 N G B χ hχ c hc ε (w ε) (gw ε) (k ε) (hw ε)).1
    have heq := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hg.1).ae_eq
      (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hΦ)
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at heq
    have hgΦ : MemLp gΦ 2 (gibbs U.U ε) := hg.2.2.ae_eq
      (gibbs_absolutelyContinuous U.U ε
        (heq.mono fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx))
    have hnonneg : 0 ≤ gibbsEnergy U.U ε (gq ε + -gΦ) (gq ε + -gΦ) :=
      mul_nonneg ε.property.1.le (integral_nonneg fun _ => real_inner_self_nonneg)
    rw [gibbsEnergy_add_add_self U.U ε (hq ε).isBallCommittorAdmissible.1.2.2 hgΦ.neg]
      at hnonneg
    simp only [gibbsEnergy, Pi.neg_apply, inner_neg_right, inner_neg_left, neg_neg,
      integral_neg, mul_neg] at hnonneg
    change 0 ≤ gibbsEnergy U.U ε (gq ε) (gq ε) + -(2 * gibbsEnergy U.U ε (gq ε) gΦ) +
      gibbsEnergy U.U ε gΦ gΦ at hnonneg
    linarith only [hnonneg]
  · have hcoord (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
        (hzero : ∀ v : ↥G.V, v.val ∈ D → c v = 0) (x : Set (EuclideanSpace ℝ (Fin d))) :
        (∑ j : {v : ↥G.V // v.val ∉ D}, if j.val.val = x then c j.val else 0) =
          ∑ j : ↥G.V, if j.val = x then c j else 0 := by
      let f (v : ↥G.V) := if v.val = x then c v else 0
      have hz : (∑ j : {v : ↥G.V // ¬ v.val ∉ D}, f j.val) = 0 := by
        exact Finset.sum_eq_zero fun j _ => by
          simp only [f, hzero j.val (not_not.mp j.property), ite_self]
      change (∑ j : {v : ↥G.V // v.val ∉ D}, f j.val) = ∑ j, f j
      rw [← Fintype.sum_subtype_add_sum_subtype (fun v : ↥G.V => v.val ∉ D) f, hz, add_zero]
    have hground : networkEnergy G ∅ (k ε) (fun v => c v.val) =
        networkEnergy G P.D (k ε) (fun v => c v.val) := by
      simp only [networkEnergy_eq_sum, edgeDifference,
        hcoord ∅ (fun _ hv => (Finset.notMem_empty _ hv).elim), hcoord P.D hc0]
    have hp := hpair ε (hε.trans (min_le_left _ _)) gΦ hΦ
    have he := henergy c hc ε (hε.trans (min_le_right _ _)) (w ε) (gw ε) (k ε) (hw ε) gΦ hΦ
    rw [hcomm] at hp
    rw [hground] at he
    let K := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
    have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
    have hdecay {r C : ℝ} (hr : δ ≤ r) (hC : 0 ≤ C) :
        C * K * Real.exp (-r / ε) ≤ C * K * Real.exp (-δ / ε) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)) (mul_nonneg hC hK)
    have hp' := (abs_le.mp (hp.trans (hdecay (min_le_left δp δe) hCp.le))).1
    have he' := (abs_le.mp (he.trans (hdecay (min_le_right δp δe) hCe.le))).2
    change networkEnergy G P.D (k ε) (fun v => c v.val) -
      (2 * Cp + Ce) * K * Real.exp (-δ / ε) ≤
      2 * gibbsEnergy U.U ε (gq ε) gΦ - gibbsEnergy U.U ε gΦ gΦ
    rw [show (2 * Cp + Ce) * K * Real.exp (-δ / ε) =
      2 * (Cp * K * Real.exp (-δ / ε)) + Ce * K * Real.exp (-δ / ε) by ring]
    linarith only [hp', he']

end EyringKramer.Multiwell.Comparison

end
