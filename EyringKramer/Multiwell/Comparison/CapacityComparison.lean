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
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance

import EyringKramer.Multiwell.Comparison.CapacityLower
import EyringKramer.Multiwell.Comparison.CapacityUpper
import EyringKramer.Multiwell.Comparison.Labels
import EyringKramer.Multiwell.Comparison.References
import EyringKramer.Multiwell.Comparison.Trial
import EyringKramer.Multiwell.LocalSaddle.BoxCutoff
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.Network.ExactEnergy

/-! # Joint comparison of capacity and reference means with the exact network -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

/-- The continuum capacity and all reference means agree with their network counterparts
up to an exponentially small error, uniformly at sufficiently small noise. -/
theorem capacity_and_committor_network_error {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (hminRef : ∀ v (m : ClusterMinimum A v.val), U.U (ref v).val.val ≤ U.U m.val.val)
    (hstart : (ref P.u.val).val = P.m)
    (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε))
    (cstar : Ioc (0 : ℝ) 1 → {v : ↥G.V // v.val ∉ P.D} → ℝ)
    (hu : ∀ ε, cstar ε P.u = 1)
    (hmin : ∀ ε (w : {v : ↥G.V // v.val ∉ P.D} → ℝ), w P.u = 1 →
      networkEnergy G P.D (κ ε) (cstar ε) ≤ networkEnergy G P.D (κ ε) w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η,
      ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |gibbsEnergy U.U ε (gq ε) (gq ε) /
          (networkEnergy G P.D (κ ε) (cstar ε)) - 1| ≤ C * Real.exp (-δ / ε) ∧
        ∀ v : ↥G.V, |referenceMean ((Q v).cube.set) (q ε) -
          extendGrounded G P.D (cstar ε) v| ≤ C * Real.exp (-δ / ε) := by
  classical
  obtain ⟨B, _, _⟩ := exists_clusterBumps N
  choose χ hχ using fun z => LocalSaddle.box_cutoff_exists (N.box z)
  have hlocal (ε : Ioc (0 : ℝ) 1) (e : ↥G.E) :=
    (((LocalSaddle.affine_trace_class (N.box e.val)).choose_spec.2.2 ε (κ ε e)).mp
      (hκ ε e)).1
  choose w gw hw he using hlocal
  have htrial (ε : Ioc (0 : ℝ) 1) (e : ↥G.E) :=
    And.intro (hw ε e) (And.intro (hκ ε e) (he ε e).symm)
  obtain ⟨η₀, hη₀, hlower⟩ := network_energy_le_capacity_add_error P N B χ hχ ref
    hminRef hstart w gw κ htrial q gq hq
  obtain ⟨Cu, δu, εu, hCu, hδu, hεu, hupper⟩ :=
    capacity_le_network_capacity P N κ hκ q gq hq cstar hu hmin
  obtain ⟨_, _, m, a, _, εn, _, _, hm, ha, _, hεn, hcompare⟩ :=
    Network.exact_network_energy_uniform_comparison P N κ hκ
  refine ⟨η₀, hη₀, fun η hη hηlt Q => ?_⟩
  obtain ⟨Cl, δl, εl, hCl, hδl, hεl, hlower⟩ := hlower η hη hηlt Q
  let S := Cu + Cl
  have hS : 0 < S := add_pos hCu hCl
  let r := min δu δl
  have hr : 0 < r := lt_min hδu hδl
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let C := S / a + Real.sqrt (S / m)
  have hC : 0 < C := add_pos_of_pos_of_nonneg (div_pos hS ha) (Real.sqrt_nonneg _)
  refine ⟨C, δ, min εu (min εl εn), hC, hδ, lt_min hεu (lt_min hεl hεn), ?_⟩
  intro ε hε
  let K := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  let c (v : ↥G.V) := referenceMean ((Q v).cube.set) (q ε)
  let cg (v : {v : ↥G.V // v.val ∉ P.D}) := c v.val
  obtain ⟨hc, hcu, hcD⟩ :=
    reference_means_mem_Icc_and_terminals P ref hstart η Q ε (q ε) (gq ε) (hq ε)
  obtain ⟨⟨gΦ, hΦ⟩, _⟩ :=
    glued_trial_memWeightedH1 N G B χ hχ c hc ε (w ε) (gw ε) (κ ε) (htrial ε)
  have hlo := hlower ε (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) gΦ hΦ.1
  have hlow : networkEnergy G P.D (κ ε) cg -
      Cl * K * Real.exp (-δl / ε) ≤ gibbsEnergy U.U ε (gq ε) (gq ε) :=
    hlo.2.trans hlo.1
  have hup := (hupper ε (hε.trans (min_le_left _ _))).1
  obtain ⟨hcoerc, hcap⟩ :=
    hcompare ε (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hscale := (hcap (cstar ε) (hu ε) (hmin ε)).1
  have hk : 0 < networkEnergy G P.D (κ ε) (cstar ε) :=
    (mul_pos ha hK).trans_le hscale
  have hsplit := Network.network_energy_eq_min_add G P.D P.u (κ ε) (cstar ε)
    (hu ε) (hmin ε) cg hcu
  have hdecay {t : ℝ} (ht : r ≤ t) : Real.exp (-t / (ε : ℝ)) ≤ Real.exp (-r / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ht) ε.property.1.le)
  have hlu := mul_le_mul_of_nonneg_left (hdecay (min_le_left _ _))
    (mul_nonneg hCu.le hK.le)
  have hll := mul_le_mul_of_nonneg_left (hdecay (min_le_right _ _))
    (mul_nonneg hCl.le hK.le)
  have hdiff : networkEnergy G P.D (κ ε) (cg - cstar ε) ≤
      S * K * Real.exp (-r / ε) := by
    rw [hsplit] at hlow
    dsimp only [S]
    rw [add_mul, add_mul]
    linarith only [hlow, hup, hlu, hll]
  have hminc := hmin ε cg hcu
  have habs : |gibbsEnergy U.U ε (gq ε) (gq ε) -
      networkEnergy G P.D (κ ε) (cstar ε)| ≤ S * K * Real.exp (-r / ε) := by
    apply abs_le.mpr
    dsimp only [S]
    rw [add_mul, add_mul]
    constructor <;> linarith only [hlow, hup, hminc, hlu, hll,
      mul_nonneg (mul_nonneg hCu.le hK.le) (Real.exp_pos (-r / (ε : ℝ))).le,
      mul_nonneg (mul_nonneg hCl.le hK.le) (Real.exp_pos (-r / (ε : ℝ))).le]
  have hhalf : Real.exp (-r / (ε : ℝ)) ≤ Real.exp (-δ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (by dsimp only [δ]; linarith only [hr])) ε.property.1.le)
  constructor
  · have hratio : |gibbsEnergy U.U ε (gq ε) (gq ε) /
        networkEnergy G P.D (κ ε) (cstar ε) - 1| ≤ S / a * Real.exp (-r / ε) := by
      rw [div_sub_one hk.ne', abs_div, abs_of_pos hk]
      apply (div_le_iff₀ hk).mpr
      calc
        _ ≤ S * K * Real.exp (-r / ε) := habs
        _ ≤ S * (networkEnergy G P.D (κ ε) (cstar ε) / a) * Real.exp (-r / ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_left _ hS.le
          exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hscale)
        _ = _ := by ring
    exact hratio.trans ((mul_le_mul_of_nonneg_left hhalf (div_pos hS ha).le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        (Real.exp_pos _).le))
  · have hn2 : ‖cg - cstar ε‖ ^ 2 ≤ S / m * Real.exp (-r / ε) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hm).mpr
      have hd : networkEnergy G P.D (κ ε) (cg - cstar ε) / K ≤
          S * Real.exp (-r / ε) := by
        apply (div_le_iff₀ hK).mpr
        calc
          _ ≤ S * K * Real.exp (-r / ε) := hdiff
          _ = _ := by ring
      simpa only [mul_comm] using (hcoerc (cg - cstar ε)).2.2.trans hd
    have hesq : (Real.exp (-δ / (ε : ℝ))) ^ 2 = Real.exp (-r / ε) := by
      rw [sq, ← Real.exp_add]
      congr 1
      dsimp only [δ]
      ring
    have hn : ‖cg - cstar ε‖ ≤ Real.sqrt (S / m) * Real.exp (-δ / ε) := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (Real.exp_pos _).le)).mp
      rw [mul_pow, Real.sq_sqrt (div_pos hS hm).le, hesq]
      exact hn2
    intro v
    by_cases hv : v.val ∉ P.D
    · rw [extendGrounded, dite_eq_left hv]
      have hcoord : |c v - cstar ε ⟨v, hv⟩| ≤ ‖cg - cstar ε‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (cg - cstar ε) ⟨v, hv⟩
      exact hcoord.trans (hn.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (div_pos hS ha).le) (Real.exp_pos _).le))
    · have hz : referenceMean ((Q v).cube.set) (q ε) = 0 := hcD v (not_not.mp hv)
      rw [extendGrounded, dite_eq_right hv, hz, sub_self, abs_zero]
      exact mul_nonneg hC.le (Real.exp_pos _).le

end EyringKramer.Multiwell.Comparison

end
