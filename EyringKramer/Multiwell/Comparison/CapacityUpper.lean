/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.Foundations.Variational

import EyringKramer.Multiwell.Comparison.Labels
import EyringKramer.Multiwell.Comparison.Trial
import EyringKramer.Multiwell.Comparison.TrialEnergy
import EyringKramer.Multiwell.LocalSaddle.BoxCutoff
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.Network.ExactEnergy

/-! # The network upper bound for continuum capacity -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

/-- The full-vertex energy of the trial coefficients is the original grounded energy. -/
private theorem networkEnergy_extendGrounded {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (k : ↥G.E → ℝ) (c : {v : ↥G.V // v.val ∉ D} → ℝ) :
    networkEnergy G ∅ k (fun v => extendGrounded G D c v.val) = networkEnergy G D k c := by
  classical
  have hsum (S : Finset (Set (EuclideanSpace ℝ (Fin d))))
      (f : {v : ↥G.V // v.val ∉ S} → ℝ) (v : ↥G.V) :
      (∑ w, if w.val.val = v.val then f w else 0) = extendGrounded G S f v := by
    by_cases hv : v.val ∉ S
    · rw [extendGrounded, dite_eq_left hv,
        Finset.sum_eq_single_of_mem ⟨v, hv⟩ (Finset.mem_univ _)]
      · exact ite_eq_left rfl
      · intro w _ hw
        exact ite_eq_right fun h => hw (Subtype.ext (Subtype.ext h))
    · rw [extendGrounded, dite_eq_right hv]
      apply Finset.sum_eq_zero
      intro w _
      exact ite_eq_right fun (h : w.val.val = v.val) => hv (h ▸ w.property)
  simp only [networkEnergy_eq_sum, edgeDifference]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨ht, hh⟩ := G.endpoints_mem e.val e.property
  rw [hsum ∅ _ ⟨G.head e.val, hh⟩, hsum ∅ _ ⟨G.tail e.val, ht⟩,
    hsum D c ⟨G.head e.val, hh⟩, hsum D c ⟨G.tail e.val, ht⟩]
  simp only [extendGrounded, dite_eq_left (Finset.notMem_empty _)]

/-- The network committor gives an exponentially accurate upper bound on the ball capacity
and a uniform bound at the leading saddle scale. -/
theorem capacity_le_network_capacity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε))
    (cstar : Ioc (0 : ℝ) 1 → {v : ↥G.V // v.val ∉ P.D} → ℝ)
    (hu : ∀ ε, cstar ε P.u = 1)
    (hmin : ∀ ε (w : {v : ↥G.V // v.val ∉ P.D} → ℝ), w P.u = 1 →
      networkEnergy G P.D (κ ε) (cstar ε) ≤ networkEnergy G P.D (κ ε) w) :
    ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      gibbsEnergy U.U ε (gq ε) (gq ε) ≤ networkEnergy G P.D (κ ε) (cstar ε) +
        C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) * Real.exp (-δ / ε) ∧
      gibbsEnergy U.U ε (gq ε) (gq ε) ≤
        C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) := by
  classical
  obtain ⟨B, _, _⟩ := exists_clusterBumps N
  choose χ hχ using fun z => LocalSaddle.box_cutoff_exists (N.box z)
  obtain ⟨C, δ, η, hC, hδ, hη, hglue⟩ := glued_trial_energy_error N G B χ hχ
  obtain ⟨_, _, _, _, b, η', _, _, _, _, hb, hη', hcompare⟩ :=
    Network.exact_network_energy_uniform_comparison P N κ hκ
  refine ⟨C + b, δ, min η η', add_pos hC hb, hδ, lt_min hη hη', fun ε hε => ?_⟩
  obtain ⟨cmin, hstart, hminimal, hunique, hrange, _, _⟩ :=
    Network.exists_unique_network_committor G P.D P.targets_subset P.targets_nonempty P.u (κ ε)
      (fun e => LocalSaddle.saddle_conductance_pos (N.box e.val) ε (κ ε e) (hκ ε e))
  have heq : cstar ε = cmin :=
    hunique (cstar ε) (hu ε) (le_antisymm (hmin ε cmin hstart) (hminimal (cstar ε) (hu ε)))
  let c := extendGrounded G P.D (cstar ε)
  have hc (v : ↥G.V) : c v ∈ Icc (0 : ℝ) 1 := by
    unfold c extendGrounded
    split
    · rw [heq]
      exact hrange _
    · exact ⟨le_rfl, zero_le_one⟩
  have hcstart : c P.u.val = 1 := by
    simpa only [c, extendGrounded, dite_eq_left P.u.property] using hu ε
  have hlocal (e : ↥G.E) :=
    (((LocalSaddle.affine_trace_class (N.box e.val)).choose_spec.2.2 ε (κ ε e)).mp (hκ ε e)).1
  choose w gw hw henergy using hlocal
  have htrial (e : ↥G.E) := And.intro (hw e) (And.intro (hκ ε e) (henergy e).symm)
  obtain ⟨⟨gΦ, hΦ⟩, _, htrace, _, _⟩ := glued_trial_memWeightedH1 N G B χ hχ c hc ε w gw
    (κ ε) htrial
  let Φ := gluedTrial N B G c χ (fun e x => LocalSaddle.lifting (N.box e.val) x + w e x)
  have htrace' : ∀ᵐ x ∂volume, ∀ v : ↥G.V, x ∈ A.clusterBalls v.val → Φ x = c v :=
    ae_all_iff.mpr fun v => (ae_restrict_iff' (A.measurableSet_clusterBalls v.val)).mp (htrace v)
  have hadm : IsBallCommittorAdmissible U.U ε (A.ball P.m) (absorbingSet P) Φ gΦ := by
    refine ⟨hΦ, ?_, ?_⟩
    · filter_upwards [htrace'] with x hx hxm
      exact (hx P.u.val (A.mem_clusterBalls.mpr ⟨P.m, P.m_mem, hxm⟩)).trans hcstart
    · filter_upwards [htrace'] with x hx hxb
      rw [absorbingSet_eq_closedBallUnion, mem_closedBallUnion] at hxb
      obtain ⟨m, ⟨v, hv, hmv⟩, hxm⟩ := hxb
      let vertex : ↥G.V := ⟨v, P.targets_subset hv⟩
      exact (hx vertex (A.mem_clusterBalls.mpr ⟨m, hmv, hxm⟩)).trans
        (dite_eq_right (not_not_intro hv))
  have hle := (hq ε).energy_le hadm
  have herr := hglue c hc ε (hε.trans (min_le_left _ _)) w gw (κ ε) htrial gΦ hΦ.1
  rw [networkEnergy_extendGrounded] at herr
  let K := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_pos _).le
  have hupper := hle.trans (sub_le_iff_le_add'.mp ((abs_le.mp herr).2))
  have hnet := ((hcompare ε (hε.trans (min_le_right _ _))).2 (cstar ε) (hu ε) (hmin ε)).2
  change gibbsEnergy U.U ε (gq ε) (gq ε) ≤
      networkEnergy G P.D (κ ε) (cstar ε) + (C + b) * K * Real.exp (-δ / ε) ∧
    gibbsEnergy U.U ε (gq ε) (gq ε) ≤ (C + b) * K
  constructor
  · exact hupper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) hK) (Real.exp_pos _).le))
  · have hexp : Real.exp (-δ / (ε : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ε.property.1.le)
    calc
      _ ≤ networkEnergy G P.D (κ ε) (cstar ε) + C * K * Real.exp (-δ / ε) := hupper
      _ ≤ b * K + C * K := add_le_add hnet (mul_le_of_le_one_right (mul_nonneg hC.le hK) hexp)
      _ = (C + b) * K := by rw [← add_mul, add_comm b C]

end EyringKramer.Multiwell.Comparison

end
