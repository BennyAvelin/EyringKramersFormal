/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import Mathlib.Topology.Connected.PathConnected
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Spectral.Analytic.GaussianBounds
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Topology.ConnectedComponents

/-! # Communication height between distinct minima -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

/-- The infimum of the peak potentials of continuous paths between distinct local minima. -/
def communicationHeight {d : ℕ} {U : MorsePotential d} (m n : Minimum U) (_hne : m ≠ n) : ℝ :=
  sInf (Set.range fun γ : Path m.val n.val => sSup (Set.range fun t => U.U (γ t)))

/-- Communication height is the infimum of peak potentials over all continuous paths. -/
theorem communication_height_eq_infimum {d : ℕ} {U : MorsePotential d}
    (m n : Minimum U) (hne : m ≠ n) :
    communicationHeight m n hne =
      sInf (Set.range fun γ : Path m.val n.val => sSup (Set.range fun t => U.U (γ t))) := by
  rfl

/-- Every path to a different minimum must cross a small sphere with a fixed positive rise. -/
private theorem communication_endpoint_barrier {d : ℕ} {U : MorsePotential d}
    (m n : Minimum U) (hne : m ≠ n) :
    ∃ b : ℝ, U.U m.val < b ∧ ∀ γ : Path m.val n.val,
      b ≤ sSup (Set.range fun t => U.U (γ t)) := by
  have hm : IsLocalMin U.U m.val := by
    simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.val_mem_minima
  have hpos := Geometry.hessian_posDef_of_isLocalMin U m.val hm
  have hess (v : Spectral.Point d) (hv : v ≠ 0) :
      0 < iteratedFDeriv ℝ 2 U.U m.val (fun _ => v) := by
    rw [iteratedFDeriv_two_apply,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth]
    exact hpos.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hv)
  obtain ⟨ρ, κ, hρ, hκ, hlower⟩ :=
    Spectral.Analytic.taylor_lower_at_minimum U.dim_pos U.U
      (U.smooth.of_le (by norm_num)) m.val hm.fderiv_eq_zero hess
  have hdist : 0 < dist n.val m.val :=
    dist_pos.mpr (fun h => hne (Subtype.ext h.symm))
  let r := min ρ (dist n.val m.val / 2)
  have hr : 0 < r := lt_min hρ (half_pos hdist)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrn : r ≤ dist n.val m.val :=
    (min_le_right _ _).trans (half_le_self hdist.le)
  refine ⟨U.U m.val + κ * r ^ 2, lt_add_of_pos_right _ (mul_pos hκ (pow_pos hr 2)), ?_⟩
  intro γ
  have hcont : Continuous (fun t => dist (γ t) m.val) :=
    γ.continuous.dist continuous_const
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hcont
    (show r ∈ Set.Icc (dist (γ 0) m.val) (dist (γ 1) m.val) by
      rw [γ.source, γ.target, dist_self]
      exact ⟨hr.le, hrn⟩)
  change dist (γ t) m.val = r at ht
  have hball : γ t ∈ Metric.closedBall m.val ρ := by
    rw [Metric.mem_closedBall, ht]
    exact hrρ
  have hbound := hlower (γ t) hball
  rw [← dist_eq_norm, ht] at hbound
  exact hbound.trans (le_csSup
    (isCompact_range (U.smooth.continuous.comp γ.continuous)).bddAbove ⟨t, rfl⟩)

/-- The path infimum exceeds both endpoint values and detects strict sublevel connectivity. -/
theorem communication_height_strict_threshold {d : ℕ} {U : MorsePotential d}
    (m n : Minimum U) (hne : m ≠ n) :
    let peaks := Set.range fun γ : Path m.val n.val =>
      sSup (Set.range fun t => U.U (γ t));
    let T := communicationHeight m n hne;
    peaks.Nonempty ∧ BddBelow peaks ∧ U.U m.val < T ∧ U.U n.val < T ∧
      ∀ t : ℝ, let V := {x | U.U x < t};
        (m.val ∈ V ∧ n.val ∈ connectedComponentIn V m.val) ↔ T < t := by
  classical
  dsimp only
  let peaks := Set.range fun γ : Path m.val n.val =>
    sSup (Set.range fun t => U.U (γ t))
  have hnonempty : peaks.Nonempty := ⟨_, ⟨PathConnectedSpace.somePath m.val n.val, rfl⟩⟩
  obtain ⟨bm, hbm, hm⟩ := communication_endpoint_barrier m n hne
  have hlower : ∀ a ∈ peaks, bm ≤ a := by
    rintro a ⟨γ, rfl⟩
    exact hm γ
  have hbounded : BddBelow peaks := ⟨bm, hlower⟩
  have hmT : U.U m.val < communicationHeight m n hne := by
    rw [communication_height_eq_infimum]
    exact hbm.trans_le (le_csInf hnonempty hlower)
  obtain ⟨bn, hbn, hn⟩ := communication_endpoint_barrier n m (Ne.symm hne)
  have hnT : U.U n.val < communicationHeight m n hne := by
    rw [communication_height_eq_infimum]
    apply hbn.trans_le (le_csInf hnonempty ?_)
    rintro a ⟨γ, rfl⟩
    have heq : Set.range (fun t => U.U (γ.symm t)) =
        Set.range (fun t => U.U (γ t)) := by
      rw [Set.range_comp' U.U γ.symm, Set.range_comp' U.U γ, γ.symm_range]
    simpa only [heq] using hn γ.symm
  refine ⟨hnonempty, hbounded, hmT, hnT, ?_⟩
  intro t
  constructor
  · rintro ⟨hmV, hnV⟩
    have hopen : IsOpen {x | U.U x < t} := isOpen_lt U.smooth.continuous continuous_const
    obtain ⟨γ, hγ⟩ := hopen.joinedIn_of_mem_connectedComponentIn hnV
    have hcompact := isCompact_range (U.smooth.continuous.comp γ.continuous)
    obtain ⟨s, hs⟩ := hcompact.sSup_mem (Set.range_nonempty _)
    have hpeak : sSup (Set.range fun r => U.U (γ r)) < t := by
      change U.U (γ s) = sSup (Set.range fun r => U.U (γ r)) at hs
      rw [← hs]
      exact connectedComponentIn_subset _ _ (hγ s)
    rw [communication_height_eq_infimum]
    exact (csInf_le hbounded (Set.mem_range_self γ)).trans_lt hpeak
  · intro ht
    rw [communication_height_eq_infimum] at ht
    obtain ⟨a, ⟨γ, rfl⟩, hγ⟩ := exists_lt_of_csInf_lt hnonempty ht
    have hpath (s : unitInterval) : U.U (γ s) < t :=
      (le_csSup (isCompact_range (U.smooth.continuous.comp γ.continuous)).bddAbove
        (Set.mem_range_self s)).trans_lt hγ
    have hmV : m.val ∈ {x | U.U x < t} := by
      change U.U m.val < t
      have hzero := hpath 0
      rw [γ.source] at hzero
      exact hzero
    refine ⟨hmV, ?_⟩
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
      γ.source_mem_range (Set.range_subset_iff.mpr hpath) γ.target_mem_range

end EyringKramer.Multiwell.Hierarchy

end
