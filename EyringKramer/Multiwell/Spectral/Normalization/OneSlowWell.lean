/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Multiwell.Spectral.Normalization.Analysis
import EyringKramer.Multiwell.Spectral.Normalization.Geometry

/-! # The one-slow-well estimate under a constant potential shift -/

public section

namespace EyringKramer.Multiwell.Spectral.Normalization

set_option linter.unusedVariables false in
/-- Shifting the starting height to zero preserves the analytic time and its
compact-uniform product estimate at the first min–max value. -/
theorem one_slow_statement_shift_iff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u})
    {U' : MorsePotential d} {L' : CommonHeight U'} {G' : ClusterGraph L'} {A' : MinimumBalls L'}
    (P' : ClusterStart G' A') (hU' : U'.U = fun x => U.U x - P.h) (hH' : L'.H = L.H - P.h)
    (hV' : G'.V = G.V) (hmin' : A'.minima = A.minima)
    (hrad' : ∀ (m' : ↥A'.minima) (m : ↥A.minima), m'.val = m.val → A'.radius m' = A.radius m)
    (hD' : P'.D = P.D) (hu' : P'.u.val.val = P.u.val.val) (hh' : P'.h = 0)
    (hB : IsMinimumBallTarget U (absorbingSet P)) (hB' : IsMinimumBallTarget U' (absorbingSet P'))
    (T : Noise → Point d → ℝ) :
    ((∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      ∀ K : Set (Point d), IsCompact K → K ⊆ P.u.val.val →
        ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
          ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
            |minmaxValue A P.D ε 1 * T ε x - 1| ≤ C * Real.exp (-c / ε)) ↔
    ((∀ ε, IsNetworkMeanHittingTime U' hB' ε (T ε)) ∧
      ∀ K : Set (Point d), IsCompact K → K ⊆ P'.u.val.val →
        ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
          ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
            |minmaxValue A' P'.D ε 1 * T ε x - 1| ≤ C * Real.exp (-c / ε)) := by
  let em : ↥A.minima ≃ ↥A'.minima := Equiv.subtypeEquivRight fun m => by rw [hmin']
  have hm (m : ↥A.minima) : (em m).val = m.val := rfl
  have hr (m : ↥A.minima) : A'.radius (em m) = A.radius m := hrad' (em m) m (hm m)
  obtain ⟨Pshift, _, hDshift, _, _, hBshift⟩ :=
    exists_shifted_start P.h U' hU' L' hH' A A' em hm hr G G' hV' P
  have htarget : absorbingSet P' = absorbingSet P :=
    (congrArg (targetSet A') (hD'.trans hDshift.symm)).trans hBshift
  obtain ⟨_, htime⟩ := shifted_analytic_time P.h U' hU' (absorbingSet P) hB
  have htime' (ε : Noise) :
      IsNetworkMeanHittingTime U' hB' ε (T ε) ↔ IsNetworkMeanHittingTime U hB ε (T ε) := by
    revert hB'
    generalize absorbingSet P' = B' at htarget ⊢
    subst B'
    intro hB'
    exact htime ε (T ε)
  have hminmax (ε : Noise) : minmaxValue A' P'.D ε 1 = minmaxValue A P.D ε 1 := by
    rw [hD']
    obtain ⟨_, _, _, _, _, _, _, heq⟩ := shifted_minmax P.h U' hU' L' hH' A A' em hm hr P.D ε
    exact heq 1
  simp only [htime', hu', hminmax]

end EyringKramer.Multiwell.Spectral.Normalization
