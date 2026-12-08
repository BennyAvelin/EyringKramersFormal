/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Multiwell.Analytic.DirichletData
import EyringKramer.Multiwell.Analytic.BoundedDirichlet
import EyringKramer.Multiwell.Analytic.Exhaustion
import EyringKramer.Multiwell.Analytic.ExteriorRegularity
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.Foundations.FrozenBridges
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.OpenPos

/-! # The variational Poisson solution as the least nonnegative classical time -/

public section

open Filter MeasureTheory Metric Set TopologicalSpace

namespace EyringKramer.Multiwell.Analytic

/-- The continuous representative of the variational Poisson solution lies below every
nonnegative classical solution. This generalizes the bounded exhaustion argument in
`EyringKramer.Poisson.weak_poisson_minimal`. -/
theorem variational_poisson_le_classical {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U B ε T g) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, v =ᵐ[volume] T ∧ Continuous v ∧
      ∀ z : EuclideanSpace ℝ (Fin d) → ℝ, Continuous z → EqOn z 0 B → ContDiffOn ℝ 2 z Bᶜ →
        (∀ x ∈ Bᶜ, -gibbsGenerator U.U ε z x = 1) → (∀ x, 0 ≤ z x) →
        ∀ x, v x ≤ z x := by
  obtain ⟨v, R₀, _, hvT, hv, _, _, _, w, _, hw, _, hlim, _⟩ :=
    variational_poisson_bounded_exhaustion U B hB ε T g hT
  obtain ⟨M, r, _, _, _, hBalls⟩ := isMinimumBallTarget_iff.mp hB
  have hClosed : IsClosed B :=
    hBalls.symm ▸ (isCompact_closedBallUnion (ι := ↥M) Subtype.val r univ).isClosed
  refine ⟨v, hvT, hv, ?_⟩
  intro z hzc _ hzs hze hz0 x
  apply le_of_tendsto (hlim x)
  filter_upwards [eventually_ge_atTop R₀] with R hR
  let D := ball (0 : EuclideanSpace ℝ (Fin d)) R \ B
  obtain ⟨hwc, hw0, hws, hwe⟩ := (hw R hR).1
  by_cases hx : x ∈ D
  · have hOpen : IsOpen D := isOpen_ball.sdiff hClosed
    have hBounded : Bornology.IsBounded D := isBounded_ball.subset sdiff_subset
    have hDrift := hBounded.isCompact_closure.exists_bound_of_continuousOn
      (U.smooth.continuous_gradient (by simp)).continuousOn
    refine classical_gibbs_comparison U.dim_pos D hOpen ⟨x, hx⟩ hBounded ε ε.property.1
      U.U (w R) z hDrift hws (hzs.mono fun _ hy => hy.2) hwc.continuousOn hzc.continuousOn
      ?_ ?_ x hx
    · intro y hy
      change gibbsGenerator U.U ε z y ≤ gibbsGenerator U.U ε (w R) y
      exact le_of_eq (neg_injective ((hze y hy.2).trans (hwe y hy).symm))
    · intro y hy
      rw [hOpen.frontier_eq] at hy
      rw [hw0 hy.2]
      exact hz0 y
  · rw [hw0 hx]
    exact hz0 x

/-- A variational Poisson solution has a representative that is the least nonnegative
classical solution with zero target data, as required by the analytic time predicate. -/
theorem variational_poisson_is_network_time {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U B ε T g) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, v =ᵐ[volume] T ∧
      IsNetworkMeanHittingTime U hB ε v := by
  obtain ⟨v, hvT, hv, hvB, hvs, _, hve⟩ :=
    variational_poisson_exists_classical U B hB ε T g hT
  obtain ⟨w, hwT, hw, hleast⟩ := variational_poisson_le_classical U B hB ε T g hT
  have hwv : w = v := Measure.eq_of_ae_eq (hwT.trans hvT.symm) hw hv
  subst w
  have hv0 : ∀ x, 0 ≤ v x := by
    apply (continuous_const.ae_le_iff_le volume hv).mp
    filter_upwards [hvT, variational_poisson_nonneg U B hB ε T g hT] with x hx hnonneg
    exact hx.symm ▸ hnonneg
  refine ⟨v, hvT, (isNetworkMeanHittingTime_iff hB ε v).mpr
    ⟨⟨hv, hvB, hvs.of_le (by simp), ?_, hv0⟩, ?_⟩⟩
  · intro x hx
    exact neg_eq_iff_eq_neg.mp (hve x hx)
  · rintro z ⟨hzc, hzB, hzs, hze, hz0⟩
    exact hleast z hzc hzB hzs (fun x hx => neg_eq_iff_eq_neg.mpr (hze x hx)) hz0

/-- At each positive noise at most one, the exterior Poisson problem has a unique least
nonnegative classical solution with zero target data. -/
theorem network_mean_hitting_time_existsUnique {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    ∃! T, IsNetworkMeanHittingTime U hB ε T := by
  obtain ⟨J, hJ, _⟩ := variational_poisson_existsUnique U B hB ε
  obtain ⟨T, _, hT⟩ := variational_poisson_is_network_time U B hB ε
    (jetValue J.val) (jetGradient J.val) hJ
  refine ⟨T, hT, ?_⟩
  intro S hS
  have hT' := (isNetworkMeanHittingTime_iff hB ε T).mp hT
  have hS' := (isNetworkMeanHittingTime_iff hB ε S).mp hS
  exact funext fun x => le_antisymm (hS'.2 T hT'.1 x) (hT'.2 S hS'.1 x)

end EyringKramer.Multiwell.Analytic

end
