/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TargetDomain
import EyringKramer.Multiwell.Comparison.ClusterBalls
import EyringKramer.Multiwell.Comparison.SmoothUpTo
import EyringKramer.Multiwell.Analytic.BoundedDirichlet
import EyringKramer.Multiwell.Analytic.Coercivity
import EyringKramer.Multiwell.Analytic.Pointwise
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import Mathlib.Topology.Piecewise

/-! # The auxiliary Poisson solution on a perforated target cut -/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

private theorem perforated_target_subset_allBalls_compl {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L}
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : IsCluster L v) (t : ℝ) (htH : t < L.H) :
    perforatedTarget A v t ⊆ A.allBallsᶜ := by
  intro x hx hxA
  obtain ⟨m, hxm⟩ := A.mem_allBalls.mp hxA
  have hm := (A.mem_minima m.val).mp m.property
  -- The spectral argument is adapted from Geometry.Neighborhoods (Apache-2.0).
  have hne : U.U m.val ≠ L.H := by
    intro heq
    let z : HeightSaddle L := ⟨m.val, hm.fderiv_eq_zero, heq⟩
    obtain ⟨hlam, hunit, heig, _⟩ := Geometry.height_saddle_axis_spec z
    have hpd := Geometry.hessian_posDef_of_isLocalMin U m.val hm
    have he0 : WithLp.ofLp z.axis ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).not.mpr (norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero))
    have hpositive := hpd.dotProduct_mulVec_pos he0
    rw [heig, dotProduct_smul, smul_eq_mul, star_trivial] at hpositive
    have hee : WithLp.ofLp z.axis ⬝ᵥ WithLp.ofLp z.axis = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hunit, one_pow]
        using real_inner_self_eq_norm_sq z.axis
    rw [hee, mul_one] at hpositive
    exact (not_lt_of_ge hlam.le) (neg_pos.mp hpositive)
  rcases lt_or_gt_of_ne hne with hmH | hHm
  · exact hx.2 (mem_clusterBalls_of_mem_ball_of_lt_height hv hmH hx.1.1 hxm)
  · exact (not_lt_of_ge (htH.trans (A.above m hHm hxm)).le) hx.1.2

private theorem exists_zero_extended_poisson {d : ℕ} (U : MorsePotential d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : Analytic.IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      Analytic.IsZeroDirichletPoisson U.U D ε w ∧
      Poisson.SmoothUpTo w D (frontier D) := by
  classical
  obtain ⟨_, _, _, v, _, hv, hvup, hvbd, hveq⟩ :=
    Analytic.bounded_dirichlet_exists_unique U ε ⟨D, hD.1⟩ hD 0 (fun _ => 1)
      contDiffOn_const contDiffOn_const
  have hvcl : ContinuousOn v (closure D) := by
    refine continuousOn_of_locally_continuousOn fun x hx => ?_
    by_cases hxD : x ∈ D
    · exact ⟨D, hD.1, hxD, hv.continuousOn.mono inter_subset_right⟩
    obtain ⟨O, hO, hxO, q, hq, heq⟩ :=
      hvup x ⟨hx, hD.1.interior_eq.symm ▸ hxD⟩
    rw [← closure_eq_self_union_frontier] at heq
    exact ⟨O, hO, hxO, (hq.continuousOn.mono inter_subset_right).congr
      (fun _ hy => (heq ⟨hy.2, hy.1⟩).symm)⟩
  let w := D.indicator v
  have hwd : EqOn w v D := fun _ hx => indicator_of_mem hx v
  have hwcl : EqOn w v (closure D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact hwd hxD
    · rw [show w x = 0 from indicator_of_notMem hxD v,
        hvbd ⟨hx, hD.1.interior_eq.symm ▸ hxD⟩]
      rfl
  have hwc : Continuous w :=
    continuous_piecewise (fun x hx => hvbd hx) hvcl continuousOn_const
  refine ⟨w, ⟨hwc, fun x hx => indicator_of_notMem hx v,
    (hv.of_le (by simp)).congr hwd, ?_⟩, ?_⟩
  · intro x hx
    have he := hwd.eventuallyEq_of_mem (hD.1.mem_nhds hx)
    rw [gibbsGenerator, (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
      he.gradient_eq]
    exact hveq x hx
  · exact hvup.congr_closure hwcl.symm

/-- One zero-extended solution family has every positive exponential bound, since it vanishes
on the balls at all minima and the corresponding height increment is zero. -/
theorem exists_target_poisson_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (t : ℝ) (hst : N.s < t) (htH : t < L.H)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : v ∈ P.D) :
    ∃ W : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ ε, Analytic.IsZeroDirichletPoisson U.U (perforatedTarget A v t) ε (W ε) ∧
        EqOn (W ε) 0 A.allBalls ∧
        Poisson.SmoothUpTo (W ε) (perforatedTarget A v t)
          (frontier (perforatedTarget A v t)) ∧ ∀ x, 0 ≤ W ε x) ∧
      ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
        ∀ x ∈ perforatedTarget A v t, W ε x ≤ C * Real.exp (β / ε) := by
  classical
  let D := perforatedTarget A v t
  have hD := (smooth_perforated_target_cut P N t hst htH v hv).2.2.2.1
  have hDX : D ⊆ A.allBallsᶜ :=
    perforated_target_subset_allBalls_compl v (G.vertex_cluster v (P.targets_subset hv)) t htH
  have hB : IsMinimumBallTarget U A.allBalls := by
    refine ⟨A.minima, A.radius, ⟨P.m.val, P.m.property⟩,
      fun m => ⟨(A.mem_minima m.val).mp m.property, A.radius_pos m⟩, A.disjoint, ?_⟩
    ext x
    simp only [MinimumBalls.allBalls, closedBallUnion, mem_iUnion, mem_univ, exists_true_left]
  have hF : ∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ),
      (∀ m, 0 < r m) ∧
      (Pairwise fun m n : ↥M => Disjoint (Metric.ball m.val (r m))
        (Metric.ball n.val (r n))) ∧ A.allBalls = closedBallUnion Subtype.val r univ :=
    ⟨A.minima, A.radius, A.radius_pos,
      fun _ _ hmn => (A.disjoint hmn).mono
        Metric.ball_subset_closedBall Metric.ball_subset_closedBall, rfl⟩
  have hpath := Analytic.has_height_increment_all_balls U A.allBalls (fun m hm => by
    let n : ↥A.minima := ⟨m, (A.mem_minima m).mpr hm⟩
    exact interior_maximal (show Metric.ball m (A.radius n) ⊆ A.allBalls from
      fun _ hx => A.mem_allBalls.mpr ⟨n, Metric.ball_subset_closedBall hx⟩)
      Metric.isOpen_ball (Metric.mem_ball_self (A.radius_pos n)))
  choose W hW using fun ε => exists_zero_extended_poisson U D hD ε
  have hzero (ε) : EqOn (W ε) 0 A.allBalls := by
    intro x hx
    exact (hW ε).1.2.1 (fun hxD => hDX hxD hx)
  have hpower (ε) := Analytic.zero_dirichlet_poisson_power_energy U A.allBalls hB
    D A.allBalls hD hDX ε (W ε) (hW ε).1 (ae_of_all _ fun x hx => hzero ε hx)
  refine ⟨W, fun ε => ⟨(hW ε).1, hzero ε, (hW ε).2, (hpower ε).1⟩, ?_⟩
  intro β hβ
  obtain ⟨C, hC, hbound⟩ := Analytic.zero_dirichlet_poisson_compact_le U
    A.allBalls hB A.allBalls hF 0 le_rfl hpath (closure D) hD.2.1.isCompact_closure β hβ
  refine ⟨C, hC, fun ε x hx => ?_⟩
  have hH1 : MemWeightedH1ZeroOn U.U ε A.allBalls (W ε) (D.indicator (gradient (W ε))) := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, sub_self,
      Real.rpow_zero, mul_one, one_smul] using ((hpower ε).2 2 le_rfl).1
  simpa only [zero_add] using hbound D hD hDX ε (W ε) _ (hW ε).1 hH1 x (subset_closure hx)

end EyringKramer.Multiwell.Comparison

end
