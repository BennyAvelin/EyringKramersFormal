/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.LoadObjects
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.Variational
import EyringKramer.Multiwell.Comparison.TargetDomain
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Geometry.Targets

/-! # The potential gap on the closed load remainder -/

public noncomputable section

open Filter MeasureTheory Set Topology

namespace EyringKramer.Multiwell.Comparison

private theorem load_remainder_pointwise_gap {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (t : ℝ) (hht : P.h < t)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ loadRemainder P t) : P.h < U.U x := by
  classical
  by_contra h
  have hxh : U.U x ≤ P.h := le_of_not_gt h
  have hxH : U.U x < L.H := hxh.trans_lt P.h_lt_H
  let C := connectedComponentIn {y | U.U y < L.H} x
  have hxC : x ∈ C := mem_connectedComponentIn hxH
  have hopen : IsOpen C := (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  have hnotarget : ∀ y ∈ C, ∀ v ∈ P.D, y ∉ v := by
    intro y hy v hv hyv
    obtain ⟨a, _, hva⟩ := G.vertex_cluster v (P.targets_subset hv)
    have hvC : v = C := by
      exact hva.trans ((connectedComponentIn_eq (hva ▸ hyv)).trans
        (connectedComponentIn_eq hy).symm)
    have hxv : x ∈ targetCut U v t := ⟨hvC.symm ▸ hxC, hxh.trans_lt hht⟩
    exact hx (Or.inl (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hxv⟩⟩))
  obtain ⟨m, hm, hlocal, hmin⟩ :=
    (Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U)
      L.H x hxH).2.2.1
  let a : ↥A.minima := ⟨m, (A.mem_minima m).mpr hlocal⟩
  have hmh : P.h ≤ U.U m := P.nontarget_depth a (hnotarget m hm)
  have hlower : ∀ y ∈ C, P.h ≤ U.U y :=
    fun y hy => hmh.trans (hmin y (subset_closure hy))
  have hxeq : U.U x = P.h := le_antisymm hxh (hlower x hxC)
  have hxlocal : IsLocalMin U.U x :=
    (show IsMinOn U.U C x from fun y hy => hxeq ▸ hlower y hy).isLocalMin
      (hopen.mem_nhds hxC)
  let b : ↥A.minima := ⟨x, (A.mem_minima x).mpr hxlocal⟩
  obtain ⟨v, hv, hxv⟩ := P.depth_in_component b (hnotarget x hxC) hxeq
  let w : {v : ↥G.V // v.val ∉ P.D} :=
    ⟨⟨v, hv⟩, fun hvD => hnotarget x hxC v hvD hxv⟩
  have hball : A.ball b ⊆ A.clusterBalls v :=
    fun y hy => A.mem_clusterBalls.mpr ⟨b, hxv, hy⟩
  have hxball : x ∈ interior (A.ball b) :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (A.radius_pos b))
  exact hx (Or.inr (mem_iUnion.mpr ⟨w, interior_mono hball hxball⟩))

private theorem load_remainder_closed_and_minimum {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h) (t : ℝ)
    (hst : N.s < t) (htH : t < L.H) :
    IsClosed (loadRemainder P t) ∧
      ∃ m ∈ loadRemainder P t, IsMinOn U.U (loadRemainder P t) m := by
  classical
  have hclosed : IsClosed (loadRemainder P t) := by
    apply IsOpen.isClosed_compl
    exact (isOpen_iUnion fun v => isOpen_iUnion fun hv =>
      (smooth_perforated_target_cut P N t hst htH v hv).1.1).union
        (isOpen_iUnion fun _ => isOpen_interior)
  have hcompact := (Geometry.isCompact_sublevel U L.H).union A.isCompact_allBalls
  let : Nonempty (Fin d) := ⟨⟨0, U.dim_pos⟩⟩
  obtain ⟨x, hx⟩ := nonempty_compl.mpr (show
      {y | U.U y ≤ L.H} ∪ A.allBalls ≠ univ from fun heq =>
    NormedSpace.unbounded_univ ℝ _ (heq ▸ hcompact.isBounded))
  have hxR : x ∈ loadRemainder P t := by
    rintro (htarget | hfree)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp htarget
      obtain ⟨_, hxv⟩ := mem_iUnion.mp hv
      exact hx (Or.inl (hxv.2.le.trans htH.le))
    · obtain ⟨v, hxv⟩ := mem_iUnion.mp hfree
      obtain ⟨m, _, hxm⟩ := A.mem_clusterBalls.mp (interior_subset hxv)
      exact hx (Or.inr (A.mem_allBalls.mpr ⟨m, hxm⟩))
  refine ⟨hclosed, U.smooth.continuous.continuousOn.exists_isMinOn' hclosed hxR ?_⟩
  have hout : ∀ᶠ y in cocompact (EuclideanSpace ℝ (Fin d)), ¬ U.U y ≤ U.U x :=
    (Geometry.isCompact_sublevel U (U.U x)).compl_mem_cocompact
  filter_upwards [hout.filter_mono inf_le_left] with y hy
  exact le_of_not_ge hy

/-- Properness turns the pointwise gap on the closed remainder into a uniform gap.
The committor range and the Gibbs tail bound then control its load. -/
theorem committor_load_remainder_gap {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h) (t : ℝ)
    (hst : N.s < t) (htH : t < L.H)
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε)) :
    IsClosed (loadRemainder P t) ∧ P.h < sInf (U.U '' loadRemainder P t) ∧
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1,
        (∫ x in loadRemainder P t, q ε x ∂(gibbs U.U ε)) ≤
          C * Real.exp (-(P.h + δ) / ε) := by
  classical
  obtain ⟨hclosed, m, hm, hmin⟩ := load_remainder_closed_and_minimum P N t hst htH
  have hgap := load_remainder_pointwise_gap P t (N.above_h.trans hst) m hm
  have hbelow : BddBelow (U.U '' loadRemainder P t) := by
    refine ⟨U.U m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  have hinf : sInf (U.U '' loadRemainder P t) = U.U m :=
    le_antisymm (csInf_le hbelow (mem_image_of_mem U.U hm))
      (le_csInf ⟨U.U m, mem_image_of_mem U.U hm⟩ (by
        rintro _ ⟨x, hx, rfl⟩
        exact hmin hx))
  have hdisj : Disjoint (A.ball P.m) (absorbingSet P) := by
    apply disjoint_left.mpr
    intro x hxm hxB
    rw [absorbingSet_eq_closedBallUnion] at hxB
    obtain ⟨a, ⟨v, hv, hav⟩, hxa⟩ := mem_closedBallUnion.mp hxB
    have hne : P.m ≠ a := by
      intro heq
      have hmv : P.m.val ∈ v := heq ▸ hav
      obtain ⟨b, _, hub⟩ := G.vertex_cluster P.u.val.val P.u.val.property
      obtain ⟨c, _, hvc⟩ := G.vertex_cluster v (P.targets_subset hv)
      have huv : P.u.val.val = v :=
        (hub.trans (connectedComponentIn_eq (hub ▸ P.m_mem))).trans
          (hvc.trans (connectedComponentIn_eq (hvc ▸ hmv))).symm
      exact P.u.property (huv.symm ▸ hv)
    exact disjoint_left.mp (A.disjoint hne) hxm hxa
  let C := max (Real.exp (U.U m) * (∫ x, Real.exp (-U.U x))) 1
  refine ⟨hclosed, hinf ▸ hgap, C, U.U m - P.h,
    zero_lt_one.trans_le (le_max_right _ _), sub_pos.mpr hgap, fun ε => ?_⟩
  have htail := (Analytic.gibbs_tailmass_le U).2 ε (loadRemainder P t)
    hclosed.measurableSet (U.U m) (fun x hx => hmin hx)
  have hfinite : gibbs U.U ε (loadRemainder P t) < ⊤ :=
    htail.trans_lt ENNReal.ofReal_lt_top
  suffices hunit : ∀ᵐ x ∂volume, q ε x ∈ Icc (0 : ℝ) 1 by
    have hnorm : ∀ᵐ x ∂gibbs U.U ε, ‖q ε x‖ ≤ 1 := by
      filter_upwards [gibbs_absolutelyContinuous U.U ε hunit] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    calc
      (∫ x in loadRemainder P t, q ε x ∂gibbs U.U ε) ≤
          ‖∫ x in loadRemainder P t, q ε x ∂gibbs U.U ε‖ := le_abs_self _
      _ ≤ 1 * (gibbs U.U ε).real (loadRemainder P t) :=
        norm_setIntegral_le_of_norm_le_const_ae hfinite (ae_restrict_of_ae hnorm)
      _ ≤ Real.exp (U.U m) * (∫ x, Real.exp (-U.U x)) * Real.exp (-U.U m / ε) := by
        rw [one_mul, Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      _ ≤ C * Real.exp (-(P.h + (U.U m - P.h)) / ε) := by
        rw [add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact Analytic.committor_ae_mem_unit_interval U P.m.val (A.radius P.m)
    (A.radius_pos P.m) (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P)
    hdisj ε (q ε) (gq ε) (hq ε)

end EyringKramer.Multiwell.Comparison

end
