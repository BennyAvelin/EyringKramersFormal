/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TargetDomain
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Analytic.BoundedDirichlet
import EyringKramer.Multiwell.Analytic.ExteriorRegularity
import EyringKramer.Multiwell.Analytic.ExteriorWeakEquation
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Geometry.Targets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Frontier

/-! # Harmonic majorants on perforated target cuts -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped Distributions RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ}

-- Extend the homogeneous Gibbs equation from compactly supported tests to zero-trace tests.
private theorem harmonic_pairing {D : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} {w : W1p volume D 2}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp (fun x => energyIntegrand (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0)
      ⊤ (volume.restrict (D : Set _)))
    (hwg : W1p.gradient w =ᵐ[volume.restrict (D : Set _)] g)
    (hw : Poisson.IsWeakEllipticSolution D a 0 u g) (z : W1p0 volume D 2) :
    energyFormH1 (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 w
      (z : W1p volume D 2) = 0 := by
  apply forall_energyFormH1_eq_zero_of_forall_testFunction hcoeff _ z
  intro φ
  change energyFormH1 (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 w
    (W1p.ofTestFunctionₗ volume D 2 φ) = 0
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc
    _ = ∫ x in D, a x * ⟪g x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫ := by
      apply integral_congr_ae
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hwg] with x hx hg
      rw [W1p.gradient_ofTestFunctionₗ, hx, hg, matrixBilinearForm_smul_one_apply]
      rfl
    _ = 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using
        hw.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset

/-- On the full perforated cut, the harmonic function with data zero on the balls and one
on the outer frontier bounds the continuum committor almost everywhere. -/
theorem exists_target_harmonic_majorant {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (t : ℝ) (hst : N.s < t) (htH : t < L.H)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : v ∈ P.D) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) q gq) :
    ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
      (ContinuousOn p (closure (perforatedTarget A v t)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) p (perforatedTarget A v t) ∧
        Poisson.SmoothUpTo p (perforatedTarget A v t) (frontier (perforatedTarget A v t)) ∧
        EqOn p 0 (frontier (A.clusterBalls v)) ∧ EqOn p 1 (frontier (targetCut U v t)) ∧
        (∀ x ∈ perforatedTarget A v t, gibbsGenerator U.U ε p x = 0)) ∧
      (∀ᵐ x ∂volume, x ∈ perforatedTarget A v t → 0 ≤ q x ∧ q x ≤ p x) := by
  classical
  let X := EuclideanSpace ℝ (Fin d)
  obtain ⟨hQ, hlevel, hballs, hD, hDB⟩ := smooth_perforated_target_cut P N t hst htH v hv
  let D : Opens X := ⟨perforatedTarget A v t, hD.1⟩
  have hfront : frontier (D : Set X) =
      frontier (targetCut U v t) ∪ frontier (A.clusterBalls v) :=
    hQ.1.frontier_sdiff_of_isClosed (A.isClosed_clusterBalls v) hballs
  let b : X → ℝ := fun x => Real.smoothTransition ((U.U x - N.s) / (t - N.s))
  have hb : ContDiff ℝ (⊤ : ℕ∞) b :=
    Real.smoothTransition.contDiff.comp ((U.smooth.sub contDiff_const).div_const _)
  have hb1 : EqOn b 1 (frontier (targetCut U v t)) := by
    intro x hx
    have hxt : U.U x = t := hlevel hx
    change Real.smoothTransition ((U.U x - N.s) / (t - N.s)) = 1
    rw [hxt, div_self (sub_ne_zero.mpr hst.ne.symm), Real.smoothTransition.one]
  have hb0 : EqOn b 0 (frontier (A.clusterBalls v)) := by
    intro x hx
    have hxB := (A.isClosed_clusterBalls v).closure_eq ▸ hx.1
    obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hxB
    obtain ⟨y, _, hvC⟩ := G.vertex_cluster v (P.targets_subset hv)
    have hmH : U.U m.val < L.H := connectedComponentIn_subset _ _ (hvC ▸ hm)
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (N.above_balls m hmH hxm).le)
        (sub_pos.mpr hst).le)
  obtain ⟨w, hw, -, p, hpw, hp, hpup, hpbd, hpL⟩ :=
    Analytic.bounded_dirichlet_exists_unique U ε D hD b 0 hb.contDiffOn contDiffOn_const
  have hpcl : ContinuousOn p (closure (D : Set X)) := by
    refine continuousOn_of_locally_continuousOn fun x hx => ?_
    by_cases hxD : x ∈ D
    · exact ⟨D, D.isOpen, hxD, hp.continuousOn.mono inter_subset_right⟩
    obtain ⟨O, hO, hxO, f, hf, heq⟩ := hpup x ⟨hx, D.isOpen.interior_eq.symm ▸ hxD⟩
    rw [← closure_eq_self_union_frontier] at heq
    exact ⟨O, hO, hxO, (hf.continuousOn.mono inter_subset_right).congr
      (fun _ hy => (heq ⟨hy.2, hy.1⟩).symm)⟩
  have hp0 : EqOn p 0 (frontier (A.clusterBalls v)) := fun _ hx =>
    (hpbd (hfront.symm ▸ Or.inr hx)).trans (hb0 hx)
  have hp1 : EqOn p 1 (frontier (targetCut U v t)) := fun _ hx =>
    (hpbd (hfront.symm ▸ Or.inl hx)).trans (hb1 hx)
  refine ⟨p, ⟨hpcl, hp, hpup, hp0, hp1, fun x hx => neg_eq_zero.mp (hpL x hx)⟩, ?_⟩
  -- A target cluster cannot meet the starting cluster, including its whole starting ball.
  have hstartDisj (v' : Set X) (hv' : v' ∈ P.D) : Disjoint P.u.val.val v' := by
    apply disjoint_left.mpr
    intro x hxu hxv
    obtain ⟨y, _, hu⟩ := G.vertex_cluster P.u.val.val P.u.val.property
    obtain ⟨z, _, hv'C⟩ := G.vertex_cluster v' (P.targets_subset hv')
    have heq : P.u.val.val = v' := by
      calc
        P.u.val.val = connectedComponentIn {y | U.U y < L.H} x :=
          hu.trans (connectedComponentIn_eq (hu ▸ hxu))
        _ = v' := (hv'C.trans (connectedComponentIn_eq (hv'C ▸ hxv))).symm
    exact P.u.property (heq.symm ▸ hv')
  have hmH : U.U P.m.val < L.H := P.m_height.trans_lt P.h_lt_H
  have hstartBall : A.ball P.m ⊆ P.u.val.val := by
    obtain ⟨y, _, hu⟩ := G.vertex_cluster P.u.val.val P.u.val.property
    rw [hu, connectedComponentIn_eq (hu ▸ P.m_mem)]
    exact A.below P.m hmH
  have hB := Geometry.absorbingSet_isMinimumBallTarget P
  have hAB : Disjoint (A.ball P.m) (absorbingSet P) := by
    rw [absorbingSet_eq_closedBallUnion]
    refine disjoint_left.mpr fun x hx hb => ?_
    obtain ⟨m, ⟨v', hv', hm⟩, hxm⟩ := mem_closedBallUnion.mp hb
    have hne : m ≠ P.m := by
      intro he
      exact disjoint_left.mp (hstartDisj v' hv') P.m_mem (he ▸ hm)
    exact disjoint_left.mp (A.disjoint hne) hxm hx
  have hDext : (D : Set X) ⊆ (A.ball P.m ∪ absorbingSet P)ᶜ := by
    intro x hx hxAB
    rcases hxAB with hxA | hxB
    · exact disjoint_left.mp (hstartDisj v hv) (hstartBall hxA) hx.1.1
    · exact disjoint_left.mp hDB hx hxB
  have hDball : frontier (A.clusterBalls v) ⊆ absorbingSet P := by
    intro x hx
    have hxB : x ∈ A.clusterBalls v := (A.isClosed_clusterBalls v).closure_eq ▸ hx.1
    obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hxB
    rw [absorbingSet_eq_closedBallUnion]
    exact mem_closedBallUnion.mpr ⟨m, ⟨v, hv, hm⟩, hxm⟩
  obtain ⟨q₀, g₀, hq₀, hstat, huniq⟩ := Analytic.committor_exists_unique U P.m.val
    (A.radius P.m) (A.radius_pos P.m) (absorbingSet P) hB hAB ε
  have hqq := (huniq q gq hq).1
  have hunit := Analytic.committor_ae_mem_unit_interval U P.m.val (A.radius P.m) (A.radius_pos P.m)
    (absorbingSet P) hB hAB ε q₀ g₀ hq₀
  obtain ⟨r, hrq, hrc, -, hrB, -, -, -⟩ := Analytic.committor_exists_classical U P.m.val
    (A.radius P.m) (A.radius_pos P.m) (absorbingSet P) hB hAB ε q₀ g₀ hq₀
  have hrOne : ∀ x, r x ≤ 1 := by
    have hae : r ≤ᵐ[volume.restrict (univ : Set X)] (fun _ => 1) := by
      rw [Measure.restrict_univ]
      filter_upwards [hunit, hrq] with x hx he
      exact he.trans_le hx.2
    exact fun x =>
      hrc.continuousOn.le_of_ae_le isOpen_univ continuousOn_const hae x (mem_univ x)
  have hK := hD.2.1.isCompact_closure
  let a : X → ℝ := fun x => (ε : ℝ) * gibbsDensity U.U ε x
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have ha : Continuous a := continuous_const.mul hρ
  have hqD : Poisson.IsWeakEllipticSolution D a 0 q₀ g₀ := by
    have he := Analytic.weak_elliptic_exterior (W := D) U.smooth
      hq₀.isBallCommittorAdmissible.1 0 (fun φ k hk => by
        rw [zero_mul]
        exact hstat φ k ⟨hk.1, hk.2.mono fun _ hz hx => hz (fun hxD => hDext hxD hx)⟩)
    simpa only [zero_mul, ← Pi.zero_def] using he
  have hqLp := hq₀.isBallCommittorAdmissible.1
  have hqInt {Y : Type} [NormedAddCommGroup Y] {f : X → Y}
      (hf : MemLp f 2 (gibbs U.U ε)) : MemLp f 2 (volume.restrict (D : Set X)) := by
    rw [gibbs_eq_withDensity] at hf
    exact (memLp_restrict_of_memLp_withDensity hK hρ.continuousOn
      (fun x _ => gibbsDensity_pos U.U ε x) hf).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  obtain ⟨u, huq, hug⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    (hqInt hqLp.2.1) (hqInt hqLp.2.2) hqD.1.1
  obtain ⟨c, hc, hlow⟩ := hK.exists_forall_le' ha.continuousOn
    (fun x _ => mul_pos ε.property.1 (gibbsDensity_pos U.U ε x))
  obtain ⟨C, hupp⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hell : ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ D, c ≤ a x ∧ a x ≤ C :=
    ⟨c, C, hc, fun x hx => ⟨hlow x (subset_closure hx),
      (le_abs_self (a x)).trans (hupp x (subset_closure hx))⟩⟩
  obtain ⟨hcompare, htrace⟩ :=
    Analytic.weak_gibbs_comparison U.dim_pos D hD.2.1 U.U U.smooth.continuous.measurable ε hell
  obtain ⟨T, hT, hpos⟩ := htrace hD
  have hur := huq.trans (ae_restrict_of_ae hrq.symm)
  have htraceLe : ∀ᵐ x ∂(μHE[d - 1] : Measure X).restrict (frontier (D : Set X)),
      T u x ≤ T w x := by
    have hbd : ∀ x ∈ frontier (D : Set X), r x ≤ p x := by
      intro x hx
      rcases hfront ▸ hx with hxQ | hxB
      · rw [hp1 hxQ]
        exact hrOne x
      · rw [hp0 hxB, hrB (hDball hxB)]
    filter_upwards [hT u r hrc.continuousOn hur, hT w p hpcl hpw.symm,
      ae_restrict_of_forall_mem isClosed_frontier.measurableSet hbd] with x hx hy hz
    rw [hx, hy]
    exact hz
  have hpweak : Poisson.IsWeakEllipticSolution D a 0 (W1p.value w) (W1p.gradient w) := by
    simpa only [Pi.zero_apply, zero_mul, ← Pi.zero_def] using hw.1
  let M : X → Matrix (Fin d) (Fin d) ℝ := fun x => a x • 1
  have hM : Continuous M := ha.smul continuous_const
  have hcoeff := memLp_energyIntegrand_of_continuousOn (mu := volume) (Omega := D)
    (a := M) (b := 0) (c := 0) hK hM.continuousOn continuousOn_const continuousOn_const
  have hle := (hcompare u w (hpos u w htraceLe) (fun z _ => by
    have hz : energyFormH1 M 0 0 (u - w) (z : W1p volume D 2) = 0 := by
      rw [energyFormH1_sub_left hcoeff, harmonic_pairing hcoeff hug hqD z,
        harmonic_pairing hcoeff Filter.EventuallyEq.rfl hpweak z, sub_zero]
    apply le_of_eq
    calc
      _ = energyFormH1 M 0 0 (u - w) (z : W1p volume D 2) := by
        rw [energyFormH1_zero_zero_eq_setIntegral]
        apply integral_congr_ae
        filter_upwards [W1p.gradient_sub_ae u w] with x hx
        change W1p.gradient (u - w) x = W1p.gradient u x - W1p.gradient w x at hx
        simp only [M, a, matrixBilinearForm_smul_one_apply, hx,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = 0 := hz)).1
  have hlep : ∀ᵐ x ∂volume.restrict (D : Set X), q₀ x ≤ p x := by
    filter_upwards [hle, huq, hpw] with x hx hxq hxp
    rwa [hxq, ← hxp] at hx
  filter_upwards [hqq, hunit, ae_imp_of_ae_restrict hlep] with x hx hxu hxp hxD
  exact ⟨hx ▸ hxu.1, hx.trans_le (hxp hxD)⟩


end EyringKramer.Multiwell.Comparison

end
