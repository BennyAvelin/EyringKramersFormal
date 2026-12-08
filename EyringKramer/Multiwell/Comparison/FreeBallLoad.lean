/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.Variational
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Comparison.AnchorEstimate
import EyringKramer.Multiwell.Comparison.CapacityUpper
import EyringKramer.Multiwell.Comparison.ReferenceBounds
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Network.Committor
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-! # Deviation from the reference mean on a free cluster's minimum balls -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

/-- The non-target minimum-depth condition bounds the potential on the entire free cluster. -/
private theorem free_cluster_potential_lower {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (v : {v : ↥G.V // v.val ∉ P.D}) :
    ∀ x ∈ v.val.val, P.h ≤ U.U x := by
  obtain ⟨a, ha, hv⟩ := G.vertex_cluster v.val.val v.val.property
  obtain ⟨m, hm, hlocal, hmin⟩ :=
    (Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U)
      L.H a ha).2.2.1
  have hmv : m ∈ v.val.val := hv.symm ▸ hm
  have hdepth := cluster_minimum_depth_of_nontarget P v.val v.property
    ⟨⟨m, (A.mem_minima m).mpr hlocal⟩, hmv⟩
  intro x hx
  exact hdepth.trans (hmin x (subset_closure (hv ▸ hx)))

/-- The free-ball committor estimate, in the original energy convention.
The squared form of Cauchy--Schwarz retains the square root of the capacity scale. -/
theorem free_ball_committor_l1_deviation {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (v : {v : ↥G.V // v.val ∉ P.D}) (ref : ClusterMinimum A v.val.val)
    (hminRef : ∀ m : ClusterMinimum A v.val.val, U.U ref.val.val ≤ U.U m.val.val)
    (η : ℝ) (hη : 0 < η) (_hgap : referenceClimb v.val ref + η < L.H - P.h)
    (Q : ReferenceCube ref.val η)
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε)) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∫ x in A.clusterBalls v.val.val,
        |q ε x - referenceMean Q.cube.set (q ε)| ∂(gibbs U.U ε)) ≤
      C * (ε : ℝ)^((d : ℝ)/4 - 1/2) * Real.exp (-P.h / ε) *
        Real.exp (-(L.H - P.h - referenceClimb v.val ref - η) / (2 * (ε : ℝ))) := by
  classical
  let K := A.clusterBalls v.val.val
  have hK : IsCompact K := A.isCompact_clusterBalls _
  have hv : ∀ x ∈ v.val.val, U.U x < L.H := by
    obtain ⟨a, _, heq⟩ := G.vertex_cluster v.val.val v.val.property
    rw [heq]
    exact fun x hx => connectedComponentIn_subset _ _ hx
  have hKv : K ⊆ v.val.val := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hx
    obtain ⟨a, _, heq⟩ := G.vertex_cluster v.val.val v.val.property
    have heq' : connectedComponentIn {y | U.U y < L.H} m.val = v.val.val :=
      (heq.trans (connectedComponentIn_eq (heq ▸ hm))).symm
    exact heq' ▸ A.below m (hv m.val hm) hxm
  have hrefball : ref.val.val ∈ K := A.mem_clusterBalls.mpr
    ⟨ref.val, ref.property, Metric.mem_closedBall_self (A.radius_pos ref.val).le⟩
  have hrefbelow : U.U ref.val.val < N.s :=
    N.above_balls ref.val (hv _ ref.property)
      (Metric.mem_closedBall_self (A.radius_pos ref.val).le)
  have hclimb : anchorClimb N v.val ref K = referenceClimb v.val ref := by
    rw [anchorClimb, ite_eq_right (fun h => (h hrefball).not_gt hrefbelow)]
  obtain ⟨Ca, hCa, hanchor⟩ :=
    reference_mean_weighted_l2 P N v.val ref hminRef η hη Q K hK hKv
  choose κ hκ using fun (ε : Ioc (0 : ℝ) 1) (e : ↥G.E) =>
    (LocalSaddle.conductance_exists_unique (N.box e.val) ε).1.exists
  have hpos (ε : Ioc (0 : ℝ) 1) (e : ↥G.E) : 0 < κ ε e :=
    LocalSaddle.saddle_conductance_pos (N.box e.val) ε (κ ε e) (hκ ε e)
  choose cstar hu hmin _hrest using fun ε => Network.exists_unique_network_committor
    G P.D P.targets_subset P.targets_nonempty P.u (κ ε) (hpos ε)
  obtain ⟨Ce, δ, ε₀, hCe, _, hε₀, hcapacity⟩ :=
    capacity_le_network_capacity P N κ hκ q gq hq cstar hu hmin
  let M := Real.exp P.h * (∫ x, Real.exp (-U.U x))
  let B := M * Ca * Ce
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun x => (Real.exp_pos (-U.U x)).le)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hM hCa.le) hCe.le
  have hBsq : B ≤ (B + 1)^2 := by nlinarith only [hB, sq_nonneg B]
  refine ⟨B + 1, ε₀, by positivity, hε₀, fun ε hε => ?_⟩
  have hεpos := ε.property.1
  let μ := gibbs U.U ε
  let f := fun x => q ε x - referenceMean Q.cube.set (q ε)
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hqε := (hq ε).1.1
  have hlocal (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S) :
      MemLp (q ε) 2 (volume.restrict S) :=
    memLp_restrict_of_memLp_withDensity hS
      (continuous_gibbsDensity U.smooth.continuous ε).continuousOn
      (fun x _ => gibbsDensity_pos U.U ε x) hqε.2.1
  have hf : MemLp f 2 (μ.restrict K) :=
    (hqε.2.1.restrict K).sub (memLp_const _)
  have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun x => |f x|) K hK.measure_ne_top hf.norm.integrable_sq
  simp only [sq_abs] at hcs
  have hmass : μ.real K ≤ M * Real.exp (-P.h / (ε : ℝ)) := by
    have hm := (Analytic.gibbs_tailmass_le U).2 ε K hK.measurableSet P.h
      (fun x hx => free_cluster_potential_lower P v x (hKv hx))
    simpa only [measureReal_def, ENNReal.toReal_ofReal
      (mul_nonneg hM (Real.exp_pos _).le), M] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hl2 := hanchor ε (q ε) (gq ε) hqε.1 hlocal hqε.2.2
  rw [hclimb] at hl2
  have henergy := (hcapacity ε hε).2
  have hl2' : (∫ x in K, f x ^ 2 ∂μ) ≤
      Ca / (ε : ℝ) * Real.exp ((referenceClimb v.val ref + η) / ε) *
        (Ce * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε))) := by
    simpa only [sq_abs] using hl2.trans
      (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hsq := hcs.trans (mul_le_mul hmass hl2'
    (integral_nonneg fun x => sq_nonneg (f x))
    (mul_nonneg hM (Real.exp_pos _).le))
  let S := (ε : ℝ)^((d : ℝ)/4 - 1/2) * Real.exp (-P.h / ε) *
    Real.exp (-(L.H - P.h - referenceClimb v.val ref - η) / (2 * (ε : ℝ)))
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hscale :
      (M * Real.exp (-P.h / (ε : ℝ))) *
        (Ca / (ε : ℝ) * Real.exp ((referenceClimb v.val ref + η) / ε) *
          (Ce * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)))) = B * S^2 := by
    dsimp only [S, B]
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast ε.property.1.le,
      ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    rw [show ((d : ℝ) / 4 - 1 / 2) * (2 : ℕ) = (d : ℝ) / 2 - 1 by ring,
      Real.rpow_sub ε.property.1, Real.rpow_one]
    have hexp : Real.exp (-P.h / (ε : ℝ)) *
        Real.exp ((referenceClimb v.val ref + η) / ε) * Real.exp (-L.H / ε) =
        Real.exp (2 * (-P.h / (ε : ℝ))) *
          Real.exp (2 * (-(L.H - P.h - referenceClimb v.val ref - η) /
            (2 * (ε : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc
      _ = M * Ca * Ce * ((ε : ℝ) ^ ((d : ℝ) / 2) / ε) *
          (Real.exp (-P.h / (ε : ℝ)) * Real.exp ((referenceClimb v.val ref + η) / ε) *
            Real.exp (-L.H / ε)) := by ring
      _ = _ := by rw [hexp]; ring_nf
  rw [hscale] at hsq
  have hfinal : (∫ x in K, |f x| ∂μ)^2 ≤ ((B + 1) * S)^2 :=
    hsq.trans (by
      rw [mul_pow (B + 1) S]
      exact mul_le_mul_of_nonneg_right hBsq (sq_nonneg S))
  have hle : (∫ x in K, |f x| ∂μ) ≤ (B + 1) * S :=
    (sq_le_sq₀ (integral_nonneg fun x => abs_nonneg (f x))
      (mul_nonneg (by positivity) hS)).mp hfinal
  simpa only [S, mul_assoc, K, f, μ] using hle

end EyringKramer.Multiwell.Comparison

end
