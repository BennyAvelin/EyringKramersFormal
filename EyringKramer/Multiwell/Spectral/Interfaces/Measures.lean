/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Geometry.Sublevels
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The spectral Gibbs measure

The unnormalized Gibbs measure gives the cluster masses and has the same null sets as
Lebesgue measure.
-/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Interfaces

/-- The Gibbs measure is Lebesgue measure weighted by the unnormalized exponential density. -/
theorem gibbs_eq_withDensity {d : ℕ} (U : MorsePotential d) (ε : Noise) :
    EyringKramer.Multiwell.gibbs U.U ε =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))) :=
  EyringKramer.Multiwell.gibbs_eq_withDensity U.U ε

/-- The cluster mass is the real Gibbs mass of its compact union of minimum balls. -/
theorem clusterMass_eq_gibbs {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (v : Set (Point d)) (hv : IsCluster L v) (ε : Noise) :
    clusterMass A hv ε = (EyringKramer.Multiwell.gibbs U.U ε (A.clusterBalls v)).toReal ∧
      IsCompact (A.clusterBalls v) ∧
      IntegrableOn (fun x => Real.exp (-U.U x / ε)) (A.clusterBalls v) volume := by
  have hcompact := A.isCompact_clusterBalls v
  have hcontinuous := continuous_gibbsDensity U.smooth.continuous ε
  have hintegrable : IntegrableOn (gibbsDensity U.U ε) (A.clusterBalls v) volume :=
    hcontinuous.continuousOn.integrableOn_compact hcompact
  refine ⟨?_, hcompact, hintegrable⟩
  rw [clusterMass_eq_integral, gibbs_eq_withDensity, withDensity_apply _ hcompact.measurableSet]
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le) hintegrable.aestronglyMeasurable

/-- Every cluster has positive Gibbs mass. -/
theorem clusterMass_pos {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (v : Set (Point d)) (hv : IsCluster L v) (ε : Noise) :
    0 < clusterMass A hv ε := by
  obtain ⟨x, hx, hcluster⟩ := hv
  obtain ⟨m, hm, hlocal, _⟩ :=
    (Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U)
      L.H x hx).2.2.1
  let mi : ↥A.minima := ⟨m, (A.mem_minima m).mpr hlocal⟩
  have hball : Metric.closedBall m (A.radius mi) ⊆ A.clusterBalls v :=
    fun y hy => A.mem_clusterBalls.mpr ⟨mi, hcluster.symm ▸ hm, hy⟩
  have hvol : 0 < volume (A.clusterBalls v) :=
    (Metric.measure_closedBall_pos volume m (A.radius_pos mi)).trans_le (measure_mono hball)
  let : NeZero (volume (A.clusterBalls v)) := ⟨hvol.ne'⟩
  change 0 < ∫ y in A.clusterBalls v, Real.exp (-U.U y / ε)
  exact integral_exp_pos (clusterMass_eq_gibbs A v ⟨x, hx, hcluster⟩ ε).2.2

/-- A measurable positive real density preserves Lebesgue null sets. -/
theorem withDensity_null_iff {d : ℕ} (ρ : Point d → ℝ) (hρ : Measurable ρ)
    (hpos : ∀ x, 0 < ρ x) : ∀ S : Set (Point d), MeasurableSet S →
      ((volume.withDensity (fun x => ENNReal.ofReal (ρ x))) S = 0 ↔ volume S = 0) := by
  intro S _hS
  rw [withDensity_apply_eq_zero' (f := fun x => ENNReal.ofReal (ρ x))
    (ENNReal.measurable_ofReal.comp hρ).aemeasurable]
  have hsupport : {x : Point d | ENNReal.ofReal (ρ x) ≠ 0} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (hpos x)).ne'
  rw [hsupport, Set.univ_inter]

end EyringKramer.Multiwell.Spectral.Interfaces
