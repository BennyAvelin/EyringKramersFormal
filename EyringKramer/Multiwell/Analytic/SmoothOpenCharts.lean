/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import EyringKramer.Poisson.Green.DefiningFunction

/-!
# Lipschitz charts for smooth bounded open sets

The regular defining functions give `Poisson.HasC1Boundary`, so the graph-domain
API supplies one-sided orthonormal charts without connectedness. Centering each chart,
reversing its normal coordinate, and restricting to a cylinder gives Tau Ceti's
Lipschitz-domain condition, including for disconnected open subsets of the line.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace EyringKramer.Multiwell.Analytic

/-- A smooth bounded open set has Lipschitz charts, without connectedness. -/
theorem IsSmoothBoundedOpen.isLipschitzDomain {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedOpen D) :
    D.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hc : Poisson.HasC1Boundary D := by
    refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV, φ, hφ, hgrad, hdef⟩ := hD.2.2 x hx
    exact ⟨V, hV, hxV, φ, (hφ.of_le (by simp)).contDiffOn, hgrad, hdef⟩
  have hg := Poisson.Green.HasC1Boundary.isGraphDomain hc (m := n) rfl
  apply TauCeti.isLipschitzDomain_of_contDiffAt
  intro x hx
  obtain ⟨Ψ, γ, hγ, V, hV, hgraph⟩ := hg.2 x hx
  let R : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
      (LinearIsometryEquiv.refl ℝ E)
  let e := (Ψ.trans (AffineIsometryEquiv.vaddConst ℝ (Ψ x)).symm).trans
    R.toAffineIsometryEquiv
  let ψ : E → ℝ := fun y => (Ψ x).fst - γ (y + (Ψ x).snd)
  have hxGraph : (Ψ x).fst = γ (Ψ x).snd := (hgraph x (mem_of_mem_nhds hV)).2.mp hx
  have he : e x = 0 := by simp [e]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hxGraph]
  have hψ : ContDiff ℝ 1 ψ :=
    contDiff_const.sub (hγ.comp (contDiff_id.add contDiff_const))
  have hpre : e.symm ⁻¹' V ∈ 𝓝 0 := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    rwa [← he, e.symm_apply_apply]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨e, ψ, r / 2, r / 2, he, half_pos hr, half_pos hr, hψ0, hψ.contDiffAt, ?_⟩
  intro z hz
  have hzV : e.symm z ∈ V := hball (by
    simpa only [add_halves] using TauCeti.normalCylinder_subset_ball (r / 2) (r / 2) hz)
  have hcoord : Ψ (e.symm z) = R.symm z + Ψ x := by
    change Ψ (Ψ.symm (R.symm z + Ψ x)) = _
    exact Ψ.apply_symm_apply _
  rw [(hgraph _ hzV).1]
  change (Ψ (e.symm z)).fst < γ (Ψ (e.symm z)).snd ↔ ψ z.snd < z.fst
  rw [hcoord]
  change -z.fst + (Ψ x).fst < γ (z.snd + (Ψ x).snd) ↔
    (Ψ x).fst - γ (z.snd + (Ψ x).snd) < z.fst
  constructor <;> intro h <;> linarith only [h]

end EyringKramer.Multiwell.Analytic

end
