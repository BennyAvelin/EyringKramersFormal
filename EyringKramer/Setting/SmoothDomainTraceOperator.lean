/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.SmoothDomainCharts
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic

/-!
# The surface trace operator on a smooth bounded domain

Whole-space Sobolev classes restrict to the domain and have a bounded surface `L²`
trace with respect to Euclidean Hausdorff measure. The trace agrees almost everywhere
with the boundary values of a continuous representative.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace EyringKramer

/-- Restriction to a smooth bounded domain followed by its bounded surface trace. -/
@[expose] def IsSmoothBoundedDomain.wholeSpaceTrace {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D) :
    TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1]).restrict
        (frontier D)) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨D, hD.1⟩
  exact
    ((TauCeti.W1p.frontierTraceOfIsLipschitzDomain (mu := volume) (p := 2)
      (Ω := Ω) ENNReal.ofNat_ne_top hD.isLipschitzDomain hD.2.2.1).comp
      (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)))

/-- The transported whole-space trace agrees with any continuous representative. -/
theorem IsSmoothBoundedDomain.wholeSpaceTrace_ae_eq_of_continuous {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D)
    {w : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : Continuous f) (hw : TauCeti.W1p.value w =ᵐ[volume] f) :
    hD.wholeSpaceTrace w =ᵐ[(μHE[n]).restrict (frontier D)] f := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨D, hD.1⟩
  have hres : TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) w)
      =ᵐ[volume.restrict D] f :=
    (TauCeti.W1p.value_restrictL_ae le_top w).trans (ae_restrict_of_ae hw)
  have h := TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
    (p := 2) ENNReal.ofNat_ne_top hD.isLipschitzDomain hD.2.2.1 hf.continuousOn hres
  change hD.wholeSpaceTrace w =ᵐ[(μHE[Module.finrank ℝ
    (EuclideanSpace ℝ (Fin (n + 1))) - 1]).restrict (frontier D)] f at h
  apply h.filter_mono
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel, le_refl]

/-- The operator's representative lies in `L²` for Euclidean Hausdorff surface measure. -/
theorem IsSmoothBoundedDomain.wholeSpaceTrace_memLp_surface {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D)
    (w : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2) :
    MemLp (fun x => hD.wholeSpaceTrace w x) 2 ((μHE[n]).restrict (frontier D)) := by
  apply (Lp.memLp (hD.wholeSpaceTrace w)).mono_measure
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel, le_refl]

end EyringKramer

end
