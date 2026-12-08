/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.W1p.Extension
import EyringKramer.Multiwell.Analytic.SmoothOpenCharts
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Traces and zero extensions on smooth bounded open sets

The intrinsic Lipschitz-domain trace agrees with continuous boundary values, matches
across shared interfaces for whole-space Sobolev functions, and has kernel `W¹,²₀`.
Test-function approximation and extension by zero use the same Tau Ceti Sobolev spaces.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped Distributions

namespace EyringKramer.Multiwell.Analytic

open TauCeti in
/-- The traces of a whole-space Sobolev function agree on a shared frontier. If the
function vanishes almost everywhere on one open set, its trace vanishes on the interface. -/
theorem smooth_trace_agrees_across_interface {d : ℕ} (hd : 1 ≤ d)
    (D E : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))))
    (hE : IsSmoothBoundedOpen (E : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (hΓ : Γ ⊆ frontier (D : Set (EuclideanSpace ℝ (Fin d))) ∩
      frontier (E : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (TD : W1p volume D 2 →L[ℝ]
        Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (D : Set (EuclideanSpace ℝ (Fin d))))))
      (TE : W1p volume E 2 →L[ℝ]
        Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (E : Set (EuclideanSpace ℝ (Fin d)))))),
      (∀ (w : W1p volume D 2) (v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn v (closure (D : Set (EuclideanSpace ℝ (Fin d)))) →
        W1p.value w =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] v →
        TD w =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (D : Set (EuclideanSpace ℝ (Fin d))))] v) ∧
      (∀ (w : W1p volume E 2) (v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn v (closure (E : Set (EuclideanSpace ℝ (Fin d)))) →
        W1p.value w =ᵐ[volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))] v →
        TE w =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (E : Set (EuclideanSpace ℝ (Fin d))))] v) ∧
      (∀ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
        ((TD (W1p.restrictL (le_top : D ≤ ⊤) w)) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ]
        ((TE (W1p.restrictL (le_top : E ≤ ⊤) w)) : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      ∀ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
        (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (E : Set (EuclideanSpace ℝ (Fin d)))] 0 →
        ((TD (W1p.restrictL (le_top : D ≤ ⊤) w)) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] 0 := by
  cases d with
  | zero => omega
  | succ n =>
    have hσ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[(n + 1) - 1] := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← hσ]
    let σ : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
      μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1]
    obtain ⟨TD, hTD, -⟩ := W1p.exists_frontierTrace_of_isLipschitzDomain
      (mu := volume) (p := 2) (Ω := D) ENNReal.ofNat_ne_top hD.isLipschitzDomain hD.2.1
    obtain ⟨TE, hTE, -⟩ := W1p.exists_frontierTrace_of_isLipschitzDomain
      (mu := volume) (p := 2) (Ω := E) ENNReal.ofNat_ne_top hE.isLipschitzDomain hE.2.1
    have hΓD := hΓ.trans inter_subset_left
    have hΓE := hΓ.trans inter_subset_right
    let SD := (Lp.restrictOfSubsetL (μ := σ) hΓD).comp (TD.comp (W1p.restrictL le_top))
    let SE := (Lp.restrictOfSubsetL (μ := σ) hΓE).comp (TE.comp (W1p.restrictL le_top))
    have hagree (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2) :
        TD (W1p.restrictL le_top w) =ᵐ[σ.restrict Γ] TE (W1p.restrictL le_top w) := by
      have hEq : SD w = SE w := by
        have hdense := W1p.denseRange_ofTestFunctionₗ_top
          (E := EuclideanSpace ℝ (Fin (n + 1))) (mu := volume) (p := 2) ENNReal.ofNat_ne_top
        refine hdense.induction_on w (isClosed_eq SD.continuous SE.continuous) ?_
        intro φ
        apply Lp.ext
        have hφD := hTD _ φ φ.continuous.continuousOn
          (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
        have hφE := hTE _ φ φ.continuous.continuousOn
          (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
        exact ((Lp.coeFn_restrictOfSubsetL hΓD _).trans
          (ae_restrict_of_ae_restrict_of_subset hΓD hφD)).trans
          (((Lp.coeFn_restrictOfSubsetL hΓE _).trans
            (ae_restrict_of_ae_restrict_of_subset hΓE hφE)).symm)
      have hSD : SD w =ᵐ[σ.restrict Γ] TD (W1p.restrictL le_top w) :=
        Lp.coeFn_restrictOfSubsetL hΓD _
      have hSE : SE w =ᵐ[σ.restrict Γ] TE (W1p.restrictL le_top w) :=
        Lp.coeFn_restrictOfSubsetL hΓE _
      rw [hEq] at hSD
      exact hSD.symm.trans hSE
    refine ⟨TD, TE, hTD, hTE, hagree, ?_⟩
    intro w hw
    exact (hagree w).trans (ae_restrict_of_ae_restrict_of_subset hΓE
      (hTE _ 0 continuous_const.continuousOn ((W1p.value_restrictL_ae le_top w).trans hw)))

/-- The trace, its zero kernel, norm approximation by test functions, and zero extension
of both components of a zero-boundary Sobolev jet on a smooth bounded open set. -/
theorem smooth_trace_zero_iff_and_extend {d : ℕ} (hd : 1 ≤ d)
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : TauCeti.W1p volume D 2 →L[ℝ]
        Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (D : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ (w : TauCeti.W1p volume D 2) (v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn v (closure (D : Set (EuclideanSpace ℝ (Fin d)))) →
        TauCeti.W1p.value w =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] v →
        T w =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (D : Set (EuclideanSpace ℝ (Fin d))))] v) ∧
      (∀ u b : TauCeti.W1p volume D 2,
        T (u - b) = 0 ↔ u - b ∈ TauCeti.w1p0Submodule volume D 2) ∧
      (∀ u : TauCeti.W1p volume D 2,
        u ∈ TauCeti.w1p0Submodule volume D 2 ↔ ∃ φ : ℕ → 𝓓(D, ℝ),
          Tendsto (fun n => TauCeti.W1p.ofTestFunctionₗ volume D 2 (φ n)) atTop (𝓝 u)) ∧
      ∀ u : TauCeti.W1p0 volume D 2,
        ∃ v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
          TauCeti.W1p.value v =ᵐ[volume]
            (D : Set (EuclideanSpace ℝ (Fin d))).indicator
              (TauCeti.W1p.value (u : TauCeti.W1p volume D 2)) ∧
          TauCeti.W1p.gradient v =ᵐ[volume]
            (D : Set (EuclideanSpace ℝ (Fin d))).indicator
              (TauCeti.W1p.gradient (u : TauCeti.W1p volume D 2)) := by
  cases d with
  | zero => omega
  | succ n =>
    have hσ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[(n + 1) - 1] := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← hσ]
    let T := TauCeti.W1p.frontierTraceOfIsLipschitzDomain (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top hD.isLipschitzDomain hD.2.1
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro w v hv hw
      exact TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
        ENNReal.ofNat_ne_top hD.isLipschitzDomain hD.2.1 hv hw
    · intro u b
      exact (TauCeti.W1p.mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq_zero
        ENNReal.ofNat_ne_top hD.isLipschitzDomain hD.2.1 (u - b)).symm
    · intro u
      exact TauCeti.mem_w1p0Submodule_iff_exists_seq_tendsto
    · intro u
      exact ⟨(TauCeti.W1p0.extendByZeroL le_top u : TauCeti.W1p volume ⊤ 2),
        TauCeti.W1p0.value_extendByZeroL_top_ae u,
        TauCeti.W1p0.gradient_extendByZeroL_top_ae u⟩

end EyringKramer.Multiwell.Analytic

end
