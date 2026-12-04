/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Poisson.Density
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Local zero-trace classes for the Poisson solution

Localizing a weighted Sobolev function that vanishes on the absorbing terminal gives an
unweighted zero-trace function on its exterior.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- If `u` and its weak gradient satisfy `MemVB Tm ε u g`, then multiplying `u` by a smooth
compactly supported `χ` gives a function agreeing almost everywhere on `Tm.Bᶜ` with an
unweighted `H¹₀(Tm.Bᶜ)` representative. -/
theorem memVB_localization_exists_w1p0 (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {u : 𝓔 → ℝ} {g : 𝓔 → 𝓔} (hu : MemVB Tm ε u g)
    (W : Opens 𝓔) (hW : (W : Set 𝓔) = Tm.Bᶜ)
    (χ : 𝓔 → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ w : TauCeti.W1p0 volume W 2,
      (TauCeti.W1p.value (w : TauCeti.W1p volume W 2) : 𝓔 → ℝ)
        =ᵐ[volume.restrict (W : Set 𝓔)] fun x => χ x * u x := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : 𝓔)
  let Ω : Opens 𝓔 := ⟨ball 0 R, isOpen_ball⟩
  have hΩ : Bornology.IsBounded (Ω : Set 𝓔) := isBounded_ball
  obtain ⟨φ, U, Uₙ, hφ, hUv, hUₙv, hconv⟩ :=
    exists_w1p_tendsto_of_zero_trace V Tm ε (Or.inr rfl) hu.1 hu.2 Ω hΩ
  obtain ⟨M, hM, hχM, hgM⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  let L := TauCeti.W1p.localizeL (μ := volume) (p := 2) (le_top : Ω ≤ ⊤)
    χ hχ hM (fun x _ => hχM x) (fun x _ => hgM x) (fun x hx => hR hx.2)
  let T : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume W 2 :=
    (TauCeti.W1p.restrictL (le_top : W ≤ ⊤)).comp L
  have hT (Z : TauCeti.W1p volume Ω 2) (f : 𝓔 → ℝ)
      (hf : (TauCeti.W1p.value Z : 𝓔 → ℝ) =ᵐ[volume.restrict (Ω : Set 𝓔)] f) :
      (TauCeti.W1p.value (T Z) : 𝓔 → ℝ)
        =ᵐ[volume.restrict (W : Set 𝓔)] fun x => χ x * f x := by
    have hL := TauCeti.W1p.value_localizeL_ae (μ := volume) (p := 2)
      (le_top : Ω ≤ ⊤) hχ hM (fun x _ => hχM x) (fun x _ => hgM x)
      (fun x hx => hR hx.2) Z
    simp only [Opens.coe_top, Measure.restrict_univ] at hL
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : W ≤ ⊤) (L Z),
      ae_restrict_of_ae hL,
      ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hf)] with x hx hy hz
    rw [show TauCeti.W1p.value (T Z) x = TauCeti.W1p.value (L Z) x from hx, hy]
    by_cases hxΩ : x ∈ (Ω : Set 𝓔)
    · rw [indicator_of_mem hxΩ, hz hxΩ, smul_eq_mul]
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxΩ (hR hs))
      rw [indicator_of_notMem hxΩ, hχ0, zero_mul]
  let ψ (n : ℕ) : TestFunction W ℝ ⊤ :=
    ⟨fun x => χ x * φ n x, hχ.mul (hφ n).1, hc.mul_right,
      tsupport_mul_subset_right.trans (by simpa only [hW] using (hφ n).2.2)⟩
  have hmem (n : ℕ) : T (Uₙ n) ∈ TauCeti.w1p0Submodule volume W 2 := by
    have heq : T (Uₙ n) = TauCeti.W1p.ofTestFunctionₗ volume W 2 (ψ n) := by
      apply TauCeti.W1p.ext_value
      apply Lp.ext
      exact (hT (Uₙ n) (φ n) (hUₙv n)).trans
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (ψ n)).symm
    rw [heq]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ n)
  have hmemU : T U ∈ TauCeti.w1p0Submodule volume W 2 :=
    (TauCeti.w1p0Submodule volume W 2).isClosed.mem_of_tendsto
      (T.continuous.continuousAt.tendsto.comp hconv) (Eventually.of_forall hmem)
  exact ⟨⟨T U, hmemU⟩, hT U u hUv⟩

end EyringKramer.Poisson

end
