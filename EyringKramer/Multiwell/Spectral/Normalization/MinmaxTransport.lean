/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.MinmaxBridge
import EyringKramer.Foundations.WeakGradient
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Representative and variational transport for constant Gibbs scaling -/

public noncomputable section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- The canonical L² change of measure retains representatives for both directions. -/
theorem exists_shifted_lp_equiv {d : ℕ} {U Uhat : MorsePotential d} (ε : Noise)
    (a : ℝ) (ha : 0 < a)
    (hμ : gibbs Uhat.U ε = ENNReal.ofReal a • gibbs U.U ε)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ e : Lp E 2 (gibbs U.U ε) ≃ₗ[ℝ] Lp E 2 (gibbs Uhat.U ε),
      ∀ f, (fun x => e f x) =ᵐ[volume] (fun x => f x) := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hainv : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  have hback : gibbs U.U ε = (ENNReal.ofReal a)⁻¹ • gibbs Uhat.U ε := by
    rw [hμ, smul_smul, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_smul]
  let F : Lp E 2 (gibbs U.U ε) →L[ℝ] Lp E 2 (gibbs Uhat.U ε) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ.le
  let G : Lp E 2 (gibbs Uhat.U ε) →L[ℝ] Lp E 2 (gibbs U.U ε) :=
    Lp.LpToLpOfMeasureLeSMul hainv hback.le
  have hF (f : Lp E 2 (gibbs U.U ε)) :
      (fun x => F f x) =ᵐ[volume] (fun x => f x) :=
    (ae_eq_gibbs_iff Uhat.smooth.continuous.measurable ε).mp
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ.le f)
  have hG (f : Lp E 2 (gibbs Uhat.U ε)) :
      (fun x => G f x) =ᵐ[volume] (fun x => f x) :=
    (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mp
      (Lp.coeFn_LpToLpOfMeasureLeSMul hainv hback.le f)
  refine ⟨{ F.toLinearMap with
    invFun := G
    left_inv := ?_
    right_inv := ?_ }, hF⟩
  · intro f
    apply Lp.ext
    exact (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr
      ((hG (F f)).trans (hF f))
  · intro f
    apply Lp.ext
    exact (ae_eq_gibbs_iff Uhat.smooth.continuous.measurable ε).mpr
      ((hF (G f)).trans (hG f))

/-- Equality of the entire quotient sets transports the real infimum and supremum. -/
theorem minmax_eq_of_linear_transport {d : ℕ} {U Uhat : MorsePotential d}
    {L : CommonHeight U} {Lhat : CommonHeight Uhat}
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (D : Finset (Set (Point d)))
    (ε : Noise) (ef : ScalarL2 U ε ≃ₗ[ℝ] ScalarL2 Uhat ε)
    (eg : VectorL2 U ε ≃ₗ[ℝ] VectorL2 Uhat ε)
    (hgrad : ∀ f g, DirichletGradient Uhat ε (targetSet Ahat D) (ef f) (eg g) ↔
      DirichletGradient U ε (targetSet A D) f g)
    (hray : ∀ f g, rayleighValue Uhat ε (ef f) (eg g) = rayleighValue U ε f g)
    (k : ℕ+) : minmaxValue Ahat D ε k = minmaxValue A D ε k := by
  have hquot (W : Submodule ℝ (ScalarL2 U ε)) :
      {q : ℝ | ∃ f ∈ W.map ef.toLinearMap, f ≠ 0 ∧ ∃ g : VectorL2 Uhat ε,
        DirichletGradient Uhat ε (targetSet Ahat D) f g ∧
          q = rayleighValue Uhat ε f g} =
      {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
        DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g} := by
    ext q
    constructor
    · rintro ⟨f, ⟨u, hu, rfl⟩, hf, g, hg, hq⟩
      obtain ⟨v, rfl⟩ := eg.surjective g
      refine ⟨u, hu, ?_, v, (hgrad u v).mp hg, ?_⟩
      · exact fun hz => hf (by rw [hz, map_zero])
      · exact hq.trans (hray u v)
    · rintro ⟨f, hf, hf0, g, hg, hq⟩
      refine ⟨ef f, ⟨f, hf, rfl⟩, ?_, eg g, (hgrad f g).mpr hg, ?_⟩
      · exact fun hz => hf0 (ef.injective (hz.trans (map_zero ef).symm))
      · exact hq.trans (hray f g).symm
  have hadm (W : Submodule ℝ (ScalarL2 U ε)) :
      (∀ f ∈ W.map ef.toLinearMap, ∃ g : VectorL2 Uhat ε,
        DirichletGradient Uhat ε (targetSet Ahat D) f g) ↔
      (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) := by
    constructor
    · intro h f hf
      obtain ⟨g, hg⟩ := h (ef f) ⟨f, hf, rfl⟩
      obtain ⟨v, rfl⟩ := eg.surjective g
      exact ⟨v, (hgrad f v).mp hg⟩
    · rintro h f ⟨u, hu, rfl⟩
      obtain ⟨g, hg⟩ := h u hu
      exact ⟨eg g, (hgrad u g).mpr hg⟩
  rw [minmaxValue_eq_rayleighValue, minmaxValue_eq_rayleighValue]
  congr 1
  ext r
  constructor
  · rintro ⟨W, hdim, hW, hr⟩
    let V := W.map ef.symm.toLinearMap
    have hV : V.map ef.toLinearMap = W :=
      (Submodule.map_symm_eq_iff ef).mp rfl
    refine ⟨V, (ef.symm.finrank_map_eq W).trans hdim, ?_, ?_⟩
    · exact (hadm V).mp (by rwa [hV])
    · rw [← hquot V, hV]
      exact hr
  · rintro ⟨W, hdim, hW, hr⟩
    refine ⟨W.map ef.toLinearMap, (ef.finrank_map_eq W).trans hdim,
      (hadm W).mpr hW, ?_⟩
    rw [hquot W]
    exact hr

/-- Transport the complete variational problem under a positive constant Gibbs scaling. -/
theorem exists_minmax_transport {d : ℕ} {U Uhat : MorsePotential d}
    {L : CommonHeight U} {Lhat : CommonHeight Uhat}
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (D : Finset (Set (Point d)))
    (ε : Noise) (a : ℝ) (ha : 0 < a)
    (hμ : gibbs Uhat.U ε = ENNReal.ofReal a • gibbs U.U ε)
    (hB : targetSet Ahat D = targetSet A D) :
    ∃ (ef : ScalarL2 U ε ≃ₗ[ℝ] ScalarL2 Uhat ε)
      (eg : VectorL2 U ε ≃ₗ[ℝ] VectorL2 Uhat ε),
      (∀ f, (fun x => ef f x) =ᵐ[volume] (fun x => f x)) ∧
      (∀ g, (fun x => eg g x) =ᵐ[volume] (fun x => g x)) ∧
      (∀ f g, DirichletGradient Uhat ε (targetSet Ahat D) (ef f) (eg g) ↔
        DirichletGradient U ε (targetSet A D) f g) ∧
      (∀ f g, rayleighValue Uhat ε (ef f) (eg g) = rayleighValue U ε f g) ∧
      (∀ W : Submodule ℝ (ScalarL2 U ε),
        Module.finrank ℝ (W.map ef.toLinearMap) = Module.finrank ℝ W) ∧
      ∀ k : ℕ+, minmaxValue Ahat D ε k = minmaxValue A D ε k := by
  obtain ⟨ef, hef⟩ : ∃ ef : ScalarL2 U ε ≃ₗ[ℝ] ScalarL2 Uhat ε,
      ∀ f, (fun x => ef f x) =ᵐ[volume] (fun x => f x) :=
    exists_shifted_lp_equiv ε a ha hμ ℝ
  obtain ⟨eg, heg⟩ : ∃ eg : VectorL2 U ε ≃ₗ[ℝ] VectorL2 Uhat ε,
      ∀ g, (fun x => eg g x) =ᵐ[volume] (fun x => g x) :=
    exists_shifted_lp_equiv ε a ha hμ (Point d)
  have hgrad (f : ScalarL2 U ε) (g : VectorL2 U ε) :
      DirichletGradient Uhat ε (targetSet Ahat D) (ef f) (eg g) ↔
        DirichletGradient U ε (targetSet A D) f g := by
    change (IsWeakGradient (fun x => ef f x) (fun x => eg g x) ∧ _) ↔
      (IsWeakGradient (fun x => f x) (fun x => g x) ∧ _)
    rw [isWeakGradient_congr_ae (hef f) (heg g)]
    apply and_congr_right
    intro _
    apply Filter.eventually_congr
    filter_upwards [hef f] with x hx
    rw [hB, hx]
  have hintegral (φ : Point d → ℝ) :
      (∫ x, φ x ∂gibbs Uhat.U ε) = a * ∫ x, φ x ∂gibbs U.U ε := by
    rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  have hray (f : ScalarL2 U ε) (g : VectorL2 U ε) :
      rayleighValue Uhat ε (ef f) (eg g) = rayleighValue U ε f g := by
    have hf : massSq Uhat ε (ef f) = a * massSq U ε f := by
      rw [massSq_eq_integral, massSq_eq_integral]
      calc
        _ = ∫ x, (f x) ^ 2 ∂gibbs Uhat.U ε := integral_congr_ae
          ((ae_eq_gibbs_iff Uhat.smooth.continuous.measurable ε).mpr
            ((hef f).mono fun x hx => congrArg (fun t : ℝ => t ^ 2) hx))
        _ = _ := hintegral _
    have hg : formEnergy Uhat ε (eg g) = a * formEnergy U ε g := by
      rw [formEnergy_eq_integral, formEnergy_eq_integral]
      have heq : (∫ x, ‖eg g x‖ ^ 2 ∂gibbs Uhat.U ε) =
          ∫ x, ‖g x‖ ^ 2 ∂gibbs Uhat.U ε := integral_congr_ae
        ((ae_eq_gibbs_iff Uhat.smooth.continuous.measurable ε).mpr
          ((heg g).mono fun x hx => congrArg (fun t : Point d => ‖t‖ ^ 2) hx))
      rw [heq, hintegral, mul_left_comm (ε : ℝ)]
    rw [rayleighValue_eq, rayleighValue_eq, hf, hg, mul_div_mul_left _ _ ha.ne']
  exact ⟨ef, eg, hef, heg, hgrad, hray, ef.finrank_map_eq,
    minmax_eq_of_linear_transport A Ahat D ε ef eg hgrad hray⟩

end EyringKramer.Multiwell.Spectral.Normalization

end
