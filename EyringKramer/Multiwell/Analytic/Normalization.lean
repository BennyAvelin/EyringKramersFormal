/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Multiwell.Foundations.Gibbs
import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Multiwell.Geometry.Targets
import EyringKramer.Poisson.Integration
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Gibbs normalization formulas

The generator, measure and energy use the unnormalized Gibbs density `exp (-U / ε)`.
The diagonal energy is the squared gradient norm integral.
-/

public section

open MeasureTheory Set
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

-- The statement retains smoothness; these formulas hold by definition.
set_option linter.unusedVariables false in
/-- The explicit formulas for the Gibbs generator, measure, bilinear and diagonal energies. -/
theorem gibbs_form_eq {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gibbsGenerator U ε w = (fun x => (ε : ℝ) * Δ w x - ⟪gradient U x, gradient w x⟫) ∧
      gibbs U ε = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x / ε))) ∧
      gibbsEnergy U ε g k = (ε : ℝ) * ∫ x, ⟪g x, k x⟫ ∂gibbs U ε ∧
      gibbsEnergy U ε (gradient v) (gradient v) =
        (ε : ℝ) * ∫ x, ‖gradient v x‖ ^ 2 ∂gibbs U ε := by
  refine ⟨rfl, gibbs_eq_withDensity U ε, rfl, ?_⟩
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq]

/-- Adding a constant leaves the generator unchanged and scales the Gibbs measure and energy
by the same exponential factor. -/
theorem gibbs_add_const {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (c : ℝ) (ε : Ioc (0 : ℝ) 1) :
    gibbs (fun x => U x + c) ε = ENNReal.ofReal (Real.exp (-c / ε)) • gibbs U ε ∧
      (∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
        gibbsGenerator (fun x => U x + c) ε w = gibbsGenerator U ε w) ∧
      ∀ g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        gibbsEnergy (fun x => U x + c) ε g k = Real.exp (-c / ε) * gibbsEnergy U ε g k := by
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun x => U x + c) := hU.add contDiff_const
  have hmeasure :
      gibbs (fun x => U x + c) ε = ENNReal.ofReal (Real.exp (-c / ε)) • gibbs U ε := by
    rw [(gibbs_form_eq _ hshift ε 0 0 0 0).2.1, (gibbs_form_eq U hU ε 0 0 0 0).2.1,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [add_comm (U x) c, neg_add, add_div, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ⟨hmeasure, ?_, ?_⟩
  · intro w
    funext x
    rw [gibbsGenerator, gibbsGenerator, TauCeti.gradient_add_const]
  · intro g k
    simp only [gibbsEnergy, hmeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_left_comm (ε : ℝ)]

/-- The exterior of a minimum-ball target is open and nonempty, and its Gibbs measure
is the restriction of the ambient Gibbs measure. The potential is bounded below there. -/
theorem exterior_gibbs_restrict {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    IsOpen Bᶜ ∧ Bᶜ.Nonempty ∧ BddBelow (U.U '' Bᶜ) ∧
      exteriorGibbs U.U ε B = (gibbs U.U ε).restrict Bᶜ := by
  obtain ⟨hd, _, ⟨a, ha, b, hb⟩, _⟩ := Geometry.potential_assumptions U
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcompact : IsCompact B := by
    obtain ⟨M, r, _, _, _, hEq⟩ := hB
    rw [hEq]
    exact isCompact_iUnion fun m : ↥M => isCompact_closedBall m.val (r m)
  refine ⟨hcompact.isClosed.isOpen_compl, nonempty_compl.mpr ?_, ?_, rfl⟩
  · intro hEq
    exact NormedSpace.unbounded_univ ℝ _ (hEq ▸ hcompact.isBounded)
  · refine ⟨-b, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    calc
      -b ≤ a * ‖x‖ ^ 2 - b := by
        simpa only [zero_sub] using sub_le_sub_right (mul_nonneg ha.le (sq_nonneg ‖x‖)) b
      _ ≤ U.U x := hb x

/-- Subtracting the starting height preserves the open, nonempty exterior and gives a
bounded-below potential there. Its exterior Gibbs measure is the corresponding restriction. -/
theorem shifted_exterior {d : ℕ} (U : MorsePotential d) {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) (ε : Ioc (0 : ℝ) 1) :
    let V := fun x => U.U x - P.h
    let B := absorbingSet P
    IsOpen Bᶜ ∧ Bᶜ.Nonempty ∧ BddBelow (V '' Bᶜ) ∧
      exteriorGibbs V ε B = (gibbs V ε).restrict Bᶜ := by
  obtain ⟨hopen, hnonempty, ⟨b, hb⟩, _⟩ :=
    exterior_gibbs_restrict U (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P) ε
  refine ⟨hopen, hnonempty, ⟨b - P.h, ?_⟩, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sub_le_sub_right (hb (mem_image_of_mem U.U hx)) P.h

/-- Quadratic growth makes the unit-noise density integrable and bounds Gibbs mass on
any measurable set with a finite real lower bound for the potential. -/
theorem gibbs_tailmass_le {d : ℕ} (U : MorsePotential d) :
    Integrable (fun x => Real.exp (-U.U x)) volume ∧
      ∀ (ε : Ioc (0 : ℝ) 1) (S : Set (EuclideanSpace ℝ (Fin d))),
        MeasurableSet S → ∀ b : ℝ, (∀ x ∈ S, b ≤ U.U x) →
          gibbs U.U ε S ≤
            ENNReal.ofReal (Real.exp b * (∫ x, Real.exp (-U.U x)) * Real.exp (-b / ε)) := by
  obtain ⟨_, hU, ⟨a, ha, c, hc⟩, _⟩ := Geometry.potential_assumptions U
  have hint : Integrable (fun x => Real.exp (-U.U x)) volume := by
    refine ((Poisson.isotropic_gaussian_integrable (d := d) a ha).const_mul
      (Real.exp c)).mono_nonneg
        (Real.continuous_exp.comp hU.continuous.neg).aestronglyMeasurable
        (ae_of_all _ fun x => (Real.exp_pos _).le) ?_
    refine ae_of_all _ fun x => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hc x]
  refine ⟨hint, fun ε S hS b hb => ?_⟩
  have hpoint (x) (hx : x ∈ S) :
      Real.exp (-U.U x / ε) ≤ Real.exp b * Real.exp (-U.U x) * Real.exp (-b / ε) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    apply (div_le_iff₀ ε.property.1).2
    have hbound := mul_le_mul_of_nonneg_left (hb x hx) (sub_nonneg.mpr ε.property.2)
    have heq : (b + -U.U x + -b / (ε : ℝ)) * ε =
        b * ε - U.U x * ε - b := by
      field_simp [ne_of_gt ε.property.1]
      ring
    rw [heq]
    linarith only [hbound]
  have hmajor : Integrable
      (fun x => Real.exp b * Real.exp (-U.U x) * Real.exp (-b / ε)) volume :=
    (hint.const_mul _).mul_const _
  rw [(gibbs_form_eq U.U hU ε (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)).2.1, withDensity_apply _ hS]
  calc
    (∫⁻ x in S, ENNReal.ofReal (Real.exp (-U.U x / ε))) ≤
        ∫⁻ x in S,
          ENNReal.ofReal (Real.exp b * Real.exp (-U.U x) * Real.exp (-b / ε)) := by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' hS).2
        (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal (hpoint x hx))
    _ ≤ ∫⁻ x,
        ENNReal.ofReal (Real.exp b * Real.exp (-U.U x) * Real.exp (-b / ε)) :=
      lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ = ENNReal.ofReal
        (Real.exp b * (∫ x, Real.exp (-U.U x)) * Real.exp (-b / ε)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hmajor
        (ae_of_all _ fun x => by positivity), integral_mul_const, integral_const_mul]

/-- The ambient Gibbs measure of a Morse potential is finite at every allowed noise. -/
theorem isFiniteMeasure_gibbs {d : ℕ} (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1) :
    IsFiniteMeasure (gibbs U.U ε) := by
  obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
  refine ⟨((gibbs_tailmass_le U).2 ε univ MeasurableSet.univ (-b) ?_).trans_lt
    ENNReal.ofReal_lt_top⟩
  intro x _
  simpa only [zero_sub] using
    (sub_le_sub_right (mul_nonneg ha.le (sq_nonneg ‖x‖)) b).trans (hb x)

/-- The infimum of the potential on the target exterior bounds its total Gibbs mass. -/
theorem exterior_gibbs_mass_le {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B) :
    let b := sInf (U.U '' Bᶜ)
    ∀ (ε : Ioc (0 : ℝ) 1), exteriorGibbs U.U ε B univ ≤
      ENNReal.ofReal (Real.exp b * (∫ x, Real.exp (-U.U x)) * Real.exp (-b / ε)) := by
  dsimp only
  intro ε
  obtain ⟨hopen, _, hbounded, hrestrict⟩ := exterior_gibbs_restrict U B hB ε
  rw [hrestrict, Measure.restrict_apply_univ]
  exact (gibbs_tailmass_le U).2 ε Bᶜ hopen.measurableSet _ fun x hx =>
    csInf_le hbounded (mem_image_of_mem U.U hx)

/-- A fixed inverse power of the noise is absorbed by a positive gap in the exponential rate. -/
theorem inv_rpow_mul_exp_le (a : ℝ) (ha : 0 ≤ a) (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1), (ε : ℝ) ^ (-a) * Real.exp (-γ / ε) ≤ C ∧
      ∀ c c' : ℝ, c - c' = γ → (ε : ℝ) ^ (-a) * Real.exp (-c / ε) ≤ C * Real.exp (-c' / ε) := by
  obtain ⟨C, -, hC⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le ha hγ
  refine ⟨C, lt_of_lt_of_le (by positivity) (hC 1 zero_le_one), fun ε => ?_⟩
  have hbound : (ε : ℝ) ^ (-a) * Real.exp (-γ / ε) ≤ C := by
    simpa only [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv, neg_mul] using
      hC ((ε : ℝ)⁻¹) (inv_nonneg.mpr ε.property.1.le)
  refine ⟨hbound, fun c c' hgap => ?_⟩
  have hexp : Real.exp (-c / ε) = Real.exp (-γ / ε) * Real.exp (-c' / ε) := by
    rw [← Real.exp_add, ← add_div, ← neg_add, ← hgap, sub_add_cancel]
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

end EyringKramer.Multiwell.Analytic

end
