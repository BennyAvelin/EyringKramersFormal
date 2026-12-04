/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import EyringKramer.Poisson.Shift

/-! # Mass balls under additive potential shifts

The mass ball keeps its positive radius and center when the potential is shifted.
The transport theorem preserves sublevel components,
variational committors, integrability, and integrals normalized by the local mass.
-/

@[expose] public noncomputable section

namespace EyringKramer

/-- The same mass ball for `U + a`; the starting well is unchanged. -/
def MassBall.addConst {d : ℕ} {V : EKPotential d} (Ba : MassBall V) (a : ℝ) :
    MassBall (V.addConst a) where
  r := Ba.r
  r_pos := Ba.r_pos
  closedBall_subset := by
    rw [EKPotential.addConst_mA, wellA_addConst]
    exact Ba.closedBall_subset

/-- An additive potential shift preserves the radius of a mass ball. -/
@[simp]
theorem MassBall.addConst_r {d : ℕ} {V : EKPotential d} (Ba : MassBall V) (a : ℝ) :
    (Ba.addConst a).r = Ba.r :=
  rfl

end EyringKramer

open MeasureTheory Set

namespace EyringKramer.Localization

/-- Additive shifts preserve localization geometry and committors, and multiply Gibbs integrals and
the local mass by the same strictly positive constant. -/
theorem localization_shift_transport {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (a : ℝ) :
    ((V.addConst a).mA = V.mA ∧ wellA (V.addConst a) = wellA V ∧
      wellB (V.addConst a) = wellB V) ∧
    (∀ t : ℝ, {x | (V.addConst a).U x < t + a} = {x | V.U x < t} ∧
      {x | (V.addConst a).U x ≤ t + a} = {x | V.U x ≤ t} ∧
      wellSublevel (V.addConst a) (t + a) = wellSublevel V t ∧
      closedWellSublevel (V.addConst a) (t + a) = closedWellSublevel V t ∧
      connectedComponentIn {x | (V.addConst a).U x ≤ t + a} (V.addConst a).mA =
        connectedComponentIn {x | V.U x ≤ t} V.mA) ∧
    ∀ ε : Ioc (0 : ℝ) 1, 0 < Real.exp (-a / (ε : ℝ)) ∧
      gibbs (V.addConst a) ε =
        ENNReal.ofReal (Real.exp (-a / (ε : ℝ))) • gibbs V ε ∧
      (∀ (h : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsCommittor (Tm.addConst a) ε h g ↔ IsCommittor Tm ε h g) ∧
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        (Integrable f (gibbs (V.addConst a) ε) ↔ Integrable f (gibbs V ε)) ∧
        (∫ x, f x ∂gibbs (V.addConst a) ε) =
          Real.exp (-a / (ε : ℝ)) * ∫ x, f x ∂gibbs V ε) ∧
      ∀ Ba : MassBall V, (Ba.addConst a).r = Ba.r ∧
        Metric.ball (V.addConst a).mA (Ba.addConst a).r = Metric.ball V.mA Ba.r ∧
        wellMass (Ba.addConst a) ε = Real.exp (-a / (ε : ℝ)) * wellMass Ba ε ∧
        ∀ h : EuclideanSpace ℝ (Fin d) → ℝ,
          (∫ x, h x ∂gibbs (V.addConst a) ε) / wellMass (Ba.addConst a) ε =
            (∫ x, h x ∂gibbs V ε) / wellMass Ba ε := by
  refine ⟨⟨rfl, wellA_addConst V a, wellB_addConst V a⟩, ?_, ?_⟩
  · intro t
    have hlt : {x | (V.addConst a).U x < t + a} = {x | V.U x < t} := by
      simp only [EKPotential.addConst_U, add_lt_add_iff_right]
    have hle : {x | (V.addConst a).U x ≤ t + a} = {x | V.U x ≤ t} := by
      simp only [EKPotential.addConst_U, add_le_add_iff_right]
    have hwell : wellSublevel (V.addConst a) (t + a) = wellSublevel V t := by
      simp only [wellSublevel, hlt, EKPotential.addConst_mA]
    exact ⟨hlt, hle, hwell, congrArg closure hwell, by
      rw [hle, EKPotential.addConst_mA]⟩
  · intro ε
    obtain ⟨c, _hc_nonneg, hc⟩ := Poisson.nonnegative_shift V
    have hpos := Real.exp_pos (-a / (ε : ℝ))
    have hzero : ENNReal.ofReal (Real.exp (-a / (ε : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpos).ne'
    have hμ := Poisson.gibbs_addConst V a ε
    have hLp {E : Type} [NormedAddCommGroup E]
        (f : EuclideanSpace ℝ (Fin d) → E) :
        MemLp f 2 (gibbs (V.addConst a) ε) ↔ MemLp f 2 (gibbs V ε) := by
      rw [hμ]
      simpa only [ENNReal.ofReal, ENNReal.smul_def] using
        (memLp_smul_measure_nnreal_iff
          (c := Real.toNNReal (Real.exp (-a / (ε : ℝ))))
          (Real.toNNReal_pos.mpr hpos).ne' (f := f) (p := 2) (μ := gibbs V ε))
    have hadm (h : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
        IsCapacityAdmissible (Tm.addConst a) ε h g ↔ IsCapacityAdmissible Tm ε h g := by
      simp only [IsCapacityAdmissible, MemWeightedH1, hLp,
        Terminals.addConst_A, Terminals.addConst_B]
    have henergy (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
        energy (V.addConst a) ε g =
          ENNReal.ofReal (Real.exp (-a / (ε : ℝ))) * energy V ε g := by
      simp only [energy, hμ, lintegral_smul_measure, smul_eq_mul]
      exact mul_left_comm _ _ _
    have hcap := Poisson.capacity_addConst Tm a ε
    have hintegrable (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        Integrable f (gibbs (V.addConst a) ε) ↔ Integrable f (gibbs V ε) := by
      rw [hμ]
      exact integrable_smul_measure hzero ENNReal.ofReal_ne_top
    -- Use the nonnegative potential `V.addConst c` as the common reference measure.
    have hratio : gibbs (V.addConst a) ε =
        ENNReal.ofReal (Real.exp (-a / (ε : ℝ)) / Real.exp (-c / (ε : ℝ))) •
          gibbs (V.addConst c) ε := by
      rw [(hc Tm ε).1, smul_smul,
        ← ENNReal.ofReal_mul (div_nonneg hpos.le (Real.exp_pos _).le),
        div_mul_cancel₀ _ (Real.exp_ne_zero _)]
      exact hμ
    have hint (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        (∫ x, f x ∂gibbs (V.addConst a) ε) =
          Real.exp (-a / (ε : ℝ)) * ∫ x, f x ∂gibbs V ε := by
      by_cases hf : Integrable f (gibbs V ε)
      · rw [hratio, integral_smul_measure,
          ENNReal.toReal_ofReal (div_nonneg hpos.le (Real.exp_pos _).le),
          smul_eq_mul, (hc Tm ε).2.2.2.1 f hf, ← mul_assoc,
          div_mul_cancel₀ _ (Real.exp_ne_zero _)]
      · rw [integral_undef (fun hi => hf ((hintegrable f).mp hi)),
          integral_undef hf, mul_zero]
    refine ⟨hpos, hμ, ?_, ?_, ?_⟩
    · intro h g
      simp only [IsCommittor, hadm, henergy, hcap,
        ENNReal.mul_right_inj hzero ENNReal.ofReal_ne_top]
    · intro f
      exact ⟨hintegrable f, hint f⟩
    · intro Ba
      have hmass : wellMass (Ba.addConst a) ε =
          Real.exp (-a / (ε : ℝ)) * wellMass Ba ε := by
        simp only [wellMass, EKPotential.addConst_mA, MassBall.addConst_r,
          EKPotential.addConst_U, neg_add, add_div, Real.exp_add]
        rw [integral_mul_const, mul_comm]
      refine ⟨rfl, rfl, hmass, ?_⟩
      intro h
      rw [hint, hmass]
      exact mul_div_mul_left _ _ hpos.ne'

end EyringKramer.Localization

end
