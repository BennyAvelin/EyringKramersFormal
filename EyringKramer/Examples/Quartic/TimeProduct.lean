/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
import EyringKramer.Examples.Quartic.Admissibility
import EyringKramer.Examples.Quartic.LocalCapacity
import EyringKramer.Examples.Quartic.MinimumMass
import EyringKramer.Time.CapacityQuotient

/-!
# The product formula for the quartic mean hitting time

The capacity quotient and mass factorization give the product of the two longitudinal
integrals `minimumIntegral` and `saddleIntegral`, multiplied by `exp(1/(4ε))/ε`.
-/

public section

open Set

namespace EyringKramer.Quartic

/-- For terminals sufficiently close to the quartic minima, there is a fixed `ℓ`
such that every mean hitting time at `mA` equals the product of `minimumIntegral ℓ ε`
and `saddleIntegral ℓ ε` times `exp(1/(4ε))/ε`, up to exponentially small relative error
at sufficiently small noise. -/
theorem mean_time_product (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ →
      Tm.B ⊆ Metric.ball V.mB r₀ →
      ∃ ℓ : Ioo (0 : ℝ) (1 / 2), ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ T : EuclideanSpace ℝ (Fin 2) → ℝ, IsMeanHittingTime Tm ε T →
            |T V.mA / (Real.exp (1 / (4 * ε)) * minimumIntegral ℓ ε *
              saddleIntegral ℓ ε / ε) - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨r₀, hr₀, hcapacity⟩ := local_capacity V hU hA
  refine ⟨r₀, hr₀, fun Tm hTA hTB => ?_⟩
  obtain ⟨ℓ, _, Ccap, ccap, εcap, hCcap, hccap, hεcap, hcap⟩ := hcapacity Tm hTA hTB
  obtain ⟨_, _, _, _, _, _, _, _, rb, hrb, hball, _⟩ := small_terminals.2 V hU hA
  have hmA : V.mA ∈ wellA V := hball (Metric.mem_closedBall_self hrb.le)
  have hK : ({V.mA} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ wellA V :=
    singleton_subset_iff.mpr hmA
  obtain ⟨rq, hrq, hquotient⟩ := Time.mean_time_capacity_quotient V Tm isCompact_singleton hK
  obtain ⟨rm, hrm, hfactor⟩ := well_mass_factorization V hU hA
  let Ba : MassBall V :=
    ⟨min rb (min rq rm), lt_min hrb (lt_min hrq hrm),
      (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball⟩
  obtain ⟨Cq, cq, εq, hCq, hcq, hεq, htime⟩ :=
    hquotient Ba ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨Cm, cm, εm, hCm, hcm, hεm, hmass⟩ :=
    hfactor Ba ((min_le_right _ _).trans (min_le_right _ _)) ℓ
  let D := max Cq (max Cm Ccap)
  let c := min cq (min cm ccap)
  have hD : 0 < D := hCq.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hcq (lt_min hcm hccap)
  let εs := c / (2 * D)
  have hεs : 0 < εs := div_pos hc (mul_pos two_pos hD)
  refine ⟨ℓ, 8 * D, c, min εq (min εm (min εcap εs)), mul_pos (by norm_num) hD, hc,
    lt_min hεq (lt_min hεm (lt_min hεcap hεs)), fun ε hε T hT => ?_⟩
  obtain ⟨hεq', hε'⟩ := le_min_iff.mp hε
  obtain ⟨hεm', hε'⟩ := le_min_iff.mp hε'
  obtain ⟨hεcap', hεs'⟩ := le_min_iff.mp hε'
  have he := ε.property.1
  let δ := D * Real.exp (-c / (ε : ℝ))
  have hδ₀ : 0 ≤ δ := mul_nonneg hD.le (Real.exp_pos _).le
  -- The common exponential bound is at most one half below the chosen cutoff.
  have hδ : δ ≤ 1 / 2 := by
    have hgrowth : 2 * D ≤ c / (ε : ℝ) :=
      (le_div_iff₀ he).mpr (by
        rw [mul_comm]
        exact (le_div_iff₀ (mul_pos two_pos hD)).mp hεs')
    change D * Real.exp (-c / (ε : ℝ)) ≤ 1 / 2
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hgrowth, Real.add_one_le_exp (c / (ε : ℝ))]
  have hRate {C k : ℝ} (hC : C ≤ D) (hk : c ≤ k) :
      C * Real.exp (-k / (ε : ℝ)) ≤ δ :=
    mul_le_mul hC (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hk) he.le))
      (Real.exp_pos _).le hD.le
  obtain ⟨hJ, hL, _, hcap'⟩ := hcap ε hεcap'
  obtain ⟨hM, hmass'⟩ := hmass ε hεm'
  let massLeading := Real.sqrt (2 * Real.pi * ε) * minimumIntegral ℓ ε
  let a := (capacity Tm ε).toReal / capacityLeading ℓ ε
  let b := wellMass Ba ε / massLeading
  let f := T V.mA * (capacity Tm ε).toReal / wellMass Ba ε
  have ha : |a - 1| ≤ δ := hcap'.trans
    (hRate ((le_max_right _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hb : |b - 1| ≤ δ := hmass'.trans
    (hRate ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hf : |f - 1| ≤ δ :=
    (htime ε hεq' T hT V.mA (mem_singleton _)).trans
      (hRate (le_max_left _ _) (min_le_left _ _))
  have haLower : (1 / 2 : ℝ) ≤ a := by
    linarith only [(abs_le.mp ha).1, hδ]
  have haPos : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le haLower
  have hcapNe : (capacity Tm ε).toReal ≠ 0 := (div_ne_zero_iff.mp haPos.ne').1
  have hmassNe : wellMass Ba ε ≠ 0 := by
    have hbPos : 0 < b := by linarith only [(abs_le.mp hb).1, hδ]
    exact (div_ne_zero_iff.mp hbPos.ne').1
  -- The transverse Gaussian cancels between the leading mass and capacity.
  let product := Real.exp (1 / (4 * ε)) * minimumIntegral ℓ ε * saddleIntegral ℓ ε / ε
  have hGaussian : 0 < Real.sqrt (2 * Real.pi * ε) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) he)
  have hProduct : product = massLeading / capacityLeading ℓ ε := by
    dsimp only [product, massLeading, capacityLeading]
    rw [neg_div, Real.exp_neg]
    field_simp [he.ne', hGaussian.ne', hJ.ne', (Real.exp_pos _).ne']
  have hNormalized : T V.mA / product = f * b / a := by
    rw [hProduct]
    dsimp only [f, b, a]
    field_simp [hL.ne', hcapNe, hmassNe, (mul_pos hGaussian hM).ne']
  rw [hNormalized]
  have hlow : 0 ≤ 1 - δ := by linarith only [hδ]
  have hfLower : 1 - δ ≤ f := by linarith only [(abs_le.mp hf).1]
  have hbLower : 1 - δ ≤ b := by linarith only [(abs_le.mp hb).1]
  have hfUpper : f ≤ 1 + δ := by linarith only [(abs_le.mp hf).2]
  have hbUpper : b ≤ 1 + δ := by linarith only [(abs_le.mp hb).2]
  have hprodLower : (1 - δ) * (1 - δ) ≤ f * b :=
    mul_le_mul hfLower hbLower hlow (hlow.trans hfLower)
  have hprodUpper : f * b ≤ (1 + δ) * (1 + δ) :=
    mul_le_mul hfUpper hbUpper (hlow.trans hbLower) (by linarith only [hδ₀])
  have hδsq : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hδ hδ₀
  have hdiff : |f * b - a| ≤ 4 * δ := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith only [hprodLower, (abs_le.mp ha).2, mul_self_nonneg δ, hδ₀]
    · nlinarith only [hprodUpper, (abs_le.mp ha).1, hδsq, hδ₀]
  calc
    |f * b / a - 1| = |f * b - a| / a := by
      rw [div_sub_one haPos.ne', abs_div, abs_of_pos haPos]
    _ ≤ 4 * δ / a := div_le_div_of_nonneg_right hdiff haPos.le
    _ ≤ 4 * δ / (1 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hδ₀) (by norm_num) haLower
    _ = _ := by dsimp only [δ]; ring

end EyringKramer.Quartic

end
