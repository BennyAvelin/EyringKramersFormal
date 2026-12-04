/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
import EyringKramer.Capacity.Normalization
import EyringKramer.Correctors.Algebra.CorrectorSeq
import EyringKramer.Examples.Sharpness.Capacity
import EyringKramer.Examples.Sharpness.CompetitorErrors
import EyringKramer.Examples.Sharpness.LowCoefficients
import EyringKramer.Examples.Sharpness.Mass
import EyringKramer.Examples.Sharpness.Minima
import EyringKramer.Examples.Sharpness.SaddleJets
import EyringKramer.Examples.Sharpness.SecondCoefficient
import EyringKramer.Frozen.Defs.TimeCoeff
import EyringKramer.Frozen.Thm.TimeCoeffExplicit
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.Passage.SmallTerminals
import EyringKramer.Time.CapacityQuotient
import EyringKramer.Time.MeanTime

/-! # Mean hitting time for the coupled example

For sufficiently small terminals, the mean hitting time at the starting minimum has
first- and second-order expansions after division by the Eyring–Kramers prefactor.
The leading well mass is Gaussian because the potential is exactly quadratic near
the starting minimum.
-/

public section

open Set Matrix

namespace EyringKramer.Sharpness

/-- The quadratic well mass and capacity correction give the first-order mean hitting time
with a quadratic remainder for sufficiently small terminals. -/
theorem mean_time_first_order (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∀ (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |T ε M.V.mA / (2 * Real.pi / Real.sqrt (M.profile.a * M.profile.α) *
            Real.exp (M.V.U M.V.z / ε)) - (1 + M.c / (M.profile.a * M.b) * ε)| ≤
            C * (ε : ℝ) ^ 2 := by
  obtain ⟨r₀, hr₀, hcapacity⟩ := capacity_first_order M
  refine ⟨r₀, hr₀, fun Tm hTA hTB T hT => ?_⟩
  obtain ⟨Cc, εc, hεc, hcap⟩ := hcapacity Tm hTA hTB
  have hcenter : {M.V.mA} ⊆ wellA M.V :=
    singleton_subset_iff.mpr (Tm.subset_wellA (interior_subset Tm.mA_mem_interior))
  obtain ⟨rt, hrt, hquotient⟩ := Time.mean_time_capacity_quotient M.V Tm
    (isCompact_singleton (x := M.V.mA)) hcenter
  obtain ⟨rm, hrm, hmass⟩ := quadratic_well_mass M
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds Tm.mA_mem_interior)
  let Ba : MassBall M.V := ⟨min r (min rm rt), lt_min hr (lt_min hrm hrt),
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
      (hball.trans (interior_subset.trans Tm.subset_wellA))⟩
  obtain ⟨Cm, hCm, δm, hδm, εm, hεm, hm⟩ :=
    hmass Ba ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨Ct, δt, εt, hCt, hδt, hεt, ht⟩ :=
    hquotient Ba ((min_le_right _ _).trans (min_le_right _ _))
  let k := M.c / (M.profile.a * M.b)
  let D := |Cc| + |k| + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  let Dm := Cm * (2 / δm ^ 2)
  let Dt := Ct * (2 / δt ^ 2)
  let C := 2 * (2 * Dm + Dt + (|Cc| * (1 + |k|) + k ^ 2))
  let εcap := 1 / (2 * D)
  let εtime := δt / (2 * (|Ct| + 1))
  refine ⟨C, min (min εc (min εm εt)) (min εcap εtime),
    lt_min (lt_min hεc (lt_min hεm hεt)) (lt_min (by positivity) (by positivity)),
    fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hεest := hεsmall.trans (min_le_left _ _)
  have hεsep := hεsmall.trans (min_le_right _ _)
  let massLeading := 2 * Real.pi * (ε : ℝ) / Real.sqrt (M.profile.α * M.b)
  let timeLeading := 2 * Real.pi / Real.sqrt (M.profile.a * M.profile.α) *
    Real.exp (M.V.U M.V.z / ε)
  let capRatio := (capacity Tm ε).toReal / saddleK M.V ε
  let massRatio := wellMass Ba ε / massLeading
  let timeRatio := T ε M.V.mA * (capacity Tm ε).toReal / wellMass Ba ε
  let firstOrder := 1 + k * (ε : ℝ)
  -- The capacity stays separated from zero on the chosen temperature window.
  have hc : |capRatio - (1 - k * ε)| ≤ |Cc| * (ε : ℝ) ^ 2 :=
    (hcap ε (hεest.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cc) (sq_nonneg _))
  have hsq : (ε : ℝ) ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr ε.property.2)]
  have hcapErr : k * ε + |Cc| * (ε : ℝ) ^ 2 ≤ D * ε := by
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self k) hε.le,
      mul_le_mul_of_nonneg_left hsq (abs_nonneg Cc), hε]
  have hcapSmall := (le_div_iff₀ (mul_pos two_pos hD)).mp
    (hεsep.trans (min_le_left εcap εtime))
  have hcapHalf : 1 / 2 ≤ capRatio := by
    linarith only [(abs_le.mp hc).1, hcapErr, hcapSmall]
  have hcapPos : 0 < capRatio := lt_of_lt_of_le (by norm_num) hcapHalf
  -- The time identity also supplies the nonvanishing needed to cancel the well mass.
  have htime : |timeRatio - 1| ≤ Ct * Real.exp (-δt / (ε : ℝ)) :=
    ht ε (hεest.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (T ε) (hT ε) M.V.mA (mem_singleton _)
  obtain ⟨htimeHalf, htimeTwo⟩ := Competitor.near_one_of_exp hδt hε
    (hεsep.trans (min_le_right εcap εtime)) htime
  have htimePos : 0 < timeRatio := lt_of_lt_of_le (by norm_num) htimeHalf
  have htimeAbs : |timeRatio| ≤ 2 := by rw [abs_of_pos htimePos]; exact htimeTwo
  have ht₂ : |timeRatio - 1| ≤ Dt * (ε : ℝ) ^ 2 :=
    htime.trans (by
      simpa only [Dt, mul_assoc] using
        mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_sq hδt hε) hCt.le)
  have hm₂ : |massRatio - 1| ≤ Dm * (ε : ℝ) ^ 2 :=
    (hm ε (hεest.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans (by
      simpa only [Dm, mul_assoc] using
        mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_sq hδm hε) hCm.le)
  -- In dimension two the determinant formula gives the exact Gaussian prefactor.
  have ha := M.profile.a_pos
  have hα := M.profile.α_pos
  have hb := M.b_pos
  have hdet : |(hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.z).det| =
      M.profile.a * M.b := by
    rw [hessianMatrix_saddle, det_diagonal, Fin.prod_univ_two]
    norm_num [neg_mul, abs_of_pos (mul_pos ha hb)]
  have hroot : Real.sqrt (M.profile.a * M.b) * Real.sqrt (M.profile.a * M.profile.α) =
      M.profile.a * Real.sqrt (M.profile.α * M.b) := by
    rw [← Real.sqrt_mul (mul_pos ha hb).le,
      show M.profile.a * M.b * (M.profile.a * M.profile.α) =
        M.profile.a ^ 2 * (M.profile.α * M.b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  have hleading : saddleK M.V ε * timeLeading = massLeading := by
    rw [saddle_capacity_normalization Tm, (saddle_data M).1, hdet]
    have hdim : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hdim, Real.rpow_one, neg_div, Real.exp_neg]
    dsimp only [timeLeading, massLeading]
    calc
      _ = (2 * Real.pi * ε * M.profile.a) /
          (Real.sqrt (M.profile.a * M.b) * Real.sqrt (M.profile.a * M.profile.α)) := by
        field_simp [Real.pi_ne_zero, Real.exp_ne_zero, Real.sqrt_ne_zero'.mpr (mul_pos ha hb),
          Real.sqrt_ne_zero'.mpr (mul_pos ha hα)]
      _ = _ := by
        rw [hroot]
        field_simp [ha.ne', Real.sqrt_ne_zero'.mpr (mul_pos hα hb)]
  have hratio : T ε M.V.mA / timeLeading = timeRatio * massRatio / capRatio := by
    have hmassNe : wellMass Ba ε ≠ 0 := (div_ne_zero_iff.mp htimePos.ne').2
    have hcapNe : (capacity Tm ε).toReal ≠ 0 := (div_ne_zero_iff.mp hcapPos.ne').1
    have hKNe : saddleK M.V ε ≠ 0 := (div_ne_zero_iff.mp hcapPos.ne').2
    have htimeNe : timeLeading ≠ 0 := by positivity
    dsimp only [timeRatio, massRatio, capRatio]
    rw [← hleading]
    field_simp [hmassNe, hcapNe, hKNe, htimeNe]
  have hprod : |timeRatio * massRatio - 1| ≤ (2 * Dm + Dt) * (ε : ℝ) ^ 2 := by
    rw [show timeRatio * massRatio - 1 =
      timeRatio * (massRatio - 1) + (timeRatio - 1) by ring]
    calc
      _ ≤ |timeRatio * (massRatio - 1)| + |timeRatio - 1| := abs_add_le _ _
      _ ≤ 2 * (Dm * (ε : ℝ) ^ 2) + Dt * (ε : ℝ) ^ 2 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul htimeAbs hm₂ (abs_nonneg _) (by norm_num)) ht₂
      _ = _ := by ring
  have hlinear : |firstOrder| ≤ 1 + |k| := Competitor.linear_factor_bound hε.le ε.property.2
  have hprodCap : |1 - capRatio * firstOrder| ≤
      (|Cc| * (1 + |k|) + k ^ 2) * (ε : ℝ) ^ 2 := by
    rw [show 1 - capRatio * firstOrder =
      k ^ 2 * (ε : ℝ) ^ 2 - (capRatio - (1 - k * ε)) * firstOrder by
        dsimp only [firstOrder]; ring]
    calc
      _ ≤ |k ^ 2 * (ε : ℝ) ^ 2| + |(capRatio - (1 - k * ε)) * firstOrder| := abs_sub _ _
      _ ≤ k ^ 2 * (ε : ℝ) ^ 2 + (|Cc| * (ε : ℝ) ^ 2) * (1 + |k|) := by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), abs_mul]
        exact add_le_add le_rfl (mul_le_mul hc hlinear (abs_nonneg _) (by positivity))
      _ = _ := by ring
  change |T ε M.V.mA / timeLeading - firstOrder| ≤ C * (ε : ℝ) ^ 2
  rw [hratio, show timeRatio * massRatio / capRatio - firstOrder =
    (timeRatio * massRatio - capRatio * firstOrder) / capRatio by
      field_simp [hcapPos.ne'], abs_div, abs_of_pos hcapPos]
  apply (div_le_iff₀ hcapPos).mpr
  calc
    _ ≤ |timeRatio * massRatio - 1| + |1 - capRatio * firstOrder| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (timeRatio * massRatio - 1) (1 - capRatio * firstOrder)
    _ ≤ (2 * Dm + Dt) * (ε : ℝ) ^ 2 + (|Cc| * (1 + |k|) + k ^ 2) * (ε : ℝ) ^ 2 :=
      add_le_add hprod hprodCap
    _ = (C * (ε : ℝ) ^ 2) * (1 / 2) := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcapHalf (by positivity)

private theorem ekTime_eq (M : Model) (ε : Ioc (0 : ℝ) 1) :
    ekTime M.V ε = 2 * Real.pi / Real.sqrt (M.profile.a * M.profile.α) *
      Real.exp (M.V.U M.V.z / ε) := by
  obtain ⟨_, hzero, _, hessian_min, _, _⟩ := exact_quadratic_minima M
  have ha := M.profile.a_pos
  have hdet : |(-M.profile.a) * M.b| = M.profile.a * M.b := by
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos ha M.b_pos)]
  rw [ekTime, (saddle_data M).1, hzero, sub_zero, hessianMatrix_saddle, hessian_min,
    det_diagonal, det_diagonal, Fin.prod_univ_two, Fin.prod_univ_two]
  change 2 * Real.pi / M.profile.a *
      Real.sqrt (|(-M.profile.a) * M.b| / (M.profile.α * M.b)) *
      Real.exp (M.V.U M.V.z / ε) = _
  rw [hdet, mul_div_mul_right _ _ M.b_pos.ne', Real.sqrt_div ha.le,
    Real.sqrt_mul ha.le]
  congr 1
  calc
    _ = (2 * Real.pi * (Real.sqrt M.profile.a / M.profile.a)) /
        Real.sqrt M.profile.α := by ring
    _ = _ := by rw [Real.sqrt_div_self, ← div_eq_mul_inv, div_div]

/-- The coupled model's normalized mean hitting time through order two in the noise. -/
theorem mean_time_second_order (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∀ (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |T ε M.V.mA / (2 * Real.pi / Real.sqrt (M.profile.a * M.profile.α) *
            Real.exp (M.V.U M.V.z / ε)) -
            (1 + M.c / (M.profile.a * M.b) * ε +
              M.c ^ 2 * (5 * M.profile.a - 3 * M.b) /
                (2 * M.profile.a ^ 2 * M.b ^ 2 * (M.profile.a + M.b)) * (ε : ℝ) ^ 2)| ≤
            C * (ε : ℝ) ^ 3 := by
  obtain ⟨r₀, hr₀, hball, _, _, _⟩ := exists_ball_terminals M.V
  refine ⟨r₀, hr₀, fun Tm _ _ T hT => ?_⟩
  have hcenter : {M.V.mA} ⊆ wellA M.V :=
    singleton_subset_iff.mpr (hball (Metric.mem_closedBall_self hr₀.le))
  obtain ⟨r, hr, htime⟩ := Time.mean_time_small_balls M.V Tm
    (isCompact_singleton (x := M.V.mA)) hcenter
  -- The expansion imposes a separate radius bound on the auxiliary mass ball.
  let Ba : MassBall M.V := ⟨min r₀ r, lt_min hr₀ hr,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball⟩
  obtain ⟨hS, hHa, hexpansion⟩ := (htime Ba (min_le_right _ _)).1.2.2
  -- Proof irrelevance identifies the precision witnesses in the coefficient formulas.
  obtain ⟨_, p, hp, _⟩ := existsUnique_correctorSeq M.V
  obtain ⟨_, _, ha₁, ha₂, hb₁⟩ := low_coefficients M
  obtain ⟨_, hb₂⟩ := capCoeff_two_explicit M
  let A := massCoeff (hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA) hHa
    (jet M.V.U M.V.isEKPotential.smooth M.V.mA)
  let B := capCoeff (saddleCorrectorData M.V hS) p hp
  obtain ⟨h₁, h₂⟩ := timeCoeff_explicit A B
  have hc₁ : timeCoeff A B 1 = M.c / (M.profile.a * M.b) := by
    rw [h₁, show A 1 = 0 from ha₁, show B 1 = _ from hb₁ p hp, zero_sub, neg_div, neg_neg]
  have hc₂ : timeCoeff A B 2 =
      M.c ^ 2 * (5 * M.profile.a - 3 * M.b) /
        (2 * M.profile.a ^ 2 * M.b ^ 2 * (M.profile.a + M.b)) := by
    rw [h₂, show A 2 = 0 from ha₂, show A 1 = 0 from ha₁,
      show B 1 = _ from hb₁ p hp, show B 2 = _ from (hb₂ p hp).2]
    have ha := M.profile.a_pos
    have hb := M.b_pos
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring
  obtain ⟨C, ε₀, _, hε₀, herror⟩ := hexpansion 2
  refine ⟨C, ε₀, hε₀, fun ε hε => ?_⟩
  have h := herror p hp ε hε (T ε) (hT ε) M.V.mA (mem_singleton _)
  change |T ε M.V.mA / ekTime M.V ε -
    ∑ n ∈ Finset.range 3, timeCoeff A B n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ 3 at h
  have hc₀ : timeCoeff A B 0 = 1 := by simp only [timeCoeff, WellFounded.Nat.fix_eq]
  simpa only [ekTime_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, one_mul, hc₀, hc₁, hc₂] using h

end EyringKramer.Sharpness

end
