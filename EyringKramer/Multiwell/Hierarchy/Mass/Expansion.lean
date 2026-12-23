/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ThermalScale
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Frozen.Thm.Multiwell.FirstLocalCoefficients
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MinimumBallRealization
import EyringKramer.Lib.Gaussian.Wick
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.LocalSaddle.JetIdentities
import EyringKramer.Multiwell.Mass.MinimumExpansion

/-! # Gaussian moments and mass expansions for original minimum balls and merger children -/

public section

namespace EyringKramer.Multiwell.Hierarchy

/-- The zeroth minimum mass coefficient is one, and each coefficient is the Gaussian
mean of the corresponding even-index weight polynomial. -/
theorem minimum_mass_coefficients_normal_moments {d : ℕ} {U : MorsePotential d}
    (m : Minimum U) (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) :
    massCoeff (hessianMatrix U.U U.smooth m.val) hQ (jet U.U U.smooth m.val) 0 = 1 ∧
    ∀ k : ℕ, massCoeff (hessianMatrix U.U U.smooth m.val) hQ (jet U.U U.smooth m.val) k =
      gaussMean (hessianMatrix U.U U.smooth m.val) hQ
        (weightPoly (jet U.U U.smooth m.val) (2 * k)) := by
  refine ⟨?_, fun _ => rfl⟩
  rw [massCoeff, Nat.mul_zero,
    (EyringKramer.Multiwell.LocalSaddle.weight_polynomial_formula (jet U.U U.smooth m.val)).1,
    ← gaussMeanLinear_apply, gaussMeanLinear_one]

/-- The first minimum mass coefficient is the Gaussian mean of half the squared cubic jet
minus the quartic jet. -/
theorem minimum_first_weight_and_mass_moment {d : ℕ} {U : MorsePotential d}
    (m : Minimum U) (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) :
    let J := jet U.U U.smooth m.val
    weightPoly J 2 = MvPolynomial.C (1 / 2 : ℝ) * J 3 ^ 2 - J 4 ∧
    massCoeff (hessianMatrix U.U U.smooth m.val) (hQ) (jet U.U U.smooth m.val) 1 =
      gaussMean (hessianMatrix U.U U.smooth m.val) hQ
        (MvPolynomial.C (1 / 2 : ℝ) * J 3 ^ 2 - J 4) := by
  intro J
  have hWeight : weightPoly J 2 = MvPolynomial.C (1 / 2 : ℝ) * J 3 ^ 2 - J 4 :=
    (EyringKramer.weightPoly_first_five J).2.2.1
  refine ⟨hWeight, ?_⟩
  rw [← hWeight]
  exact (minimum_mass_coefficients_normal_moments m hQ).2 1

-- The radius equality identifies the integration region. The coefficients depend on the center.
set_option linter.unusedVariables false in
/-- The first mass coefficient on the original minimum balls has both the Laplace and
Gaussian moment formulas. -/
theorem original_minimum_first_mass_coefficient {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (L : CommonHeight U) (A' : MinimumBalls L)
    (h : A'.minima = minima U)
    (hr : ∀ m : Minimum U, A'.radius ⟨m.val, h.symm ▸ m.property⟩ = A.radius m)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef) :
    ∀ m : Minimum U,
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
        laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹ ∧
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
        gaussMean (hessianMatrix U.U U.smooth m.val) (Q m)
          (weightPoly (jet U.U U.smooth m.val) (2 * 1)) := by
  obtain ⟨_, hLaplace⟩ := (EyringKramer.Multiwell.first_local_coefficients A').1
  intro m
  let m' : ↥A'.minima := ⟨m.val, h.symm ▸ m.property⟩
  obtain ⟨hWeight, hMass⟩ := minimum_first_weight_and_mass_moment m (Q m)
  refine ⟨hLaplace m', ?_⟩
  rw [Nat.mul_one, hWeight]
  exact hMass

/-- The Gibbs mass of each original minimum ball has its all-orders Gaussian expansion. -/
theorem original_minimum_ball_mass_expansion {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (m : Minimum U)
    (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) (K : ℕ) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
      |minimumBallMass A m ε / thermalScale d (U.U m.val) ε -
        ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
          (((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
            massCoeff (hessianMatrix U.U U.smooth m.val) (hQ) (jet U.U U.smooth m.val) j)| ≤
          M * (ε : ℝ) ^ (K + 1) := by
  obtain ⟨L, A', hMinima, _, _, hRadius, hLeading, _⟩ := minimumBallRealization A
  let m' : ↥A'.minima := ⟨m.val, hMinima.symm ▸ m.property⟩
  obtain ⟨C, η, hη, hBound⟩ := Mass.minimum_ball_mass_expansion A' m' hQ K
  refine ⟨max C 1, min η 1, lt_max_of_lt_right zero_lt_one, lt_min hη zero_lt_one,
    min_le_right _ _, fun ε hε => ?_⟩
  rw [minimumBallMass_eq_integral, ← hRadius m, ← hLeading m]
  simp_rw [mul_rotate' ((ε : ℝ) ^ _), ← Finset.mul_sum]
  exact (hBound ε (hε.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ε.property.1.le _))

open Classical in
/-- The mass of a merger child has its all-orders expansion at its own bottom.
Each higher minimum also satisfies an exponential bound at that scale. -/
theorem child_mass_expansion_at_own_bottom {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (P : Merger U) (v : Child P)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef) :
    0 < childMassCoeff P v Q 0 ∧
    (∀ k : ℕ, childMassCoeff P v Q k =
      ∑ m ∈ (childMinima P v).filter (fun m => U.U m.val = childBottom P v),
        ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
          massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) k) ∧
    ∀ K : ℕ, ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
      (|childMass A P v ε / thermalScale d (childBottom P v) ε -
        ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * childMassCoeff P v Q j| ≤
        M * (ε : ℝ) ^ (K + 1)) ∧
      (∀ m ∈ childMinima P v, childBottom P v < U.U m.val →
        |minimumBallMass A m ε / thermalScale d (childBottom P v) ε| ≤
          M * Real.exp (-(U.U m.val - childBottom P v) / ε)) := by
  let b := childBottom P v
  let s := childMinima P v
  let a (m : Minimum U) (k : ℕ) :=
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) k
  have hCoeff (k : ℕ) :
      childMassCoeff P v Q k = ∑ m ∈ s.filter (fun m => U.U m.val = b), a m k := by
    simp only [childMassCoeff, s, childMinima, ← Finset.filter_filter, b, a]
  obtain ⟨m₀, hm₀, hb₀, hleast⟩ := exists_childBottom_minimum P v
  refine ⟨?_, hCoeff, ?_⟩
  · rw [hCoeff]
    refine Finset.sum_pos (fun m _ => ?_) ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, hb₀⟩⟩
    dsimp only [a]
    rw [(minimum_mass_coefficients_normal_moments m (Q m)).1, mul_one]
    exact div_pos (by positivity) (Real.sqrt_pos.2 (Q m).det_pos)
  intro K
  let aBottom (m : Minimum U) (k : ℕ) := if U.U m.val = b then a m k else 0
  have hlocal (m : Minimum U) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ η → m ∈ s →
        (|minimumBallMass A m ε / thermalScale d b ε -
          ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * aBottom m j| ≤
            C * (ε : ℝ) ^ (K + 1)) ∧
        (b < U.U m.val → |minimumBallMass A m ε / thermalScale d b ε| ≤
          C * Real.exp (-(U.U m.val - b) / ε)) := by
    by_cases hm : m ∈ s
    · by_cases hmb : U.U m.val = b
      · obtain ⟨C, η, hC, hη, hη₁, hbound⟩ := original_minimum_ball_mass_expansion A m (Q m) K
        refine ⟨C, η, hC, hη, hη₁, fun ε hε _ => ⟨?_, ?_⟩⟩
        · simp only [aBottom, ite_eq_left hmb]
          simpa only [hmb, a] using hbound ε hε
        · rw [hmb]
          exact fun h => (lt_irrefl _ h).elim
      have hbLe : b ≤ U.U m.val := by
        rw [show b = U.U m₀.val from hb₀.symm]
        exact hleast m hm
      have hgap : b < U.U m.val := lt_of_le_of_ne hbLe (Ne.symm hmb)
      obtain ⟨D, η, hD, hη, hη₁, hbound⟩ := original_minimum_ball_mass_expansion A m (Q m) 0
      obtain ⟨B, _, hdecay⟩ :=
        Analytic.inv_rpow_mul_exp_le (K + 1 : ℕ) (by positivity) (U.U m.val - b) (sub_pos.mpr hgap)
      let C := |a m 0| + D
      have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) hD
      refine ⟨max C (C * B), η, lt_max_of_lt_left hC, hη, hη₁, fun ε hε _ => ?_⟩
      have hErr : |minimumBallMass A m ε / thermalScale d (U.U m.val) ε - a m 0| ≤
          D * (ε : ℝ) := by
        simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one, a]
          using hbound ε hε
      have hOwn : |minimumBallMass A m ε / thermalScale d (U.U m.val) ε| ≤ C := by
        have hDiff := (abs_sub_abs_le_abs_sub _ _).trans
          (hErr.trans (mul_le_of_le_one_right hD.le ε.property.2))
        exact sub_le_iff_le_add'.mp hDiff
      have hScale : minimumBallMass A m ε / thermalScale d b ε =
          minimumBallMass A m ε / thermalScale d (U.U m.val) ε *
            Real.exp (-(U.U m.val - b) / ε) := by
        rw [show -(U.U m.val - b) / (ε : ℝ) = -U.U m.val / ε - (-b / ε) by ring,
          Real.exp_sub, div_mul_div_comm]
        unfold thermalScale
        field_simp [Real.exp_ne_zero, (Real.rpow_pos_of_pos ε.property.1 ((d : ℝ) / 2)).ne']
      have hExp : |minimumBallMass A m ε / thermalScale d b ε| ≤
          C * Real.exp (-(U.U m.val - b) / ε) := by
        rw [hScale, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hOwn (Real.exp_nonneg _)
      have hPoly : Real.exp (-(U.U m.val - b) / ε) ≤ B * (ε : ℝ) ^ (K + 1) := by
        have h := (hdecay ε).1
        rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast, inv_mul_eq_div] at h
        exact (div_le_iff₀ (pow_pos ε.property.1 _)).mp h
      refine ⟨?_, fun _ =>
        hExp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
      simp only [aBottom, ite_eq_right hmb, mul_zero, Finset.sum_const_zero, sub_zero]
      calc
        _ ≤ C * Real.exp (-(U.U m.val - b) / ε) := hExp
        _ ≤ C * (B * (ε : ℝ) ^ (K + 1)) := mul_le_mul_of_nonneg_left hPoly hC.le
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ε.property.1.le _)
    · exact ⟨1, 1, one_pos, one_pos, le_rfl, fun _ _ h => (hm h).elim⟩
  choose C η hC hη hη₁ hbound using hlocal
  have hs : s.Nonempty := ⟨m₀, hm₀⟩
  refine ⟨∑ m ∈ s, C m, s.inf' hs η, Finset.sum_pos (fun m _ => hC m) hs,
    (Finset.lt_inf'_iff hs).2 (fun m _ => hη m),
    (Finset.inf'_le η hm₀).trans (hη₁ m₀), fun ε hε => ?_⟩
  have hεm (m : Minimum U) (hm : m ∈ s) : (ε : ℝ) ≤ η m :=
    hε.trans (Finset.inf'_le η hm)
  constructor
  · have hSeries : (∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * childMassCoeff P v Q j) =
        ∑ m ∈ s, ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * aBottom m j := by
      simp_rw [hCoeff, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
    change |childMass A P v ε / thermalScale d b ε - _| ≤ _
    rw [childMass_eq_sum, Finset.sum_div, hSeries, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m hm => (hbound m ε (hεm m hm) hm).1)
  · intro m hm hgap
    exact ((hbound m ε (hεm m hm) hm).2 hgap).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun n _ => (hC n).le) hm)
        (Real.exp_nonneg _))

end EyringKramer.Multiwell.Hierarchy

end
