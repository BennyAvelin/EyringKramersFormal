/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Shift
public import EyringKramer.Setting.Assumptions
public import EyringKramer.Frozen.Defs.Gibbs
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.MinCut

/-!
# Nonnegative normalization of the potential

A constant shift makes the potential nonnegative and scales the Gibbs measure, capacity,
weighted mass, and separating area by the same positive factor. The generator and the
normalized capacity are invariant, and the weighted distance scales by the reciprocal factor.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

variable {d : ℕ}

private theorem exp_neg_add (u c ε : ℝ) :
    Real.exp (-(u + c) / ε) = Real.exp (-c / ε) * Real.exp (-u / ε) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem exp_add (u c ε : ℝ) :
    Real.exp ((u + c) / ε) = Real.exp (c / ε) * Real.exp (u / ε) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Adding `c` to the potential scales the Gibbs measure by `exp(-c / ε)`. -/
theorem gibbs_addConst (V : EKPotential d) (c : ℝ) (ε : Ioc (0 : ℝ) 1) :
    gibbs (V.addConst c) ε =
      ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) • gibbs V ε := by
  simp only [gibbs, EKPotential.addConst_U, exp_neg_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact withDensity_smul' _ _ ENNReal.ofReal_ne_top

private theorem memLp_smul_iff {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {μ : Measure α} {p a : ℝ≥0∞}
    (ha₀ : a ≠ 0) (ha : a ≠ ∞) : MemLp f p (a • μ) ↔ MemLp f p μ := by
  constructor
  · intro hf
    have h := hf.smul_measure (ENNReal.inv_ne_top.mpr ha₀)
    simpa only [smul_smul, ENNReal.inv_mul_cancel ha₀ ha, one_smul] using h
  · exact fun hf => hf.smul_measure ha

/-- Adding `c` to the potential scales the capacity by the Gibbs factor `exp(-c / ε)`. -/
theorem capacity_addConst {V : EKPotential d} (Tm : Terminals V) (c : ℝ)
    (ε : Ioc (0 : ℝ) 1) : capacity (Tm.addConst c) ε =
      ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) * capacity Tm ε := by
  have ha₀ : ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  simp only [capacity, Terminals.addConst_A, Terminals.addConst_B, gibbs_addConst,
    memLp_smul_iff ha₀ ENNReal.ofReal_ne_top, lintegral_smul_measure, smul_eq_mul]
  simp_rw [ENNReal.mul_iInf_of_ne ha₀ ENNReal.ofReal_ne_top]
  congr 1
  funext u
  congr 1
  funext g
  congr 1
  funext h
  exact mul_left_comm _ _ _

private theorem poissonSolution_addConst {V : EKPotential d} (Tm : Terminals V) (c : ℝ)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNonnegPoissonSolution (Tm.addConst c) ε T ↔ IsNonnegPoissonSolution Tm ε T := by
  simp only [IsNonnegPoissonSolution, Terminals.addConst_B]
  have hgrad : gradient (V.addConst c).U = gradient V.U := by
    funext x
    simp only [gradient, EKPotential.addConst, fderiv_add_const]
  rw [hgrad]

private theorem meanHittingTime_addConst {V : EKPotential d} (Tm : Terminals V) (c : ℝ)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanHittingTime (Tm.addConst c) ε T ↔ IsMeanHittingTime Tm ε T := by
  simp only [IsMeanHittingTime, poissonSolution_addConst]

private theorem saddleProj_addConst (V : EKPotential d) (c : ℝ) :
    saddleProj (V.addConst c) = saddleProj V := by
  simp only [saddleProj, EKPotential.addConst_z, hessianMatrix_addConst]

private theorem saddleAxis_addConst (V : EKPotential d) (c : ℝ) :
    saddleAxis (V.addConst c) = saddleAxis V := by
  unfold saddleAxis
  simp only [saddleProj_addConst]

private theorem saddleLam_addConst (V : EKPotential d) (c : ℝ) :
    saddleLam (V.addConst c) = saddleLam V := by
  simp only [saddleLam, saddleAxis_addConst, EKPotential.addConst_z, hessianMatrix_addConst]

private theorem saddleK_addConst (V : EKPotential d) (c : ℝ) (ε : Ioc (0 : ℝ) 1) :
    saddleK (V.addConst c) ε = Real.exp (-c / (ε : ℝ)) * saddleK V ε := by
  simp only [saddleK, saddleI, saddleZ, saddleLam_addConst, saddleAxis_addConst,
    EKPotential.addConst_z, EKPotential.addConst_U, hessianMatrix_addConst, exp_neg_add]
  ring

private theorem weightedDist_addConst {V : EKPotential d} (Tm : Terminals V) (c : ℝ)
    (ε : Ioc (0 : ℝ) 1) : weightedDist (Tm.addConst c) ε =
      ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * weightedDist Tm ε := by
  have ha₀ : ENNReal.ofReal (Real.exp (c / (ε : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  simp only [weightedDist, Terminals.addConst_A, Terminals.addConst_B,
    EKPotential.addConst_U, exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.mul_iInf_of_ne ha₀ ENNReal.ofReal_ne_top]

private theorem minCut_addConst {V : EKPotential d} (Tm : Terminals V) (c : ℝ)
    (ε : Ioc (0 : ℝ) 1) : minCut (Tm.addConst c) ε =
      ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) * minCut Tm ε := by
  have ha₀ : ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  simp only [minCut, Terminals.addConst_A, Terminals.addConst_B,
    EKPotential.addConst_U, exp_neg_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.mul_iInf_of_ne ha₀ ENNReal.ofReal_ne_top]

/-- There is a shift `c` making the potential nonnegative. For every terminal pair and
`ε ∈ (0, 1]`, it scales the Gibbs measure, its integrals of integrable functions, the capacity,
`saddleK`, and `minCut` by `exp(-c / ε)`. It scales `weightedDist` by the reciprocal factor
and preserves `IsMeanHittingTime` and the ratio of capacity to `saddleK`. -/
theorem nonnegative_shift {d : ℕ} (V : EKPotential d) :
    ∃ c : ℝ, (∀ x, 0 ≤ (V.addConst c).U x) ∧
      ∀ (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1),
        gibbs (V.addConst c) ε =
          ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) • gibbs V ε ∧
        capacity (Tm.addConst c) ε =
          ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) * capacity Tm ε ∧
        (∀ T : EuclideanSpace ℝ (Fin d) → ℝ,
          IsMeanHittingTime (Tm.addConst c) ε T ↔ IsMeanHittingTime Tm ε T) ∧
        (∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Integrable f (gibbs V ε) →
          (∫ x, f x ∂gibbs (V.addConst c) ε) =
            Real.exp (-c / (ε : ℝ)) * ∫ x, f x ∂gibbs V ε) ∧
        saddleK (V.addConst c) ε = Real.exp (-c / (ε : ℝ)) * saddleK V ε ∧
        (capacity (Tm.addConst c) ε).toReal / saddleK (V.addConst c) ε =
          (capacity Tm ε).toReal / saddleK V ε ∧
        weightedDist (Tm.addConst c) ε =
          ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * weightedDist Tm ε ∧
        minCut (Tm.addConst c) ε =
          ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) * minCut Tm ε := by
  obtain ⟨a, ha, C, hC⟩ := (potential_assumptions V).quadratic_lower
  refine ⟨C, ?_, ?_⟩
  · intro x
    rw [EKPotential.addConst_U]
    have hax : 0 ≤ a * ‖x‖ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith only [hC x, hax]
  · intro Tm ε
    refine ⟨gibbs_addConst V C ε, capacity_addConst Tm C ε,
      meanHittingTime_addConst Tm C ε, ?_, saddleK_addConst V C ε, ?_,
      weightedDist_addConst Tm C ε, minCut_addConst Tm C ε⟩
    · intro f _hf
      rw [gibbs_addConst, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        smul_eq_mul]
    · rw [capacity_addConst, saddleK_addConst, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

end EyringKramer.Poisson

end
