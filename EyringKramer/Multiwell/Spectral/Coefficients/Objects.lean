/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Network.Normalization

public import EyringKramer.Multiwell.Foundations.GroundedEnergy

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs

import EyringKramer.Frozen.Thm.Multiwell.FirstLocalCoefficients
import EyringKramer.Coefficients.WeightPolynomials

/-! # Gaussian mass and saddle coefficients

The leading mass and conductance factors are expressed through Hessian determinants.
The mass coefficients are Gaussian averages of the Taylor weight polynomials.
-/

public section

open scoped BigOperators

namespace EyringKramer.Multiwell.Spectral

open Classical in
/-- The Laplace leading factors and the relative first mass coefficient on slow clusters. -/
theorem leading_factors_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) :
    (∀ m : ↥A.minima, minimumMassLeading A m =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det)) ∧
    (∀ e : ↥G.E, saddleLeading e.val = (2 * Real.pi) ^ ((d : ℝ) / 2) * e.val.lam /
      (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth e.val.val).det|)) ∧
    (∀ v : FreeVertex G D,
      clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property) =
        ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = h),
          ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det)) ∧
    (∀ v : SlowVertex G A D h,
      0 < clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property)) ∧
    (∀ v : SlowVertex G A D h,
      clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q =
        (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
            m.val ∈ v.val.val.val ∧ U.U m.val = h),
          minimumMassLeading A m *
            laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) /
          clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property)) := by
  have cluster_pos (v : SlowVertex G A D h) :
      0 < clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) := by
    have hv : v.val ∈ Finset.univ.filter (fun w : FreeVertex G D =>
        ∃ m : ↥A.minima, m.val ∈ w.val.val ∧ U.U m.val = h) := v.property
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hv).2
    rw [clusterMassLeading]
    refine Finset.sum_pos (fun n _ => ?_) ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    exact div_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
      (Real.sqrt_pos.mpr (Q n).det_pos)
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, cluster_pos, ?_⟩
  intro v
  obtain ⟨_, first⟩ := (first_local_coefficients A).1
  rw [clusterMassFirst, ite_eq_left (cluster_pos v), clusterMassCoeff]
  congr 1
  exact Finset.sum_congr rfl fun m _ => congrArg (minimumMassLeading A m * ·) (first m)

/-- Minimum mass coefficients are Gaussian means of the formal exponential weights. -/
theorem minimum_weight_identity {d : ℕ} (u : Point d → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (m : Point d) (_hmin : IsLocalMin u m)
    (Q : (hessianMatrix u hu m).PosDef) :
    (∀ n : ℕ, massCoeff (hessianMatrix u hu m) Q (jet u hu m) n =
      gaussMean (hessianMatrix u hu m) Q (weightPoly (jet u hu m) (2 * n))) ∧
    weightPoly (jet u hu m) 0 = 1 ∧
    massCoeff (hessianMatrix u hu m) Q (jet u hu m) 0 = 1 ∧
    (∀ l : ℕ, weightPoly (jet u hu m) l = PowerSeries.coeff l
      (PowerSeries.subst
        (-∑ j ∈ Finset.Icc 1 l, PowerSeries.monomial j ((jet u hu m) (j + 2)))
        (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))) := by
  refine ⟨fun _ => rfl, (weightPoly_first_five _).1, ?_, fun _ => rfl⟩
  rw [massCoeff, Nat.mul_zero, (weightPoly_first_five _).1]
  simp only [gaussMean, map_one, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul]

end EyringKramer.Multiwell.Spectral
