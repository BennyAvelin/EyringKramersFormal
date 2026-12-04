/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor

/-! # The normalized saddle model energy measure

The model energy density is proportional to a centered Gaussian. Its mass identifies the saddle
capacity scale `saddleK V ε` after the change to physical coordinates.
-/

public section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

/-- The orthogonal saddle coordinates factor the ambient quadratic integral. -/
private theorem integral_saddle_density {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    (∫ ξ, quadraticDensity (saddleAbsHessian V) ε ξ) = saddleI V ε * saddleZ V ε := by
  have hd := V.isEKPotential.two_le_dim
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨_, O, hO, _, hquad⟩ := saddle_precision_posDef V
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let prod := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))
  let chart := prod.symm.trans (split.symm.trans
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).trans O.toMeasurableEquiv))
  have hprod : MeasurePreserving prod :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))
  have hsplit : MeasurePreserving split :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hchart : MeasurePreserving chart :=
    O.measurePreserving.comp ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      ((hsplit.symm split).comp (hprod.symm prod)))
  have hcoords (p : ℝ × EuclideanSpace ℝ (Fin n)) :
      chart p = O (p.1 • EuclideanSpace.single (saddleIdx V) 1 +
        transverseInsert (d := n + 1) p.2) := by
    apply congrArg O
    let ξ := WithLp.toLp 2 (split.symm (p.1, WithLp.ofLp p.2))
    change ξ = _
    have hsum := ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr ξ).symm
    rw [Fin.sum_univ_succ] at hsum
    have hzero : saddleIdx V = 0 := rfl
    have hsucc (j : Fin n) : transverseIdx (d := n + 1) j = j.succ := rfl
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ξ, split,
      MeasurableEquiv.piFinSuccAbove_symm_apply, WithLp.ofLp_toLp, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, ← Fin.succAbove_zero_apply,
      Fin.insertNth_apply_succAbove, transverseInsert, hzero, hsucc] using! hsum
  obtain ⟨hI, hZ, _⟩ := (saddle_model_integrals V O 1 hO).2.2.2.2 ε
  rw [← hchart.integral_comp' (quadraticDensity (saddleAbsHessian V) ε), hI, hZ,
    ← integral_prod_mul]
  congr 1
  funext p
  have hphase : quadraticPhase (saddleAbsHessian V) (chart p) =
      saddleLongQuad V p.1 +
        1 / 2 * (WithLp.ofLp p.2 ⬝ᵥ frameTransverseHessian V O *ᵥ WithLp.ofLp p.2) := by
    rw [hcoords]
    let ξ := O (p.1 • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert (d := n + 1) p.2)
    calc
      quadraticPhase (saddleAbsHessian V) ξ =
          (WithLp.ofLp ξ ⬝ᵥ saddleAbsHessian V *ᵥ WithLp.ofLp ξ) / 2 :=
        quadraticPhase_eq_dotProduct _ _
      _ = _ := by
        rw [show WithLp.ofLp ξ ⬝ᵥ saddleAbsHessian V *ᵥ WithLp.ofLp ξ = _ from
          hquad p.1 p.2, saddleLongQuad]
        ring
  rw [quadraticDensity, hphase, ← Real.exp_add]
  congr 1
  ring

/-- The model energy density is integrable with positive mass and is proportional to
`exp(-modelPhase V ξ)`. Normalizing by `modelMass V` gives `saddleGaussian`. The saddle scale
`saddleK V ε` equals this mass times `(√ε)^d * exp(-V.U V.z / ε)`. -/
theorem model_measure {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-modelPotential V ξ) *
        leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2) ∧
      0 < modelMass V ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-modelPotential V ξ) *
        leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 =
          (saddleLam V / (2 * Real.pi)) * Real.exp (-modelPhase V ξ)) ∧
      saddleGaussian V hS.2.2 = volume.withDensity (fun ξ => ENNReal.ofReal
        (Real.exp (-modelPotential V ξ) *
          leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 / modelMass V)) ∧
      ∀ ε : Ioc (0 : ℝ) 1, saddleK V ε =
        (Real.sqrt (ε : ℝ)) ^ d * Real.exp (-V.U V.z / (ε : ℝ)) * modelMass V := by
  have hS := (saddle_precision_posDef V).1
  obtain ⟨hint, hnorm, hraw, hdensity, _, _⟩ :=
    gaussian_precision_density (saddleAbsHessian V) hS.2.2
  have hc : 0 < saddleLam V / (2 * Real.pi) := div_pos hS.1 (by positivity)
  have hweight (ξ : EuclideanSpace ℝ (Fin d)) : Real.exp (-modelPotential V ξ) *
      leadingProfileDeriv (saddleLam V) ⟪saddleAxis V, ξ⟫ ^ 2 =
        (saddleLam V / (2 * Real.pi)) * Real.exp (-modelPhase V ξ) := by
    let x := WithLp.ofLp ξ
    let e := WithLp.ofLp (saddleAxis V)
    have hs : x ⬝ᵥ e = ⟪saddleAxis V, ξ⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hphase : modelPhase V ξ =
        modelPotential V ξ + saddleLam V * ⟪saddleAxis V, ξ⟫ ^ 2 := by
      suffices h : (x ⬝ᵥ saddleAbsHessian V *ᵥ x) / 2 =
          (x ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ x) / 2 +
            saddleLam V * ⟪saddleAxis V, ξ⟫ ^ 2 by
        simpa only [modelPhase, modelPotential, quadraticPhase, dotProduct, mulVec,
          Finset.mul_sum, mul_assoc] using h
      change (x ⬝ᵥ (hessianMatrix V.U V.isEKPotential.smooth V.z +
        (2 * saddleLam V) • vecMulVec e e) *ᵥ x) / 2 = _
      simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
        IsCentralScalar.op_smul_eq_smul, smul_eq_mul, dotProduct_comm e x, hs]
      ring
    rw [leadingProfileDeriv, neg_sq, mul_pow, Real.sq_sqrt hc.le, ← Real.exp_natCast_mul,
      mul_left_comm, ← Real.exp_add, hphase]
    congr 2
    ring
  have hmass : modelMass V =
      (saddleLam V / (2 * Real.pi)) * quadraticNormalization (saddleAbsHessian V) 1 := by
    simp only [modelMass, hweight, integral_const_mul, ← hraw, quadraticDensity,
      div_one, modelPhase]
  refine ⟨hS, ?_, hmass ▸ mul_pos hc hnorm, hweight, ?_, fun ε => ?_⟩
  · simp only [hweight, modelPhase]
    simpa only [quadraticDensity, div_one] using hint.const_mul (saddleLam V / (2 * Real.pi))
  · rw [saddleGaussian, hdensity]
    congr 1
    funext ξ
    rw [hweight, hmass, modelPhase, quadraticDensity, div_one, mul_div_mul_left _ _ hc.ne']
  · have hε := ε.property.1
    have hlam := hS.1
    have hI : saddleI V ε ^ 2 = 2 * Real.pi * (ε : ℝ) / saddleLam V := by
      rw [saddleI_eq]
      have hfun : (fun s : ℝ => Real.exp (-saddleLongQuad V s / (ε : ℝ))) =
          fun s => Real.exp (-(saddleLam V / (2 * (ε : ℝ))) * s ^ 2) := by
        funext s
        rw [saddleLongQuad]
        congr 1
        ring
      rw [hfun, integral_gaussian, Real.sq_sqrt (by positivity)]
      field_simp
    have hIne : saddleI V ε ≠ 0 := by
      have hpos : 0 < saddleI V ε ^ 2 := hI ▸ by positivity
      exact pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.mp hpos.ne'
    have hscale (ξ : EuclideanSpace ℝ (Fin d)) :
        quadraticDensity (saddleAbsHessian V) ε ξ =
          quadraticDensity (saddleAbsHessian V) 1 ((Real.sqrt (ε : ℝ))⁻¹ • ξ) := by
      simp only [quadraticDensity, quadraticPhase, PiLp.smul_apply, smul_eq_mul, div_one]
      congr 1
      simp_rw [show ∀ a b c : ℝ, ((Real.sqrt (ε : ℝ))⁻¹ * a) * b *
          ((Real.sqrt (ε : ℝ))⁻¹ * c) = (Real.sqrt (ε : ℝ))⁻¹ ^ 2 * (a * b * c) from
        fun a b c => by ring, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hε.le, div_eq_mul_inv]
      ring
    have hprod := integral_saddle_density V ε
    simp only [hscale, Measure.integral_comp_inv_smul_of_nonneg volume _ (Real.sqrt_nonneg _),
      finrank_euclideanSpace_fin, smul_eq_mul, hraw] at hprod
    calc
      saddleK V ε = (ε : ℝ) * Real.exp (-V.U V.z / (ε : ℝ)) *
          (saddleI V ε * saddleZ V ε) / saddleI V ε ^ 2 := by
        rw [saddleK]
        field_simp [hIne]
      _ = _ := by
        rw [← hprod, hI, hmass]
        field_simp

end EyringKramer.CorrectorAnalysis

end
