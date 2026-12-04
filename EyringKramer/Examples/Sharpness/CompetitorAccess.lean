/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Capacity.Flow
import EyringKramer.Capacity.AccessResistance
import EyringKramer.Capacity.NeckResistance
import EyringKramer.Capacity.TubeCurrent
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # Absolute access resistance for the sharpness competitors

The current vanishes on the transverse boundary of the closed tube, so the resistance
outside the neck is bounded by the resistance on the access image. Half the positive
access gap absorbs the Gaussian power of the noise.
-/

public noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- Resistance splits exactly into its neck and exterior tube parts. The zero
extension makes the identity independent of how much of the neck lies in the tube. -/
theorem competitor_resistance_decomposition (M : Model) (Tm : Terminals M.V)
    (r : {r : ℝ // IsNeckScale M.V r}) (ς : ℝ) (hς : IsWellAOrientation M.V ς)
    (T : AccessTube M.V Tm r ς) (χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff M.V r χ) (ε : Ioc (0 : ℝ) 1) :
    flowResistance M.V ε (tubeCurrent r T χ ε) univ =
      flowResistance M.V ε (tubeCurrent r T χ ε) (neck M.V r) +
        flowResistance M.V ε (tubeCurrent r T χ ε) (tubeImage T \ neck M.V r) := by
  let j := tubeCurrent r T χ ε
  let f := fun x => ENNReal.ofReal (Real.exp (M.V.U x / ε)) * ‖j x‖ₑ ^ 2
  have hsupp : f.support ⊆ tubeImage T := by
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hjzero := (tube_current_spec Tm r ς hς T χ hχ ε).2.2.2.1 x hx
    simp only [f, j, hjzero, eNorm_zero, zero_pow two_ne_zero, mul_zero]
  have hN := (isOpen_neck M.V r).measurableSet
  have hneck : (∫⁻ x in tubeImage T ∩ neck M.V r, f x) =
      ∫⁻ x in neck M.V r, f x := by
    have hh := setLIntegral_eq_of_support_subset (μ := volume.restrict (neck M.V r)) hsupp
    rwa [Measure.restrict_restrict' hN] at hh
  have hsplit := lintegral_inter_add_sdiff (μ := volume) f (tubeImage T) hN
  rw [hneck, setLIntegral_eq_of_support_subset hsupp] at hsplit
  unfold flowResistance
  rw [Measure.restrict_univ, ← mul_add]
  exact congrArg (fun a => (ENNReal.ofReal (ε : ℝ))⁻¹ * a) hsplit.symm

/-- The resistance outside the straight neck has an absolute fixed-gap exponential
bound, including the transverse boundary of the closed tube. -/
theorem competitor_access_resistance (M : Model) (Tm : Terminals M.V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation M.V ς → ∀ T : AccessTube M.V Tm r ς,
        ∀ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ, IsTransverseCutoff M.V r χ →
          ∃ C > 0, ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            flowResistance M.V ε (tubeCurrent r T χ ε) (tubeImage T \ neck M.V r) ≤
              ENNReal.ofReal (C * Real.exp ((M.V.U M.V.z - δ) / ε)) := by
  obtain ⟨r₀, hr₀, haccess⟩ := access_resistance_exponentially_small Tm
  refine ⟨r₀, hr₀, fun r hr ς hς T χ hχ => ?_⟩
  obtain ⟨_, B, _, _, ε₀, _, hε₀, hbound⟩ := haccess r hr ς hς T χ hχ
  obtain ⟨P, hP, hpoly⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (show (0 : ℝ) ≤ 3 / 2 by norm_num) (half_pos T.δa_pos)
  refine ⟨|B| * P + 1, by positivity, T.δa / 2, half_pos T.δa_pos,
    ε₀, hε₀, fun ε hεsmall => ?_⟩
  let j := tubeCurrent r T χ ε
  let f := fun x => ENNReal.ofReal (Real.exp (M.V.U x / ε)) * ‖j x‖ₑ ^ 2
  let D := tubeImage T \ neck M.V r
  let A := T.Ψ '' accessParameterSet T
  have hcurrent := (tube_current_spec Tm r ς hς T χ hχ ε).2.2
  have hDm : MeasurableSet D := by
    obtain ⟨W, _, hQW, hsmooth, hinj, _⟩ := T.exists_open_diffeo
    have hQm : MeasurableSet (tubeParameterSet T) :=
      measurableSet_Icc.prod isClosed_closure.measurableSet
    have hE : MeasurableEmbedding (tubeEmbedding T) :=
      ContinuousOn.measurableEmbedding hQm (hsmooth.continuousOn.mono hQW)
        (hinj.mono hQW)
    exact hE.measurableSet_range.diff (isOpen_neck M.V r).measurableSet
  have hsupp : (D.indicator f).support ⊆ A := by
    intro x hx
    have hxD : x ∈ D := by
      by_contra hxD
      exact hx (indicator_of_notMem hxD f)
    obtain ⟨q, rfl⟩ := hxD.1
    by_cases hs : q.val.1 ∈ neckI M.V r
    · have hy : q.val.2 ∉ neckY M.V r := by
        intro hy
        apply hxD.2
        change T.Ψ q.val ∈ neck M.V r
        rw [T.eq_saddleChart q ⟨subset_closure hs, subset_closure hy⟩]
        have hsub : saddleChart M.V ς q - M.V.z =
            (q.val.1 * ς) • saddleAxis M.V +
              (q.val.2 : EuclideanSpace ℝ (Fin 2)) := by
          rw [saddleChart, add_assoc, add_sub_cancel_left]
        have hlong : saddleS M.V (saddleChart M.V ς q) = q.val.1 * ς := by
          rw [saddleS, hsub, add_comm]
          exact TauCeti.inner_add_smul _ (saddleAxis_spec M.V).2.1 q.val.2 _
        have htrans : saddleY M.V (saddleChart M.V ς q) = q.val.2 := by
          rw [saddleY, hlong, hsub, add_sub_cancel_left]
        change saddleLongQuad M.V (saddleS M.V _) < 4 * (r : ℝ) ∧
          saddleTransQuad M.V (saddleY M.V _) < (r : ℝ)
        rw [hlong, htrans]
        have hquad : saddleLongQuad M.V (q.val.1 * ς) =
            saddleLongQuad M.V q.val.1 := by
          have hsign : ς ^ 2 = 1 := by rcases hς.1 with h | h <;> norm_num [h]
          rw [saddleLongQuad, saddleLongQuad, mul_pow, hsign, mul_one]
        rw [hquad]
        exact ⟨hs, hy⟩
      have hχzero : χ q.val.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2.1 h))
      have hjzero : j (T.Ψ q) = 0 := by
        change tubeCurrent r T χ ε (T.Ψ q) = 0
        simp only [hcurrent.1 q, transverseFluxDensity, hχzero, zero_mul, zero_div,
          zero_smul]
      apply False.elim
      apply hx
      rw [indicator_of_mem hxD]
      change f (T.Ψ q) = 0
      simp only [f, hjzero, eNorm_zero, zero_pow two_ne_zero, mul_zero]
    · exact ⟨q, ⟨q.property, hs⟩, rfl⟩
  have hregion : flowResistance M.V ε j D ≤ flowResistance M.V ε j A := by
    unfold flowResistance
    apply mul_le_mul_right _ _
    change (∫⁻ x in D, f x) ≤ ∫⁻ x in A, f x
    rw [← lintegral_indicator hDm, ← setLIntegral_eq_of_support_subset hsupp]
    apply lintegral_mono
    intro x
    exact indicator_le_self' (fun _ _ => zero_le) x
  obtain ⟨hraw, hgauss, _⟩ := hbound ε hεsmall
  have haccess' : flowResistance M.V ε j A ≤ ENNReal.ofReal
      (B * (ε : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp ((M.V.U M.V.z - T.δa) / ε)) := by
    exact hraw.trans (ENNReal.ofReal_le_ofReal (by norm_num at hgauss ⊢; exact hgauss))
  have hpol : (ε : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-(T.δa / 2) / ε) ≤ P := by
    simpa only [neg_div, Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv, neg_mul] using
      hpoly ((ε : ℝ)⁻¹) (inv_nonneg.mpr ε.property.1.le)
  have hexp : Real.exp ((M.V.U M.V.z - T.δa) / (ε : ℝ)) =
      Real.exp (-(T.δa / 2) / ε) *
        Real.exp ((M.V.U M.V.z - T.δa / 2) / ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (hregion.trans haccess').trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ |B| * (ε : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.exp ((M.V.U M.V.z - T.δa) / ε) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self B)
          (Real.rpow_nonneg ε.property.1.le _)) (Real.exp_pos _).le
    _ = |B| * ((ε : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-(T.δa / 2) / ε)) *
        Real.exp ((M.V.U M.V.z - T.δa / 2) / ε) := by rw [hexp]; ring
    _ ≤ |B| * P * Real.exp ((M.V.U M.V.z - T.δa / 2) / ε) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le

end EyringKramer.Sharpness

end
