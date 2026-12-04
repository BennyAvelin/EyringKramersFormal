/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Flow
import EyringKramer.Capacity.AccessGaussian

/-! # Measurability of the tube current

The parameter-space formula for the tube current is measurable, and its extension through the
tube embedding remains measurable.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/-- The zero-extended tube current is measurable. -/
theorem measurable_tubeCurrent {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    (r : {r : ℝ // IsNeckScale V r}) {ς : ℝ} (T : AccessTube V Tm r ς)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ε : Ioc (0 : ℝ) 1) : Measurable (tubeCurrent r T χ ε) := by
  classical
  let Q := tubeParameterSet T
  obtain ⟨W, hW, hQW, hsmooth, hinj, _⟩ := T.exists_open_diffeo
  have hQm : MeasurableSet Q := measurableSet_Icc.prod isClosed_closure.measurableSet
  have hE : MeasurableEmbedding (tubeEmbedding T) :=
    ContinuousOn.measurableEmbedding hQm (hsmooth.continuousOn.mono hQW) (hinj.mono hQW)
  have hD := (hsmooth.continuousOn_fderiv_of_isOpen hW (by norm_num)).mono hQW
  have hcD := continuousOn_iff_continuous_domRestrict.1 hD
  have hcJ : Continuous (fun q : Q => tubeJacobian T q) :=
    (ContinuousLinearMap.continuous_det.comp (hcD.clm_comp continuous_const)).abs
  let jQ : Q → EuclideanSpace ℝ (Fin d) := fun q =>
    (transverseFluxDensity V r χ ε q.val.2 / tubeJacobian T q) •
      fderiv ℝ T.Ψ q (1, 0)
  have hmjQ : Measurable jQ :=
    (((continuous_transverseFluxDensity r hχ ε).comp
      (continuous_snd.comp continuous_subtypeVal)).measurable.div hcJ.measurable).smul
        (hcD.clm_apply continuous_const).measurable
  have hm := hE.measurable_extend hmjQ
    (measurable_const (a := (0 : EuclideanSpace ℝ (Fin d))))
  convert hm using 1
  funext x
  by_cases hx : x ∈ tubeImage T
  · obtain ⟨q, rfl⟩ := hx
    rw [hE.injective.extend_apply]
    change tubeCurrent r T χ ε (T.Ψ q) = jQ q
    have hq : T.Ψ q ∈ tubeImage T := ⟨q, rfl⟩
    have hinv :
        (Equiv.ofInjective (tubeEmbedding T) (tubeEmbedding T).injective).symm
          ⟨T.Ψ q, hq⟩ = q := Equiv.ofInjective_symm_apply _ q
    simp only [tubeCurrent, dite_eq_left hq, hinv, jQ]
  · rw [Function.extend_apply' _ _ _ (fun h => hx h)]
    simp only [tubeCurrent, dite_eq_right hx]

end EyringKramer

end
