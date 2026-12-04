/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.GaussianIntegration.Integration
import EyringKramer.GaussianIntegration.Moments
import EyringKramer.Lib.Calculus.QuadraticCutoff
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-! # The transverse cutoff and its Gaussian normalization

The transverse cutoff exists, is even, and preserves the Gaussian normalizations up to
exponentially small relative errors.
-/

public section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace InnerProductSpace

namespace EyringKramer

/--
The relative inner-ball estimate also controls any weighted truncation that retains all the mass
below a fixed positive level. The constants are uniform over those weights.
-/
private theorem gaussian_weighted_setIntegral_ratio
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) {a : ℝ} (ha : 0 < a) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (S : Set E), {x | F x < a} ⊆ S →
        ∀ w : E → ℝ, Measurable w → (∀ x, w x ∈ Icc 0 1) →
          (∀ x, F x < a → w x = 1) →
          ∀ ε : Ioc (0 : ℝ) 1,
            |(∫ x in S, w x * Real.exp (-F x / ε) ∂μ) /
              (∫ x, Real.exp (-F x / ε) ∂μ) - 1| ≤ C * Real.exp (-c / ε) := by
  let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have hmem : (0 : E) ∈ {x | F x < a} := by
    simpa only [mem_ofPred_eq, map_zero] using ha
  obtain ⟨ρ, hρ, hρsub⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_lt F.continuous continuous_const).mem_nhds hmem)
  obtain ⟨δ, hδ, hGaussian⟩ := gaussian_integration μ F hF
  let b := min ρ (δ 0 0)
  have hb : 0 < b := lt_min hρ (hδ 0 0)
  let B := Metric.ball (0 : E) b
  have hlevel : B ⊆ {x | F x < a} :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hρsub
  obtain ⟨K, c, hc, htail⟩ := (hGaussian B (isGaussianDomain_ball hb)).1
  refine ⟨|K|, c, abs_nonneg _, hc, fun S hS w hw h01 hplateau ε => ?_⟩
  let g : E → ℝ := fun x => Real.exp (-F x / ε)
  have hg (x : E) : 0 ≤ g x := (Real.exp_pos _).le
  have hε := ε.property.1
  have hgi : Integrable g μ := by
    have h := (gaussian_integrable_moments_and_tail μ ((ε : ℝ)⁻¹ • F)
      (hF.smul (inv_pos.mpr hε))).1 0 le_rfl
    simpa only [g, Real.rpow_zero, one_mul, smul_apply, smul_eq_mul, neg_mul,
      mul_comm ((ε : ℝ)⁻¹), ← div_eq_mul_inv, neg_div] using h
  have hmass : 0 < ∫ x, g x ∂μ := integral_exp_pos hgi
  have hwi := hgi.bdd_mul hw.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  have hlower : (∫ x in B, g x ∂μ) ≤ ∫ x in S, w x * g x ∂μ := by
    calc
      (∫ x in B, g x ∂μ) = ∫ x in B, w x * g x ∂μ := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        simp only [hplateau x (hlevel hx), one_mul]
      _ ≤ _ := setIntegral_mono_set hwi.integrableOn
        (ae_of_all _ fun x => mul_nonneg (h01 x).1 (hg x))
        (ae_of_all _ (hlevel.trans hS))
  have hupper : (∫ x in S, w x * g x ∂μ) ≤ ∫ x, g x ∂μ :=
    (setIntegral_mono hwi.integrableOn hgi.integrableOn fun x =>
      mul_le_of_le_one_left (hg x) (h01 x).2).trans
      (setIntegral_le_integral hgi (ae_of_all _ hg))
  have hbound := htail 0 0 (Metric.ball_subset_ball (min_le_right _ _)) ε hε ε.property.2
  change |(∫ x in B, g x ∂μ) - (∫ x, g x ∂μ)| ≤ _ at hbound
  have hratio :
      (∫ x in S, w x * g x ∂μ) / (∫ x, g x ∂μ) - 1 =
        ((∫ x in S, w x * g x ∂μ) - (∫ x, g x ∂μ)) / (∫ x, g x ∂μ) := by
    rw [sub_div, div_self hmass.ne']
  change |(∫ x in S, w x * g x ∂μ) / (∫ x, g x ∂μ) - 1| ≤ _
  rw [hratio, abs_div, abs_of_pos hmass]
  apply (div_le_iff₀ hmass).2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hupper)]
  calc
    _ ≤ (∫ x, g x ∂μ) - ∫ x in B, g x ∂μ := sub_le_sub_left hlower _
    _ ≤ |(∫ x in B, g x ∂μ) - ∫ x, g x ∂μ| := by
      rw [← neg_sub]
      exact neg_le_abs _
    _ ≤ K * Real.exp (-c / ε) * ∫ x, g x ∂μ := hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le) hmass.le

/--
The canonical transverse volume is the Hausdorff measure in the definition of the full
transverse integral.
-/
private theorem saddleZ_eq_integral_transverse {d : ℕ} (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) (ε : Ioc (0 : ℝ) 1) :
    saddleZ V ε = ∫ y : (ℝ ∙ saddleAxis V)ᗮ, Real.exp (-saddleTransQuad V y / ε) := by
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  have hne : saddleAxis V ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at he
    exact zero_ne_one he
  have hdim : Module.finrank ℝ Y = d - 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin]
    have := V.isEKPotential.two_le_dim
    omega
  have hmap : Measure.map (Subtype.val : Y → EuclideanSpace ℝ (Fin d)) volume =
      (μHE[d - 1]).restrict (Y : Set (EuclideanSpace ℝ (Fin d))) := by
    have hRange : range (Subtype.val : Y → EuclideanSpace ℝ (Fin d)) = (Y : Set _) := by
      change range (Subtype.val : ↥(Y : Set _) → EuclideanSpace ℝ (Fin d)) = (Y : Set _)
      exact Subtype.range_val
    have h := Y.subtypeₗᵢ.isometry.map_euclideanHausdorffMeasure (d := d - 1)
    simpa only [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, hRange] using h
  rw [saddleZ_eq, ← hmap]
  exact Y.subtypeₗᵢ.isometry.isClosedEmbedding.integral_map _

/--
A transverse cutoff exists at each neck scale. Every such cutoff is even, and its Gaussian
integrals with cutoff powers zero, one, and two have exponentially small relative errors
compared with `saddleZ V ε`. The integrals over `neckI V r` and `neckJ V r` have the same type
of error compared with `saddleI V ε`.
-/
theorem exists_transverse_cutoff {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) :
    (∃ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ) ∧
    ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      (∀ y, χ (-y) = χ y) ∧ ∃ C c : ℝ, 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
        (∀ k : ℕ, k ≤ 2 →
          |(∫ y in neckY V r, χ y ^ k * Real.exp (-saddleTransQuad V y / ε)) /
            saddleZ V ε - 1| ≤ C * Real.exp (-c / ε)) ∧
        |(∫ s in neckI V r, Real.exp (-saddleLongQuad V s / ε)) / saddleI V ε - 1| ≤
          C * Real.exp (-c / ε) ∧
        |truncatedNormalization V r ε / saddleI V ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨⟨hlam, he, _⟩, O, hO, hQ, _⟩ := saddle_precision_posDef V
  obtain ⟨_, hrange, _, hquad, _⟩ := saddle_model_integrals V O 1 hO
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  let H := hessianMatrix V.U V.isEKPotential.smooth V.z
  let G : QuadraticForm ℝ Y :=
    (1 / 2 : ℝ) • (H.toQuadraticForm'.comp
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp Y.subtype))
  have hG_eq (y : Y) : G y = saddleTransQuad V y := by
    simp only [G, H, smul_apply, smul_eq_mul, QuadraticMap.comp_apply, LinearMap.comp_apply,
      Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', saddleTransQuad, LinearEquiv.coe_coe,
      WithLp.coe_linearEquiv, Submodule.subtype_apply]
  have hG : G.PosDef := by
    intro y hy
    have hy_range : (y : EuclideanSpace ℝ (Fin d)) ∈ range (frameTransverse O) := by
      rw [hrange]
      exact y.property
    obtain ⟨z, hz⟩ := hy_range
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hy
      apply Subtype.ext
      simpa only [hz0, frameTransverse, transverseInsert, PiLp.zero_apply, zero_smul,
        Finset.sum_const_zero, map_zero, Submodule.coe_zero] using hz.symm
    rw [hG_eq, saddleTransQuad, ← hz, ← hquad z]
    apply mul_pos (by norm_num)
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hz0)
  have hr := r.property.pos
  refine ⟨?_, fun χ hχ => ?_⟩
  · simpa only [IsTransverseCutoff, neckY, hG_eq] using exists_quadratic_level_cutoff G hG r hr
  rcases hχ with ⟨hsmooth, _, _, h01, hone, _, κ, hκ⟩
  have heven (y : Y) : χ (-y) = χ y := by
    rw [hκ, hκ, ← hG_eq, ← hG_eq, QuadraticMap.map_neg]
  let g : QuadraticForm ℝ ℝ := (saddleLam V / 2) • QuadraticMap.sq
  have hg_eq (s : ℝ) : g s = saddleLongQuad V s := by
    rw [saddleLongQuad, smul_apply, QuadraticMap.sq_apply, smul_eq_mul, pow_two]
  have hg : g.PosDef := by
    intro s hs
    rw [hg_eq, saddleLongQuad]
    exact mul_pos (half_pos hlam) (sq_pos_of_ne_zero hs)
  obtain ⟨CY, cY, hCY, hcY, hY⟩ :=
    gaussian_weighted_setIntegral_ratio volume G hG (a := (r : ℝ) / 4) (by positivity)
  obtain ⟨CI, cI, hCI, hcI, hI⟩ :=
    gaussian_weighted_setIntegral_ratio volume g hg (a := (r : ℝ) / 16) (by positivity)
  let C := max CY CI
  let c := min cY cI
  refine ⟨heven, C, c, lt_min hcY hcI, fun ε => ?_⟩
  have hwiden {A b : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C) (hcb : c ≤ b) :
      A * Real.exp (-b / ε) ≤ C * Real.exp (-c / ε) :=
    mul_le_mul hAC
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hcb) ε.property.1.le))
      (Real.exp_pos _).le (hA.trans hAC)
  have hYsub : {y | G y < (r : ℝ) / 4} ⊆ neckY V r := by
    intro y hy
    change G y < (r : ℝ) / 4 at hy
    change saddleTransQuad V y < (r : ℝ)
    rw [← hG_eq]
    linarith only [hy, hr]
  have hlong (S : Set ℝ) (hS : {s | g s < (r : ℝ) / 16} ⊆ S) :
      |(∫ s in S, Real.exp (-saddleLongQuad V s / ε)) / saddleI V ε - 1| ≤
        C * Real.exp (-c / ε) := by
    have h := hI S hS (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun _ _ => rfl) ε
    rw [saddleI_eq]
    simpa only [one_mul, hg_eq] using h.trans (hwiden hCI (le_max_right _ _) (min_le_right _ _))
  refine ⟨fun k _ => ?_, hlong _ ?_, hlong _ ?_⟩
  · have h := hY (neckY V r) hYsub (fun y => χ y ^ k) (hsmooth.continuous.measurable.pow_const k)
      (fun y => ⟨pow_nonneg (h01 y).1 _, pow_le_one₀ (h01 y).1 (h01 y).2⟩)
      (fun y hy => by rw [hone y (le_of_lt ((hG_eq y) ▸ hy)), one_pow]) ε
    rw [saddleZ_eq_integral_transverse V he]
    simpa only [hG_eq] using h.trans (hwiden hCY (le_max_left _ _) (min_le_left _ _))
  · intro s hs
    change g s < (r : ℝ) / 16 at hs
    change saddleLongQuad V s < 4 * (r : ℝ)
    rw [← hg_eq]
    linarith only [hs, hr]
  · intro s hs
    change g s < (r : ℝ) / 16 at hs
    change saddleLongQuad V s < (r : ℝ) / 16
    rwa [hg_eq] at hs

end EyringKramer

end
