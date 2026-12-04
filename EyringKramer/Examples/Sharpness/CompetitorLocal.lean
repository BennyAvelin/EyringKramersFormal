/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.CompetitorCoordinates
public import EyringKramer.Examples.Sharpness.CompetitorMoments
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-! # The mixed-quartic estimate in intrinsic neck coordinates

The physical mixed-quartic integrals give expansions in intrinsic saddle coordinates
for either sign in the exponent. The longitudinal intervals are taken inside the fixed
exact rectangle, so the positive quartic exponential is integrated on a bounded set.
-/

public noncomputable section

open Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness.Competitor

/-- The transverse half-width of the actual open neck. -/
@[expose] def width (M : Model) (r : ℝ) : ℝ := Real.sqrt (2 * r / M.b)

/-- A positive neck scale gives a positive transverse half-width. -/
theorem width_pos (M : Model) {r : ℝ} (hr : 0 < r) : 0 < width M r :=
  Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hr) M.b_pos)

/-- The transverse isometry pulls the open neck disk back to the interval
with endpoints `-width M r` and `width M r`. -/
theorem transverse_preimage (M : Model) (r : ℝ) :
    transverseEquiv M ⁻¹' neckY M.V r = Ioo (-width M r) (width M r) := by
  ext y
  change saddleTransQuad M.V (transverseEquiv M y) < r ↔ _
  rw [transverse_quad_subtype]
  change M.b / 2 * y ^ 2 < r ↔ -width M r < y ∧ y < width M r
  rw [← abs_lt, width, Real.lt_sqrt (abs_nonneg y), sq_abs, lt_div_iff₀ M.b_pos]
  constructor <;> intro h <;> linarith only [h]

/-- An inscribed rectangle of the given longitudinal width and the full transverse
neck width still satisfies the exact neck conditions. -/
theorem smaller_rectangle (M : Model) {l t : ℝ} (hD : IsExactRectangle M l t)
    (r : {r : ℝ // IsNeckScale M.V r})
    (hbox : closure (neckBox M.V r) ⊆ rectangle l t)
    {j : ℝ} (hj : 0 < j) (hjsq : M.profile.a / 2 * j ^ 2 ≤ 4 * (r : ℝ)) :
    IsExactRectangle M j (width M r) := by
  have hw := width_pos M r.property.pos
  have hwsq : width M r ^ 2 = 2 * (r : ℝ) / M.b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le r.property.pos.le) M.b_pos.le)
  refine ⟨hj, hw, fun x hx => hD.2.2 x (subset_closure (hbox (subset_closure ?_)))⟩
  obtain ⟨hs, hy⟩ := closure_rectangle_bounds hx
  have hs2 : (x 0) ^ 2 ≤ j ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hy2 : (x 1) ^ 2 ≤ width M r ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  constructor
  · rw [(saddle_quadratics M x).1]
    have hmul := mul_le_mul_of_nonneg_left hs2 (half_pos M.profile.a_pos).le
    exact (hmul.trans hjsq).trans_lt (by linarith only [r.property.pos])
  · rw [(saddle_quadratics M x).2]
    have hmul := mul_le_mul_of_nonneg_left hy2 (half_pos M.b_pos).le
    rw [hwsq] at hmul
    have heq : M.b / 2 * (2 * (r : ℝ) / M.b) = (r : ℝ) := by
      field_simp [M.b_pos.ne']
    exact (hmul.trans_eq heq).trans_lt (by linarith only [r.property.pos])

private theorem integral_rectangle (l t : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Continuous f) :
    (∫ x in rectangle l t, f x) =
      ∫ s in Ioo (-l) l, ∫ y in Ioo (-t) t, f (point s y) := by
  let e := TauCeti.euclideanPlaneEquivProd
  let S := Ioo (-l) l ×ˢ Ioo (-t) t
  let g : ℝ × ℝ → ℝ := fun q => f (point q.1 q.2)
  have hg : Continuous g := by
    convert hf.comp TauCeti.euclideanPlaneEquivProdL.symm.continuous using 1
    funext q
    change f (point q.1 q.2) = f (TauCeti.euclideanPlaneEquivProdL.symm q)
    rw [TauCeti.euclideanPlaneEquivProdL_symm_apply]
    rfl
  have hi : IntegrableOn g S (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpre : e ⁻¹' S = rectangle l t := by
    ext x
    simp only [e, S, TauCeti.euclideanPlaneEquivProd_apply, mem_preimage,
      mem_prod, mem_Ioo, rectangle, mem_ofPred_eq, abs_lt]
  have hpoint (x : EuclideanSpace ℝ (Fin 2)) : point (x 0) (x 1) = x := by
    ext i
    fin_cases i <;> rfl
  have hh := TauCeti.measurePreserving_euclideanPlaneEquivProd.setIntegral_preimage_emb
    e.measurableEmbedding g S
  rw [hpre] at hh
  simp only [g, TauCeti.euclideanPlaneEquivProd_apply] at hh
  change (∫ x in rectangle l t, f (point (x 0) (x 1))) = _ at hh
  simp_rw [hpoint] at hh
  rw [Measure.volume_eq_prod] at hh
  exact hh.trans (setIntegral_prod g hi)

/-- Inside an exact rectangle, the saddle remainder in physical coordinates is
`c * (x 0)² * (x 1)²`. -/
theorem remainder_eq (M : Model) {l t : ℝ} (hD : IsExactRectangle M l t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectangle l t) :
    saddleRemainder M.V x = M.c * (x 0) ^ 2 * (x 1) ^ 2 := by
  rw [saddleRemainder, (hD.2.2 x (subset_closure hx)).1,
    (saddle_quadratics M x).1, (saddle_quadratics M x).2]
  ring

/-- The same quadratic remainder holds for either intrinsic longitudinal interval
contained in the neck box, with the squared transverse cutoff. -/
theorem local_integral_moments (M : Model) {l t : ℝ} (hD : IsExactRectangle M l t)
    (r : {r : ℝ // IsNeckScale M.V r})
    (hbox : closure (neckBox M.V r) ⊆ rectangle l t)
    (j : ℝ) (hj : 0 < j) (hjsq : M.profile.a / 2 * j ^ 2 ≤ 4 * (r : ℝ))
    (ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ) (hχ : IsTransverseCutoff M.V r χ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) →
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(∫ s in Ioo (-j) j, ∫ y in neckY M.V r,
            χ y ^ 2 * Real.exp (-(saddleLongQuad M.V s + saddleTransQuad M.V y) / ε) *
              Real.exp (sign * saddleRemainder M.V (saddleChart M.V ς (s, y)) / ε)) /
            (saddleI M.V ε * saddleZ M.V ε) -
          (1 + sign * M.c / (M.profile.a * M.b) * ε)| ≤ C * (ε : ℝ) ^ 2 := by
  have hsmall := smaller_rectangle M hD r hbox hj hjsq
  let W := fun x => liftedCutoff M.V χ x ^ 2
  obtain ⟨C, hC, ε₀, hε₀, hmoment⟩ := quartic_lebesgue_moments M j (width M r) hsmall W
    (isEvenWeight_liftedCutoff_sq M r χ hχ)
  refine ⟨C, hC, ε₀, hε₀, fun sign hsign ε hεsmall => ?_⟩
  let f := fun x : EuclideanSpace ℝ (Fin 2) => W x * Real.exp
    ((-(M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) +
      sign * M.c * (x 0) ^ 2 * (x 1) ^ 2) / ε)
  have hcut : Continuous (liftedCutoff M.V χ) := hχ.1.continuous.comp
    (((ℝ ∙ saddleAxis M.V)ᗮ.orthogonalProjectionOnto).continuous.comp
      (continuous_id.sub continuous_const))
  have hf : Continuous f := by dsimp only [f, W]; fun_prop
  have habs : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hsq : ς ^ 2 = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hfun (s y : ℝ) (hs : s ∈ Ioo (-j) j)
      (hy : y ∈ Ioo (-width M r) (width M r)) :
      f (point s y) =
        χ (transverseEquiv M y) ^ 2 *
          Real.exp (-(saddleLongQuad M.V s + saddleTransQuad M.V (transverseEquiv M y)) / ε) *
          Real.exp (sign * saddleRemainder M.V
            (saddleChart M.V ς (s, transverseEquiv M y)) / ε) := by
    have hx : point (s * ς) y ∈ rectangle j (width M r) := by
      exact ⟨by simpa only [point, PiLp.toLp_apply, cons_val_zero, abs_mul, habs, mul_one]
        using abs_lt.mpr hs, abs_lt.mpr hy⟩
    have hR : saddleRemainder M.V (saddleChart M.V ς (s, transverseEquiv M y)) =
        M.c * s ^ 2 * y ^ 2 := by
      rw [chart_point]
      change saddleRemainder M.V (point (s * ς) y) = _
      rw [remainder_eq M hsmall hx]
      simp only [point, PiLp.toLp_apply, cons_val_zero, cons_val_one, mul_pow, hsq,
        mul_one]
    have hW : W (point s y) = χ (transverseEquiv M y) ^ 2 := by
      have hh := chart_cutoff M 1 χ (s, transverseEquiv M y)
      rw [chart_point] at hh
      change liftedCutoff M.V χ (point (s * 1) y) = _ at hh
      rw [mul_one] at hh
      exact congrArg (· ^ 2) hh
    rw [hR, transverse_quad_subtype, saddleLongQuad, (saddle_data M).1]
    change f (point s y) = χ (transverseEquiv M y) ^ 2 *
      Real.exp (-(M.profile.a / 2 * s ^ 2 + M.b / 2 * y ^ 2) / ε) *
        Real.exp (sign * (M.c * s ^ 2 * y ^ 2) / ε)
    dsimp only [f]
    rw [hW]
    simp only [point, PiLp.toLp_apply, cons_val_zero, cons_val_one]
    have hphase : (-(M.profile.a * s ^ 2 / 2 + M.b * y ^ 2 / 2) +
        sign * M.c * s ^ 2 * y ^ 2) / (ε : ℝ) =
        -(M.profile.a / 2 * s ^ 2 + M.b / 2 * y ^ 2) / ε +
          sign * (M.c * s ^ 2 * y ^ 2) / ε := by ring
    rw [hphase, Real.exp_add]
    ring
  have hintegral : (∫ x in rectangle j (width M r), f x) =
      ∫ s in Ioo (-j) j, ∫ y in neckY M.V r,
        χ y ^ 2 * Real.exp (-(saddleLongQuad M.V s + saddleTransQuad M.V y) / ε) *
          Real.exp (sign * saddleRemainder M.V (saddleChart M.V ς (s, y)) / ε) := by
    rw [integral_rectangle _ _ _ hf]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hh := (transverseEquiv M).measurePreserving.setIntegral_preimage_emb
      (transverseEquiv M).toHomeomorph.measurableEmbedding
      (fun y => χ y ^ 2 * Real.exp
        (-(saddleLongQuad M.V s + saddleTransQuad M.V y) / ε) *
          Real.exp (sign * saddleRemainder M.V (saddleChart M.V ς (s, y)) / ε))
      (neckY M.V r)
    rw [transverse_preimage] at hh
    exact (setIntegral_congr_fun measurableSet_Ioo (fun y hy => hfun s y hs hy)).trans hh
  have hnorm : saddleI M.V ε * saddleZ M.V ε =
      2 * Real.pi * (ε : ℝ) / Real.sqrt (M.profile.a * M.b) := by
    have hε := ε.property.1
    have ha := M.profile.a_pos
    rw [(gaussian_normalizations M ε).1, (gaussian_normalizations M ε).2,
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (ε : ℝ) / M.profile.a),
      show 2 * Real.pi * (ε : ℝ) / M.profile.a *
        (2 * Real.pi * (ε : ℝ) / M.b) =
        (2 * Real.pi * (ε : ℝ)) ^ 2 / (M.profile.a * M.b) by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hh := hmoment sign hsign ε hεsmall
  change |(∫ x in rectangle j (width M r), f x) / _ - _| ≤ _ at hh
  rwa [hintegral, ← hnorm] at hh

end EyringKramer.Sharpness.Competitor

end
