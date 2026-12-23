/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
public import TauCeti.Analysis.Sobolev.W1p.Basic
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.EndFaceBoundary
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.LocalSaddle.BoxRigidity
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-! # Sobolev traces on the end faces of a local saddle box -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

universe u

private theorem face_integral_bound {F : Type u} [MeasurableSpace F]
    (ν : Measure F) [SFinite ν] {a : ℝ} (ha : 0 < a) {f : ℝ × F → ℝ}
    (hf : MemLp f 2 ((volume.restrict (Ioo (-a) a)).prod ν)) :
    MemLp (fun y => ∫ t in Ioo (-a) a, f (t, y)) 2 ν ∧
      lpNorm (fun y => ∫ t in Ioo (-a) a, f (t, y)) 2 ν ≤
        Real.sqrt (2 * a) * lpNorm f 2 ((volume.restrict (Ioo (-a) a)).prod ν) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-a) a)
  have hmass : (volume : Measure ℝ).real (Ioo (-a) a) = 2 * a := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hsq : Integrable (fun p => f p ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hmeas : AEStronglyMeasurable (fun y => ∫ t, f (t, y) ∂μ) ν :=
    hf.aestronglyMeasurable.prod_swap.integral_prod_right'
  -- Bound the integral on each axial slice before integrating over the cross-section.
  have hbound : ∀ᵐ y ∂ν, (∫ t, f (t, y) ∂μ) ^ 2 ≤
      (2 * a) * ∫ t, f (t, y) ^ 2 ∂μ := by
    filter_upwards [hsq.prod_left_ae] with y hy
    rw [← hmass]
    exact TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq _ _
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hy
  have hi : Integrable (fun y => (2 * a) * ∫ t, f (t, y) ^ 2 ∂μ) ν :=
    hsq.integral_prod_right.const_mul _
  have hout : MemLp (fun y => ∫ t, f (t, y) ∂μ) 2 ν := by
    apply (memLp_two_iff_integrable_sq hmeas).2
    exact hi.mono' (hmeas.pow 2) (hbound.mono fun y hy => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hout, ?_⟩
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).1
  have hnorm {α : Type u} [MeasurableSpace α] {m : Measure α} {v : α → ℝ}
      (hv : MemLp v 2 m) : lpNorm v 2 m ^ 2 = ∫ x, v x ^ 2 ∂m := by
    rw [← toReal_eLpNorm, ← Lp.norm_toLp v hv, Lp.norm_sq_eq_integral_of_ae_eq hv.coeFn_toLp]
    simp only [Real.norm_eq_abs, sq_abs]
  change lpNorm (fun y => ∫ t, f (t, y) ∂μ) 2 ν ^ 2 ≤
    (Real.sqrt (2 * a) * lpNorm f 2 (μ.prod ν)) ^ 2
  rw [hnorm hout, mul_pow, Real.sq_sqrt (by positivity),
    hnorm (show MemLp f 2 (μ.prod ν) from hf), integral_prod_symm _ hsq, ← integral_const_mul]
  exact integral_mono_ae ((memLp_two_iff_integrable_sq hmeas).1 hout) hi hbound

private theorem smooth_face_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : b = -a ∨ b = a)
    (x e y : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ t in Ioo (-a) a,
      (f (x + t • e + y) + (t + b) * ⟪∇ f (x + t • e + y), e⟫)) / (2 * a) =
      f (x + b • e + y) := by
  let v (t : ℝ) := f (x + t • e + y)
  let w (t : ℝ) := (t + b) * v t
  let D (t : ℝ) := v t + (t + b) * ⟪∇ f (x + t • e + y), e⟫
  -- The kernel times the smooth representative has the required integrand as derivative.
  have hw (t : ℝ) : HasDerivAt w (D t) t := by
    have hc : HasDerivAt (fun s : ℝ => x + s • e + y) e t :=
      by simpa only [one_smul] using
        (((hasDerivAt_id' t).smul_const e).const_add x).add_const y
    have hv : HasDerivAt v ⟪∇ f (x + t • e + y), e⟫ t := by
      rw [inner_gradient_left]
      exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hc
    simpa only [D, w, one_mul] using ((hasDerivAt_id' t).add_const b).fun_mul hv
  have hD : Continuous D := by
    dsimp only [D, v]
    exact (hf.continuous.comp (by fun_prop)).add
      ((continuous_id.add continuous_const).mul
        ((hf.continuous_gradient (by norm_num)).comp (by fun_prop) |>.inner continuous_const))
  have hle : -a ≤ a := by linarith
  change (∫ t in Ioo (-a) a, D t) / (2 * a) = v b
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hw t) (hD.intervalIntegrable _ _),
    div_eq_iff (by positivity : 2 * a ≠ 0)]
  rcases hb with rfl | rfl <;> dsimp only [w] <;> ring

private theorem exists_box_face_trace {d : ℕ} (Ω : TopologicalSpace.Opens (Spectral.Point d))
    {a b : ℝ} (ha : 0 < a) (hb : b = -a ∨ b = a)
    (x e : Spectral.Point d) (he : ‖e‖ = 1)
    (I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d)
    (ν : Measure (Spectral.Point (d - 1))) [SFinite ν]
    (hmap : MeasurePreserving (fun p : ℝ × Spectral.Point (d - 1) => x + p.1 • e + I p.2)
      ((volume.restrict (Ioo (-a) a)).prod ν) (volume.restrict Ω)) :
    ∃ T : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 ν,
      (∀ u : TauCeti.W1p volume Ω 2, (T u : Spectral.Point (d - 1) → ℝ) =ᵐ[ν]
        fun y => (∫ t in Ioo (-a) a, (TauCeti.W1p.value u (x + t • e + I y) +
          (t + b) * ⟪TauCeti.W1p.gradient u (x + t • e + I y), e⟫)) / (2 * a)) ∧
      ∀ (u : TauCeti.W1p volume Ω 2) (f : Spectral.Point d → ℝ), ContDiff ℝ 1 f →
        TauCeti.W1p.value u =ᵐ[volume.restrict Ω] f →
        (T u : Spectral.Point (d - 1) → ℝ) =ᵐ[ν] fun y => f (x + b • e + I y) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-a) a)
  let W := TauCeti.W1p volume Ω 2
  let C (p : ℝ × Spectral.Point (d - 1)) := x + p.1 • e + I p.2
  let V (u : W) (p : ℝ × Spectral.Point (d - 1)) := TauCeti.W1p.value u (C p)
  let G (u : W) (p : ℝ × Spectral.Point (d - 1)) := TauCeti.W1p.gradient u (C p)
  let K (u : W) (p : ℝ × Spectral.Point (d - 1)) := (p.1 + b) * ⟪G u p, e⟫
  let F (u : W) := V u + K u
  let A (u : W) (y : Spectral.Point (d - 1)) := ∫ t, F u (t, y) ∂μ
  have hp : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Ioo (-a) a :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hK (u : W) : ∀ᵐ p ∂μ.prod ν, ‖K u p‖ ≤ (2 * a) * ‖G u p‖ := by
    filter_upwards [hp] with p hpt
    have hpb : |p.1 + b| ≤ 2 * a := by
      apply (abs_add_le ..).trans
      have ht : |p.1| ≤ a := abs_le.2 ⟨hpt.1.le, hpt.2.le⟩
      have hb' : |b| = a := by rcases hb with rfl | rfl <;> simp [ha.le]
      linarith only [ht, hb']
    calc
      ‖K u p‖ = |p.1 + b| * |⟪G u p, e⟫| := abs_mul _ _
      _ ≤ (2 * a) * ‖G u p‖ := by
        apply mul_le_mul hpb _ (abs_nonneg _) (by positivity)
        simpa only [he, mul_one] using abs_real_inner_le_norm (G u p) e
  have hV (u : W) := (Lp.memLp (TauCeti.W1p.value u)).comp_measurePreserving hmap
  have hG (u : W) := (Lp.memLp (TauCeti.W1p.gradient u)).comp_measurePreserving hmap
  have hKm (u : W) : AEStronglyMeasurable (K u) (μ.prod ν) :=
    ((measurable_fst.add measurable_const).aestronglyMeasurable).mul
      ((hG u).aestronglyMeasurable.inner aestronglyMeasurable_const)
  have hKlp (u : W) : MemLp (K u) 2 (μ.prod ν) :=
    ((hG u).norm.const_mul (2 * a)).mono' (hKm u) (hK u)
  have hF (u : W) : MemLp (F u) 2 (μ.prod ν) := (hV u).add (hKlp u)
  have hFnorm (u : W) : lpNorm (F u) 2 (μ.prod ν) ≤ (1 + 2 * a) * ‖u‖ := by
    have hv : lpNorm (V u) 2 (μ.prod ν) = ‖TauCeti.W1p.value u‖ := by
      rw [← toReal_eLpNorm, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmap)
    have hg : lpNorm (G u) 2 (μ.prod ν) = ‖TauCeti.W1p.gradient u‖ := by
      rw [← toReal_eLpNorm, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmap)
    calc
      _ ≤ lpNorm (V u) 2 (μ.prod ν) + lpNorm (K u) 2 (μ.prod ν) :=
        lpNorm_add_le (hV u) (by norm_num)
      _ ≤ ‖TauCeti.W1p.value u‖ + (2 * a) * ‖TauCeti.W1p.gradient u‖ := by
        rw [hv, ← hg]
        exact add_le_add le_rfl (lpNorm_le_mul_lpNorm_of_ae_le_mul (hKm u) (hG u) (hK u))
      _ ≤ (1 + 2 * a) * ‖u‖ := by
        rw [add_mul, one_mul]
        exact add_le_add (TauCeti.W1p.norm_value_le u)
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u) (by positivity))
  have hA (u : W) := face_integral_bound ν ha (hF u)
  have hslice {f g : ℝ × Spectral.Point (d - 1) → ℝ} (h : f =ᵐ[μ.prod ν] g) :
      ∀ᵐ y ∂ν, (fun t => f (t, y)) =ᵐ[μ] fun t => g (t, y) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)
  have hint (u : W) : ∀ᵐ y ∂ν, Integrable (fun t => F u (t, y)) μ := by
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hh := (memLp_two_iff_integrable_sq (hF u).aestronglyMeasurable).mp (hF u)
    filter_upwards [hh.prod_left_ae, (hF u).aestronglyMeasurable.prod_swap.prodMk_left] with y hy hm
    exact ((memLp_two_iff_integrable_sq hm).2 hy).integrable (by norm_num)
  let L : W →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun u => (hA u).1.toLp (A u)
      map_add' := by
        intro u v
        apply Lp.ext
        have h : F (u + v) =ᵐ[μ.prod ν] F u + F v := by
          filter_upwards [hmap.quasiMeasurePreserving.ae (TauCeti.W1p.value_add_ae u v),
            hmap.quasiMeasurePreserving.ae (TauCeti.W1p.gradient_add_ae u v)] with p hv hg
          simp only [F, Pi.add_apply, V, K, G, C, hv, hg, inner_add_left]
          ring
        filter_upwards [(hA (u + v)).1.coeFn_toLp, (hA u).1.coeFn_toLp, (hA v).1.coeFn_toLp,
          Lp.coeFn_add ((hA u).1.toLp (A u)) ((hA v).1.toLp (A v)),
          hslice h, hint u, hint v] with y huv hu hv hadd hy hiu hiv
        rw [huv, hadd, Pi.add_apply, hu, hv]
        exact (integral_congr_ae hy).trans (integral_add hiu hiv)
      map_smul' := by
        intro c u
        apply Lp.ext
        have h : F (c • u) =ᵐ[μ.prod ν] c • F u := by
          filter_upwards [hmap.quasiMeasurePreserving.ae (TauCeti.W1p.value_smul_ae c u),
            hmap.quasiMeasurePreserving.ae (TauCeti.W1p.gradient_smul_ae c u)] with p hv hg
          simp only [F, Pi.add_apply, Pi.smul_apply, V, K, G, C, hv, hg, real_inner_smul_left,
            smul_eq_mul]
          ring
        filter_upwards [(hA (c • u)).1.coeFn_toLp, (hA u).1.coeFn_toLp,
          Lp.coeFn_smul c ((hA u).1.toLp (A u)), hslice h] with y hcu hu hsmul hy
        rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, hu]
        exact (integral_congr_ae hy).trans (integral_smul c _) }
  let B := L.mkContinuous (Real.sqrt (2 * a) * (1 + 2 * a)) (fun u => by
    change ‖(hA u).1.toLp (A u)‖ ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm, mul_assoc]
    exact (hA u).2.trans (mul_le_mul_of_nonneg_left (hFnorm u) (Real.sqrt_nonneg _)))
  let T := (2 * a)⁻¹ • B
  have hT (u : W) : (T u : Spectral.Point (d - 1) → ℝ) =ᵐ[ν]
      fun y => A u y / (2 * a) := by
    change (((2 * a)⁻¹ • (hA u).1.toLp (A u) : Lp ℝ 2 ν) : Spectral.Point (d - 1) → ℝ)
      =ᵐ[ν] _
    filter_upwards [Lp.coeFn_smul (2 * a)⁻¹ ((hA u).1.toLp (A u)),
      (hA u).1.coeFn_toLp] with y hs hy
    rw [hs, Pi.smul_apply, hy, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨T, hT, ?_⟩
  intro u f hf huv
  have hug := TauCeti.W1p.gradient_ae_eq_of_contDiffOn u hf.contDiffOn huv
  have h : F u =ᵐ[μ.prod ν] fun p => f (C p) + (p.1 + b) * ⟪∇ f (C p), e⟫ := by
    filter_upwards [hmap.quasiMeasurePreserving.ae huv, hmap.quasiMeasurePreserving.ae hug]
      with p hv hg
    simp only [F, Pi.add_apply, V, K, G, C, hv, hg]
  filter_upwards [hT u, hslice h] with y hy hy'
  rw [hy]
  change (∫ t, F u (t, y) ∂μ) / (2 * a) = _
  rw [integral_congr_ae hy']
  exact smooth_face_integral ha hb x e (I y) hf

-- The range condition makes the transverse frame span the orthogonal complement of the axis.
set_option linter.unusedVariables false in
/-- The two end traces given by the weak axial derivative and an affine kernel. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_local_box_end_face_traces
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    (hN : IsOpen N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩;
    let g := saddleGeometry z;
    let a := Real.sqrt (8 * N.r / g.2.1);
    ∀ (I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d)
      (hI : Set.range I = {y | (⟪y, g.1⟫ : ℝ) = 0}),
      let Y := {y : Spectral.Point (d - 1) |
        EyringKramer.Multiwell.LocalSaddle.precisionQuadratic g.2.2 (I y) < N.r};
      ∃ Tneg Tpos : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict Y),
        (∀ u : TauCeti.W1p volume Ω 2,
          (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] fun y =>
            (∫ t in Ioo (-a) a, (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
              (z.val + t • g.1 + I y) + (t + (-1) * a) *
                ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
                  (z.val + t • g.1 + I y), g.1⟫)) / (2 * a)) ∧
        (∀ u : TauCeti.W1p volume Ω 2,
          (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] fun y =>
            (∫ t in Ioo (-a) a, (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
              (z.val + t • g.1 + I y) + (t + (1) * a) *
                ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
                  (z.val + t • g.1 + I y), g.1⟫)) / (2 * a)) ∧
        (∀ (u : TauCeti.W1p volume Ω 2) (f : Spectral.Point d → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) f →
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain] f →
          (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y]
            fun y => f (z.val + ((-1) * a) • g.1 + I y)) ∧
        (∀ (u : TauCeti.W1p volume Ω 2) (f : Spectral.Point d → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) f →
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain] f →
          (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y]
            fun y => f (z.val + ((1) * a) • g.1 + I y)) ∧
        0 < (volume : Measure (Spectral.Point (d - 1))) Y ∧
        (d = 1 → ∀ u : TauCeti.W1p volume Ω 2,
          (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] fun _ => Tneg u 0) ∧
        (d = 1 → ∀ u : TauCeti.W1p volume Ω 2,
          (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] fun _ => Tpos u 0) := by
  intro Ω g a I hI Y
  classical
  obtain ⟨he, hlam, _, _, _, _, _⟩ := saddle_geometry_spec z
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) N.radius_pos) hlam)
  have he' : ‖g.1‖ = 1 := he
  -- Complete the supplied transverse isometry with the unit axial direction.
  let K := (ℝ ∙ g.1)ᗮ
  have hIK (y : Spectral.Point (d - 1)) : I y ∈ K := by
    change I y ∈ (ℝ ∙ g.1)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    change I y ∈ {v | (⟪v, g.1⟫ : ℝ) = 0}
    rw [← hI]
    exact mem_range_self y
  let I' : Spectral.Point (d - 1) →ₗᵢ[ℝ] K :=
    ⟨I.toLinearMap.codRestrict K hIK, I.norm_map⟩
  have hsurj : Function.Surjective I' := by
    intro w
    have hw : (w : Spectral.Point d) ∈ Set.range I := by
      rw [hI]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    obtain ⟨y, hy⟩ := hw
    exact ⟨y, Subtype.ext hy⟩
  let Q := (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ ℝ) (LinearIsometryEquiv.ofSurjective I' hsurj)).trans
      (TauCeti.lineOrthogonalIsometry g.1 he')
  let C (p : ℝ × Spectral.Point (d - 1)) := z.val + p.1 • g.1 + I p.2
  have hC (p : ℝ × Spectral.Point (d - 1)) : C p = z.val + Q (WithLp.toLp 2 p) := by
    rcases p with ⟨t, y⟩
    change z.val + t • g.1 + I y = z.val + Q (WithLp.toLp 2 (t, y))
    rw [show Q (WithLp.toLp 2 (t, y)) = t • g.1 + I y by
      exact TauCeti.lineOrthogonalIsometry_apply g.1 he' t (I' y)]
    exact add_assoc _ _ _
  have hCinj : Function.Injective C := fun p q hpq =>
    WithLp.toLp_injective 2 (Q.injective (add_left_cancel ((hC p).symm.trans (hpq.trans (hC q)))))
  have hvol : MeasurePreserving C ((volume : Measure ℝ).prod volume) volume := by
    rw [show C = (fun q => z.val + q) ∘ Q ∘ WithLp.toLp 2 from funext hC]
    exact (measurePreserving_add_left volume z.val).comp
      (Q.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Spectral.Point (d - 1))))
  -- The product description uses a transverse frame with the same range.
  obtain ⟨J, hJ, hdomain⟩ := (local_saddle_box_product_domain N).2.2.2.2.2.2
  change N.domain = {v | ∃ (t : ℝ) (y : Spectral.Point (d - 1)),
    t ∈ Ioo (-a) a ∧ LocalSaddle.precisionQuadratic g.2.2 (J y) < N.r ∧
      v = z.val + t • g.1 + J y} at hdomain
  have hpre : C ⁻¹' N.domain = Ioo (-a) a ×ˢ Y := by
    ext p
    change C p ∈ N.domain ↔ p.1 ∈ Ioo (-a) a ∧ p.2 ∈ Y
    rw [hdomain]
    constructor
    · rintro ⟨t, y, ht, hy, hx⟩
      obtain ⟨w, hw⟩ : J y ∈ Set.range I := by
        rw [hI, ← hJ]
        exact mem_range_self y
      have hp : p = (t, w) := hCinj (hx.trans (by simp only [C, hw]))
      rw [hp]
      exact ⟨ht, show LocalSaddle.precisionQuadratic g.2.2 (I w) < N.r from hw.symm ▸ hy⟩
    · rintro ⟨ht, hy⟩
      obtain ⟨w, hw⟩ : I p.2 ∈ Set.range J := by
        rw [hJ, ← hI]
        exact mem_range_self p.2
      refine ⟨p.1, w, ht, ?_, ?_⟩
      · change LocalSaddle.precisionQuadratic g.2.2 (I p.2) < N.r at hy
        exact hw.symm ▸ hy
      · simp only [C, hw]
  have hmap : MeasurePreserving C
      ((volume.restrict (Ioo (-a) a)).prod (volume.restrict Y)) (volume.restrict Ω) := by
    rw [Measure.prod_restrict, ← hpre]
    exact hvol.restrict_preimage hN.measurableSet
  have hY : IsOpen Y := by
    apply isOpen_lt _ continuous_const
    simpa only [Function.comp_def, quadraticPhase_eq_dotProduct, LocalSaddle.precisionQuadratic]
      using (continuous_quadraticPhase g.2.2).comp I.continuous
  have hY₀ : (0 : Spectral.Point (d - 1)) ∈ Y := by
    change LocalSaddle.precisionQuadratic g.2.2 (I 0) < N.r
    simpa only [map_zero, LocalSaddle.precisionQuadratic, WithLp.ofLp_zero,
      zero_dotProduct, zero_div] using N.radius_pos
  obtain ⟨Tneg, htneg, hsneg⟩ := exists_box_face_trace Ω ha (b := -a) (Or.inl rfl)
    z.val g.1 he' I (volume.restrict Y) hmap
  obtain ⟨Tpos, htpos, hspos⟩ := exists_box_face_trace Ω ha (b := a) (Or.inr rfl)
    z.val g.1 he' I (volume.restrict Y) hmap
  have hzero (hd : d = 1) (y : Spectral.Point (d - 1)) : y = 0 := by
    subst d
    ext i
    exact Fin.elim0 i
  refine ⟨Tneg, Tpos, ?_, ?_, ?_, ?_, hY.measure_pos volume ⟨0, hY₀⟩, ?_, ?_⟩
  · simpa only [neg_one_mul] using htneg
  · simpa only [one_mul] using htpos
  · intro u f hf hv
    simpa only [neg_one_mul] using hsneg u f (hf.of_le (by norm_num)) hv
  · intro u f hf hv
    simpa only [one_mul] using hspos u f (hf.of_le (by norm_num)) hv
  · intro hd u
    exact Filter.Eventually.of_forall fun y => congrArg (Tneg u) (hzero hd y)
  · intro hd u
    exact Filter.Eventually.of_forall fun y => congrArg (Tpos u) (hzero hd y)

-- The quantified range equality places the transverse coordinates in the same hyperplane.
set_option linter.unusedVariables false in
/-- The affine Dirichlet class has opposite end values and contains no constants. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_affine_end_face_values
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    (hN : IsOpen N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩;
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫);
    let g := saddleGeometry z;
    let a := Real.sqrt (8 * N.r / g.2.1);
    ∀ (I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d)
      (hI : Set.range I = {y | (⟪y, g.1⟫ : ℝ) = 0}),
      let Y := {y : Spectral.Point (d - 1) |
        EyringKramer.Multiwell.LocalSaddle.precisionQuadratic g.2.2 (I y) < N.r};
      ∃ Tneg Tpos : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict Y),
        (∀ u : TauCeti.W1p volume Ω 2,
          (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] fun y =>
            (∫ t in Ioo (-a) a, (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
              (z.val + t • g.1 + I y) + (t + (-1) * a) *
                ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
                  (z.val + t • g.1 + I y), g.1⟫)) / (2 * a)) ∧
        (∀ u : TauCeti.W1p volume Ω 2,
          (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] fun y =>
            (∫ t in Ioo (-a) a, (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
              (z.val + t • g.1 + I y) + (t + (1) * a) *
                ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
                  (z.val + t • g.1 + I y), g.1⟫)) / (2 * a)) ∧
        (∀ w : TauCeti.W1p0 volume Ω 2,
          Tneg (w : TauCeti.W1p volume Ω 2) = 0 ∧
            Tpos (w : TauCeti.W1p volume Ω 2) = 0) ∧
        (∀ u : TauCeti.W1p volume Ω 2,
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain] lifting →
          (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] 0 ∧
            (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] 1) ∧
        ∀ (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p0 volume Ω 2),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain]
            fun x => lifting x + TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) →
          (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] 0 ∧
            (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] 1 ∧
            ¬ ∃ c : ℝ, TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
              =ᵐ[volume.restrict N.domain] fun _ => c := by
  intro Ω lifting g a I hI Y
  obtain ⟨Tneg, Tpos, htneg, htpos, hsneg, hspos, hY, _, _⟩ :=
    exists_local_box_end_face_traces N hN I hI
  simp only [neg_one_mul] at hsneg
  simp only [one_mul] at hspos
  have ha : 0 < a := Real.sqrt_pos.2
    (div_pos (mul_pos (by norm_num) N.radius_pos) (saddle_geometry_spec z).2.1)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) lifting :=
    N.smooth.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  have hzero (w : TauCeti.W1p0 volume Ω 2) :
      Tneg (w : TauCeti.W1p volume Ω 2) = 0 ∧
        Tpos (w : TauCeti.W1p volume Ω 2) = 0 :=
    ⟨local_box_end_trace_eq_zero N hN I hI (Or.inl rfl) Y Tneg hsneg w,
      local_box_end_trace_eq_zero N hN I hI (Or.inr rfl) Y Tpos hspos w⟩
  have hlift (u : TauCeti.W1p volume Ω 2)
      (hu : TauCeti.W1p.value u =ᵐ[volume.restrict N.domain] lifting) :
      (Tneg u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] 0 ∧
        (Tpos u : Spectral.Point (d - 1) → ℝ) =ᵐ[volume.restrict Y] 1 := by
    constructor
    · refine (hsneg u lifting hsmooth hu).trans (ae_of_all _ fun y => ?_)
      change N.p (⟪z.val + (-a) • g.1 + I y - z.val, g.1⟫) = 0
      simpa only [ite_eq_right (not_lt_of_ge (neg_nonpos.mpr ha.le))] using
        (local_box_end_face_boundary N I hI (b := -a) (Or.inl rfl) y).2
    · refine (hspos u lifting hsmooth hu).trans (ae_of_all _ fun y => ?_)
      change N.p (⟪z.val + a • g.1 + I y - z.val, g.1⟫) = 1
      simpa only [ite_eq_left ha] using
        (local_box_end_face_boundary N I hI (b := a) (Or.inr rfl) y).2
  refine ⟨Tneg, Tpos, htneg, htpos, hzero, hlift, ?_⟩
  intro u w hu
  have hv : TauCeti.W1p.value (u - (w : TauCeti.W1p volume Ω 2))
      =ᵐ[volume.restrict N.domain] lifting := by
    filter_upwards [TauCeti.W1p.value_sub_ae u (w : TauCeti.W1p volume Ω 2), hu]
      with x hx hux
    rw [hx, Pi.sub_apply, hux, add_sub_cancel_right]
  obtain ⟨hn, hp⟩ := hlift (u - (w : TauCeti.W1p volume Ω 2)) hv
  rw [map_sub, (hzero w).1, sub_zero] at hn
  rw [map_sub, (hzero w).2, sub_zero] at hp
  refine ⟨hn, hp, ?_⟩
  rintro ⟨c, hc⟩
  have hcn := hsneg u (fun _ => c) contDiff_const hc
  have hcp := hspos u (fun _ => c) contDiff_const hc
  have : (ae (volume.restrict Y)).NeBot := ae_restrict_neBot.2 (ne_of_gt hY)
  have hcontra : ∀ᵐ y ∂volume.restrict Y, (0 : ℝ) = 1 := by
    filter_upwards [hn, hp, hcn, hcp] with y hyn hyp hycn hycp
    exact hyn.symm.trans (hycn.trans (hycp.symm.trans hyp))
  exact zero_ne_one hcontra.exists.choose_spec

/-- A Sobolev function with a.e. zero weak gradient on the local box is a.e. constant. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_value_ae_const_of_gradient_zero
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    (hN : IsOpen N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩;
    ∀ u : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain] 0 →
      ∃ c : ℝ, TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
        =ᵐ[volume.restrict N.domain] fun _ => c := by
  intro Ω u hg
  obtain ⟨_, _, _, hconn, _⟩ := local_saddle_box_product_domain N
  exact EyringKramer.Multiwell.LocalSaddle.zero_weak_gradient_eq_const Ω hconn u hg

end EyringKramer.Multiwell.Hierarchy
