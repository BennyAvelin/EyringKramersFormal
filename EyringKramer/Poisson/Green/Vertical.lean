/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.FDeriv.WithLp
public import EyringKramer.Poisson.Green.Charts
public import EyringKramer.Poisson.Green.Slice
import EyringKramer.Poisson.Green.VolumeIntegrable

/-!
# Fundamental theorem of calculus over undergraphs for Gauss–Green

Apply the one-dimensional fundamental theorem of calculus on each vertical
slice and integrate over the base of the graph.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Poisson.Green

/-- For a compactly supported `C¹` field and a measurable height, the integral
of the vertical derivative of the vertical component over the subgraph equals
the integral over the graph base of that component evaluated on the graph. -/
theorem integral_vertical_component_derivative_subgraph_eq {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Measurable h)
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    (∫ z in {z : Chart m | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2},
      (WithLp.ofLp
        (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin m)))))).1) =
      ∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 := by
  let E := EuclideanSpace ℝ (Fin m)
  let v : Chart m := WithLp.toLp 2 (1, (0 : E))
  let g : Chart m → ℝ := fun z ↦ (WithLp.ofLp (Y z)).1
  let D : Set (Chart m) := {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let S : Set (ℝ × E) := {p | p.1 < h p.2}
  have hD : (WithLp.toLp 2 : ℝ × E → Chart m) ⁻¹' D = S := by
    ext p
    change (WithLp.ofLp (WithLp.toLp 2 p)).1 <
      h (WithLp.ofLp (WithLp.toLp 2 p)).2 ↔ p.1 < h p.2
    rfl
  have hS : MeasurableSet S := by
    exact measurableSet_lt measurable_fst (hh.comp measurable_snd)
  have hg : ContDiff ℝ 1 g := by
    exact contDiff_fst.comp (WithLp.contDiff_ofLp.comp hY)
  have hgs : HasCompactSupport g := by
    apply hYs.comp_left (g := fun w : Chart m ↦ (WithLp.ofLp w).1)
    simp only [WithLp.ofLp_zero, Prod.fst_zero]
  have hderiv (z : Chart m) :
      fderiv ℝ g z v = (WithLp.ofLp (fderiv ℝ Y z v)).1 := by
    change fderiv ℝ ((WithLp.fstL 2 ℝ ℝ E : Chart m →L[ℝ] ℝ) ∘ Y) z v = _
    rw [(WithLp.fstL 2 ℝ ℝ E).fderiv_comp_left
      (hY.differentiable (by norm_num) z)]
    simp [v]
  have hgInt : Integrable (fun z : Chart m ↦ fderiv ℝ g z v) volume :=
    integrable_fderiv_apply_of_hasCompactSupport hg hgs v
  have hFInt : Integrable
      (fun p : ℝ × E ↦ fderiv ℝ g (WithLp.toLp 2 p) v) volume := by
    exact
      ((WithLp.volume_preserving_toLp ℝ E).integrable_comp
        hgInt.aestronglyMeasurable).mpr hgInt
  let F : ℝ × E → ℝ := fun p ↦
    (WithLp.ofLp
      (fderiv ℝ Y (WithLp.toLp 2 p) (WithLp.toLp 2 (1, (0 : E))))).1
  have hFInt' : Integrable F volume := by
    simpa only [F, hderiv] using hFInt
  have hFiber (y : E) :
      (∫ t, S.indicator F (t, y) ∂volume) = ∫ t in Iio (h y), F (t, y) := by
    have hEq : (fun t : ℝ ↦ S.indicator F (t, y)) =
        (Iio (h y)).indicator (fun t ↦ F (t, y)) := by
      funext t
      change (if (t, y) ∈ S then F (t, y) else 0) =
        (if t ∈ Iio (h y) then F (t, y) else 0)
      simp [S]
    rw [hEq, integral_indicator measurableSet_Iio]
  have hSlice (y : E) :
      (∫ t in Iio (h y), F (t, y)) =
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 := by
    calc
      _ = ∫ t in Iio (h y), fderiv ℝ g (WithLp.toLp 2 (t, y)) v := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact (hderiv (WithLp.toLp 2 (t, y))).symm
      _ = g (WithLp.toLp 2 (h y, y)) :=
        integral_vertical_derivative_Iio_eq g hg hgs (h y) y
      _ = (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 := rfl
  calc
    (∫ z in D, (WithLp.ofLp (fderiv ℝ Y z v)).1) =
        ∫ p in S, F p ∂volume := by
      simpa only [hD, F, v, WithLp.ofLp_toLp] using
        ((WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb
          (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding
          (fun z : Chart m ↦ (WithLp.ofLp (fderiv ℝ Y z v)).1) D).symm
    _ = ∫ p, S.indicator F p ∂volume := by
      rw [integral_indicator hS]
    _ = ∫ y, ∫ t, S.indicator F (t, y) ∂volume ∂volume := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_symm _ (hFInt'.indicator hS)
    _ = ∫ y, ∫ t in Iio (h y), F (t, y) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact hFiber y
    _ = ∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact hSlice y

end EyringKramer.Poisson.Green

end
