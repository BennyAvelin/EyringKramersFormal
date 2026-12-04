/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.FDeriv.WithLp
public import EyringKramer.Poisson.Green.Charts
import EyringKramer.Poisson.Green.GraphSupport
public import EyringKramer.Poisson.Green.Tangential
import EyringKramer.Poisson.Green.VolumeIntegrable

/-!
# Horizontal fundamental theorem of calculus over undergraphs for Gauss–Green

Sum the tangential derivative identities over an orthonormal basis to compute the
horizontal contribution to the divergence integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Poisson.Green

private abbrev GGBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def gaussGreenHorizontalComponent {m : ℕ} (i : Fin m)
    (Y : Chart m → Chart m) : Chart m → ℝ :=
  fun z ↦ inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) (WithLp.ofLp (Y z)).2

private def gaussGreenHorizontalTrace {m : ℕ} (h : GGBase m → ℝ)
    (Y : Chart m → Chart m) (i : Fin m) : GGBase m → ℝ :=
  fun y ↦ (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
    gaussGreenHorizontalComponent i Y (TauCeti.normalGraphEmbedding h y)

private theorem gaussGreenHorizontalComponent_contDiff {m : ℕ} (i : Fin m)
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (gaussGreenHorizontalComponent i Y) := by
  let π : Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let L : Chart m →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp π
  change ContDiff ℝ 1 (fun z ↦ L (Y z))
  exact ContDiff.continuousLinearMap_comp L hY

private theorem gaussGreenHorizontalComponent_hasCompactSupport {m : ℕ} (i : Fin m)
    (Y : Chart m → Chart m) (hYs : HasCompactSupport Y) :
    HasCompactSupport (gaussGreenHorizontalComponent i Y) := by
  let π : Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let L : Chart m →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp π
  change HasCompactSupport (fun z ↦ L (Y z))
  apply hYs.comp_left (g := L)
  simp [L]

private theorem gaussGreenHorizontalComponent_fderiv {m : ℕ} (i : Fin m)
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y) (z : Chart m) :
    fderiv ℝ (gaussGreenHorizontalComponent i Y) z
        (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)) =
      inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
        (WithLp.ofLp (fderiv ℝ Y z
          (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 := by
  let π : Chart m →L[ℝ] GGBase m := WithLp.sndL 2 ℝ ℝ (GGBase m)
  let L : Chart m →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp π
  change fderiv ℝ (L ∘ Y) z
      (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)) = _
  rw [L.fderiv_comp_left (hY.differentiable (by norm_num) z)]
  simp [L, π, ContinuousLinearMap.comp_apply, WithLp.sndL_apply]

private theorem gaussGreenHorizontalTrace_continuous {m : ℕ}
    (h : GGBase m → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y) (i : Fin m) :
    Continuous (gaussGreenHorizontalTrace h Y i) := by
  have hderiv : Continuous (fun y : GGBase m =>
      fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgraph := hh.continuous.normalGraphEmbedding
  have hcomponent : Continuous (gaussGreenHorizontalComponent i Y) :=
    (gaussGreenHorizontalComponent_contDiff i Y hY).continuous
  exact hderiv.mul (hcomponent.comp hgraph)

private theorem gaussGreenHorizontalPairing {m : ℕ} (h : GGBase m → ℝ)
    (y v : GGBase m) :
    (∑ i : Fin m, (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
      inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) v) = inner ℝ (gradient h y) v := by
  have hcoeff (i : Fin m) :
      fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i) =
        inner ℝ (gradient h y) (EuclideanSpace.basisFun (Fin m) ℝ i) := by
    rw [← toDual_gradient]
    rfl
  calc
    _ = ∑ i : Fin m, inner ℝ (gradient h y) (EuclideanSpace.basisFun (Fin m) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) v := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoeff]
    _ = inner ℝ (gradient h y) v :=
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_inner_mul_inner _ _

/-- For a compactly supported `C¹` field, the horizontal divergence integral
over a `C¹` subgraph equals the negative integral over the graph base of
the tangential component on the graph paired with the gradient of the height. -/
theorem integral_horizontal_divergence_subgraph_eq {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    (∫ z in {z : Chart m | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2},
      ∑ i : Fin m, inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
        (WithLp.ofLp (fderiv ℝ Y z
          (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2) =
      -∫ y, inner ℝ (gradient h y)
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
  let D : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let v : Fin m → Chart m := fun i =>
    WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)
  let g : Fin m → Chart m → ℝ := fun i => gaussGreenHorizontalComponent i Y
  let R : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun i => gaussGreenHorizontalTrace h Y i
  have hgi (i : Fin m) : ContDiff ℝ 1 (g i) := by
    exact gaussGreenHorizontalComponent_contDiff i Y hY
  have hgis (i : Fin m) : HasCompactSupport (g i) := by
    exact gaussGreenHorizontalComponent_hasCompactSupport i Y hYs
  have hRi (i : Fin m) : HasCompactSupport (R i) := by
    exact hasCompactSupport_graph_pullback h Y hYs
      (fun y v => (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
        gaussGreenHorizontalComponent i id v)
      (by intro y; simp [gaussGreenHorizontalComponent])
  have hRiCont (i : Fin m) : Continuous (R i) :=
    gaussGreenHorizontalTrace_continuous h hh Y hY i
  have hRiInt (i : Fin m) : Integrable (R i) volume :=
    (hRiCont i).integrable_of_hasCompactSupport (hRi i)
  have hgiDerivInt (i : Fin m) :
      Integrable (fun z : Chart m => fderiv ℝ (g i) z (v i)) volume := by
    exact integrable_fderiv_apply_of_hasCompactSupport (hgi i) (hgis i) (v i)
  have hgiDerivIntD (i : Fin m) :
      Integrable (fun z : Chart m => fderiv ℝ (g i) z (v i))
        (volume.restrict D) :=
    (hgiDerivInt i).mono_measure Measure.restrict_le_self
  have hhorizontalFTC (i : Fin m) :
      (∫ z in D, fderiv ℝ (g i) z (v i)) = -∫ y, R i y := by
    simpa [D, R, g, v, gaussGreenHorizontalTrace,
      gaussGreenHorizontalComponent, TauCeti.normalGraphEmbedding_apply] using
      (integral_tangential_derivative_subgraph_eq h hh (g i) (hgi i) (hgis i)
        (EuclideanSpace.basisFun (Fin m) ℝ i))
  calc
    _ = ∫ z in D, ∑ i : Fin m, fderiv ℝ (g i) z (v i) := by
      apply integral_congr_ae
      filter_upwards [] with z
      apply Finset.sum_congr rfl
      intro i hi
      exact (gaussGreenHorizontalComponent_fderiv i Y hY z).symm
    _ = ∑ i : Fin m, ∫ z in D, fderiv ℝ (g i) z (v i) := by
      rw [integral_finsetSum Finset.univ (fun i hi => hgiDerivIntD i)]
    _ = ∑ i : Fin m, -∫ y, R i y := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hhorizontalFTC i
    _ = -∫ y, ∑ i : Fin m, R i y := by
      rw [integral_finsetSum Finset.univ (fun i hi => hRiInt i)]
      simp
    _ = -∫ y, inner ℝ (gradient h y)
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [R, gaussGreenHorizontalTrace, gaussGreenHorizontalComponent,
        TauCeti.normalGraphEmbedding_apply]
      change (∑ i : Fin m, (fderiv ℝ h y (EuclideanSpace.basisFun (Fin m) ℝ i)) *
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
            (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) = _
      exact gaussGreenHorizontalPairing h y
        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2

end EyringKramer.Poisson.Green

end
