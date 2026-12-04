/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Area
public import EyringKramer.Poisson.Green.Horizontal
public import EyringKramer.Poisson.Green.Vertical
public import EyringKramer.Poisson.Green.VolumeIntegrable
import TauCeti.Analysis.Calculus.Gradient
import EyringKramer.Poisson.Green.GraphSupport

/-!
# Gauss–Green flux on an undergraph

Combine the vertical and horizontal divergence integrals and the graph area
formula to prove the flux identity for a subgraph.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Gradient

namespace EyringKramer.Poisson.Green

private abbrev GGUnderGraphBase (m : ℕ) := EuclideanSpace ℝ (Fin m)

private theorem ggUnderGraphTraceExpansion {m : ℕ}
    (Y : Chart m → Chart m) (z : Chart m) :
    LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap =
      (WithLp.ofLp (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1 +
        ∑ i : Fin m,
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
            (WithLp.ofLp
              (fderiv ℝ Y z (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 := by
  let b0 := OrthonormalBasis.singleton Unit ℝ
  let b1 := EuclideanSpace.basisFun (Fin m) ℝ
  let b := OrthonormalBasis.prod b0 b1
  rw [LinearMap.trace_eq_sum_inner (fderiv ℝ Y z).toLinearMap b]
  simp [b, b0, b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply]

private theorem ggUnderGraphVerticalPart_integrable {m : ℕ}
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    Integrable (fun z : Chart m =>
      (WithLp.ofLp
        (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1) volume := by
  let v : Chart m := WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))
  let g : Chart m →L[ℝ] ℝ :=
    WithLp.fstL 2 ℝ ℝ (GGUnderGraphBase m)
  exact g.integrable_comp (integrable_fderiv_apply_of_hasCompactSupport hY hYs v)

private theorem ggUnderGraphHorizontalPart_integrable {m : ℕ}
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    Integrable (fun z : Chart m =>
      ∑ i : Fin m,
        inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
          (WithLp.ofLp
            (fderiv ℝ Y z (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2) volume := by
  classical
  let v : Fin m → Chart m := fun i =>
    WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)
  let g : Fin m → Chart m →L[ℝ] ℝ := fun i =>
    (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).comp
      (WithLp.sndL 2 ℝ ℝ (GGUnderGraphBase m))
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (g i).integrable_comp (integrable_fderiv_apply_of_hasCompactSupport hY hYs (v i))

/-- On a `C¹` subgraph the graph normal has unit norm, and the divergence and
boundary flux of a compactly supported `C¹` field are integrable. The two
integrals are equal. -/
theorem gauss_green_subgraph {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (Y : Chart m → Chart m) (hY : ContDiff ℝ 1 Y)
    (hYs : HasCompactSupport Y) :
    let D : Set (Chart m) :=
      {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
    let Γ : Set (Chart m) :=
      {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
    let ν : Chart m → Chart m := fun z ↦
      ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
        WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)
    (∀ z ∈ Γ, ‖ν z‖ = 1) ∧
      IntegrableOn
        (fun z ↦ LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap) D volume ∧
      IntegrableOn (fun z ↦ inner ℝ (Y z) (ν z)) Γ μHE[m] ∧
      (∫ z in D, LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap) =
        (∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m]) := by
  let D : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let Γ : Set (Chart m) :=
    {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
  let ν : Chart m → Chart m := fun z ↦
    ‖WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
      WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2)
  have harea := integrableOn_normal_flux_and_integral_eq_on_graph h hh Y hY.continuous hYs
  have hdiv := integrableOn_divergence_of_hasCompactSupport hY hYs D
  have hvertInt := ggUnderGraphVerticalPart_integrable Y hY hYs
  have hhorInt := ggUnderGraphHorizontalPart_integrable Y hY hYs
  have htrace (z : Chart m) :
      LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap =
        (WithLp.ofLp
          (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1 +
          ∑ i : Fin m,
            inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
              (WithLp.ofLp
                (fderiv ℝ Y z
                  (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 :=
    ggUnderGraphTraceExpansion Y z
  constructor
  · intro z hz
    have hn :
        WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2) ≠ (0 : Chart m) := by
      intro he
      have hfst := congrArg (fun q : Chart m => (WithLp.ofLp q).1) he
      have hfst' : (1 : ℝ) = 0 := by
        simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.fst_zero] using hfst
      norm_num at hfst'
    exact norm_smul_inv_norm (𝕜 := ℝ) hn
  · refine ⟨hdiv, ?_, ?_⟩
    · simpa [Γ, ν] using harea.1
    · have htraceIntegral :
          (∫ z in D, LinearMap.trace ℝ (Chart m) (fderiv ℝ Y z).toLinearMap) =
            (∫ z in D,
              (WithLp.ofLp
                (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1) +
              ∫ z in D,
                ∑ i : Fin m,
                  inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
                    (WithLp.ofLp
                      (fderiv ℝ Y z
                        (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 := by
          calc
            _ = ∫ z in D,
                ((WithLp.ofLp
                  (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1 +
                  ∑ i : Fin m,
                    inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
                      (WithLp.ofLp
                        (fderiv ℝ Y z
                          (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun z => htrace z
            _ = _ := integral_add hvertInt.integrableOn hhorInt.integrableOn
      calc
        _ = (∫ z in D,
              (WithLp.ofLp
                (fderiv ℝ Y z (WithLp.toLp 2 (1, (0 : GGUnderGraphBase m))))).1) +
              ∫ z in D,
                ∑ i : Fin m,
                  inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
                    (WithLp.ofLp
                      (fderiv ℝ Y z
                        (WithLp.toLp 2 (0, EuclideanSpace.basisFun (Fin m) ℝ i)))).2 :=
                htraceIntegral
        _ = (∫ y,
              (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) +
              (-∫ y,
                inner ℝ (gradient h y)
                  (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) := by
              rw [integral_vertical_component_derivative_subgraph_eq
                  h hh.continuous.measurable Y hY hYs,
                integral_horizontal_divergence_subgraph_eq h hh Y hY hYs]
        _ = ∫ y,
              (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1 -
                inner ℝ (gradient h y)
                  (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
              have hfirstcont : Continuous (fun y : GGUnderGraphBase m =>
                    (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) := by
                  exact (WithLp.fstL 2 ℝ ℝ (GGUnderGraphBase m)).continuous.comp
                    (by simpa only [Function.comp_def, TauCeti.normalGraphEmbedding_apply] using
                      hY.continuous.comp hh.continuous.normalGraphEmbedding)
              have hfirstsupp : HasCompactSupport (fun y : GGUnderGraphBase m =>
                    (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) := by
                simpa only [TauCeti.normalGraphEmbedding_apply] using
                  (hasCompactSupport_graph_pullback h Y hYs
                    (fun _ z => (WithLp.ofLp z).1) (by intro y; simp))
              have hfirstInt : Integrable (fun y : GGUnderGraphBase m =>
                  (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) volume :=
                hfirstcont.integrable_of_hasCompactSupport (μ := volume) hfirstsupp
              have hsecondcont : Continuous (fun y : GGUnderGraphBase m =>
                    inner ℝ (gradient h y)
                      (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) := by
                  exact (hh.continuous_gradient one_ne_zero).inner
                    ((WithLp.sndL 2 ℝ ℝ (GGUnderGraphBase m)).continuous.comp
                      (by simpa only [Function.comp_def, TauCeti.normalGraphEmbedding_apply] using
                        hY.continuous.comp hh.continuous.normalGraphEmbedding))
              have hsecondsupp : HasCompactSupport (fun y : GGUnderGraphBase m =>
                    inner ℝ (gradient h y)
                      (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) := by
                simpa only [TauCeti.normalGraphEmbedding_apply] using
                  (hasCompactSupport_graph_pullback h Y hYs
                    (fun y z => inner ℝ (gradient h y) (WithLp.ofLp z).2) (by intro y; simp))
              have hsecondInt : Integrable (fun y : GGUnderGraphBase m =>
                  inner ℝ (gradient h y)
                    (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2) volume :=
                hsecondcont.integrable_of_hasCompactSupport (μ := volume) hsecondsupp
              calc
                _ = (∫ y, (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).1) -
                      ∫ y, inner ℝ (gradient h y)
                        (WithLp.ofLp (Y (WithLp.toLp 2 (h y, y)))).2 := by
                  ring
                _ = _ := (integral_sub hfirstInt hsecondInt).symm
        _ = ∫ z in Γ, inner ℝ (Y z) (ν z) ∂μHE[m] := by
              exact harea.2

end EyringKramer.Poisson.Green

end
