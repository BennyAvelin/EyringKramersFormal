/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.FDeriv.WithLp
public import EyringKramer.Poisson.Green.Charts

/-!
# Fundamental theorem of calculus on vertical slices for Gauss–Green

Integrate the normal derivative of a compactly supported scalar function along
a vertical half-line.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Poisson.Green

/-- Integrating the vertical derivative of a compactly supported `C¹` function
on the half-line below a fixed height gives its value at that height. -/
theorem integral_vertical_derivative_Iio_eq {m : ℕ} (g : Chart m → ℝ)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    (∫ t in Iio a,
      fderiv ℝ g (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin m))))) =
        g (WithLp.toLp 2 (a, y)) := by
  let f : ℝ → ℝ := fun t ↦ g (WithLp.toLp 2 (t, y))
  let K : Set ℝ :=
    (fun z : Chart m ↦ (WithLp.ofLp z).1) '' tsupport g
  have hK : IsCompact K := by
    exact hgs.image
      (continuous_fst.comp
        (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin m))))
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    apply Function.support_subset_iff'.2
    intro t ht
    dsimp [f]
    by_contra hne
    apply ht
    refine ⟨WithLp.toLp 2 (t, y), ?_, ?_⟩
    · exact subset_tsupport g (Function.mem_support.mpr hne)
    · simp
  have hf : ContDiff ℝ 1 f := by
    change ContDiff ℝ 1 (fun t : ℝ ↦ g (WithLp.toLp 2 (t, y)))
    apply hg.comp
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff
      |>.comp (contDiff_id.prodMk contDiff_const)
  have hline (t : ℝ) :
      HasDerivAt f
        (fderiv ℝ g (WithLp.toLp 2 (t, y))
          (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin m))))) t := by
    simpa only [f] using
      TauCeti.hasDerivAt_comp_toLp_fst (hg.differentiable (by norm_num) _)
  have hIic :
      (∫ t in Iic a,
        fderiv ℝ g (WithLp.toLp 2 (t, y))
          (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin m))))) = f a := by
    calc
      _ = ∫ t in Iic a, deriv f t := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact (hline t).deriv.symm
      _ = f a := HasCompactSupport.integral_Iic_deriv_eq hf hfs a
  calc
    (∫ t in Iio a,
      fderiv ℝ g (WithLp.toLp 2 (t, y))
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin m))))) =
        ∫ t in Iic a,
          fderiv ℝ g (WithLp.toLp 2 (t, y))
            (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin m)))) := by
              symm
              exact integral_Iic_eq_integral_Iio
    _ = f a := hIic
    _ = g (WithLp.toLp 2 (a, y)) := rfl

end EyringKramer.Poisson.Green

end
