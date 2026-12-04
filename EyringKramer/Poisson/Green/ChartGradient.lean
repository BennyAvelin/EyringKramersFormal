/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Charts

/-!
# Gradient of a graph defining function

Compute the gradient of the local graph defining function in the original coordinates.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped Gradient

namespace EyringKramer.Poisson.Green

private def lev {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) : Chart m → ℝ :=
  fun z => (WithLp.ofLp z).1 - h (WithLp.ofLp z).2

private theorem level_hasGrad {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : ContDiff ℝ 1 h) (t : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (lev h) (WithLp.toLp 2 (1, -gradient h p)) (WithLp.toLp 2 (t,p)) := by
  let q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
  have hd : DifferentiableAt ℝ h p := hh.differentiable (by norm_num) p
  have hcomp : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin m) => h y.2)
      ((fderiv ℝ h p).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))) (t,p) := by
    have ht := HasFDerivAt.comp (f := Prod.snd) (x := (t,p)) hd.hasFDerivAt hasFDerivAt_snd
    convert ht using 1; rfl
  have hbase : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin m) => y.1 - h y.2)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) -
        (fderiv ℝ h p).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))) (t,p) := by
    exact hasFDerivAt_fst.sub hcomp
  have hq : HasFDerivAt (fun z : Chart m => q z) q.toContinuousLinearMap
      (WithLp.toLp 2 (t,p)) := q.hasFDerivAt
  have hc : HasFDerivAt (lev h)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) -
        (fderiv ℝ h p).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))).comp
        q.toContinuousLinearMap)
      (WithLp.toLp 2 (t,p)) := by
    have ht := HasFDerivAt.comp (f := q) (x := WithLp.toLp 2 (t,p)) hbase hq
    convert ht using 1; rfl
  have heq : (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) -
      (fderiv ℝ h p).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))).comp
      q.toContinuousLinearMap =
      InnerProductSpace.toDual ℝ (Chart m) (WithLp.toLp 2 (1, -gradient h p)) := by
    ext z
    change (q z).1 - (fderiv ℝ h p) (q z).2 =
      (InnerProductSpace.toDual ℝ (Chart m) (WithLp.toLp 2 (1, -gradient h p))) z
    rw [← inner_gradient_left]
    simp [q, InnerProductSpace.toDual, inner, mul_comm]
    ring
  have hc' := hc.congr_fderiv heq
  simpa using hc'.hasGradientAt

/-- For a `C¹` height `h`, the gradient of the chart level function `t - h y` at `p` is
the image of `(1, -∇h y)` under the inverse linear isometry of `Ψ`, where `(t, y)`
are the chart coordinates of `p`. -/
theorem hasGradientAt_chart_level
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] Chart m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : ContDiff ℝ 1 h) (p : E) :
    HasGradientAt (fun x => (WithLp.ofLp (Ψ x)).1 - h (WithLp.ofLp (Ψ x)).2)
      (Ψ.linearIsometryEquiv.symm
        (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ p)).2))) p := by
  let L := Ψ.linearIsometryEquiv
  let n : Chart m := WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ p)).2)
  have hd : HasGradientAt (lev h) n (Ψ p) := by
    simpa only [n, Prod.mk.eta, WithLp.toLp_ofLp] using
      level_hasGrad h hh (WithLp.ofLp (Ψ p)).1 (WithLp.ofLp (Ψ p)).2
  have hΨ : HasFDerivAt (fun x => Ψ x) L.toContinuousLinearEquiv.toContinuousLinearMap p :=
    Ψ.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ E (L.symm n) =
      (InnerProductSpace.toDual ℝ (Chart m) n).comp
        L.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext z
    change inner ℝ (L.symm n) z = inner ℝ n (L z)
    simpa only [L.apply_symm_apply] using (L.inner_map_map (L.symm n) z).symm
  change HasFDerivAt (lev h ∘ Ψ) (InnerProductSpace.toDual ℝ E (L.symm n)) p
  rw [hdual]
  exact hd.hasFDerivAt.comp p hΨ

end EyringKramer.Poisson.Green

end
