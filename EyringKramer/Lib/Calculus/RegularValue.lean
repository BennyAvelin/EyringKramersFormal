/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-! # Charts for regular level sets

A surjective differential admits a complementary projection onto its kernel.
Pairing this projection with the original map gives an invertible differential,
so the inverse function theorem supplies a chart with the original map as its
first coordinate.
-/

public section

open scoped Topology

namespace EyringKramer

/-- Near a point with surjective differential, a locally `C^n` map with `1 ≤ n` between
finite-dimensional spaces is the first coordinate of a `C^n` chart with a `C^n` inverse.
The remaining coordinate lies in the kernel of the differential at the base point. -/
theorem exists_levelSet_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : WithTop ℕ∞} (hn : 1 ≤ n) {f : E → F} {x₀ : E}
    (hf : ∃ W ∈ 𝓝 x₀, ContDiffOn ℝ n f W)
    (hsurj : Function.Surjective (fderiv ℝ f x₀)) :
    ∃ e : OpenPartialHomeomorph E
        (F × LinearMap.ker (fderiv ℝ f x₀ : E →ₗ[ℝ] F)),
      x₀ ∈ e.source ∧ (∀ x ∈ e.source, (e x).1 = f x) ∧
        ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  obtain ⟨W, hW, hfW⟩ := hf
  obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp hW
  let A := fderiv ℝ f x₀
  obtain ⟨P, hP⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let L : E ≃L[ℝ] F × A.ker := A.equivProdOfSurjectiveOfIsCompl P hA
    (LinearMap.range_eq_of_proj hP) (LinearMap.isCompl_of_proj hP)
  have hg : ContDiffOn ℝ n (fun x => (f x, P x)) U :=
    (hfW.mono hUW).prodMk P.contDiff.contDiffOn
  have hgd : HasFDerivAt (fun x => (f x, P x)) (L : E →L[ℝ] F × A.ker) x₀ :=
    ((hfW.contDiffAt hW).differentiableAt hn0).hasFDerivAt.prodMk P.hasFDerivAt
  obtain ⟨e, he, hxe, heU, heinv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hU hxU hn hgd.fderiv.symm
  refine ⟨e, hxe, ?_, ?_, heinv⟩
  · intro x _
    exact congrArg Prod.fst (congrFun he x)
  · rw [he]
    exact hg.mono heU

end EyringKramer

end
