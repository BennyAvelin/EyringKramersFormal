/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.DefiningFunction

/-!
# Closure and frontier of graph domains

Show that a graph domain is the interior of its closure and that taking the
closure preserves the frontier.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace EyringKramer.Poisson.Green

/-- A one-sided graph domain is the interior of its closure. -/
theorem IsGraphDomain.interior_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {hm : Module.finrank ℝ E = m + 1} {D : Set E}
    (hD : IsGraphDomain D hm) : interior (closure D) = D := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxD
    have hxf : x ∈ frontier D := by
      rw [frontier, hD.1.interior_eq]
      exact ⟨interior_subset hx, hxD⟩
    obtain ⟨Ψ, h, _, V, hV, hchart⟩ := hD.2 x hxf
    have hxV := mem_of_mem_nhds hV
    have hxeq := (hchart x hxV).2.mp hxf
    let c : ℝ → E := fun t => Ψ.symm
      (WithLp.toLp 2 ((WithLp.ofLp (Ψ x)).1 + t, (WithLp.ofLp (Ψ x)).2))
    have hc : ContinuousAt c 0 :=
      Ψ.symm.continuous.continuousAt.comp
        ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin m))).continuousAt.comp
          ((continuousAt_const.add continuousAt_id).prodMk continuousAt_const))
    have hc0 : c 0 = x := by
      simp only [c, add_zero, Prod.mk.eta, WithLp.toLp_ofLp, Ψ.symm_apply_apply]
    have hmax : IsLocalMax (fun t : ℝ => t) 0 := by
      have hnear := hc.eventually (hc0 ▸
        Filter.Eventually.and hV (mem_interior_iff_mem_nhds.mp hx))
      filter_upwards [hnear] with t ht
      have hle := (mem_closure_iff_of_graph_chart Ψ h hchart ht.1).mp ht.2
      simp only [c, Ψ.apply_symm_apply, WithLp.ofLp_toLp] at hle
      change t ≤ 0
      linarith only [hle, hxeq]
    have hder := hmax.deriv_eq_zero
    norm_num only [deriv_id''] at hder
  · exact hD.1.subset_interior_closure

/-- Taking the closure of a graph domain preserves its frontier. -/
theorem IsGraphDomain.frontier_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {hm : Module.finrank ℝ E = m + 1} {D : Set E}
    (hD : IsGraphDomain D hm) : frontier (closure D) = frontier D := by
  rw [frontier, closure_closure, hD.interior_closure, frontier, hD.1.interior_eq]

end EyringKramer.Poisson.Green

end
