/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth local inverse charts

Restrict the inverse-function chart to a neighborhood where the map is smooth and
its derivative remains invertible. Both directions then have the requested regularity.
-/

public section

open Filter Topology Set

namespace EyringKramer

/-- A locally `C^n` map between real Banach spaces with `n ≠ 0` and invertible derivative
at `a` agrees near `a` with an open partial homeomorphism that is `C^n` in both directions. -/
theorem exists_openPartialHomeomorph_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [_completeSpace : CompleteSpace F]
    {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E → F} {f' : E ≃L[ℝ] F} {a : E}
    (hf : ∃ W ∈ 𝓝 a, ContDiffOn ℝ n f W)
    (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ e : OpenPartialHomeomorph E F, a ∈ e.source ∧
      (∀ x ∈ e.source, e x = f x) ∧ ContDiffOn ℝ n e e.source ∧
      ContDiffOn ℝ n e.symm e.target := by
  obtain ⟨W, hWa, hfW⟩ := hf
  have hfa : ContDiffAt ℝ n f a := hfW.contDiffAt hWa
  have hinv : (fderiv ℝ f) ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 a := by
    apply (hfa.continuousAt_fderiv hn).preimage_mem_nhds
    rw [hf'.fderiv]
    exact f'.nhds
  obtain ⟨U, hU, hUopen, haU⟩ := mem_nhds_iff.mp (inter_mem hWa hinv)
  let e₀ := hfa.toOpenPartialHomeomorph f hf' hn
  let e := e₀.restrOpen U hUopen
  have hsource : e.source = e₀.source ∩ U := e₀.restrOpen_source U hUopen
  have hforward : ContDiffOn ℝ n e e.source := by
    change ContDiffOn ℝ n f e.source
    exact hfW.mono fun x hx => (hU ((hsource ▸ hx).2)).1
  refine ⟨e, ?_, fun _ _ => rfl, hforward, ?_⟩
  · rw [hsource]
    exact ⟨hfa.mem_toOpenPartialHomeomorph_source hf' hn, haU⟩
  · intro y hy
    have hx : e.symm y ∈ e.source := e.map_target hy
    have hxU : e.symm y ∈ U := (hsource ▸ hx).2
    obtain ⟨g, hg⟩ := (hU hxU).2
    have hfx : ContDiffAt ℝ n e (e.symm y) :=
      hforward.contDiffAt (e.open_source.mem_nhds hx)
    have hderiv : HasFDerivAt e (g : E →L[ℝ] F) (e.symm y) := by
      change HasFDerivAt f (g : E →L[ℝ] F) (e.symm y)
      rw [hg]
      exact (hfx.differentiableAt hn).hasFDerivAt
    exact (e.contDiffAt_symm hy hderiv hfx).contDiffWithinAt

end EyringKramer

end
