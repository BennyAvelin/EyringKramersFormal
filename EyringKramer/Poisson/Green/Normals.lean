/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Topology
public import EyringKramer.Poisson.Green.ChartGradient
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Orientation and the normal specified by a defining function

Compare normalized gradients of defining functions and identify the outward unit
normal with the one in a graph chart.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Poisson.Green

/-- Two functions that are differentiable at a common zero `p` with nonzero
gradients have the same normalized gradient at `p` if their nonpositive
sublevels agree near `p`. -/
theorem normalized_gradient_eq_of_sublevel_germ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (hfp : f p = 0) (hgp : g p = 0)
    (hfn : gradient f p ≠ 0) (hgn : gradient g p ≠ 0)
    (hside : ∀ᶠ x in 𝓝 p, f x ≤ 0 ↔ g x ≤ 0) :
    ‖gradient f p‖⁻¹ • gradient f p = ‖gradient g p‖⁻¹ • gradient g p := by
  let a := ‖gradient f p‖⁻¹ • gradient f p
  let b := ‖gradient g p‖⁻¹ • gradient g p
  have ha : ‖a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hfn
  have hb : ‖b‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hgn
  have hfa : gradient f p = ‖gradient f p‖ • a := by
    simp only [a, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hfn), one_smul]
  have hgb : gradient g p = ‖gradient g p‖ • b := by
    simp only [b, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgn), one_smul]
  change a = b
  by_contra hab
  have habi := (inner_lt_one_iff_real_of_norm_eq_one ha hb).mpr hab
  let v := b - a
  have hfd : fderiv ℝ f p v < 0 := by
    rw [← inner_gradient_left, hfa, real_inner_smul_left]
    apply mul_neg_of_pos_of_neg (norm_pos_iff.mpr hfn)
    simpa only [v, inner_sub_right, real_inner_self_eq_norm_sq, ha, one_pow, sub_neg] using habi
  have hgd : 0 < fderiv ℝ g p v := by
    rw [← inner_gradient_left, hgb, real_inner_smul_left]
    apply mul_pos (norm_pos_iff.mpr hgn)
    simpa only [v, inner_sub_right, real_inner_self_eq_norm_sq, hb, one_pow,
      real_inner_comm b a, sub_pos] using habi
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hfline : HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have hgline : HasDerivAt (fun t : ℝ => g (p + t • v)) (fderiv ℝ g p v) 0 := by
    have hd : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have hF := hfline.tendsto_slope_zero_right.eventually (eventually_lt_nhds hfd)
  have hG := hgline.tendsto_slope_zero_right.eventually (eventually_gt_nhds hgd)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (p + t • v) ≤ 0 ↔ g (p + t • v) ≤ 0 :=
    (hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (by simpa only [zero_smul, add_zero] using hside)
  have hfalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hF, hG, hnear, self_mem_nhdsWithin] with t htF htG hts ht
    have ht0 : 0 < t := ht
    simp only [zero_add, zero_smul, add_zero, hfp, hgp, sub_zero, smul_eq_mul] at htF htG
    have hfneg : f (p + t • v) < 0 := neg_of_mul_neg_left (by simpa only [mul_comm] using htF)
      (inv_nonneg.mpr ht0.le)
    have hgpos : 0 < g (p + t • v) := (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp htG
    exact (not_le_of_gt hgpos) (hts.mp hfneg.le)
  obtain ⟨t, ht⟩ := hfalse.exists
  exact ht

/-- At a frontier point of a graph domain `D`, an outward normal given by
`IsOutwardNormal (closure D) ν` agrees with `gaussGreenChartNormal` for
every `C¹` graph chart describing `D` and its frontier near that point. -/
theorem IsOutwardNormal.eq_chart_normal {d m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)} {hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = m + 1}
    (hD : IsGraphDomain D hm) (hν : IsOutwardNormal (closure D) ν)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ frontier D)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set (EuclideanSpace ℝ (Fin d)))
    (hV : V ∈ 𝓝 p) (hh : ContDiff ℝ 1 h)
    (hchart : ∀ x ∈ V,
      (x ∈ D ↔ (WithLp.ofLp (Ψ x)).1 < h (WithLp.ofLp (Ψ x)).2) ∧
      (x ∈ frontier D ↔ (WithLp.ofLp (Ψ x)).1 = h (WithLp.ofLp (Ψ x)).2)) :
    ν p = gaussGreenChartNormal Ψ h p := by
  have hpK : p ∈ frontier (closure D) := by rwa [hD.frontier_closure]
  obtain ⟨O, hO, hpO, f, hf, hfn, hfK, hνf⟩ := hν p hpK
  obtain ⟨g, hg, _, hgf⟩ :=
    (hf.contDiffAt (hO.mem_nhds hpO)).exists_contDiff_eventuallyEq_of_finiteDimensional 1
  have hgK : ∀ᶠ x in 𝓝 p, x ∈ closure D ↔ g x ≤ 0 := by
    filter_upwards [hO.mem_nhds hpO, hgf] with x hx hxeq
    rw [hxeq]
    exact hfK x hx
  have hgp : g p = 0 := frontier_le_subset_eq hg.continuous continuous_const
    ((mem_frontier_congr hgK).mp hpK)
  have hgn : gradient g p ≠ 0 := by rw [hgf.gradient_eq]; exact hfn
  let l : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (WithLp.ofLp (Ψ x)).1 - h (WithLp.ofLp (Ψ x)).2
  let w := Ψ.linearIsometryEquiv.symm
    (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ p)).2))
  have hl : HasGradientAt l w p := hasGradientAt_chart_level Ψ h hh p
  have hlp : l p = 0 := sub_eq_zero.mpr ((hchart p (mem_of_mem_nhds hV)).2.mp hp)
  have hwn : w ≠ 0 := by
    intro hw
    have hzero := congrArg Ψ.linearIsometryEquiv hw
    have hfst := congrArg (fun z : Chart m => (WithLp.ofLp z).1) hzero
    simp [w] at hfst
  have hln : gradient l p ≠ 0 := by rw [hl.gradient]; exact hwn
  have hside : ∀ᶠ x in 𝓝 p, g x ≤ 0 ↔ l x ≤ 0 := by
    filter_upwards [hgK, hV] with x hx hxV
    exact hx.symm.trans ((mem_closure_iff_of_graph_chart Ψ h hchart hxV).trans sub_nonpos.symm)
  calc
    ν p = ‖gradient g p‖⁻¹ • gradient g p := by rw [hgf.gradient_eq]; exact hνf
    _ = ‖gradient l p‖⁻¹ • gradient l p :=
      normalized_gradient_eq_of_sublevel_germ (hg.differentiable one_ne_zero p)
        hl.differentiableAt hgp hlp hgn hln hside
    _ = _ := by rw [hl.gradient]; rfl

end EyringKramer.Poisson.Green

end
