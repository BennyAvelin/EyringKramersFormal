/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev

/-! # The weighted Dirichlet form domain -/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Analytic

/-- Weighted Sobolev pairs with zero target data give Dirichlet gradient pairs in L².
Conversely, their L² representatives satisfy the same conditions, and the gradient
class is unique. -/
theorem dirichletGradient_iff_weightedH1 {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) (ε : Noise) :
    (∀ (u : Point d → ℝ) (gu : Point d → Point d) (hu : MemWeightedH1 U.U ε u gu),
      (∀ᵐ x ∂volume, x ∈ targetSet A D → u x = 0) →
        DirichletGradient U ε (targetSet A D) (hu.2.1.toLp u) (hu.2.2.toLp gu)) ∧
    (∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
      DirichletGradient U ε (targetSet A D) f g →
        MemWeightedH1ZeroOn U.U ε (targetSet A D) f g ∧
          ∀ g' : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g' → g' = g) := by
  have hU : Measurable U.U := U.smooth.continuous.measurable
  constructor
  · intro u gu hu hzero
    have hu_ae := (ae_eq_gibbs_iff hU ε).mp hu.2.1.coeFn_toLp
    have hgu_ae := (ae_eq_gibbs_iff hU ε).mp hu.2.2.coeFn_toLp
    refine ⟨hu.1.congr_ae hu_ae.symm hgu_ae.symm, ?_⟩
    filter_upwards [hu_ae, hzero] with x hx hzero_x htarget
    exact hx.trans (hzero_x htarget)
  · intro f g h
    refine ⟨⟨⟨h.1, Lp.memLp f, Lp.memLp g⟩, h.2⟩, ?_⟩
    intro g' hg'
    apply Lp.ext
    exact (ae_eq_gibbs_iff hU ε).mpr (Interfaces.isWeakGradient_unique f g' g hg'.1 h.1)

private theorem dirichletGradient_linear_combination {d : ℕ} {U : MorsePotential d}
    {ε : Noise} {B : Set (Point d)} {f h : ScalarL2 U ε} {g k : VectorL2 U ε}
    (hf : DirichletGradient U ε B f g) (hh : DirichletGradient U ε B h k) (a b : ℝ) :
    DirichletGradient U ε B (a • f + b • h) (a • g + b • k) := by
  have hU : Measurable U.U := U.smooth.continuous.measurable
  have hf_ae := (ae_eq_gibbs_iff hU ε).mp
    ((Lp.coeFn_add (a • f) (b • h)).trans
      ((Lp.coeFn_smul a f).add (Lp.coeFn_smul b h)))
  have hg_ae := (ae_eq_gibbs_iff hU ε).mp
    ((Lp.coeFn_add (a • g) (b • k)).trans
      ((Lp.coeFn_smul a g).add (Lp.coeFn_smul b k)))
  have hweak := Interfaces.isWeakGradient_linear_combination f h g k hf.1 hh.1 a b
  refine ⟨hweak.congr_ae hf_ae.symm hg_ae.symm, ?_⟩
  filter_upwards [hf_ae, hf.2, hh.2] with x hx hfx hhx hB
  exact hx.trans (by simp only [Pi.add_apply, Pi.smul_apply, hfx hB, hhx hB,
    smul_zero, add_zero])

/-- On every admissible subspace, the unique Dirichlet gradients form a linear map. -/
theorem exists_unique_gradientLinearMap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) (ε : Noise)
    (W : Submodule ℝ (ScalarL2 U ε))
    (hW : (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g)) :
    ∃! T : W →ₗ[ℝ] VectorL2 U ε,
      ∀ f : W, DirichletGradient U ε (targetSet A D) f.val (T f) := by
  classical
  choose G hG using fun f : W => hW f.val f.property
  have huniq (f : W) (g : VectorL2 U ε)
      (hg : DirichletGradient U ε (targetSet A D) f.val g) : g = G f :=
    ((dirichletGradient_iff_weightedH1 A D ε).2 f.val (G f) (hG f)).2 g hg
  let T : W →ₗ[ℝ] VectorL2 U ε :=
    { toFun := G
      map_add' := by
        intro f h
        apply (huniq (f + h) (G f + G h) _).symm
        simpa only [one_smul, Submodule.coe_add] using
          dirichletGradient_linear_combination (hG f) (hG h) 1 1
      map_smul' := by
        intro a f
        apply (huniq (a • f) (a • G f) _).symm
        simpa only [zero_smul, add_zero, Submodule.coe_smul] using
          dirichletGradient_linear_combination (hG f) (hG f) a 0 }
  refine ⟨T, hG, ?_⟩
  intro S hS
  apply LinearMap.ext
  intro f
  exact huniq f (S f) (hS f)

end EyringKramer.Multiwell.Spectral.Analytic

end
