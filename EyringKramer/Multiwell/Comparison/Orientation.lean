/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Poisson.Sobolev

/-! # Incidence orientation of local saddle interpolation

Complementing the canonical profile negates its weak gradient and preserves its energy.
The prescribed step lifting therefore takes the tail and head values in either orientation.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

/-- The oriented local weak jet has the prescribed trace values and the exact edge energy. -/
theorem oriented_interpolation_energy {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} (z : HeightSaddle L) (N : SaddleBox z) (c : ↥G.V → ℝ)
    (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (hw : LocalSaddle.MemVariation N w gw ∧ IsSaddleConductance N ε k ∧
      gibbsEnergyOn U.U ε N.domain
        (fun x => gradient (LocalSaddle.lifting N) x + gw x)
        (fun x => gradient (LocalSaddle.lifting N) x + gw x) = k) :
    let qz := fun x => LocalSaddle.lifting N x + w x
    let gz := fun x => gradient (LocalSaddle.lifting N) x + gw x
    IsWeakGradient (fun x => orientProfile G z (qz x))
        (fun x => orientGradient G z (gz x)) ∧
      (∀ x, N.r / 256 ≤ (saddleQuadratics z x).1 →
        (((G.orientation z).val * ⟪x - z.val, z.axis⟫ < 0) →
          localInterpolation G c z (LocalSaddle.lifting N) x =
            clusterValue G c (G.tail z)) ∧
        ((0 < (G.orientation z).val * ⟪x - z.val, z.axis⟫) →
          localInterpolation G c z (LocalSaddle.lifting N) x =
            clusterValue G c (G.head z))) ∧
      gibbsEnergyOn U.U ε N.domain
        (fun x => clusterDifference G c z • orientGradient G z (gz x))
        (fun x => clusterDifference G c z • orientGradient G z (gz x)) =
          k * (clusterDifference G c z) ^ 2 := by
  dsimp only
  have hlift := LocalSaddle.lifting_contDiff_one N
  have hq : IsWeakGradient (fun x => LocalSaddle.lifting N x + w x)
      (fun x => gradient (LocalSaddle.lifting N) x + gw x) :=
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hlift.contDiffOn)).add hw.1.1
  refine ⟨?_, ?_, ?_⟩
  · rcases (G.orientation z).property with hs | hs
    · simpa only [orientProfile, orientGradient, hs, ite_true, one_smul] using hq
    · have hconst : IsWeakGradient (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
          (fun _ => 0) := by
        apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        refine TauCeti.hasWeakFDerivOn_iff.mpr fun v => ?_
        simpa only [innerSL_apply_apply, inner_zero_left] using
          (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⊤) (v := v) (1 : ℝ))
      have hcomp : IsWeakGradient (fun x => 1 - (LocalSaddle.lifting N x + w x))
          (fun x => 0 - (gradient (LocalSaddle.lifting N) x + gw x)) := hconst.sub hq
      simpa only [orientProfile, orientGradient, hs, neg_one_smul,
        show (-1 : ℝ) ≠ 1 by norm_num, ite_false, zero_sub] using hcomp
  · intro x hx
    have hp : LocalSaddle.lifting N x =
        if 0 < ⟪x - z.val, z.axis⟫ then 1 else 0 := N.step _ hx
    rcases (G.orientation z).property with hs | hs
    · simp only [hs, one_mul]
      constructor
      · intro hneg
        simp only [localInterpolation, orientProfile, hs, ite_true, hp,
          ite_eq_right (not_lt_of_ge hneg.le), mul_zero, add_zero]
      · intro hpos
        simp only [localInterpolation, orientProfile, hs, ite_true, hp, ite_eq_left hpos,
          mul_one, clusterDifference, add_sub_cancel]
    · simp only [hs, neg_one_mul, neg_lt_zero, neg_pos]
      constructor
      · intro hpos
        simp only [localInterpolation, orientProfile, hs, show (-1 : ℝ) ≠ 1 by norm_num,
          ite_false, hp, ite_eq_left hpos, sub_self, mul_zero, add_zero]
      · intro hneg
        simp only [localInterpolation, orientProfile, hs, show (-1 : ℝ) ≠ 1 by norm_num,
          ite_false, hp, ite_eq_right (not_lt_of_ge hneg.le), sub_zero, mul_one,
          clusterDifference, add_sub_cancel]
  · have hinner (g : EuclideanSpace ℝ (Fin d)) :
        ⟪clusterDifference G c z • orientGradient G z g,
          clusterDifference G c z • orientGradient G z g⟫ =
            (clusterDifference G c z) ^ 2 * ⟪g, g⟫ := by
      rcases (G.orientation z).property with hs | hs <;>
        simp only [orientGradient, hs, one_smul, neg_one_smul, real_inner_smul_left,
          real_inner_smul_right, inner_neg_left, inner_neg_right] <;> ring
    calc
      _ = (clusterDifference G c z) ^ 2 * gibbsEnergyOn U.U ε N.domain
          (fun x => gradient (LocalSaddle.lifting N) x + gw x)
          (fun x => gradient (LocalSaddle.lifting N) x + gw x) := by
        simp only [gibbsEnergyOn, hinner, integral_const_mul]
        ring
      _ = _ := by rw [hw.2.2]; ring

end EyringKramer.Multiwell.Comparison
