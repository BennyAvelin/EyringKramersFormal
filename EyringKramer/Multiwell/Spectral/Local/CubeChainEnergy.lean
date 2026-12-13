/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Multiwell.Spectral.Local.CubeChains

/-! # Cube-chain estimates with total Gibbs energy

This adapter is shared by the box-support and compact-reference estimates. Its proof is
extracted from the fixed-chain estimate in `Local/References.lean` (Benny Avelin, Apache-2.0),
with the nonnegative constant exposed for finite-cover sums.
-/

public section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The potential oscillation of a fixed cube chain controls the Gibbs-weighted squared
deviation from its terminal Lebesgue mean by the total Gibbs energy. -/
theorem cube_chain_total_energy_bound {d : ℕ} (U : MorsePotential d) (S : Poisson.CubeChain d)
    (H : ℝ) (hH : sSup (U.U '' S.set) - sInf (U.U '' (S.cube 0).set) ≤ H) :
    ∃ C ≥ 0, ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d),
      MemWeightedH1 U.U ε f g →
      (∫ x in (S.cube 0).set, (f x - EyringKramer.Multiwell.Comparison.referenceMean
        (S.cube (Fin.last S.length)).set f) ^ 2 ∂gibbs U.U ε) ≤
        C * (ε : ℝ)⁻¹ * Real.exp (H / ε) * gibbsEnergy U.U ε g g := by
  let ell : ℝ := ∑ i, 2 * (S.cube i).radius
  have hell (i) : 2 * (S.cube i).radius ≤ ell :=
    Finset.single_le_sum (fun j _ => (mul_pos two_pos (S.cube j).radius_pos).le)
      (Finset.mem_univ i)
  let overlap (i : Fin S.length) :=
    volume.real ((S.cube i.castSucc).set ∩ (S.cube i.succ).set)
  have hoverlap (i : Fin S.length) : 0 < overlap i :=
    ENNReal.toReal_pos (S.overlap i).ne'
      ((measure_mono inter_subset_left).trans_lt
        ((Metric.isBounded_closedBall.subset
          (Poisson.cube_subset_closedBall (S.cube i.castSucc))).measure_lt_top)).ne
  let weights : Option (Fin S.length) → ℝ := fun i => i.elim 1 overlap
  obtain ⟨i, _, hi⟩ := Set.exists_min_image univ weights (Set.toFinite _) ⟨none, mem_univ _⟩
  let omega := weights i
  have homega : 0 < omega := by
    cases i with
    | none => exact one_pos
    | some j => exact hoverlap j
  let C := ((S.length : ℝ) + 1) *
    ((1 + 4 * (S.length : ℝ) * ell ^ d / omega) * (d : ℝ) * ell ^ 2)
  have hell_pos : 0 < ell := (mul_pos two_pos (S.cube 0).radius_pos).trans_le (hell 0)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun ε f g hf => ?_⟩
  have hlocal := Interfaces.weighted_H1_local U.U U.smooth ε ε.property.1 f g
    hf.1 hf.2.1 hf.2.2
  have hH1 : Poisson.MemH1LocOn ⊤ f g :=
    ⟨hf.1.hasWeakFDerivOn ⊤, fun K hK _ => hlocal.2 K hK⟩
  have hbound := weighted_cube_chain_sharp U.dim_pos S ell omega hell homega
    (fun j => hi (some j) (mem_univ _)) U.U U.smooth.continuous f g hH1 ε ε.property.1
  change _ ≤ C * (ε : ℝ)⁻¹ * _ * _ at hbound
  refine hbound.trans ?_
  rw [gibbsEnergy]
  simp only [real_inner_self_eq_norm_sq]
  have hε := ε.property.1.le
  have hcoeff : 0 ≤ C * (ε : ℝ)⁻¹ := mul_nonneg hC (inv_nonneg.mpr hε)
  have hexp := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hH hε)
  have henergy : ((ε : ℝ) * ∫ x in S.set, ‖g x‖ ^ 2 ∂gibbs U.U ε) ≤
      (ε : ℝ) * ∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε :=
    mul_le_mul_of_nonneg_left (setIntegral_le_integral (hf.2.2.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun x => sq_nonneg ‖g x‖)) hε
  have hlocal_nonneg : 0 ≤ (ε : ℝ) * ∫ x in S.set, ‖g x‖ ^ 2 ∂gibbs U.U ε :=
    mul_nonneg hε (integral_nonneg fun x => sq_nonneg ‖g x‖)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hcoeff) henergy hlocal_nonneg
    (mul_nonneg hcoeff (Real.exp_nonneg _))

end EyringKramer.Multiwell.Spectral

end
