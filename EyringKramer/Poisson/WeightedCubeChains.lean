/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.CubeChains
import EyringKramer.Setting.Assumptions

/-!
# Gibbs-weighted cube-chain estimates

An unweighted Poincaré estimate along a cube chain transfers to the Gibbs measure.
Its exponential cost is controlled by the difference between the supremum of the potential
on the chain and the infimum on its first cube.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace EyringKramer.Poisson

/-- If `H` bounds the potential supremum on the chain minus its infimum on the first cube,
then a Gibbs-weighted `H¹` function vanishing almost everywhere on the last cube has
weighted `L²` mass on the first cube at most `C exp(H / ε)` times the weighted squared
gradient integral over the entire space. The constant `C > 0` is uniform in `ε ∈ (0, 1]`. -/
theorem weighted_cube_chain_bound {d : ℕ} (V : EKPotential d) (Q : CubeChain d)
    (H : ℝ) (hH : sSup (V.U '' Q.set) - sInf (V.U '' (Q.cube 0).set) ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Ioc (0 : ℝ) 1)
      (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1 V ε u g →
      (∀ᵐ x ∂volume.restrict (Q.cube (Fin.last Q.length)).set, u x = 0) →
      (∫ x in (Q.cube 0).set, u x ^ 2 ∂gibbs V ε) ≤
        C * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε) := by
  obtain ⟨C, hC, hP⟩ := cube_chain_poincare Q
  refine ⟨C * ((Q.length : ℝ) + 1), by positivity, ?_⟩
  intro ε u g hu hz
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K (P : Cube d) := e ⁻¹' (Set.pi univ fun i =>
    Icc (P.center i - P.radius) (P.center i + P.radius))
  have hK (P : Cube d) : IsCompact (K P) :=
    e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub (P : Cube d) : P.set ⊆ K P := by
    intro x hx i _
    obtain ⟨hleft, hright⟩ := abs_lt.mp (hx i)
    change P.center i - P.radius ≤ x i ∧ x i ≤ P.center i + P.radius
    exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  have hU := (potential_assumptions V).smooth.continuous
  let m := sInf (V.U '' (Q.cube 0).set)
  let M := sSup (V.U '' Q.set)
  have hm : BddBelow (V.U '' (Q.cube 0).set) :=
    ((hK (Q.cube 0)).image hU).bddBelow.mono (image_mono (hsub (Q.cube 0)))
  have hM : BddAbove (V.U '' Q.set) :=
    ((isCompact_iUnion fun j => hK (Q.cube j)).image hU).bddAbove.mono
      (image_mono (iUnion_mono fun j => hsub (Q.cube j)))
  have hloc := memH1LocOn_top_of_memWeightedH1 hu
  let A := Real.exp (-m / (ε : ℝ))
  let B := Real.exp (M / (ε : ℝ))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hupper : (gibbs V ε).restrict (Q.cube 0).set ≤
      ENNReal.ofReal A • volume.restrict (Q.cube 0).set := by
    rw [gibbs_eq_withDensity, restrict_withDensity (Q.cube 0).isOpen_set.measurableSet,
      ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (Q.cube 0).isOpen_set.measurableSet] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (csInf_le hm ⟨x, hx, rfl⟩)) (noise_pos ε).le)
  have hlower (j : Fin (Q.length + 1)) :
      volume.restrict (Q.cube j).set ≤ ENNReal.ofReal B • gibbs V ε := by
    calc
      _ = (volume.restrict (Q.cube j).set).withDensity 1 := withDensity_one.symm
      _ ≤ ENNReal.ofReal B • (gibbs V ε).restrict (Q.cube j).set := by
        rw [gibbs_eq_withDensity, restrict_withDensity (Q.cube j).isOpen_set.measurableSet,
          ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
        apply withDensity_mono
        filter_upwards [ae_restrict_mem (Q.cube j).isOpen_set.measurableSet] with x hx
        have hxU : V.U x ≤ M := le_csSup hM ⟨x, mem_iUnion.mpr ⟨j, hx⟩, rfl⟩
        change 1 ≤ ENNReal.ofReal B * ENNReal.ofReal (gibbsDensity V ε x)
        rw [← ENNReal.ofReal_mul hB, gibbsDensity, show B = Real.exp (M / (ε : ℝ)) from rfl,
          ← Real.exp_add, ← add_div, ← sub_eq_add_neg, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hxU)
          (noise_pos ε).le))
      _ ≤ ENNReal.ofReal B • gibbs V ε := _root_.smul_le_smul_left _ Measure.restrict_le_self
  have hu₂ : IntegrableOn (fun x => u x ^ 2) (Q.cube 0).set volume :=
    IntegrableOn.mono_set ((hloc.2 _ (hK (Q.cube 0)) (subset_univ _)).1.integrable_sq)
      (hsub (Q.cube 0))
  have hg₂ : Integrable (fun x => ‖g x‖ ^ 2) (gibbs V ε) :=
    hu.2.2.integrable_norm_pow two_ne_zero
  have hmass : (∫ x in (Q.cube 0).set, u x ^ 2 ∂gibbs V ε) ≤
      A * (∫ x in (Q.cube 0).set, u x ^ 2) := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hA, smul_eq_mul] using
      integral_mono_measure hupper (ae_of_all _ fun x => sq_nonneg (u x))
        (hu₂.smul_measure ENNReal.ofReal_ne_top)
  let I := ∫ x, ‖g x‖ ^ 2 ∂gibbs V ε
  have hgrad (j : Fin (Q.length + 1)) : (∫ x in (Q.cube j).set, ‖g x‖ ^ 2) ≤ B * I := by
    simpa only [I, integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul] using
      integral_mono_measure (hlower j) (ae_of_all _ fun x => sq_nonneg ‖g x‖)
        (hg₂.smul_measure ENNReal.ofReal_ne_top)
  have hexp : A * B ≤ Real.exp (H / (ε : ℝ)) := by
    change Real.exp (-m / (ε : ℝ)) * Real.exp (M / (ε : ℝ)) ≤ _
    rw [← Real.exp_add, ← add_div, neg_add_eq_sub]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hH (noise_pos ε).le)
  calc
    _ ≤ A * (∫ x in (Q.cube 0).set, u x ^ 2) := hmass
    _ ≤ A * (C * ∑ j, ∫ x in (Q.cube j).set, ‖g x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hP u g hloc hz) hA
    _ ≤ A * (C * ∑ _j : Fin (Q.length + 1), B * I) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hgrad j) hC.le) hA
    _ = C * ((Q.length : ℝ) + 1) * (A * B) * I := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
        Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity))
      (integral_nonneg fun x => sq_nonneg ‖g x‖)

end EyringKramer.Poisson
