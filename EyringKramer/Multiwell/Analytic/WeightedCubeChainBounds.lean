/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Analytic.CubeChains
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Poisson.CubeChains
import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.W1p.Exponent

/-!
# Gibbs weighting of the local cube-chain estimate

The shared weighting calculation uses an actual Sobolev jet on the open chain union.
Adapted from `EyringKramer.Poisson.weighted_cube_chain_bound`
(Benny Avelin, Apache-2.0).
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open EyringKramer.Poisson (Cube CubeChain)
open scoped ENNReal

namespace EyringKramer.Multiwell.Analytic

/-- Weight the local cube-chain estimate by the Gibbs density. The unweighted pair is
provided on the actual open chain union; its terminal average vanishes by a.e. zero data. -/
theorem weighted_cube_chain_bound_of_local {d : ℕ} (hd : 1 ≤ d)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Continuous U) (Q : CubeChain d)
    (H : ℝ) (hH : sSup (U '' Q.set) - sInf (U '' (Q.cube 0).set) ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Ioc (0 : ℝ) 1)
      (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsWeakGradient u g →
      MemLp u 2 (volume.restrict Q.set) → MemLp g 2 (volume.restrict Q.set) →
      MemLp g 2 (gibbs U ε) →
      (∀ᵐ x ∂volume.restrict (Q.cube (Fin.last Q.length)).set, u x = 0) →
      (∫ x in (Q.cube 0).set, u x ^ 2 ∂gibbs U ε) ≤
        C * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂gibbs U ε) := by
  obtain ⟨C, hC, hP⟩ := cube_chain_sub_average_le hd Q
  refine ⟨C, hC, ?_⟩
  intro ε u g hw hu hg hgμ hz
  have hQopen : IsOpen Q.set := isOpen_iUnion fun i => (Q.cube i).isOpen_set
  let D : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Q.set, hQopen⟩
  obtain ⟨v, hv, hvg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    hu hg (hw.hasWeakFDerivOn D)
  have hsub (i : Fin (Q.length + 1)) : (Q.cube i).set ⊆ Q.set :=
    subset_iUnion (fun j => (Q.cube j).set) i
  have hvlast : (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Q.cube (Fin.last Q.length)).set] 0 :=
    by
      have hv' : (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Q.cube (Fin.last Q.length)).set] u :=
        ae_mono (Measure.restrict_mono (hsub _) le_rfl) hv
      filter_upwards [hv', hz] with x hx hx0
      exact hx.trans hx0
  have hmean : (⨍ y in (Q.cube (Fin.last Q.length)).set, TauCeti.W1p.value v y) = 0 :=
    (average_congr hvlast).trans (average_zero _)
  have hplain : (∫ x in (Q.cube 0).set, u x ^ 2) ≤ C * ∫ x in Q.set, ‖g x‖ ^ 2 := by
    have h := hP D rfl v
    dsimp only at h
    rw [hmean] at h
    simp only [sub_zero] at h
    have hval : (∫ x in (Q.cube 0).set, (TauCeti.W1p.value v x) ^ 2) =
        ∫ x in (Q.cube 0).set, u x ^ 2 :=
      by
        apply integral_congr_ae
        filter_upwards [ae_mono (Measure.restrict_mono (hsub 0) le_rfl) hv] with x hx
        exact congrArg (fun z : ℝ => z ^ 2) hx
    have hgrad : (∫ x in Q.set, ‖TauCeti.W1p.gradient v x‖ ^ 2) =
        ∫ x in Q.set, ‖g x‖ ^ 2 :=
      integral_congr_ae (hvg.fun_comp (fun z => ‖z‖ ^ 2))
    rw [hval, hgrad] at h
    exact h
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K (P : Cube d) := e ⁻¹' (Set.pi univ fun i =>
    Icc (P.center i - P.radius) (P.center i + P.radius))
  have hK (P : Cube d) : IsCompact (K P) :=
    e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcubeSub (P : Cube d) : P.set ⊆ K P := by
    intro x hx i _
    obtain ⟨hleft, hright⟩ := abs_lt.mp (hx i)
    change P.center i - P.radius ≤ x i ∧ x i ≤ P.center i + P.radius
    exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  let m := sInf (U '' (Q.cube 0).set)
  let M := sSup (U '' Q.set)
  have hm : BddBelow (U '' (Q.cube 0).set) :=
    ((hK (Q.cube 0)).image hU).bddBelow.mono (image_mono (hcubeSub (Q.cube 0)))
  have hM : BddAbove (U '' Q.set) :=
    ((isCompact_iUnion fun j => hK (Q.cube j)).image hU).bddAbove.mono
      (image_mono (iUnion_mono fun j => hcubeSub (Q.cube j)))
  let A := Real.exp (-m / (ε : ℝ))
  let B := Real.exp (M / (ε : ℝ))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hupper : (gibbs U ε).restrict (Q.cube 0).set ≤
      ENNReal.ofReal A • volume.restrict (Q.cube 0).set := by
    rw [gibbs_eq_withDensity, restrict_withDensity (Q.cube 0).isOpen_set.measurableSet,
      ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (Q.cube 0).isOpen_set.measurableSet] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (csInf_le hm ⟨x, hx, rfl⟩)) ε.property.1.le)
  have hlower :
      volume.restrict Q.set ≤ ENNReal.ofReal B • gibbs U ε := by
    calc
      _ = (volume.restrict Q.set).withDensity 1 := withDensity_one.symm
      _ ≤ ENNReal.ofReal B • (gibbs U ε).restrict Q.set := by
        rw [gibbs_eq_withDensity, restrict_withDensity hQopen.measurableSet,
          ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hQopen.measurableSet] with x hx
        have hxU : U x ≤ M := le_csSup hM ⟨x, hx, rfl⟩
        change 1 ≤ ENNReal.ofReal B * ENNReal.ofReal (gibbsDensity U ε x)
        rw [← ENNReal.ofReal_mul hB, gibbsDensity, show B = Real.exp (M / (ε : ℝ)) from rfl,
          ← Real.exp_add, ← add_div, ← sub_eq_add_neg, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hxU)
          ε.property.1.le))
      _ ≤ ENNReal.ofReal B • gibbs U ε := _root_.smul_le_smul_left _ Measure.restrict_le_self
  have hu₂ : IntegrableOn (fun x => u x ^ 2) (Q.cube 0).set volume :=
    IntegrableOn.mono_set hu.integrable_sq (hsub 0)
  have hg₂ : Integrable (fun x => ‖g x‖ ^ 2) (gibbs U ε) :=
    hgμ.integrable_norm_pow two_ne_zero
  have hmass : (∫ x in (Q.cube 0).set, u x ^ 2 ∂gibbs U ε) ≤
      A * (∫ x in (Q.cube 0).set, u x ^ 2) := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hA, smul_eq_mul] using
      integral_mono_measure hupper (ae_of_all _ fun x => sq_nonneg (u x))
        (hu₂.smul_measure ENNReal.ofReal_ne_top)
  let I := ∫ x, ‖g x‖ ^ 2 ∂gibbs U ε
  have hgrad : (∫ x in Q.set, ‖g x‖ ^ 2) ≤ B * I := by
    simpa only [I, integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul] using
      integral_mono_measure hlower (ae_of_all _ fun x => sq_nonneg ‖g x‖)
        (hg₂.smul_measure ENNReal.ofReal_ne_top)
  have hexp : A * B ≤ Real.exp (H / (ε : ℝ)) := by
    change Real.exp (-m / (ε : ℝ)) * Real.exp (M / (ε : ℝ)) ≤ _
    rw [← Real.exp_add, ← add_div, neg_add_eq_sub]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hH ε.property.1.le)
  calc
    _ ≤ A * (∫ x in (Q.cube 0).set, u x ^ 2) := hmass
    _ ≤ A * (C * ∫ x in Q.set, ‖g x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hplain hA
    _ ≤ A * (C * (B * I)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad hC.le) hA
    _ = C * (A * B) * I := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity))
      (integral_nonneg fun x => sq_nonneg ‖g x‖)

/-- The shared weighted estimate for a continuous potential and a global weak weighted pair.
Compact weighted-to-unweighted conversion uses the same helper as the two-well local adapter. -/
theorem weighted_cube_chain_bound {d : ℕ} (hd : 1 ≤ d)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Continuous U) (Q : CubeChain d)
    (H : ℝ) (hH : sSup (U '' Q.set) - sInf (U '' (Q.cube 0).set) ≤ H) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemWeightedH1 U ε u g →
      (∀ᵐ x ∂volume.restrict (Q.cube (Fin.last Q.length)).set, u x = 0) →
      (∫ x in (Q.cube 0).set, u x ^ 2 ∂gibbs U ε) ≤
        C * Real.exp (H / (ε : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂gibbs U ε) := by
  obtain ⟨C, hC, h⟩ := weighted_cube_chain_bound_of_local hd U hU Q H hH
  refine ⟨C, hC, fun ε u g hu hz => ?_⟩
  have hb : Bornology.IsBounded Q.set :=
    Bornology.isBounded_iUnion.mpr fun i =>
      Metric.isBounded_closedBall.subset (Poisson.cube_subset_closedBall (Q.cube i))
  have hK := hb.isCompact_closure
  have hρ := (continuous_gibbsDensity hU ε).continuousOn (s := closure Q.set)
  have hpos := fun x (_ : x ∈ closure Q.set) => gibbsDensity_pos U ε x
  have huK := memLp_restrict_of_memLp_withDensity hK hρ hpos hu.2.1
  have hgK := memLp_restrict_of_memLp_withDensity hK hρ hpos hu.2.2
  have hmono : volume.restrict Q.set ≤ volume.restrict (closure Q.set) :=
    Measure.restrict_mono subset_closure le_rfl
  exact h ε u g hu.1 (huK.mono_measure hmono) (hgK.mono_measure hmono) hu.2.2 hz

end EyringKramer.Multiwell.Analytic

end
