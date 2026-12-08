/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.Gibbs
public import EyringKramer.Foundations.WeakGradient
import EyringKramer.Multiwell.Comparison.ReferenceChains
import EyringKramer.Multiwell.Analytic.CubeChains
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.W1p.Exponent

/-! # Weighted control of deviations from the reference mean -/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace EyringKramer.Multiwell.Comparison

/-- Transfer the mean-subtracted Poincaré estimate to the Gibbs measure on the first cube.
The density comparison follows the calculation in
`EyringKramer.Multiwell.Analytic.weighted_cube_chain_bound_of_local`. -/
private theorem weighted_reference_chain_bound {d : ℕ} (U : MorsePotential d)
    (S : Poisson.CubeChain d) (H : ℝ)
    (hH : sSup (U.U '' S.set) - sInf (U.U '' (S.cube 0).set) ≤ H) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsWeakGradient q g →
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → MemLp q 2 (volume.restrict K)) →
      MemLp g 2 (gibbs U.U ε) →
      let f := fun x => (q x - referenceMean (S.cube (Fin.last S.length)).set q) ^ 2
      IntegrableOn f (S.cube 0).set (gibbs U.U ε) ∧
        (∫ x in (S.cube 0).set, f x ∂gibbs U.U ε) ≤
          C * Real.exp (H / (ε : ℝ)) * ∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε := by
  obtain ⟨C, hC, hP⟩ := Analytic.cube_chain_sub_average_le U.dim_pos S
  refine ⟨C, hC, ?_⟩
  intro ε q g hweak hq hg f
  have hopen : IsOpen S.set := isOpen_iUnion fun i => Poisson.cube_isOpen (S.cube i)
  have hsub (i : Fin (S.length + 1)) : (S.cube i).set ⊆ S.set :=
    subset_iUnion (fun j => (S.cube j).set) i
  have hbounded : Bornology.IsBounded S.set :=
    Bornology.isBounded_iUnion.mpr fun i =>
      Metric.isBounded_closedBall.subset (Poisson.cube_subset_closedBall (S.cube i))
  have hcompact := hbounded.isCompact_closure
  have himage := hcompact.image U.smooth.continuous
  let m := sInf (U.U '' (S.cube 0).set)
  let M := sSup (U.U '' S.set)
  have hm : BddBelow (U.U '' (S.cube 0).set) :=
    himage.bddBelow.mono (image_mono ((hsub 0).trans subset_closure))
  have hM : BddAbove (U.U '' S.set) := himage.bddAbove.mono (image_mono subset_closure)
  let a := Real.exp (-m / (ε : ℝ))
  let b := Real.exp (M / (ε : ℝ))
  let μ := gibbs U.U ε
  have ha : 0 ≤ a := Real.exp_nonneg _
  have hb : 0 ≤ b := Real.exp_nonneg _
  have hupper : μ.restrict (S.cube 0).set ≤
      ENNReal.ofReal a • volume.restrict (S.cube 0).set := by
    have hmeas := (Poisson.cube_isOpen (S.cube 0)).measurableSet
    dsimp only [μ]
    rw [gibbs_eq_withDensity, restrict_withDensity hmeas, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hmeas] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (csInf_le hm ⟨x, hx, rfl⟩)) ε.property.1.le))
  have hlower : volume.restrict S.set ≤ ENNReal.ofReal b • μ := by
    calc
      _ = (volume.restrict S.set).withDensity 1 := withDensity_one.symm
      _ ≤ ENNReal.ofReal b • μ.restrict S.set := by
        dsimp only [μ]
        rw [gibbs_eq_withDensity, restrict_withDensity hopen.measurableSet,
          ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
        have hxU : U.U x ≤ M := le_csSup hM ⟨x, hx, rfl⟩
        change 1 ≤ ENNReal.ofReal b * ENNReal.ofReal (gibbsDensity U.U ε x)
        rw [← ENNReal.ofReal_mul hb, gibbsDensity,
          show b = Real.exp (M / (ε : ℝ)) from rfl, ← Real.exp_add, ← add_div,
          ← sub_eq_add_neg, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hxU) ε.property.1.le))
      _ ≤ _ := _root_.smul_le_smul_left _ Measure.restrict_le_self
  have hqS := (hq _ hcompact).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hgS := hg.of_measure_le_smul ENNReal.ofReal_ne_top hlower
  let D : Opens (EuclideanSpace ℝ (Fin d)) := ⟨S.set, hopen⟩
  obtain ⟨w, hw, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    hqS hgS (hweak.hasWeakFDerivOn D)
  have hmean : (⨍ y in (S.cube (Fin.last S.length)).set, TauCeti.W1p.value w y) =
      referenceMean (S.cube (Fin.last S.length)).set q := by
    rw [average_congr (ae_mono (Measure.restrict_mono (hsub _) le_rfl) hw)]
    rw [setAverage_eq, referenceMean, measureReal_def, smul_eq_mul]
  have hplain : (∫ x in (S.cube 0).set, f x) ≤ C * ∫ x in S.set, ‖g x‖ ^ 2 := by
    have h := hP D rfl w
    dsimp only at h
    rw [hmean] at h
    have hvalue : (∫ x in (S.cube 0).set,
        (TauCeti.W1p.value w x - referenceMean (S.cube (Fin.last S.length)).set q) ^ 2) =
        ∫ x in (S.cube 0).set, f x := by
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono (hsub 0) le_rfl) hw] with x hx
      exact congrArg (fun t => (t - referenceMean (S.cube (Fin.last S.length)).set q) ^ 2) hx
    have hgradient : (∫ x in S.set, ‖TauCeti.W1p.gradient w x‖ ^ 2) =
        ∫ x in S.set, ‖g x‖ ^ 2 :=
      integral_congr_ae (hwg.fun_comp (fun t => ‖t‖ ^ 2))
    rwa [hvalue, hgradient] at h
  have : IsFiniteMeasure (volume.restrict (S.cube 0).set) :=
    isFiniteMeasure_restrict.mpr ((hbounded.subset (hsub 0)).measure_lt_top.ne)
  have hf : IntegrableOn f (S.cube 0).set volume :=
    ((hqS.mono_measure (Measure.restrict_mono (hsub 0) le_rfl)).sub
      (memLp_const (referenceMean (S.cube (Fin.last S.length)).set q))).integrable_sq
  have hfa := hf.smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
  refine ⟨hfa.mono_measure hupper, ?_⟩
  have hmass : (∫ x in (S.cube 0).set, f x ∂μ) ≤ a * ∫ x in (S.cube 0).set, f x := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul]
      using integral_mono_measure hupper (ae_of_all _ fun x => sq_nonneg _) hfa
  let I := ∫ x, ‖g x‖ ^ 2 ∂μ
  have hgrad : (∫ x in S.set, ‖g x‖ ^ 2) ≤ b * I := by
    simpa only [I, integral_smul_measure, ENNReal.toReal_ofReal hb,
      smul_eq_mul] using integral_mono_measure hlower (ae_of_all _ fun x => sq_nonneg ‖g x‖)
        ((hg.integrable_norm_pow two_ne_zero).smul_measure ENNReal.ofReal_ne_top)
  have hexp : a * b ≤ Real.exp (H / (ε : ℝ)) := by
    change Real.exp (-m / (ε : ℝ)) * Real.exp (M / (ε : ℝ)) ≤ _
    rw [← Real.exp_add, ← add_div, neg_add_eq_sub]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hH ε.property.1.le)
  calc
    _ ≤ a * (∫ x in (S.cube 0).set, f x) := hmass
    _ ≤ a * (C * ∫ x in S.set, ‖g x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hplain ha
    _ ≤ a * (C * (b * I)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad hC.le) ha
    _ = C * (a * b) * I := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le)
      (integral_nonneg fun x => sq_nonneg ‖g x‖)

/-- On a compact subset of a cluster, the energy controls the Gibbs-weighted squared
deviation from the reference mean with the cluster's anchor height loss. -/
theorem reference_mean_weighted_l2 {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (v : ↥G.V) (ref : ClusterMinimum A v.val)
    (hminRef : ∀ m : ClusterMinimum A v.val, U.U ref.val.val ≤ U.U m.val.val)
    (η : ℝ) (hη : 0 < η) (Q : ReferenceCube ref.val η)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKv : K ⊆ v.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1, ∀ (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (gq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsWeakGradient q gq →
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S → MemLp q 2 (volume.restrict S)) →
      MemLp gq 2 (gibbs U.U ε) →
      (∫ x in K, |q x - referenceMean (Q.cube.set) q|^2 ∂(gibbs U.U ε)) ≤
        C / (ε : ℝ) * Real.exp ((anchorClimb N v ref K + η) / ε) *
          gibbsEnergy U.U ε gq gq := by
  classical
  let H := anchorClimb N v ref K + η
  choose S _ hfirst hlast hosc using fun x : K =>
    exists_reference_cube_chain P N v ref hminRef η hη Q K hK hKv x x.property
  let O (x : K) := ((S x).cube 0).set
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun x => Poisson.cube_isOpen ((S x).cube 0))
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hfirst ⟨x, hx⟩⟩)
  choose C hC hbound using fun x : K =>
    weighted_reference_chain_bound U (S x) H (by
      apply sub_le_iff_le_add'.mpr
      simpa only [H, add_assoc] using (hosc x).le)
  refine ⟨1 + ∑ x ∈ s, C x,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (hC x).le), ?_⟩
  intro ε q gq hweak hq hgq
  let μ := gibbs U.U ε
  let f := fun x => (q x - referenceMean Q.cube.set q) ^ 2
  have hchain (x : K) : IntegrableOn f (O x) μ ∧
      (∫ y in O x, f y ∂μ) ≤
        C x * Real.exp (H / (ε : ℝ)) * ∫ y, ‖gq y‖ ^ 2 ∂μ := by
    simpa only [hlast x] using hbound x ε q gq hweak hq hgq
  have hmeasure : μ.restrict K ≤ ∑ x ∈ s, μ.restrict (O x) := by
    rw [← Measure.sum_coe_finset]
    exact (Measure.restrict_mono hs le_rfl).trans
      (Measure.restrict_biUnion_le s.finite_toSet.countable)
  have hf : ∀ x ∈ s, Integrable f (μ.restrict (O x)) := fun x _ => (hchain x).1
  simp only [sq_abs]
  calc
    (∫ y in K, f y ∂μ) ≤ ∫ y, f y ∂(∑ x ∈ s, μ.restrict (O x)) :=
      integral_mono_measure hmeasure (ae_of_all _ fun y => sq_nonneg _)
        (integrable_finsetSum_measure.mpr hf)
    _ = ∑ x ∈ s, ∫ y in O x, f y ∂μ := integral_finsetSum_measure hf
    _ ≤ ∑ x ∈ s, C x * Real.exp (H / (ε : ℝ)) * ∫ y, ‖gq y‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun x _ => (hchain x).2
    _ ≤ (1 + ∑ x ∈ s, C x) * Real.exp (H / (ε : ℝ)) * (∫ y, ‖gq y‖ ^ 2 ∂μ) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _))
        (integral_nonneg fun y => sq_nonneg ‖gq y‖)
    _ = _ := by
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq, H, μ]
      field_simp [ε.property.1.ne']

end EyringKramer.Multiwell.Comparison

end
