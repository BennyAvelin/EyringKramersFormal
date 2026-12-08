/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Multiwell.Analytic.WeightedDensity
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-! # Local zero-boundary jets on the exterior of finitely many balls -/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

-- Adapted from Poisson.exists_w1p_tendsto_of_zero_trace and
-- Poisson.memVB_localization_exists_w1p0 (Apache-2.0, Benny Avelin).
private theorem exterior_w1p_approximation (U : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    (ε : Ioc (0 : ℝ) 1) {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d))}
    (hu : MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) u g)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin
      d)))) :
    ∃ (φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ) (v : TauCeti.W1p volume Ω 2)
      (vₙ : ℕ → TauCeti.W1p volume Ω 2),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧
        tsupport (φ n) ⊆ (closedBallUnion m r univ)ᶜ) ∧
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u ∧
      (∀ n, TauCeti.W1p.value (vₙ n) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ n) ∧
      Tendsto vₙ atTop (𝓝 v) := by
  obtain ⟨φ, hφ, hlim⟩ := exists_smooth_tests_tendsto U hU m r hr hF ε u g hu
  have hchar := (Poisson.weighted_weak_gradient_closed (gibbsDensity U ε)
    (continuous_gibbsDensity hU.continuous ε) (gibbsDensity_pos U ε)).1.2.2.2.2
  obtain ⟨v, hv, hvg⟩ := (hchar u g
    (by simpa only [← gibbs_eq_withDensity] using hu.1.2.1)
    (by simpa only [← gibbs_eq_withDensity] using hu.1.2.2)).mp hu.1.1 Ω hΩ
  have happ (n : ℕ) : ∃ vₙ : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value vₙ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ n ∧
      TauCeti.W1p.gradient vₙ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient (φ
        n) :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      isOpen_univ ((hφ n).1.of_le (by simp)).contDiffOn hΩ.isCompact_closure
      subset_closure (subset_univ _)
  choose vₙ hvₙ hgvₙ using happ
  obtain ⟨c, hc, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume
    hΩ.isCompact_closure (continuous_gibbsDensity hU.continuous ε).continuousOn
    (fun x _ => gibbsDensity_pos U ε x)
  rw [← gibbs_eq_withDensity] at hle
  have hleΩ : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ c • gibbs U ε :=
    (Measure.restrict_mono subset_closure le_rfl).trans hle
  let C := c ^ ((1 / (2 : ENNReal)).toReal)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
  have hbound := ENNReal.Tendsto.const_mul hlim (a := C) (Or.inr hC)
  simp only [mul_zero] at hbound
  refine ⟨φ, v, vₙ, hφ, hv, hvₙ, ?_⟩
  rw [TauCeti.W1p.tendsto_iff_value_gradient]
  constructor
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_congr_ae ((hvₙ n).sub hv)]
    exact (eLpNorm_le_of_measure_le_smul hleΩ).trans
      (mul_le_mul_right le_self_add C)
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_congr_ae ((hgvₙ n).sub hvg)]
    exact (eLpNorm_le_of_measure_le_smul hleΩ).trans
      (mul_le_mul_right le_add_self C)

/-- A compact smooth multiplier of a weighted jet with zero values on finitely many
closed balls represents an unweighted zero-boundary jet on their exterior. -/
theorem zero_ball_localization_exists_w1p0 (U : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    (ε : Ioc (0 : ℝ) 1) {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d))}
    (hu : MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) u g)
    (W : Opens (EuclideanSpace ℝ (Fin d))) (hW : (W : Set (EuclideanSpace ℝ (Fin d))) =
      (closedBallUnion m r univ)ᶜ)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ z : TauCeti.W1p0 volume W 2,
      TauCeti.W1p.value (z : TauCeti.W1p volume W 2)
        =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))] fun x => χ x * u x := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : (EuclideanSpace ℝ (Fin d)))
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
  obtain ⟨φ, v, vₙ, hφ, hv, hvₙ, hconv⟩ :=
    exterior_w1p_approximation U hU m r hr hF ε hu Ω isBounded_ball
  obtain ⟨M, hM, hχM, hgM⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  let L := TauCeti.W1p.localizeL (μ := volume) (p := 2) (le_top : Ω ≤ ⊤)
    χ hχ hM (fun x _ => hχM x) (fun x _ => hgM x) (fun x hx => hR hx.2)
  let T : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume W 2 :=
    (TauCeti.W1p.restrictL (le_top : W ≤ ⊤)).comp L
  have hT (Z : TauCeti.W1p volume Ω 2) (f : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (hf : TauCeti.W1p.value Z =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
      TauCeti.W1p.value (T Z) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))] fun x => χ x
        * f x := by
    have hL := TauCeti.W1p.value_localizeL_ae (μ := volume) (p := 2)
      (le_top : Ω ≤ ⊤) hχ hM (fun x _ => hχM x) (fun x _ => hgM x)
      (fun x hx => hR hx.2) Z
    simp only [Opens.coe_top, Measure.restrict_univ] at hL
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : W ≤ ⊤) (L Z),
      ae_restrict_of_ae hL,
      ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hf)] with x hx hy hz
    rw [show TauCeti.W1p.value (T Z) x = TauCeti.W1p.value (L Z) x from hx, hy]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · rw [indicator_of_mem hxΩ, hz hxΩ, smul_eq_mul]
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxΩ (hR hs))
      rw [indicator_of_notMem hxΩ, hχ0, zero_mul]
  let ψ (n : ℕ) : TestFunction W ℝ ⊤ :=
    ⟨fun x => χ x * φ n x, hχ.mul (hφ n).1, hc.mul_right,
      tsupport_mul_subset_right.trans (by simpa only [hW] using (hφ n).2.2)⟩
  have hmem (n : ℕ) : T (vₙ n) ∈ TauCeti.w1p0Submodule volume W 2 := by
    have heq : T (vₙ n) = TauCeti.W1p.ofTestFunctionₗ volume W 2 (ψ n) := by
      apply TauCeti.W1p.ext_value
      apply Lp.ext
      exact (hT (vₙ n) (φ n) (hvₙ n)).trans
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (ψ n)).symm
    rw [heq]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ n)
  have hmemv : T v ∈ TauCeti.w1p0Submodule volume W 2 :=
    (TauCeti.w1p0Submodule volume W 2).isClosed.mem_of_tendsto
      (T.continuous.continuousAt.tendsto.comp hconv) (Eventually.of_forall hmem)
  exact ⟨⟨T v, hmemv⟩, hT v u hv⟩

/-- Pairwise disjoint closed balls admit a compact smooth lifting of arbitrary constants,
constant on a neighborhood of each point of the corresponding closed ball. -/
theorem exists_smooth_ball_lifting {ι : Type} [Finite ι] (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι
  → ℝ)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    (b : ι → ℝ) :
    ∃ L : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) L ∧ HasCompactSupport L ∧
      ∀ i, ∀ x ∈ closedBall (m i) (r i), L =ᶠ[𝓝 x] fun _ => b i := by
  classical
  let := Fintype.ofFinite ι
  have hcut (i : ι) : ∃ θ : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧
      HasCompactSupport θ ∧ tsupport θ ⊆ (closedBallUnion m r {j | j ≠ i})ᶜ ∧
      ∀ᶠ x in 𝓝ˢ (closedBall (m i) (r i)), θ x = 1 := by
    have hsub : closedBall (m i) (r i) ⊆ (closedBallUnion m r {j | j ≠ i})ᶜ := by
      intro x hx h
      obtain ⟨j, hj, hxj⟩ := mem_closedBallUnion.mp h
      exact disjoint_left.mp (hF (Ne.symm hj)) hx hxj
    obtain ⟨θ, hθ, hc, hs, -, hone⟩ := Poisson.smooth_cutoffs.1 _ _
      (isCompact_closedBall (m i) (r i))
      (isCompact_closedBallUnion m r _).isClosed.isOpen_compl hsub
    exact ⟨θ, hθ, hc, hs, hone⟩
  choose θ hθ hc hs hone using hcut
  refine ⟨fun x => ∑ i, b i * θ i x,
    ContDiff.sum (fun i _ => contDiff_const.mul (hθ i)),
    ?_, ?_⟩
  · convert HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i x => b i * θ i x) (fun i _ => (hc i).mul_left) using 1
    ext x
    simp
  · intro i x hx
    have hall (j : ι) : ∀ᶠ y in 𝓝 x, b j * θ j y = if j = i then b i else 0 := by
      by_cases hji : j = i
      · subst j
        filter_upwards [Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) (hone i)] with y hy
        simp only [hy, mul_one, ite_true]
      · have hnot : x ∉ tsupport (θ j) := fun h => hs j h
          (mem_closedBallUnion.mpr ⟨i, Ne.symm hji, hx⟩)
        filter_upwards [(isClosed_tsupport (θ j)).isOpen_compl.mem_nhds hnot] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, ite_eq_right hji]
    filter_upwards [eventually_all.mpr hall] with y hy
    change (∑ j, b j * θ j y) = b i
    simp only [hy, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Subtracting a compact smooth lifting and multiplying by a compact smooth function
produces a zero-boundary jet on the finite-ball exterior. -/
theorem ball_lifting_localization_exists_w1p0 (U : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    (ε : Ioc (0 : ℝ) 1) {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d))} (hu : MemWeightedH1 U ε u g)
    {L : (EuclideanSpace ℝ (Fin d)) → ℝ} (hL : ContDiff ℝ (⊤ : ℕ∞) L) (hcL : HasCompactSupport L)
    (hb : ∀ i, u =ᵐ[volume.restrict (closedBall (m i) (r i))] L)
    (W : Opens (EuclideanSpace ℝ (Fin d))) (hW : (W : Set (EuclideanSpace ℝ (Fin d))) =
      (closedBallUnion m r univ)ᶜ)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ z : TauCeti.W1p0 volume W 2,
      TauCeti.W1p.value (z : TauCeti.W1p volume W 2)
        =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))] fun x => χ x * (u x - L x) := by
  let : IsLocallyFiniteMeasure (gibbs U ε) := isLocallyFiniteMeasure_gibbs hU.continuous ε
  have hLw : MemWeightedH1 U ε L (gradient L) :=
    ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hL.of_le (by simp)).contDiffOn),
      hL.continuous.memLp_of_hasCompactSupport hcL,
      hcL.memLp_gradient (hL.of_le (by simp))⟩
  have hz : MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) (u - L) (g - gradient L) := by
    refine ⟨⟨hu.1.sub hLw.1, hu.2.1.sub hLw.2.1, hu.2.2.sub hLw.2.2⟩, ?_⟩
    have hb' (i : ι) : ∀ᵐ x ∂volume, x ∈ closedBall (m i) (r i) → u x = L x :=
      (ae_restrict_iff' isClosed_closedBall.measurableSet).mp (hb i)
    filter_upwards [eventually_all.mpr hb'] with x hx hxF
    obtain ⟨i, -, hi⟩ := mem_closedBallUnion.mp hxF
    exact sub_eq_zero.mpr (hx i hi)
  exact zero_ball_localization_exists_w1p0 U hU m r hr hF ε hz W hW χ hχ hc

end EyringKramer.Multiwell.Analytic

end
