/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Smooth positive patching and compactly supported cutoffs

Smooth Urysohn functions interpolate each prescription with the constant one.
Their finite product patches disjoint prescriptions. Averaging over reflection gives
an even positive multiplier or even compactly supported cutoff when the data are
invariant under reflection.
-/

public section

open Set Filter Function
open scoped Topology Manifold

namespace EyringKramer.Sharpness

private theorem smooth_separator {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ tsupport η ⊆ U ∧
      (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, η =ᶠ[𝓝 x] (fun _ => 1)) := by
  obtain ⟨η, h0, h1, hη⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) hU.isClosed_compl hK
      (disjoint_compl_left_iff.mpr hKU) (n := (⊤ : ℕ∞))
  refine ⟨η, contMDiff_iff_contDiff.mp η.contMDiff, ?_, hη, ?_⟩
  · intro x hx
    by_contra hxU
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (h0.filter_mono (nhds_le_nhdsSet hxU))) hx
  · intro x hx
    exact h1.filter_mono (nhds_le_nhdsSet hx)

private theorem positive_patch {d : ℕ} (ι : Type) [Finite ι]
    (K U : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ i, IsClosed (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hdis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) (U i))
    (hpos : ∀ i, ∀ x ∈ U i, 0 < f i x) :
    ∃ θ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ x, 0 < θ x) ∧
      (∀ i, ∀ x ∈ K i, θ =ᶠ[𝓝 x] f i) := by
  classical
  let := Fintype.ofFinite ι
  choose η hη hηU hηrange hηone using
    fun i => smooth_separator (hK i) (hU i) (hKU i)
  let g (i : ι) (x : EuclideanSpace ℝ (Fin d)) :=
    η i x * f i x + (1 - η i x)
  have hgzero (i : ι) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ U i) :
      g i =ᶠ[𝓝 x] (fun _ => 1) := by
    have hηzero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hηU i h))
    filter_upwards [hηzero] with y hy
    simp only [g, hy, Pi.zero_apply, zero_mul, sub_zero, zero_add]
  have hg (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (g i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U i
    · exact ((hη i).contDiffAt.mul ((hf i).contDiffAt ((hU i).mem_nhds hx))).add
        (contDiffAt_const.sub (hη i).contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hgzero i hx)
  have hgpos (i : ι) (x : EuclideanSpace ℝ (Fin d)) : 0 < g i x := by
    by_cases hx : x ∈ U i
    · have hη0 := (hηrange i x).1
      have hη1 := (hηrange i x).2
      by_cases hz : η i x = 0
      · simp only [g, hz, zero_mul, sub_zero, zero_add, zero_lt_one]
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (lt_of_le_of_ne hη0 (Ne.symm hz)) (hpos i x hx))
          (sub_nonneg.mpr hη1)
    · rw [(hgzero i hx).self_of_nhds]
      exact zero_lt_one
  refine ⟨fun x => ∏ i, g i x, contDiff_prod (fun i _ => hg i),
    fun x => Finset.prod_pos (fun i _ => hgpos i x), ?_⟩
  intro i x hx
  filter_upwards [hηone i x hx, (hU i).mem_nhds (hKU i hx)] with y hηy hy
  have hgothers : ∀ j ∈ Finset.univ, j ≠ i → g j y = 1 := by
    intro j _ hji
    have hyj : y ∉ U j := fun hyj => Set.disjoint_left.mp (hdis hji) hyj hy
    exact (hgzero j hyj).self_of_nhds
  rw [Finset.prod_eq_single i hgothers (by simp)]
  simp only [g, hηy, one_mul, sub_self, add_zero]

private theorem smooth_cutoff {d : ℕ}
    (K U : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hχL, hrange, hone⟩ :=
    smooth_separator hK.isClosed isOpen_interior hKL
  exact ⟨χ, hχ, hL.of_isClosed_subset (isClosed_tsupport χ)
    (hχL.trans interior_subset), hχL.trans (interior_subset.trans hLU), hrange, hone⟩

/-- Positive smooth patching on disjoint open sets, and a compact smooth cutoff,
with even witnesses whenever the data are invariant under reflection. -/
theorem smooth_positive_patching_and_cutoff {d : ℕ} :
    (∀ (ι : Type) [Fintype ι]
      (K U : ι → Set (EuclideanSpace ℝ (Fin d)))
      (f : ι → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, IsClosed (K i)) → (∀ i, IsOpen (U i)) → (∀ i, K i ⊆ U i) →
      Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) (U i)) →
      (∀ i, ∀ x ∈ U i, 0 < f i x) →
      ∃ θ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ x, 0 < θ x) ∧
        (∀ i, ∀ x ∈ K i, θ =ᶠ[𝓝 x] f i) ∧
        ((∀ i, ∀ x, x ∈ K i ↔ -x ∈ K i) →
          (∀ i, ∀ x, x ∈ U i ↔ -x ∈ U i) →
          (∀ i, ∀ x ∈ U i, f i (-x) = f i x) → Function.Even θ)) ∧
    (∀ K U : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K → IsOpen U → K ⊆ U →
      ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
        ((∀ x, x ∈ K ↔ -x ∈ K) →
          (∀ x, x ∈ U ↔ -x ∈ U) → Function.Even χ)) := by
  classical
  constructor
  · intro ι _ K U f hK hU hKU hdis hf hpos
    obtain ⟨θ, hθ, hθpos, hθK⟩ := positive_patch ι K U f hK hU hKU hdis hf hpos
    by_cases hsym : (∀ i, ∀ x, x ∈ K i ↔ -x ∈ K i) ∧
        (∀ i, ∀ x, x ∈ U i ↔ -x ∈ U i) ∧
        (∀ i, ∀ x ∈ U i, f i (-x) = f i x)
    · refine ⟨fun x => (θ x + θ (-x)) / 2,
        (hθ.add (hθ.comp contDiff_id.neg)).div_const 2,
        fun x => div_pos (add_pos (hθpos x) (hθpos (-x))) (by norm_num), ?_, ?_⟩
      · intro i x hx
        have hneg := (hθK i (-x) ((hsym.1 i x).mp hx)).comp_tendsto
          (continuous_neg.tendsto x)
        filter_upwards [hθK i x hx, hneg, (hU i).mem_nhds (hKU i hx)] with y hy hny hyU
        change θ (-y) = f i (-y) at hny
        rw [hy, hny, hsym.2.2 i y hyU]
        ring
      · intro _ _ _ x
        simp only [neg_neg, add_comm]
    · exact ⟨θ, hθ, hθpos, hθK, fun hk hu hf => (hsym ⟨hk, hu, hf⟩).elim⟩
  · intro K U hK hU hKU
    obtain ⟨χ, hχ, hcompact, hsupport, hrange, hone⟩ := smooth_cutoff K U hK hU hKU
    by_cases hsym : (∀ x, x ∈ K ↔ -x ∈ K) ∧ (∀ x, x ∈ U ↔ -x ∈ U)
    · have hcompactneg : HasCompactSupport (fun x => χ (-x)) :=
        hcompact.comp_isClosedEmbedding (Homeomorph.neg _).isClosedEmbedding
      have hsupportneg : tsupport (fun x => χ (-x)) ⊆ U := by
        intro x hx
        exact (hsym.2 x).mpr
          (hsupport (tsupport_comp_subset_preimage χ continuous_neg hx))
      refine ⟨fun x => (χ x + χ (-x)) / 2,
        (hχ.add (hχ.comp contDiff_id.neg)).div_const 2,
        (hcompact.add hcompactneg).comp_left (g := fun r : ℝ => r / 2) (by norm_num),
        ?_, ?_, ?_, ?_⟩
      · exact (tsupport_comp_subset (g := fun r : ℝ => r / 2) (by norm_num)
          (fun x => χ x + χ (-x))).trans
          ((tsupport_add χ (fun x => χ (-x))).trans (union_subset hsupport hsupportneg))
      · intro x
        constructor
        · exact div_nonneg (add_nonneg (hrange x).1 (hrange (-x)).1) (by norm_num)
        · have hx := (hrange x).2
          have hnx := (hrange (-x)).2
          linarith only [hx, hnx]
      · intro x hx
        have hneg := (hone (-x) ((hsym.1 x).mp hx)).comp_tendsto
          (continuous_neg.tendsto x)
        filter_upwards [hone x hx, hneg] with y hy hny
        change χ (-y) = 1 at hny
        rw [hy, hny]
        norm_num
      · intro _ _ x
        simp only [neg_neg, add_comm]
    · exact ⟨χ, hχ, hcompact, hsupport, hrange, hone,
        fun hk hu => (hsym ⟨hk, hu⟩).elim⟩

end EyringKramer.Sharpness
