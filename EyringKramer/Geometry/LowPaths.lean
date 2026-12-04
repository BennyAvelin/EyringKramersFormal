/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Passage
public import EyringKramer.Frozen.Defs.IsPiecewiseC1
public import EyringKramer.Passage.NeckScale
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Geometry.CrossingThreshold
import EyringKramer.Geometry.Integrals
import TauCeti.Topology.Compactness.Compact

/-!
# The central crossing of a low path

Uses the separator and transverse rim barrier to find a central subcurve
of every joining path below the fixed energy threshold.
-/

open Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem scalar_crossing_interval {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hRange : ∀ t, f t ∈ Icc 0 1)
    (hOne : f 0 = 1) (hZero : f 1 = 0) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ f a = 1 ∧ f b = 0 ∧
      ∀ t ∈ Ioo a b, f t ∈ Ioo 0 1 := by
  have hZeros := isCompact_Icc.inter_preimage hf (isClosed_singleton (x := (0 : ℝ)))
  obtain ⟨b, hb⟩ := hZeros.exists_isLeast
    ⟨1, ⟨right_mem_Icc.mpr zero_le_one, mem_singleton_iff.mpr hZero⟩⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := hb.1.1
  have hbZero : f b = 0 := hb.1.2
  have hOnes := isCompact_Icc.inter_preimage (hf.mono (Icc_subset_Icc_right hb01.2))
    (isClosed_singleton (x := (1 : ℝ)))
  obtain ⟨a, ha⟩ := hOnes.exists_isGreatest
    ⟨0, ⟨left_mem_Icc.mpr hb01.1, mem_singleton_iff.mpr hOne⟩⟩
  have ha0 : 0 ≤ a := ha.1.1.1
  have haOne : f a = 1 := ha.1.2
  have hab : a < b := lt_of_le_of_ne ha.1.1.2 fun heq =>
    one_ne_zero (haOne.symm.trans ((congrArg f heq).trans hbZero))
  refine ⟨a, b, ha0, hab, hb01.2, haOne, hbZero, fun t ht => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_ne (hRange t).1 fun heq => ht.2.not_ge (hb.2 ?_)
    exact ⟨⟨ha0.trans ht.1.le, ht.2.le.trans hb01.2⟩, mem_singleton_iff.mpr heq.symm⟩
  · refine lt_of_le_of_ne (hRange t).2 fun heq => ht.1.not_ge (ha.2 ?_)
    exact ⟨⟨ha0.trans ht.1.le, ht.2.le⟩, mem_singleton_iff.mpr heq⟩

public section

/-- Every joining path below the energy threshold crosses the central cylinder from its
oriented negative face to its positive face. -/
theorem low_path_has_central_crossing {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ)
    (hς : IsWellAOrientation V ς) (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p)
    (Z : Separator V Tm r ς p) (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : δ < min Z.δs (103 * (r : ℝ) / 128)) :
    ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ → γ 0 ∈ Tm.A → γ 1 ∈ Tm.B →
      (∀ t ∈ Icc (0 : ℝ) 1, V.U (γ t) < V.U V.z + δ) →
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ς * saddleS V (γ a) = -neckj V r ∧ ς * saddleS V (γ b) = neckj V r ∧
        (∀ t ∈ Icc a b, |saddleS V (γ t)| ≤ neckj V r ∧
          saddleTransQuad V (saddleY V (γ t)) < (r : ℝ)) ∧
        (∀ t ∈ Ioo a b, saddleS V (γ t) ∈ neckJ V r ∧ Z.ζ (γ t) ∈ Ioo (0 : ℝ) 1) ∧
        Z.ζ (γ a) = 1 ∧ Z.ζ (γ b) = 0 := by
  intro γ hγ hA hB hLow
  have hγCont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hγ.absolutelyContinuousOnInterval.continuousOn
  let f := fun t => Z.ζ (γ t)
  have hf : ContinuousOn f (Icc 0 1) := Z.contDiff.continuous.comp_continuousOn hγCont
  obtain ⟨a, b, ha, hab, hb, hfa, hfb, hfInter⟩ := scalar_crossing_interval hf
    (fun t => Z.mem_Icc (γ t)) (Z.eventually_eq_one.self_of_nhdsSet _ hA)
    (Z.eventually_eq_zero.self_of_nhdsSet _ hB)
  have hab01 : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  obtain ⟨hδsep, hδrim⟩ := lt_min_iff.mp hδsmall
  obtain ⟨hlam, he, -⟩ := saddleAxis_spec V
  have hr : 0 < (r : ℝ) := by linarith only [hδ, hδrim]
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr (div_pos hr (mul_pos (by norm_num) hlam))
  have hJ := neckJ_eq_Ioo V hlam (r : ℝ)
  have hRim := (transverse_rim_barrier_and_threshold Tm r ς hς p hp Z).1
  obtain ⟨hpCont, -, -, hpOne, hpZero, hpStrict, -, -⟩ := hp
  -- The transverse rim estimate is stated in the oriented saddle chart.
  let s := fun t => ς * saddleS V (γ t)
  let y := fun t => (⟨saddleY V (γ t), saddleY_mem_orthogonal V he _⟩ : (ℝ ∙ saddleAxis V)ᗮ)
  have hS : Continuous (saddleS V) := by
    unfold saddleS
    fun_prop
  have hY : Continuous (saddleY V) := by
    unfold saddleY
    fun_prop
  have hs : ContinuousOn s (Icc a b) :=
    (hS.comp_continuousOn (hγCont.mono hab01)).const_mul ς
  have hy : ContinuousOn y (Icc a b) :=
    (hY.subtype_mk (saddleY_mem_orthogonal V he)).comp_continuousOn (hγCont.mono hab01)
  have hAbs (t : ℝ) : |s t| = |saddleS V (γ t)| := by
    rcases hς.1 with h | h <;> simp only [s, h, one_mul, neg_one_mul, abs_neg]
  have hChart (t : ℝ) : saddleChart V ς (s t, y t) = γ t := by
    have hSign : s t * ς = saddleS V (γ t) := by
      rcases hς.1 with h | h <;> simp only [s, h, one_mul, mul_one, neg_one_mul,
        mul_neg_one, neg_neg]
    rw [saddleChart, hSign]
    exact (eq_add_saddleS_smul_add_saddleY V (γ t)).symm
  -- On the low sublevel, interior separator values occur inside the neck.
  have hNeck (t : ℝ) (ht : t ∈ Ioo a b) : γ t ∈ neck V r := by
    by_contra hout
    have hU := (hLow t (hab01 (Ioo_subset_Icc_self ht))).le.trans
      (add_le_add le_rfl hδsep.le)
    rcases Z.eq_zero_or_eq_one (γ t) hU hout with h | h
    · exact (hfInter t ht).1.ne' h
    · exact (hfInter t ht).2.ne h
  have hProfile : EqOn f (fun t => p (s t)) (Ioo a b) :=
    fun t ht => Z.eq_profile _ (hNeck t ht)
  have hOpen : MapsTo (fun t => (s t, y t)) (Ioo a b) (neckJ V r ×ˢ neckY V r) := by
    intro t ht
    have hft := hfInter t ht
    rw [hProfile ht] at hft
    refine ⟨?_, (hNeck t ht).2⟩
    rw [hJ]
    exact ⟨lt_of_not_ge fun h => hft.2.ne (hpOne _ h),
      lt_of_not_ge fun h => hft.1.ne' (hpZero _ h)⟩
  have hClosure := hOpen.closure_of_continuousOn (by
    rw [closure_Ioo hab.ne]
    exact hs.prodMk hy)
  rw [closure_Ioo hab.ne, closure_prod_eq] at hClosure
  have hClosed : ∀ t ∈ Icc a b, s t ∈ Icc (-neckj V r) (neckj V r) ∧ y t ∈ neckY V r := by
    intro t ht
    obtain ⟨hst, hyt⟩ := hClosure ht
    refine ⟨?_, ?_⟩
    · rw [hJ, closure_Ioo (by linarith only [hj] : -neckj V r ≠ neckj V r)] at hst
      exact hst
    · by_contra hOut
      have hFrontier : y t ∈ frontier (neckY V r) :=
        ⟨hyt, fun h => hOut (interior_subset h)⟩
      have hBarrier := hRim _ hst _ hFrontier
      rw [hChart t] at hBarrier
      have hUt := hLow t (hab01 ht)
      linarith only [hBarrier, hUt, hδrim]
  -- Extend the profile identity to the endpoints by continuity.
  have hProfileClosed : EqOn f (fun t => p (s t)) (Icc a b) :=
    hProfile.of_subset_closure (hf.mono hab01) (hpCont.continuous.comp_continuousOn hs)
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  have haI := left_mem_Icc.mpr hab.le
  have hbI := right_mem_Icc.mpr hab.le
  have hEnds : s a = -neckj V r ∧ s b = neckj V r := by
    constructor
    · apply hpStrict.injOn (hClosed a haI).1 (left_mem_Icc.mpr (by linarith only [hj]))
      exact (hProfileClosed haI).symm.trans (hfa.trans (hpOne _ le_rfl).symm)
    · apply hpStrict.injOn (hClosed b hbI).1 (right_mem_Icc.mpr (by linarith only [hj]))
      exact (hProfileClosed hbI).symm.trans (hfb.trans (hpZero _ le_rfl).symm)
  refine ⟨a, b, ha, hab, hb, hEnds.1, hEnds.2, ?_, ?_, hfa, hfb⟩
  · intro t ht
    obtain ⟨hst, hyt⟩ := hClosed t ht
    exact ⟨(hAbs t ▸ abs_le.mpr hst), hyt⟩
  · intro t ht
    refine ⟨?_, hfInter t ht⟩
    rw [hJ, mem_Ioo, ← abs_lt, ← hAbs t, abs_lt]
    simpa only [hJ, mem_Ioo] using (hOpen ht).1

end

end EyringKramer
