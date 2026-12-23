/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
import EyringKramer.Multiwell.Hierarchy.Comparison.Minmax
import EyringKramer.Multiwell.Hierarchy.Network.Decomposition
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints

/-! # Ordered comparison of continuum values and the pooled spectrum -/

public section

namespace EyringKramer.Multiwell.Hierarchy

private theorem exponential_error_le_of_noise_le {C r b : ℝ} (hC : 0 < C) (hb : 0 < b)
    {ε : Spectral.Noise} (hε : (ε : ℝ) ≤ r / (C / b)) :
    C * Real.exp (-r / ε) ≤ b := by
  have hratio : C / b ≤ r / (ε : ℝ) :=
    (le_div_iff₀ ε.property.1).mpr
      (by simpa only [mul_comm] using (le_div_iff₀ (div_pos hC hb)).mp hε)
  have hexp : C / b ≤ Real.exp (r / (ε : ℝ)) :=
    hratio.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa only [mul_comm] using (div_le_iff₀ hb).mp hexp

/-- Below a fixed threshold the continuum min–max slots match the pooled list,
with a uniform relative error that preserves zero and positivity. -/
theorem ordered_pool_comparison {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    let Λ := fun ε D => pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)
    ∃ δ ε₀ Ccmp c : ℝ, 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ D : Pins U, ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
        (∀ k : ℕ+, minmaxValue A D ε k < δ ↔ (k : ℕ) ≤ (minima U).card - D.card) ∧
        (Λ ε D).length = (minima U).card - D.card ∧
        ∀ k : Fin (Λ ε D).length,
          let L := (Λ ε D).get k
          let value := minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩
          |value - L| ≤ Ccmp * Real.exp (-c / ε) * L ∧ (0 < L → 0 < value) := by
  intro Λ
  obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
  let ends := fun P : Merger U => MergerEndpoints.canonical P
  have hattain (ε : Spectral.Noise) (z : SeparatingSaddle U) :=
    (hκ ε z).1
  obtain ⟨Cc, cc, gap, εc, hCc, hcc, hgap, hεc, hεc₁, hcontinuum⟩ :=
    continuum_leaf_pencil_comparison B ps complete ρ ends κ hattain
  obtain ⟨Cp, cp, εp, _, _, hCp, hcp, hεp, _, _, _, hpool⟩ :=
    leaf_spectrum_relative_to_pool A B κ hκ hR ps complete ρ ends
  -- The trial-plane bound uses the leaf quotient scale for these same representatives and ends.
  obtain ⟨K, α, εg, hK, hα, hεg, _, htrial⟩ :=
    exists_low_continuum_near_minimizer B ps complete ρ ends κ hattain
  let C := 2 * Cc + Cp
  let c := min cc cp
  have hC : 0 < C := add_pos (mul_pos (by norm_num) hCc) hCp
  have hc : 0 < c := lt_min hcc hcp
  let εcmp := c / (C / (1 / 2))
  let εgap := α / (K / (gap / 2))
  have hεcmp : 0 < εcmp := div_pos hc (div_pos hC (by norm_num))
  have hεgap : 0 < εgap := div_pos hα (div_pos hK (half_pos hgap))
  refine ⟨gap, min (min εc εp) (min εg (min εcmp εgap)), C, c, hgap,
    lt_min (lt_min hεc hεp) (lt_min hεg (lt_min hεcmp hεgap)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hεc₁), hC, hc, ?_⟩
  intro D ε hε
  obtain ⟨_, hcompare, hmissing⟩ :=
    hcontinuum ε (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) D
  obtain ⟨hlen, hlenPool, hrelative, _⟩ :=
    hpool D ε (hε.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεg' : (ε : ℝ) ≤ εg := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall : (ε : ℝ) ≤ min εcmp εgap :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, hlenPool, ?_⟩
  · intro k
    constructor
    · intro hk
      by_contra hcount
      have hslot :
          (⟨(minima U).card - D.card + 1, Nat.succ_pos _⟩ : ℕ+) ≤ k :=
        Nat.succ_le_of_lt (lt_of_not_ge hcount)
      exact (not_lt_of_ge (hmissing.trans (hierarchy_minmax_mono A D ε hslot))) hk
    · intro hk
      have hscale : K * Real.exp (-α / ε) ≤ gap / 2 :=
        exponential_error_le_of_noise_le hK (half_pos hgap)
          (hεsmall.trans (min_le_right _ _))
      obtain ⟨W, hdim, hW, _, hsup⟩ := htrial ε hεg' D k hk _ (by positivity) le_rfl
      obtain ⟨_, _, hnonneg, hinf⟩ := hierarchy_minmax_real_infimum A D ε k
      rw [hinf]
      exact ((csInf_le ⟨0, hnonneg⟩ ⟨W, hdim, hW, rfl⟩).trans
        (hsup.trans hscale)).trans_lt (half_lt_self hgap)
  · intro k L value
    let i := Fin.cast hlen.symm k
    let G := (leafSpectrum A ps ρ ends (κ ε) D ε).get i
    let e := Real.exp (-c / (ε : ℝ))
    have he : 0 < e := Real.exp_pos _
    have hsmall : C * e ≤ 1 / 2 :=
      exponential_error_le_of_noise_le hC (by norm_num) (hεsmall.trans (min_le_left _ _))
    have hrate {r : ℝ} (hr : c ≤ r) : Real.exp (-r / (ε : ℝ)) ≤ e :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)
    have htree : |G - L| ≤ Cp * Real.exp (-cp / ε) * L := hrelative k
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans htree)
      (mul_pos hCp (Real.exp_pos _))
    have htree' : |G - L| ≤ Cp * e * L := htree.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrate (min_le_right _ _))
        hCp.le) hL)
    have hGupper : G ≤ 2 * L := by
      have hCpC : Cp ≤ C := le_add_of_nonneg_left (mul_nonneg (by norm_num) hCc.le)
      have hsmall' : Cp * e ≤ 1 := (mul_le_mul_of_nonneg_right hCpC he.le).trans
        (hsmall.trans (by norm_num))
      linarith only [(abs_le.mp htree').2, mul_le_mul_of_nonneg_right hsmall' hL]
    obtain ⟨hlower, hupper⟩ := hcompare i
    change (1 - Cc * Real.exp (-cc / ε)) * G ≤ value at hlower
    change value ≤ (1 + Cc * Real.exp (-cc / ε)) * G at hupper
    have hcont : |value - G| ≤ Cc * Real.exp (-cc / ε) * G :=
      abs_le.mpr ⟨by linarith only [hlower], by linarith only [hupper]⟩
    have herr : |value - L| ≤ C * e * L := calc
      _ ≤ |value - G| + |G - L| := abs_sub_le _ _ _
      _ ≤ Cc * Real.exp (-cc / ε) * G + Cp * e * L := add_le_add hcont htree'
      _ ≤ Cc * Real.exp (-cc / ε) * (2 * L) + Cp * e * L :=
        add_le_add (mul_le_mul_of_nonneg_left hGupper
          (mul_nonneg hCc.le (Real.exp_pos _).le)) le_rfl
      _ ≤ Cc * e * (2 * L) + Cp * e * L :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrate (min_le_left _ _)) hCc.le)
          (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) hL)) le_rfl
      _ = C * e * L := by dsimp only [C]; ring
    refine ⟨herr, fun hpos => ?_⟩
    have hhalf := mul_le_mul_of_nonneg_right hsmall hL
    linarith only [(abs_le.mp herr).1, hhalf, hpos]

open Classical in
/-- Distinct depths give strictly reversed order after rescaling the positive pooled roots. -/
theorem pooled_depth_separation {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    let tagged := fun ε D => taggedPositiveRoots A D ε (κ ε) ps (hR ε D)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ D : Pins U, ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
      ∀ x ∈ tagged ε D, ∀ y ∈ tagged ε D, y.1 < x.1 →
        Real.exp (-x.1 / ε) * x.2 < Real.exp (-y.1 / ε) * y.2 := by
  intro tagged
  obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
  let ends := fun P : Merger U => MergerEndpoints.canonical P
  obtain ⟨_, _, δ, l, u, _, _, hδ, hδ₁, hl, hu, hpool⟩ :=
    leaf_spectrum_relative_to_pool A B κ hκ hR ps complete ρ ends
  -- Every pin set uses a subset of the depths from all merger children.
  let depths : Finset ℝ := ps.biUnion fun P =>
    (Finset.univ : Finset (Child P)).image fun v => P.val.1 - childBottom P v
  have hdepth {D : Pins U} {ε : Spectral.Noise} {x : ℝ × ℝ} (hx : x ∈ tagged ε D) :
      x.1 ∈ depths := by
    change x ∈ taggedPositiveRoots A D ε (κ ε) ps (hR ε D) at hx
    erw [taggedPositiveRoots_eq_bind] at hx
    obtain ⟨P, hP, hb⟩ := Multiset.mem_bind.mp hx
    obtain ⟨b, _, hν⟩ := Multiset.mem_bind.mp hb
    obtain ⟨ν, _, rfl⟩ := Multiset.mem_map.mp hν
    have hbottom : b.val ∈ availableBottoms D P := b.property
    simp only [availableBottoms, Finset.mem_image] at hbottom
    obtain ⟨v, _, hv⟩ := hbottom
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr
      ⟨v, Finset.mem_univ _, congrArg (P.val.1 - ·) hv⟩⟩
  let gaps := ((depths ×ˢ depths).filter fun p => p.2 < p.1).image fun p => p.1 - p.2
  have hgapMem {a b : ℝ} (ha : a ∈ depths) (hb : b ∈ depths) (hab : b < a) :
      a - b ∈ gaps :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      hab⟩, rfl⟩
  have hgap : ∃ g : ℝ, 0 < g ∧ ∀ r ∈ gaps, g ≤ r := by
    by_cases h : gaps.Nonempty
    · refine ⟨gaps.min' h, ?_, gaps.min'_le⟩
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (gaps.min'_mem h)
      rw [← heq]
      exact sub_pos.mpr (Finset.mem_filter.mp hp).2
    · exact ⟨1, zero_lt_one, fun r hr => (h ⟨r, hr⟩).elim⟩
  obtain ⟨g, hg, hgap⟩ := hgap
  let εg := g / (u / (l / 2))
  refine ⟨min δ εg, lt_min hδ (div_pos hg (div_pos hu (half_pos hl))),
    (min_le_left _ _).trans hδ₁, ?_⟩
  intro D ε hε x hx y hy hyx
  obtain ⟨_, _, _, hroots⟩ := hpool D ε (hε.trans (min_le_left _ _))
  have hdiff : g ≤ x.1 - y.1 := hgap _ (hgapMem (hdepth hx) (hdepth hy) hyx)
  have hdecay : Real.exp (-(x.1 - y.1) / ε) ≤ Real.exp (-g / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hdiff) ε.property.1.le)
  have hscaled : Real.exp (-(x.1 - y.1) / ε) * x.2 ≤ l / 2 := calc
    _ ≤ Real.exp (-(x.1 - y.1) / ε) * u :=
      mul_le_mul_of_nonneg_left (hroots x hx).2 (Real.exp_pos _).le
    _ ≤ Real.exp (-g / ε) * u := mul_le_mul_of_nonneg_right hdecay hu.le
    _ ≤ l / 2 := by
      rw [mul_comm]
      exact exponential_error_le_of_noise_le hu (half_pos hl) (hε.trans (min_le_right _ _))
  calc
    _ = Real.exp (-y.1 / ε) * (Real.exp (-(x.1 - y.1) / ε) * x.2) := by
      rw [← mul_assoc, ← Real.exp_add,
        show -y.1 / (ε : ℝ) + -(x.1 - y.1) / ε = -x.1 / ε by ring]
    _ < _ := mul_lt_mul_of_pos_left
      (hscaled.trans_lt ((half_lt_self hl).trans_le (hroots y hy).1)) (Real.exp_pos _)

end EyringKramer.Multiwell.Hierarchy
