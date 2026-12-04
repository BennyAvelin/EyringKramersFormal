/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
import EyringKramer.Examples.Sharpness.SmoothPatching
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LocalPotentials

/-! # Positive interpolation, its normalized primitive, and the coupling cutoff

The positive even multiplier gives a smooth double well by integration, normalized
to vanish at both minima. A nonnegative cutoff equal to `s²` near the saddle gives the
longitudinal factor in the transverse coupling.
-/

public noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology

namespace EyringKramer.Sharpness

-- Patch the three disjoint radial regions in one-dimensional Euclidean space,
-- then pull the even witness back to the real line.
private theorem multiplier_exists (a α κ : ℝ) (ha : 0 < a) (hα : 0 < α)
    (hκ : 0 < κ) : ∃ θ : ℝ → ℝ, IsMultiplier a α κ θ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let c : E → ℝ := fun x => x 0
  let K : Fin 3 → Set E := ![ {x | |c x| ≤ 1 / 4},
    {x | 3 / 4 ≤ |c x| ∧ |c x| ≤ 5 / 4}, {x | 2 ≤ |c x|} ]
  let U : Fin 3 → Set E := ![ {x | |c x| < 1 / 2},
    {x | 1 / 2 < |c x| ∧ |c x| < 3 / 2}, {x | 3 / 2 < |c x|} ]
  let f : Fin 3 → E → ℝ := ![ (fun x => 1 / (1 - c x ^ 2)),
    (fun x => α / (a * |c x| * (|c x| + 1))),
    (fun x => κ / (a * (c x ^ 2 - 1))) ]
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := contDiff_piLp_apply 2
  have hca : Continuous (fun x => |c x|) := hc.continuous.abs
  have hK : ∀ i, IsClosed (K i) := by
    intro i
    fin_cases i
    · exact isClosed_le hca continuous_const
    · exact (isClosed_le continuous_const hca).inter (isClosed_le hca continuous_const)
    · exact isClosed_le continuous_const hca
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact isOpen_lt hca continuous_const
    · exact (isOpen_lt continuous_const hca).inter (isOpen_lt hca continuous_const)
    · exact isOpen_lt continuous_const hca
  have hKU : ∀ i, K i ⊆ U i := by
    intro i x hx
    fin_cases i
    · change |c x| ≤ 1 / 4 at hx
      change |c x| < 1 / 2
      linarith
    · change 3 / 4 ≤ |c x| ∧ |c x| ≤ 5 / 4 at hx
      change 1 / 2 < |c x| ∧ |c x| < 3 / 2
      constructor <;> linarith [hx.1, hx.2]
    · change 2 ≤ |c x| at hx
      change 3 / 2 < |c x|
      linarith
  have hdis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      apply Set.disjoint_left.mpr
      intro x hx hy
      dsimp [U] at hx hy
      linarith
  have hden0 {x : E} (hx : x ∈ U 0) : 0 < 1 - c x ^ 2 := by
    change |c x| < 1 / 2 at hx
    have := (abs_lt.mp hx)
    nlinarith
  have hden1 {x : E} (hx : x ∈ U 1) : 0 < a * |c x| * (|c x| + 1) := by
    change 1 / 2 < |c x| ∧ |c x| < 3 / 2 at hx
    exact mul_pos (mul_pos ha (by linarith [hx.1])) (by linarith [hx.1])
  have hden2 {x : E} (hx : x ∈ U 2) : 0 < a * (c x ^ 2 - 1) := by
    change 3 / 2 < |c x| at hx
    apply mul_pos ha
    nlinarith [sq_abs (c x)]
  have hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) (U i) := by
    intro i
    fin_cases i
    · exact contDiffOn_const.div (contDiffOn_const.sub (hc.pow 2).contDiffOn)
        (fun x hx => (hden0 hx).ne')
    · apply contDiffOn_const.div _ (fun x hx => (hden1 hx).ne')
      have hab : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => |c x|) (U 1) :=
        hc.contDiffOn.abs (by
          intro x hx hz
          change 1 / 2 < |c x| ∧ |c x| < 3 / 2 at hx
          rw [hz, abs_zero] at hx
          linarith [hx.1])
      exact (contDiffOn_const.mul hab).mul (hab.add contDiffOn_const)
    · exact contDiffOn_const.div
        (contDiffOn_const.mul ((hc.pow 2).contDiffOn.sub contDiffOn_const))
        (fun x hx => (hden2 hx).ne')
  have hpos : ∀ i, ∀ x ∈ U i, 0 < f i x := by
    intro i x hx
    fin_cases i
    · exact div_pos zero_lt_one (hden0 hx)
    · exact div_pos hα (hden1 hx)
    · exact div_pos hκ (hden2 hx)
  obtain ⟨θ, hθ, hp, heq, hev⟩ :=
    (smooth_positive_patching_and_cutoff (d := 1)).1 (Fin 3) K U f hK hU hKU hdis hf hpos
  have hcneg (x : E) : c (-x) = -c x := rfl
  have hab (x : E) : |c (-x)| = |c x| := by rw [hcneg, abs_neg]
  have hsymK : ∀ i, ∀ x, x ∈ K i ↔ -x ∈ K i := by
    intro i x
    fin_cases i
    · change (|c x| ≤ 1 / 4) ↔ (|c (-x)| ≤ 1 / 4)
      rw [hab]
    · change (3 / 4 ≤ |c x| ∧ |c x| ≤ 5 / 4) ↔
        (3 / 4 ≤ |c (-x)| ∧ |c (-x)| ≤ 5 / 4)
      rw [hab]
    · change (2 ≤ |c x|) ↔ (2 ≤ |c (-x)|)
      rw [hab]
  have hsymU : ∀ i, ∀ x, x ∈ U i ↔ -x ∈ U i := by
    intro i x
    fin_cases i
    · change (|c x| < 1 / 2) ↔ (|c (-x)| < 1 / 2)
      rw [hab]
    · change (1 / 2 < |c x| ∧ |c x| < 3 / 2) ↔
        (1 / 2 < |c (-x)| ∧ |c (-x)| < 3 / 2)
      rw [hab]
    · change (3 / 2 < |c x|) ↔ (3 / 2 < |c (-x)|)
      rw [hab]
  have hsymf : ∀ i, ∀ x ∈ U i, f i (-x) = f i x := by
    intro i x _
    fin_cases i
    · change 1 / (1 - c (-x) ^ 2) = 1 / (1 - c x ^ 2)
      rw [hcneg, neg_sq]
    · change α / (a * |c (-x)| * (|c (-x)| + 1)) =
        α / (a * |c x| * (|c x| + 1))
      rw [hab]
    · change κ / (a * (c (-x) ^ 2 - 1)) = κ / (a * (c x ^ 2 - 1))
      rw [hcneg, neg_sq]
  have heven := hev hsymK hsymU hsymf
  let j : ℝ → E := fun s => WithLp.toLp 2 (fun _ : Fin 1 => s)
  have hj : ContDiff ℝ (⊤ : ℕ∞) j := (contDiff_piLp 2).mpr (fun _ => contDiff_id)
  refine ⟨fun s => θ (j s), ⟨hθ.comp hj, fun s => hp (j s), ?_, ?_, ?_, ?_⟩⟩
  · intro s
    exact heven (j s)
  · have h := (heq 0 (j 0) (by change |(0 : ℝ)| ≤ 1 / 4; norm_num)).comp_tendsto
        (hj.continuous.tendsto 0)
    exact h
  · have h := (heq 1 (j 1) (by change 3 / 4 ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 5 / 4
                               norm_num)).comp_tendsto (hj.continuous.tendsto 1)
    filter_upwards [h, eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs hs0
    change θ (j s) = α / (a * |s| * (|s| + 1)) at hs
    simpa only [abs_of_pos hs0] using hs
  · intro s hs
    exact (heq 2 (j s) hs).self_of_nhds

-- Local equality of derivatives fixes a primitive once its value is normalized.
private theorem primitive_local_eq {W D g g' : ℝ → ℝ} {x : ℝ}
    (hW : ∀ s, HasDerivAt W (D s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hD : D =ᶠ[𝓝 x] g') (hx : W x = g x) : W =ᶠ[𝓝 x] g := by
  have h := TauCeti.eventually_sub_eq_sub_of_hasFDerivAt
    (φ := fun s => ContinuousLinearMap.toSpanSingleton ℝ (D s))
    (Filter.Eventually.of_forall (fun s => (hW s).hasFDerivAt)) (by
      filter_upwards [hD] with s hs
      rw [hs]
      exact (hg s).hasFDerivAt)
  filter_upwards [h] with s hs
  rw [hx] at hs
  exact sub_left_inj.mp hs

private theorem profile_of_multiplier (a α κ : ℝ) (ha : 0 < a)
    (θ : ℝ → ℝ) (hθ : IsMultiplier a α κ θ) :
    (∀ s, deriv (integratedProfile a θ) s = a * s * (s ^ 2 - 1) * θ s) ∧
      IsProfile (integratedProfile a θ) a α κ := by
  let D : ℝ → ℝ := fun s => a * s * (s ^ 2 - 1) * θ s
  let W := integratedProfile a θ
  have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
    ((contDiff_const.mul contDiff_id).mul ((contDiff_id.pow 2).sub contDiff_const)).mul
      hθ.smooth
  have hW (s : ℝ) : HasDerivAt W (D s) s :=
    intervalIntegral.integral_hasDerivAt_right (hD.continuous.intervalIntegrable 1 s)
      (hD.continuous.stronglyMeasurableAtFilter volume (𝓝 s)) hD.continuous.continuousAt
  have hder : deriv W = D := funext (fun s => (hW s).deriv)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) W := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun s => (hW s).differentiableAt, hder.symm ▸ hD⟩
  have hodd (s : ℝ) : D (-s) = -D s := by
    dsimp [D]
    rw [hθ.even s]
    ring
  have hneg (s : ℝ) : HasDerivAt (fun t => W (-t)) (D s) s := by
    exact ((hW (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by
      rw [hodd]
      ring)
  have heven : Function.Even W := by
    have heq : EqOn (fun s => W (-s)) W univ :=
      isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
        (fun s _ => (hneg s).differentiableAt.differentiableWithinAt)
        (fun s _ => (hW s).differentiableAt.differentiableWithinAt)
        (fun s _ => (hneg s).deriv.trans (hW s).deriv.symm)
        (mem_univ 0) (by rw [neg_zero])
    exact fun s => heq (mem_univ s)
  have hzero : W 1 = 0 := intervalIntegral.integral_same
  have hheight : 0 < W 0 := by
    have hanti : StrictAntiOn W (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1) hsmooth.continuous.continuousOn (by
        intro s hs
        rw [interior_Icc] at hs
        rw [hder]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos ha hs.1) (by nlinarith [hs.1, hs.2])) (hθ.positive s))
    have h := hanti (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
    rwa [hzero] at h
  have hnear0 : ∀ᶠ s in 𝓝 0, W s = W 0 - a * s ^ 2 / 2 := by
    apply primitive_local_eq hW
      (g' := fun s => -a * s)
      (fun s => by
        exact ((hasDerivAt_const s (W 0)).sub
          (((hasDerivAt_id s).pow 2).const_mul a |>.div_const 2)).congr_deriv
            (by dsimp; ring))
      _ (by ring)
    filter_upwards [hθ.near_zero,
      (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds
        (show (0 : ℝ) ^ 2 < 1 by norm_num)] with s hs hsq
    dsimp [D]
    rw [hs]
    have hne : 1 - s ^ 2 ≠ 0 := by change s ^ 2 < 1 at hsq; linarith
    field_simp [hne]
    ring
  have hnear1 : ∀ᶠ s in 𝓝 1, W s = α * (s - 1) ^ 2 / 2 := by
    apply primitive_local_eq hW
      (g' := fun s => α * (s - 1))
      (fun s => by
        exact (((((hasDerivAt_id s).sub_const 1).pow 2).const_mul α).div_const 2).congr_deriv
          (by dsimp; ring))
      _ (by simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
                using hzero)
    filter_upwards [hθ.near_one, eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)]
      with s hs hs0
    dsimp [D]
    rw [hs]
    have hsp : s + 1 ≠ 0 := by linarith
    field_simp [ha.ne', hs0.ne', hsp]
    ring
  have hnearNeg : ∀ᶠ s in 𝓝 (-1), W s = α * (s + 1) ^ 2 / 2 := by
    have hn : Tendsto (fun s : ℝ => -s) (𝓝 (-1)) (𝓝 1) := by
      simpa only [neg_neg] using continuous_neg.tendsto (-1 : ℝ)
    filter_upwards [hn.eventually hnear1] with s hs
    rw [heven] at hs
    convert hs using 1
    ring
  have hcritical (s : ℝ) : deriv W s = 0 ↔ s = -1 ∨ s = 0 ∨ s = 1 := by
    rw [hder]
    change a * s * (s ^ 2 - 1) * θ s = 0 ↔ _
    simp only [mul_eq_zero, ha.ne', (hθ.positive s).ne', false_or, or_false]
    constructor
    · rintro (rfl | hs)
      · exact Or.inr (Or.inl rfl)
      · have : (s - 1) * (s + 1) = 0 := by nlinarith [hs]
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl) <;> norm_num
  have htailDer (s : ℝ) (hs : 2 ≤ |s|) : D s = κ * s := by
    dsimp [D]
    rw [hθ.tail s hs]
    have hs2 : s ^ 2 - 1 ≠ 0 := by nlinarith [sq_abs s]
    field_simp [ha.ne', hs2]
  have hquad (s : ℝ) : HasDerivAt (fun t : ℝ => κ * t ^ 2 / 2) (κ * s) s := by
    exact (((hasDerivAt_id s).pow 2).const_mul κ |>.div_const 2).congr_deriv
      (by dsimp; ring)
  have htailPos (s : ℝ) (hs : 2 ≤ s) : W s = κ * s ^ 2 / 2 + (W 2 - κ * 2 ^ 2 / 2) := by
    have hWI : (∫ t in (2 : ℝ)..s, D t) = W s - W 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hW t)
        (hD.continuous.intervalIntegrable 2 s)
    have hDI : (∫ t in (2 : ℝ)..s, D t) = ∫ t in (2 : ℝ)..s, κ * t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs] at ht
      exact htailDer t (ht.1.trans (le_abs_self t))
    have hQI : (∫ t in (2 : ℝ)..s, κ * t) = κ * s ^ 2 / 2 - κ * 2 ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hquad t)
        ((continuous_const.mul continuous_id).intervalIntegrable 2 s)
    linarith only [hWI, hDI, hQI]
  refine ⟨fun s => (hW s).deriv, ⟨hsmooth, heven, hzero, ?_, hheight,
    hnear0, hnear1, hnearNeg, hcritical, ?_⟩⟩
  · exact (heven 1).trans hzero
  · refine ⟨W 2 - κ * 2 ^ 2 / 2, fun s hs => ?_⟩
    change W s = _
    rcases le_abs.mp hs with hs | hs
    · exact htailPos s hs
    · rw [← heven s, htailPos (-s) hs]
      ring

/-- For positive saddle, well, and tail curvature magnitudes, there is a positive even
multiplier `θ` whose normalized primitive `integratedProfile a θ` is a double-well
profile with those curvatures and derivative `a * s * (s² - 1) * θ s`. -/
theorem exists_positive_multiplier (a α κ : ℝ) (ha : 0 < a) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ θ : ℝ → ℝ, IsMultiplier a α κ θ ∧
      (∀ s, deriv (integratedProfile a θ) s = a * s * (s ^ 2 - 1) * θ s) ∧
      IsProfile (integratedProfile a θ) a α κ := by
  obtain ⟨θ, hθ⟩ := multiplier_exists a α κ ha hα hκ
  exact ⟨θ, hθ, profile_of_multiplier a α κ ha θ hθ⟩

/-- A smooth even double well with the prescribed local quadratics and quadratic tails. -/
theorem exists_profile (a α κ : ℝ) (ha : 0 < a) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ W : ℝ → ℝ, IsProfile W a α κ := by
  obtain ⟨θ, _, _, hW⟩ := exists_positive_multiplier a α κ ha hα hκ
  exact ⟨integratedProfile a θ, hW⟩

/-- A nonnegative smooth coupling supported in `(-1/2, 1/2)` and equal to `s²` near zero. -/
theorem exists_coupling : Nonempty Coupling := by
  let E := EuclideanSpace ℝ (Fin 1)
  let U : Set E := (fun x : E => x 0) ⁻¹' Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x 0) := contDiff_piLp_apply 2
  have hU : IsOpen U := isOpen_Ioo.preimage hc.continuous
  have h0 : (0 : E) ∈ U := by
    change (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
    norm_num [mem_Ioo]
  obtain ⟨χ, hχ, _, hsupp, hrange, hone, _⟩ :=
    (smooth_positive_patching_and_cutoff (d := 1)).2 {0} U isCompact_singleton hU
      (singleton_subset_iff.mpr h0)
  let j : ℝ → E := fun s => WithLp.toLp 2 (fun _ : Fin 1 => s)
  have hj : ContDiff ℝ (⊤ : ℕ∞) j := (contDiff_piLp 2).mpr (fun _ => contDiff_id)
  refine ⟨⟨fun s => χ (j s) * s ^ 2, (hχ.comp hj).mul (contDiff_id.pow 2),
    fun s => mul_nonneg (hrange (j s)).1 (sq_nonneg s), ?_, ?_⟩⟩
  · exact tsupport_mul_subset_left.trans
      ((tsupport_comp_subset_preimage χ hj.continuous).trans (preimage_mono hsupp))
  · have h := (hone 0 (mem_singleton 0)).comp_tendsto (hj.continuous.tendsto 0)
    filter_upwards [h] with s hs
    change χ (j s) = 1 at hs
    rw [hs, one_mul]

end EyringKramer.Sharpness
