/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
import EyringKramer.Setting.SaddleSpectrum

/-!
# Calculus of the axis of an access tube

Proves regularity and affine reparametrization of the tube axis, splits its
weighted length at the neck faces, and bounds the access cost using the potential gap.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace EyringKramer

/-- The tube ends and the two neck faces lie in the same parameter interval. -/
private theorem tube_axis_parameter_endpoints {d : ℕ} {V : EKPotential d}
    {Tm : Terminals V} {r ς : ℝ} (T : AccessTube V Tm r ς) :
    T.tMinus < T.tPlus ∧ -neckL V r ≤ neckL V r ∧
      T.tMinus ∈ Icc T.tMinus T.tPlus ∧ T.tPlus ∈ Icc T.tMinus T.tPlus ∧
      -neckL V r ∈ Icc T.tMinus T.tPlus ∧ neckL V r ∈ Icc T.tMinus T.tPlus := by
  have hL : 0 ≤ neckL V r := Real.sqrt_nonneg _
  have hmid : -neckL V r ≤ neckL V r := by linarith only [hL]
  have hab : T.tMinus < T.tPlus := T.tMinus_lt.trans (hmid.trans_lt T.lt_tPlus)
  exact ⟨hab, hmid, left_mem_Icc.mpr hab.le, right_mem_Icc.mpr hab.le,
    ⟨T.tMinus_lt.le, hmid.trans T.lt_tPlus.le⟩,
    ⟨T.tMinus_lt.le.trans hmid, T.lt_tPlus.le⟩⟩

/-- The transverse zero belongs to the closed transverse neck disk. -/
private theorem zero_mem_closure_neckY {d : ℕ} {V : EKPotential d} {r : ℝ}
    (hr : IsNeckScale V r) : (0 : (ℝ ∙ saddleAxis V)ᗮ) ∈ closure (neckY V r) := by
  apply subset_closure
  simpa [neckY, saddleTransQuad] using hr.pos

/-- The affine parametrization of an ordered interval stays in that interval. -/
private theorem mapsTo_affine_Icc {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ => a + (b - a) * t) (Icc 0 1) (Icc a b) := by
  intro t ht
  have hm := (convex_Icc (𝕜 := ℝ) a b).mapsTo_lineMap
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa only [AffineMap.lineMap_apply_ring', mul_comm, add_comm] using hm ht

/-- The axis is smooth on its parameter interval and joins the two terminals. -/
theorem tube_axis_regular {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (hr : IsNeckScale V r) (T : AccessTube V Tm r ς) :
    (∀ t ∈ Icc T.tMinus T.tPlus,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => T.Ψ (u, 0)) t) ∧
    ContinuousOn (deriv (fun u : ℝ => T.Ψ (u, 0))) (Icc T.tMinus T.tPlus) ∧
    IsPiecewiseC1 (tubeAxis T) ∧ tubeAxis T 0 ∈ Tm.A ∧ tubeAxis T 1 ∈ Tm.B := by
  have hy := zero_mem_closure_neckY hr
  have hab := (tube_axis_parameter_endpoints T).1
  obtain ⟨W, hW, hbox, hΨ, _, _⟩ := T.exists_open_diffeo
  let S := (fun u : ℝ => (u, (0 : (ℝ ∙ saddleAxis V)ᗮ))) ⁻¹' W
  have hS : IsOpen S := hW.preimage (continuous_id.prodMk continuous_const)
  have hline : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : ℝ => (u, (0 : (ℝ ∙ saddleAxis V)ᗮ))) :=
    contDiff_id.prodMk contDiff_const
  have hraw : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => T.Ψ (u, 0)) S :=
    hΨ.comp hline.contDiffOn (fun _ hu => hu)
  have hsub : Icc T.tMinus T.tPlus ⊆ S := fun _ ht => hbox ⟨ht, hy⟩
  have hrawAt (t : ℝ) (ht : t ∈ Icc T.tMinus T.tPlus) :=
    hraw.contDiffAt (hS.mem_nhds (hsub ht))
  refine ⟨hrawAt, (hraw.continuousOn_deriv_of_isOpen hS (by simp)).mono hsub, ?_, ?_, ?_⟩
  · have hmap : MapsTo (fun u : ℝ => T.tMinus + (T.tPlus - T.tMinus) * u)
        (Icc 0 1) S := fun u hu => hsub (mapsTo_affine_Icc hab.le hu)
    have hγ : ContDiffOn ℝ 1 (tubeAxis T) (Icc 0 1) :=
      (hraw.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop) hmap
    exact IsPiecewiseC1.of_contDiffOn hγ
  · simpa only [tubeAxis, mul_zero, add_zero] using
      interior_subset (T.left_end_mem 0 hy)
  · simpa only [tubeAxis, mul_one, add_sub_cancel] using
      interior_subset (T.right_end_mem 0 hy)

/-- Continuity of the weighted speed on the full tube interval. -/
private theorem tube_axis_speed_continuous {d : ℕ} {V : EKPotential d}
    {Tm : Terminals V} {r ς : ℝ} (hr : IsNeckScale V r) (T : AccessTube V Tm r ς)
    (ε : Ioc (0 : ℝ) 1) :
    ContinuousOn (fun t => Real.exp (V.U (T.Ψ (t, 0)) / ε) *
      ‖deriv (fun u : ℝ => T.Ψ (u, 0)) t‖) (Icc T.tMinus T.tPlus) := by
  obtain ⟨hraw, hd, _, _, _⟩ := tube_axis_regular hr T
  exact (((V.isEKPotential.smooth.continuous.comp_continuousOn
    (fun t ht => (hraw t ht).continuousAt.continuousWithinAt)).div_const ε).rexp).mul hd.norm

/-- The weighted speed is integrable on every subinterval of the tube interval. -/
private theorem tube_axis_speed_intervalIntegrable {d : ℕ} {V : EKPotential d}
    {Tm : Terminals V} {r ς a b : ℝ} (hr : IsNeckScale V r)
    (T : AccessTube V Tm r ς) (ε : Ioc (0 : ℝ) 1)
    (ha : a ∈ Icc T.tMinus T.tPlus) (hb : b ∈ Icc T.tMinus T.tPlus) :
    IntervalIntegrable (fun t => Real.exp (V.U (T.Ψ (t, 0)) / ε) *
      ‖deriv (fun u : ℝ => T.Ψ (u, 0)) t‖) volume a b :=
  ((tube_axis_speed_continuous hr T ε).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- For an integrable speed density, the nonnegative length is its real integral. -/
theorem pathWeightedLength_eq_ofReal_intervalIntegral {d : ℕ} (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) (γ : ℝ → EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (hab : a ≤ b)
    (hi : IntervalIntegrable (fun t => Real.exp (V.U (γ t) / ε) * ‖deriv γ t‖)
      volume a b) :
    pathWeightedLength V ε γ a b =
      ENNReal.ofReal (∫ t in a..b, Real.exp (V.U (γ t) / ε) * ‖deriv γ t‖) := by
  rw [pathWeightedLength, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi)
    (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  apply lintegral_congr
  intro t
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]

/-- Positive affine reparametrization preserves the weighted axis length. -/
theorem tube_axis_length_reparam {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (hr : IsNeckScale V r) (T : AccessTube V Tm r ς)
    (ε : Ioc (0 : ℝ) 1) :
    pathWeightedLength V ε (tubeAxis T) 0 1 =
      pathWeightedLength V ε (fun t => T.Ψ (t, 0)) T.tMinus T.tPlus := by
  obtain ⟨hraw, _, _, _, _⟩ := tube_axis_regular hr T
  let γ := fun t : ℝ => T.Ψ (t, 0)
  let a := T.tMinus
  let b := T.tPlus
  let q := fun t : ℝ => a + (b - a) * t
  let w := fun t : ℝ => Real.exp (V.U (γ t) / ε) * ‖deriv γ t‖
  have hab : a < b := (tube_axis_parameter_endpoints T).1
  have hmap : MapsTo q (Icc 0 1) (Icc a b) := mapsTo_affine_Icc hab.le
  have hw : ContinuousOn w (Icc a b) := tube_axis_speed_continuous hr T ε
  have hwi : IntervalIntegrable w volume a b :=
    tube_axis_speed_intervalIntegrable hr T ε (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le)
  have hder (t : ℝ) (ht : t ∈ Icc 0 1) :
      deriv (tubeAxis T) t = (b - a) • deriv γ (q t) := by
    have hq : HasDerivAt q (b - a) t := by
      simpa only [q, mul_one, id_eq] using
        ((hasDerivAt_id t).const_mul (b - a)).const_add a
    exact (((hraw _ (hmap ht)).differentiableAt (by simp)).hasDerivAt.scomp t hq).deriv
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) :
      Real.exp (V.U (tubeAxis T t) / ε) * ‖deriv (tubeAxis T) t‖ =
        (b - a) * w (q t) := by
    rw [hder t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
    change Real.exp (V.U (γ (q t)) / ε) * ((b - a) * ‖deriv γ (q t)‖) = _
    dsimp only [w]
    ring
  have hnormi : IntervalIntegrable
      (fun t => Real.exp (V.U (tubeAxis T t) / ε) * ‖deriv (tubeAxis T) t‖)
      volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    apply ContinuousOn.integrableOn_Icc
    exact (((hw.comp (by fun_prop) hmap).const_mul (b - a))).congr
      (fun t ht => heq t ht)
  rw [pathWeightedLength_eq_ofReal_intervalIntegral V ε _ zero_le_one hnormi,
    pathWeightedLength_eq_ofReal_intervalIntegral V ε _ hab.le hwi]
  congr 1
  calc
    _ = ∫ t in (0 : ℝ)..1, (b - a) * w (q t) :=
      intervalIntegral.integral_congr (fun t ht => heq t (by simpa using ht))
    _ = (b - a) * ∫ t in (0 : ℝ)..1, w (a + (b - a) * t) :=
      intervalIntegral.integral_const_mul _ _
    _ = ∫ t in a..b, w t := by
      simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using
        intervalIntegral.smul_integral_comp_add_mul w (b - a) a (a := 0) (b := 1)

/-- The axis length is the neck integral plus the lengths of its two access portions. -/
theorem tube_axis_length_split {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (hr : IsNeckScale V r) (hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) (ε : Ioc (0 : ℝ) 1) :
    pathWeightedLength V ε (tubeAxis T) 0 1 = tubeAxisAccessLength T ε +
      ENNReal.ofReal (∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) := by
  obtain ⟨_, _, _, _, _, he, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  let γ := fun t : ℝ => T.Ψ (t, 0)
  let w := fun t : ℝ => Real.exp (V.U (γ t) / ε) * ‖deriv γ t‖
  let L := neckL V r
  obtain ⟨hab, hmid, ha, hb, hl, hu⟩ := tube_axis_parameter_endpoints T
  have hi {a b : ℝ} (ha : a ∈ Icc T.tMinus T.tPlus)
      (hb : b ∈ Icc T.tMinus T.tPlus) : IntervalIntegrable w volume a b :=
    tube_axis_speed_intervalIntegrable hr T ε ha hb
  have hy := zero_mem_closure_neckY hr
  have haxis (s : ℝ) (hs : s ∈ Ioo (-L) L) :
      γ s = V.z + s • (ς • saddleAxis V) := by
    have h := T.eq_saddleChart (s, 0)
      ⟨subset_closure ((neckI_eq_Ioo V hlam r).symm ▸ hs), hy⟩
    simpa only [saddleChart, ZeroMemClass.coe_zero, add_zero, mul_smul] using h
  have hspeed (s : ℝ) (hs : s ∈ Ioo (-L) L) : ‖deriv γ s‖ = 1 := by
    have heq : γ =ᶠ[𝓝 s] (fun u => V.z + u • (ς • saddleAxis V)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) (fun u hu => haxis u hu)
    have hder := (((hasDerivAt_id s).smul_const (ς • saddleAxis V)).const_add V.z)
      |>.congr_of_eventuallyEq heq
    simp only [hder.deriv, norm_smul, Real.norm_eq_abs, abs_one, one_mul, he, mul_one]
    rcases hς.1 with h | h <;> rw [h] <;> norm_num
  have hneck : (∫ s in -L..L, w s) =
      ∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε) := by
    calc
      _ = ∫ s in -L..L, Real.exp (V.U (V.z + (s * ς) • saddleAxis V) / ε) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hmid
        intro s hs
        simp only [w, hspeed s hs, mul_one, haxis s hs, mul_smul]
      _ = ∫ s in -L..L, Real.exp (V.U (V.z + s • saddleAxis V) / ε) := by
        rcases hς.1 with h | h
        · simp only [h, mul_one]
        · simp only [h, mul_neg_one]
          simpa only [neg_neg] using intervalIntegral.integral_comp_neg
            (fun s => Real.exp (V.U (V.z + s • saddleAxis V) / ε)) (a := -L) (b := L)
      _ = _ := by
        rw [neckI_eq_Ioo V hlam r, intervalIntegral.integral_of_le hmid,
          integral_Ioc_eq_integral_Ioo]
  have hsplit : (∫ s in T.tMinus..T.tPlus, w s) =
      (∫ s in T.tMinus..-L, w s) + (∫ s in -L..L, w s) +
        (∫ s in L..T.tPlus, w s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi ha hl) (hi hl hu),
      intervalIntegral.integral_add_adjacent_intervals (hi ha hu) (hi hu hb)]
  have hn {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ s in a..b, w s :=
    intervalIntegral.integral_nonneg hab (fun _ _ => by dsimp only [w]; positivity)
  rw [tube_axis_length_reparam hr T ε,
    pathWeightedLength_eq_ofReal_intervalIntegral V ε _ hab.le (hi ha hb),
    tubeAxisAccessLength,
    pathWeightedLength_eq_ofReal_intervalIntegral V ε _ T.tMinus_lt.le (hi ha hl),
    pathWeightedLength_eq_ofReal_intervalIntegral V ε _ T.lt_tPlus.le (hi hu hb), hsplit]
  rw [ENNReal.ofReal_add (add_nonneg (hn T.tMinus_lt.le) (hn hmid))
      (hn T.lt_tPlus.le),
    ENNReal.ofReal_add (hn T.tMinus_lt.le) (hn hmid), hneck]
  ac_rfl

/-- The access cost is bounded by its fixed ordinary speed bound times the gap weight. -/
theorem tube_axis_access_gap_bound {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (hr : IsNeckScale V r) (T : AccessTube V Tm r ς) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : Ioc (0 : ℝ) 1,
      tubeAxisAccessLength T ε ≤ ENNReal.ofReal (A * Real.exp ((V.U V.z - T.δa) / ε)) := by
  obtain ⟨_, hd, _, _, _⟩ := tube_axis_regular hr T
  let γ := fun t : ℝ => T.Ψ (t, 0)
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  let D := max D₀ 0
  let L := neckL V r
  let A := D * ((-L - T.tMinus) + (T.tPlus - L))
  have hD : 0 ≤ D := le_max_right _ _
  obtain ⟨_, _, ha, hb, hl, hu⟩ := tube_axis_parameter_endpoints T
  have hA : 0 ≤ A := mul_nonneg hD
    (add_nonneg (sub_nonneg.mpr T.tMinus_lt.le) (sub_nonneg.mpr T.lt_tPlus.le))
  have hy := zero_mem_closure_neckY hr
  refine ⟨A, hA, fun ε => ?_⟩
  let w := fun t : ℝ => Real.exp (V.U (γ t) / ε) * ‖deriv γ t‖
  let B := Real.exp ((V.U V.z - T.δa) / ε) * D
  have hi {a b : ℝ} (ha : a ∈ Icc T.tMinus T.tPlus)
      (hb : b ∈ Icc T.tMinus T.tPlus) : IntervalIntegrable w volume a b :=
    tube_axis_speed_intervalIntegrable hr T ε ha hb
  have hpoint (t : ℝ) (ht : t ∈ Icc T.tMinus T.tPlus)
      (hout : t ∉ Ioo (-L) L) : w t ≤ B := by
    have hpot := T.access t ht hout 0 hy
    exact mul_le_mul
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hpot ε.property.1.le))
      ((hD₀ t ht).trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le
  have hleft : (∫ t in T.tMinus..-L, w t) ≤ (-L - T.tMinus) * B := by
    have h := intervalIntegral.integral_mono_on T.tMinus_lt.le (hi ha hl)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume T.tMinus (-L))
      (fun t ht => hpoint t ⟨ht.1, ht.2.trans hl.2⟩
        (fun h => (not_lt_of_ge ht.2) h.1))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hright : (∫ t in L..T.tPlus, w t) ≤ (T.tPlus - L) * B := by
    have h := intervalIntegral.integral_mono_on T.lt_tPlus.le (hi hu hb)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume L T.tPlus)
      (fun t ht => hpoint t ⟨hu.1.trans ht.1, ht.2⟩
        (fun h => (not_lt_of_ge ht.1) h.2))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hn : 0 ≤ ∫ t in T.tMinus..-L, w t :=
    intervalIntegral.integral_nonneg T.tMinus_lt.le (fun _ _ => by dsimp only [w]; positivity)
  have hn' : 0 ≤ ∫ t in L..T.tPlus, w t :=
    intervalIntegral.integral_nonneg T.lt_tPlus.le (fun _ _ => by dsimp only [w]; positivity)
  rw [tubeAxisAccessLength,
    pathWeightedLength_eq_ofReal_intervalIntegral V ε _ T.tMinus_lt.le (hi ha hl),
    pathWeightedLength_eq_ofReal_intervalIntegral V ε _ T.lt_tPlus.le (hi hu hb),
    ← ENNReal.ofReal_add hn hn']
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (-L - T.tMinus) * B + (T.tPlus - L) * B := add_le_add hleft hright
    _ = _ := by dsimp only [A, B]; ring

end EyringKramer
