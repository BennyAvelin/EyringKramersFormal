/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Poisson.CubeChains
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Poincaré estimates on cubes

The squared cube estimate gives the `L²` deviation from the Lebesgue average
after taking square roots. The constant is chosen independently of the Sobolev function.
Along a chain of overlapping cubes, the last cube's average controls the centering.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal

namespace EyringKramer.Multiwell.Analytic

/-- The `L²` Poincaré inequality on an open cube, with its Lebesgue average. -/
theorem cube_poincare_l2 {d : ℕ} (_hd : 1 ≤ d) (Q : EyringKramer.Poisson.Cube d)
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : (D : Set (EuclideanSpace ℝ (Fin d))) = Q.set) :
    ∃ C > 0, ∀ w : TauCeti.W1p volume D 2,
      Real.sqrt (∫ x in Q.set,
        (TauCeti.W1p.value w x - (⨍ y in Q.set, TauCeti.W1p.value w y)) ^ 2) ≤
      C * Real.sqrt (∫ x in Q.set, ‖TauCeti.W1p.gradient w x‖ ^ 2) := by
  obtain ⟨K, hK, hP⟩ := EyringKramer.Poisson.cube_poincare d
  have hside : 0 < 2 * Q.radius := mul_pos (by norm_num) Q.radius_pos
  refine ⟨Real.sqrt (K * (2 * Q.radius) ^ 2),
    Real.sqrt_pos.2 (mul_pos hK (sq_pos_of_pos hside)), ?_⟩
  intro w
  have h := Real.sqrt_le_sqrt (hP Q D hD w)
  rw [Real.sqrt_mul (mul_nonneg hK.le (sq_nonneg _))] at h
  simpa only [setAverage_eq, smul_eq_mul, measureReal_def] using h

private theorem cube_volume_lt_top {d : ℕ} (Q : Poisson.Cube d) : volume Q.set < ∞ := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K := univ.pi (fun i => Icc (Q.center i - Q.radius) (Q.center i + Q.radius))
  have hK : IsCompact (e ⁻¹' K) :=
    e.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)
  refine (hK.isBounded.subset ?_).measure_lt_top
  intro x hx i _
  have hi := abs_le.mp (hx i).le
  change Q.center i - Q.radius ≤ x i ∧ x i ≤ Q.center i + Q.radius
  exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

private theorem integral_sq_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤ 2 * ((∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ)) := by
  simpa only [Measure.restrict_univ, Real.norm_eq_abs, sq_abs, mul_add] using
    (TauCeti.MeasureTheory.setIntegral_norm_add_sq_le (s := univ)
      (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn
      (hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn)

/-- The squared deviation from the last cube's average on the first cube is bounded by the
gradient energy on the union of the chain. -/
theorem cube_chain_sub_average_le {d : ℕ} (hd : 1 ≤ d) (Q : Poisson.CubeChain d) :
    ∃ C > 0, ∀ (D : Opens (EuclideanSpace ℝ (Fin d))),
      (D : Set (EuclideanSpace ℝ (Fin d))) = Q.set → ∀ v : TauCeti.W1p volume D 2,
      let w : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.W1p.value v
      let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := TauCeti.W1p.gradient v
      (∫ x in (Q.cube 0).set, (w x - (⨍ y in (Q.cube (Fin.last Q.length)).set, w y)) ^ 2) ≤
        C * ∫ x in Q.set, ‖g x‖ ^ 2 := by
  classical
  let S (i : Fin (Q.length + 1)) := (Q.cube i).set
  let W (i : Fin (Q.length + 1)) : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨S i, (Q.cube i).isOpen_set⟩
  let I (i : Fin Q.length) := S i.castSucc ∩ S i.succ
  have hfinite (i) : volume (S i) < ∞ := cube_volume_lt_top (Q.cube i)
  have hI (i) : 0 < volume.real (I i) :=
    ENNReal.toReal_pos (Q.overlap i).ne'
      ((measure_mono inter_subset_left).trans_lt (hfinite i.castSucc)).ne
  choose K hK hP using fun i => cube_poincare_l2 hd (Q.cube i) (W i) rfl
  let B (i : Fin Q.length) :=
    Real.sqrt (2 * (K i.castSucc ^ 2 + K i.succ ^ 2) / volume.real (I i))
  let L : ℝ := ∑ i, B i
  refine ⟨2 * (K 0 ^ 2 + volume.real (S 0) * L ^ 2), ?_, ?_⟩
  · exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hK 0))
      (mul_nonneg measureReal_nonneg (sq_nonneg _)))
  intro D hD v w g
  let m (i) := ⨍ y in S i, w y
  let E := ∫ x in Q.set, ‖g x‖ ^ 2
  have hS (i) : S i ⊆ Q.set := subset_iUnion S i
  have hSD (i) : W i ≤ D := by
    change S i ⊆ (D : Set (EuclideanSpace ℝ (Fin d)))
    rw [hD]
    exact hS i
  have hg : IntegrableOn (fun x => ‖g x‖ ^ 2) Q.set := by
    rw [← hD]
    have hLp : MemLp g 2 (volume.restrict D) := Lp.memLp (TauCeti.W1p.gradient v)
    exact (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  have hdev (i) : MemLp (fun x => w x - m i) 2 (volume.restrict (S i)) := by
    let instFinite : IsFiniteMeasure (volume.restrict (S i)) :=
      isFiniteMeasure_restrict.2 (hfinite i).ne
    exact ((Lp.memLp (TauCeti.W1p.value v)).mono_measure
      (Measure.restrict_mono_set _ (hSD i))).sub (memLp_const (m i))
  have hbound (i) : (∫ x in S i, (w x - m i) ^ 2) ≤ K i ^ 2 * E := by
    let u := TauCeti.W1p.restrictL (hSD i) v
    have hv : (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (S i)] w :=
      TauCeti.W1p.value_restrictL_ae (hSD i) v
    have ha : (⨍ y in S i, TauCeti.W1p.value u y) = m i := average_congr hv
    have hval : (∫ x in S i, (TauCeti.W1p.value u x - m i) ^ 2) =
        ∫ x in S i, (w x - m i) ^ 2 := integral_congr_ae (hv.fun_comp (fun a => (a - m i) ^ 2))
    have hgrad : (∫ x in S i, ‖TauCeti.W1p.gradient u x‖ ^ 2) = ∫ x in S i, ‖g x‖ ^ 2 :=
      integral_congr_ae ((TauCeti.W1p.gradient_restrictL_ae (hSD i) v).fun_comp
        (fun a => ‖a‖ ^ 2))
    have h := hP i u
    change Real.sqrt (∫ x in S i, (TauCeti.W1p.value u x -
      (⨍ y in S i, TauCeti.W1p.value u y)) ^ 2) ≤
        K i * Real.sqrt (∫ x in S i, ‖TauCeti.W1p.gradient u x‖ ^ 2) at h
    rw [ha, hval, hgrad] at h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left
      (integral_mono_measure (Measure.restrict_mono_set _ (hS i))
        (Filter.Eventually.of_forall fun x => sq_nonneg _) hg) (sq_nonneg _))
  have hstep (i : Fin Q.length) : |m i.castSucc - m i.succ| ≤ B i * Real.sqrt E := by
    let a := i.castSucc
    let b := i.succ
    have hleft := Measure.restrict_mono_set volume (inter_subset_left : I i ⊆ S a)
    have hright := Measure.restrict_mono_set volume (inter_subset_right : I i ⊆ S b)
    have ha := (hdev a).mono_measure hleft
    have hb := (hdev b).mono_measure hright
    have hdiff : volume.real (I i) * (m a - m b) ^ 2 ≤
        2 * ((∫ x in S a, (w x - m a) ^ 2) + (∫ x in S b, (w x - m b) ^ 2)) := by
      calc
        _ = ∫ x in I i, ((m a - w x) + (w x - m b)) ^ 2 := by
          simp only [sub_add_sub_cancel, setIntegral_const, smul_eq_mul]
        _ ≤ 2 * ((∫ x in I i, (w x - m a) ^ 2) + (∫ x in I i, (w x - m b) ^ 2)) := by
          simpa only [Pi.neg_apply, neg_sub, sub_sq_comm (m a)] using
            integral_sq_add_le ha.neg hb
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left (add_le_add
            (integral_mono_measure hleft (Filter.Eventually.of_forall fun x => sq_nonneg _)
              (hdev a).integrable_sq)
            (integral_mono_measure hright (Filter.Eventually.of_forall fun x => sq_nonneg _)
              (hdev b).integrable_sq)) (by norm_num)
    have hsq : (m a - m b) ^ 2 ≤ (2 * (K a ^ 2 + K b ^ 2) / volume.real (I i)) * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hI i), mul_comm _ (volume.real (I i))]
      exact hdiff.trans (by
        rw [mul_assoc, add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound a) (hbound b)) (by norm_num))
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h
    exact h
  have htel : (∑ i : Fin Q.length, (m i.castSucc - m i.succ)) = m 0 - m (Fin.last Q.length) := by
    have h := (Fin.sum_univ_castSucc m).symm.trans (Fin.sum_univ_succ m)
    rw [Finset.sum_sub_distrib]
    linarith only [h]
  have hm : |m 0 - m (Fin.last Q.length)| ≤ L * Real.sqrt E := by
    rw [← htel, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hstep i)
  have hE : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  have hmSq : (m 0 - m (Fin.last Q.length)) ^ 2 ≤ L ^ 2 * E := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hm 2
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hE] using h
  let instFinite : IsFiniteMeasure (volume.restrict (S 0)) :=
    isFiniteMeasure_restrict.2 (hfinite 0).ne
  change (∫ x in S 0, (w x - m (Fin.last Q.length)) ^ 2) ≤ _
  calc
    _ = ∫ x in S 0, ((w x - m 0) + (m 0 - m (Fin.last Q.length))) ^ 2 := by
      simp only [sub_add_sub_cancel]
    _ ≤ 2 * ((∫ x in S 0, (w x - m 0) ^ 2) +
        volume.real (S 0) * (m 0 - m (Fin.last Q.length)) ^ 2) := by
      simpa only [setIntegral_const, smul_eq_mul] using
        integral_sq_add_le (hdev 0) (memLp_const (m 0 - m (Fin.last Q.length)))
    _ ≤ 2 * (K 0 ^ 2 * E + volume.real (S 0) * (L ^ 2 * E)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hbound 0)
        (mul_le_mul_of_nonneg_left hmSq measureReal_nonneg)) (by norm_num)
    _ = _ := by change _ = (2 * (K 0 ^ 2 + volume.real (S 0) * L ^ 2)) * E; ring

end EyringKramer.Multiwell.Analytic
