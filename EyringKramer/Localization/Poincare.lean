/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain
public import EyringKramer.Poisson.Objects
import EyringKramer.Localization.PoincareGeometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Exponent

/-! # Poincaré–Wirtinger on smooth bounded connected domains
-/

public noncomputable section


open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace EyringKramer.Localization

private theorem isLipschitzDomain_of_smooth {d : ℕ} (hd : 1 ≤ d)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsSmoothBoundedDomain Q) :
    Q.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) := by
  apply Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mpr
  intro x hx
  obtain ⟨e, γ, K, a, b, hex, hγ, ha, hb, _, hmem⟩ :=
    exists_lipschitz_charts_of_smooth_domain hd hQ x hx
  exact ⟨e, γ, K, a, b, Set.isLipschitzChart_of_forall_mem_iff ha hb hγ
    (fun z hz => by
      rw [TauCeti.mem_normalCylinder] at hz
      exact hmem z (abs_lt.mpr ⟨hz.1, hz.2.1⟩) hz.2.2),
    hex ▸ TauCeti.zero_mem_normalCylinder ha hb⟩

/-- Poincaré–Wirtinger with an `L²` gradient on a smooth bounded connected domain. -/
theorem smooth_domain_poincare_l1_l2 {d : ℕ} (hd : 1 ≤ d)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : IsSmoothBoundedDomain Q) :
    ∃ C > 0,
      (∀ u : TauCeti.W1p volume ⟨Q, hQ.1⟩ 1,
        eLpNorm (fun x =>
          (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x -
            (⨍ y in Q, (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) y))
          1 (volume.restrict Q) ≤ ENNReal.ofReal C *
            eLpNorm (TauCeti.W1p.gradient u :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Q)) ∧
      (∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Poisson.MemH1LocOn ⟨Q, hQ.1⟩ u g → MemLp u 2 (volume.restrict Q) →
          MemLp g 2 (volume.restrict Q) →
          (∫ x in Q, |u x - (⨍ y in Q, u y)|) ≤
            C * Real.sqrt (∫ x in Q, ‖g x‖ ^ 2)) := by
  have hfin : volume Q ≠ ∞ := hQ.2.2.1.measure_lt_top.ne
  have instFiniteDomainVolume : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hfin
  have hK := TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomain
    (p := 1) (mu := volume) (U := ⟨Q, hQ.1⟩)
    (isLipschitzDomain_of_smooth hd hQ) hQ.2.2.1
  obtain ⟨c, hc, hP⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
      hK hQ.2.1.isPreconnected hfin subset_rfl (hQ.1.measure_pos volume hQ.2.1.nonempty).ne'
  let M : ℝ := ((volume Q) ^ (1 / 2 : ℝ)).toReal + 1
  have hMpos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hM : (volume Q) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M := by
    have ht : (volume Q) ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  let C := (c + 1) * M
  have hCpos : 0 < C := mul_pos (add_pos_of_nonneg_of_pos hc zero_lt_one) hMpos
  have hP12 (u : TauCeti.W1p volume ⟨Q, hQ.1⟩ 1) :
      eLpNorm (fun x => TauCeti.W1p.value u x - ⨍ y in Q, TauCeti.W1p.value u y)
        1 (volume.restrict Q) ≤ ENNReal.ofReal C *
          eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Q) := by
    have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))
    have he' : eLpNorm (TauCeti.W1p.gradient u) 1 (volume.restrict Q) ≤
        eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Q) * ENNReal.ofReal M := by
      refine he.trans ?_
      norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one, one_div,
        Measure.restrict_apply_univ, Opens.coe_mk] at he ⊢
      exact mul_le_mul_right hM _
    calc
      _ ≤ ENNReal.ofReal c * eLpNorm (TauCeti.W1p.gradient u) 1
          (volume.restrict Q) := by simpa only [Lp.eNorm_def, Opens.coe_mk] using hP u
      _ ≤ ENNReal.ofReal (c + 1) *
          (eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Q) * ENNReal.ofReal M) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) he'
      _ = ENNReal.ofReal C * eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Q) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c + 1)]
        ac_rfl
  refine ⟨C, hCpos, hP12, ?_⟩
  intro u g hloc hu hg
  have hu1 : MemLp u 1 (volume.restrict Q) := hu.mono_exponent (by norm_num)
  have hg1 : MemLp g 1 (volume.restrict Q) := hg.mono_exponent (by norm_num)
  obtain ⟨v, hv, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
      (E := EuclideanSpace ℝ (Fin d)) (mu := volume) (Omega := ⟨Q, hQ.1⟩) (p := 1)
      hu1 hg1 hloc.1
  simp only [Opens.coe_mk] at hv hgrad
  have havg : (⨍ y in Q, TauCeti.W1p.value v y) = ⨍ y in Q, u y := average_congr hv
  have hdev : eLpNorm (fun x => TauCeti.W1p.value v x -
        ⨍ y in Q, TauCeti.W1p.value v y) 1 (volume.restrict Q) =
      eLpNorm (fun x => u x - ⨍ y in Q, u y) 1 (volume.restrict Q) := by
    rw [havg]
    exact eLpNorm_congr_ae (hv.fun_comp (fun z => z - ⨍ y in Q, u y))
  have hbound := hP12 v
  rw [hdev, eLpNorm_congr_ae hgrad] at hbound
  have hleft : eLpNorm (fun x => u x - ⨍ y in Q, u y) 1 (volume.restrict Q) =
      ENNReal.ofReal (∫ x in Q, |u x - ⨍ y in Q, u y|) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, inv_one, Real.norm_eq_abs, Pi.sub_def] using
      (hu1.sub (memLp_const _)).eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
  have hright : eLpNorm g 2 (volume.restrict Q) =
      ENNReal.ofReal (Real.sqrt (∫ x in Q, ‖g x‖ ^ 2)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
      hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [hleft, hright, ← ENNReal.ofReal_mul hCpos.le] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

end EyringKramer.Localization

end
