/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsWeakGradient
public import EyringKramer.Frozen.Defs.Multiwell.SaddleBoxDomain
public import EyringKramer.Multiwell.Analytic.DirichletData
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Localization.Poincare
import EyringKramer.Localization.SobolevCalculus
import EyringKramer.Multiwell.Analytic.SmoothOpenCharts
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-! # Poincaré estimates and Sobolev compositions for multiwell analysis -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace EyringKramer.Multiwell.Analytic

private abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem gradient_eq_zero_on_level {d : ℕ} {W : Opens (X d)}
    {w : X d → ℝ} {g : X d → X d} (hw : Poisson.MemH1LocOn W w g) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (W : Set (X d)), w x = c → g x = 0 := by
  exact (Poisson.sobolev_piecewise_affine_chain W w g hw id 1 LipschitzWith.id ∅
    (fun _ _ => ⟨1, 0, Eventually.of_forall fun s => by simp⟩)).2 c

private theorem lipschitzWith_clip (M : ℝ) :
    LipschitzWith 1 (fun t : ℝ => min M (max 0 t)) :=
  (LipschitzWith.id.const_max (0 : ℝ)).const_min M

private theorem memH1LocOn_truncations {d : ℕ} (hd : 1 ≤ d) {W : Opens (X d)}
    {w : X d → ℝ} {g : X d → X d} (hw : Poisson.MemH1LocOn W w g) :
    Poisson.MemH1LocOn W (fun x => max (-w x) 0) (fun x => {x | w x < 0}.indicator (-g) x) ∧
    Poisson.MemH1LocOn W (fun x => max (w x) 0) (fun x => {x | 0 < w x}.indicator g x) ∧
    Poisson.MemH1LocOn W (fun x => min 1 (max 0 (w x)))
      (fun x => {x | 0 < w x ∧ w x < 1}.indicator g x) := by
  have chain := (Localization.sobolev_chain_and_truncation hd).1 W w g hw
  have hz := gradient_eq_zero_on_level hw 0
  have ho := gradient_eq_zero_on_level hw 1
  have hneg : LipschitzWith 1 (fun t : ℝ => max (-t) 0) :=
    LipschitzWith.id.neg.max_const 0
  have hpos : LipschitzWith 1 (fun t : ℝ => max t 0) := LipschitzWith.id.max_const 0
  have hcongr {f : X d → ℝ} {a b : X d → X d} (hf : Poisson.MemH1LocOn W f a)
      (hab : a =ᵐ[volume.restrict (W : Set (X d))] b) : Poisson.MemH1LocOn W f b := by
    refine ⟨hf.1.congr_ae_deriv (hab.mono fun _ hx => congrArg (innerSL ℝ) hx), ?_⟩
    intro K hK hKW
    obtain ⟨hv, hg⟩ := hf.2 K hK hKW
    exact ⟨hv, hg.ae_eq (hab.filter_mono (ae_mono (Measure.restrict_mono hKW le_rfl)))⟩
  refine ⟨hcongr (chain _ _ hneg) ?_, hcongr (chain _ _ hpos) ?_,
    hcongr (chain _ _ (lipschitzWith_clip 1)) ?_⟩
  · filter_upwards [hz] with x hx
    rcases lt_trichotomy (w x) 0 with h | h | h
    · have he : (fun t : ℝ => max (-t) 0) =ᶠ[𝓝 (w x)] fun t => -t := by
        filter_upwards [eventually_lt_nhds h] with t ht
        exact max_eq_left (neg_nonneg.mpr ht.le)
      rw [he.deriv_eq, deriv_neg'', indicator_of_mem h, neg_one_smul, Pi.neg_apply]
    · simp only [indicator_apply, Pi.neg_apply, hx h, smul_zero, neg_zero, ite_self]
    · have he : (fun t : ℝ => max (-t) 0) =ᶠ[𝓝 (w x)] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds h] with t ht
        exact max_eq_right (neg_nonpos.mpr ht.le)
      rw [he.deriv_eq, deriv_const, zero_smul, indicator_of_notMem h.not_gt]
  · filter_upwards [hz] with x hx
    rcases lt_trichotomy (w x) 0 with h | h | h
    · have he : (fun t : ℝ => max t 0) =ᶠ[𝓝 (w x)] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds h] with t ht
        exact max_eq_right ht.le
      rw [he.deriv_eq, deriv_const, zero_smul, indicator_of_notMem h.not_gt]
    · simp only [indicator_apply, hx h, smul_zero, ite_self]
    · have he : (fun t : ℝ => max t 0) =ᶠ[𝓝 (w x)] id := by
        filter_upwards [eventually_gt_nhds h] with t ht
        exact max_eq_left ht.le
      rw [he.deriv_eq, deriv_id, one_smul, indicator_of_mem h]
  · filter_upwards [hz, ho] with x hx hy
    rcases lt_trichotomy (w x) 0 with h | h | h
    · have he : (fun t : ℝ => min 1 (max 0 t)) =ᶠ[𝓝 (w x)] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds h] with t ht
        rw [max_eq_left ht.le, min_eq_right zero_le_one]
      have hn : x ∉ {x | 0 < w x ∧ w x < 1} := fun ht => h.not_gt ht.1
      rw [he.deriv_eq, deriv_const, zero_smul, indicator_of_notMem hn]
    · simp only [indicator_apply, hx h, smul_zero, ite_self]
    · rcases lt_trichotomy (w x) 1 with h₁ | h₁ | h₁
      · have he : (fun t : ℝ => min 1 (max 0 t)) =ᶠ[𝓝 (w x)] id := by
          filter_upwards [eventually_gt_nhds h, eventually_lt_nhds h₁] with t ht ht₁
          rw [max_eq_right ht.le, min_eq_right ht₁.le, id_eq]
        rw [he.deriv_eq, deriv_id, one_smul, indicator_of_mem (show _ ∧ _ from ⟨h, h₁⟩)]
      · simp only [indicator_apply, hy h₁, smul_zero, ite_self]
      · have he : (fun t : ℝ => min 1 (max 0 t)) =ᶠ[𝓝 (w x)] fun _ => 1 := by
          filter_upwards [eventually_gt_nhds h₁] with t ht
          exact min_eq_left (ht.le.trans (le_max_right 0 t))
        have hn : x ∉ {x | 0 < w x ∧ w x < 1} := fun ht => h₁.not_gt ht.2
        rw [he.deriv_eq, deriv_const, zero_smul, indicator_of_notMem hn]

private theorem memH1LocOn_rpow {d : ℕ} (hd : 1 ≤ d) {W : Opens (X d)}
    {w : X d → ℝ} {g : X d → X d} (hw : Poisson.MemH1LocOn W w g) {α M : ℝ}
    (hα : 1 ≤ α) (hM : ∀ᵐ x ∂volume.restrict (W : Set (X d)), 0 ≤ w x ∧ w x ≤ M) :
    Poisson.MemH1LocOn W (fun x => w x ^ α) (fun x => (α * w x ^ (α - 1)) • g x) := by
  have hr : ContDiff ℝ 1 (fun t : ℝ => t ^ α) :=
    Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hα)
  obtain ⟨F, K, hF, hK, heq, -⟩ := hr.exists_contDiff_bdd_deriv_eventuallyEq M
  have hcomp := (Localization.sobolev_chain_and_truncation hd).1 W w g hw F K
    (lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hK)
  have hv : (fun x => F (w x)) =ᵐ[volume.restrict (W : Set (X d))] fun x => w x ^ α :=
    hM.mono fun x hx => (heq _ (by simpa only [abs_of_nonneg hx.1] using hx.2)).eq_of_nhds
  have hg : (fun x => deriv F (w x) • g x) =ᵐ[volume.restrict (W : Set (X d))]
      fun x => (α * w x ^ (α - 1)) • g x := by
    filter_upwards [hM] with x hx
    rw [(heq _ (by simpa only [abs_of_nonneg hx.1] using hx.2)).deriv_eq, Real.deriv_rpow_const]
  refine ⟨(hcomp.1.congr_ae hv).congr_ae_deriv
    (hg.mono fun _ hx => congrArg (innerSL ℝ) hx), ?_⟩
  intro S hS hSW
  have hμ := ae_mono (Measure.restrict_mono hSW (le_refl (volume : Measure (X d))))
  exact ⟨(hcomp.2 S hS hSW).1.ae_eq (hv.filter_mono hμ),
    (hcomp.2 S hS hSW).2.ae_eq (hg.filter_mono hμ)⟩

section Trace

open TauCeti


private theorem continuous_contDiffComp {d : ℕ} {D : Opens (X d)}
    [IsFiniteMeasure ((volume.restrict (D : Set (X d))))]
    {F : ℝ → ℝ} {K : ℝ≥0} (hF : ContDiff ℝ 1 F) (hK : ∀ t, ‖deriv F t‖₊ ≤ K)
    (hF0 : F 0 = 0) :
    Continuous (W1p.contDiffComp (mu := (volume : Measure (X d))) (Omega := D) (p := 2)
      ENNReal.ofNat_ne_top hF hK hF0) := by
  let C := W1p.contDiffComp (mu := (volume : Measure (X d))) (Omega := D) (p := 2)
    ENNReal.ofNat_ne_top hF hK hF0
  let J (z : Sobolev1Jet (X d)) : Sobolev1Jet (X d) :=
    WithLp.toLp 2 (F z.fst, deriv F z.fst • z.snd)
  have hJ : Continuous J := (WithLp.prod_continuous_toLp 2 ℝ (X d)).comp
    ((hF.continuous.comp (WithLp.continuous_fst 2 ℝ (X d))).prodMk
      (((hF.continuous_deriv le_rfl).comp (WithLp.continuous_fst 2 ℝ (X d))).smul
        (WithLp.continuous_snd 2 ℝ (X d))))
  have hLip := lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hK
  have hnorm (z : Sobolev1Jet (X d)) : ‖J z‖ ≤ ‖(K : ℝ) • z‖ := by
    have hv : ‖F z.fst‖ ≤ (K : ℝ) * ‖z.fst‖ := by
      simpa only [dist_zero_right, hF0] using hLip.dist_le_mul z.fst 0
    have hg : ‖deriv F z.fst‖ ≤ (K : ℝ) := hK z.fst
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp only [J, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.smul_fst, WithLp.smul_snd,
      norm_smul, Real.norm_of_nonneg K.coe_nonneg]
    gcongr
  have hJet (u : W1p (volume : Measure (X d)) D 2) :
      (C u : Sobolev1JetLp (volume : Measure (X d)) D 2) =ᵐ[(volume.restrict (D : Set (X d)))]
        fun x => J ((u : Sobolev1JetLp (volume : Measure (X d)) D 2) x) := by
    filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (C u),
      W1p.coe_ae_eq_toLp_value_gradient u,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 u,
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 u] with x hv hu hval hgrad
    rw [hv, hu]
    simp only [C, J, WithLp.toLp_fst, WithLp.toLp_snd, hval, hgrad]
  -- The jet bound transfers uniform integrability from the input sequence.
  change Continuous C
  rw [continuous_iff_seqContinuous]
  intro u v huv
  apply tendsto_subtype_rng.mpr
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hsrc : Tendsto (fun n => (u (ns n) : Sobolev1JetLp (volume : Measure (X d)) D 2)) atTop
      (𝓝 (v : Sobolev1JetLp (volume : Measure (X d)) D 2)) := (tendsto_subtype_rng.mp huv).comp hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hsrc).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let f (n : ℕ) : Sobolev1JetLp (volume : Measure (X d)) D 2 := u (ns (ms n))
  let g (n : ℕ) : Sobolev1JetLp (volume : Measure (X d)) D 2 := C (u (ns (ms n)))
  have hf : Tendsto (fun n => (K : ℝ) • f n) atTop
      (𝓝 ((K : ℝ) • (v : Sobolev1JetLp (volume : Measure (X d)) D 2))) :=
    (hsrc.comp hms.tendsto_atTop).const_smul (K : ℝ)
  have hui := unifIntegrable_of_tendsto_Lp (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    (fun n => Lp.memLp ((K : ℝ) • f n))
    (Lp.memLp ((K : ℝ) • (v : Sobolev1JetLp (volume : Measure (X d)) D 2)))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf)
  change Tendsto g atTop (𝓝 (C v : Sobolev1JetLp (volume : Measure (X d)) D 2))
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) ENNReal.ofNat_ne_top
    (fun n => (Lp.memLp (g n)).aestronglyMeasurable)
    (Lp.memLp (C v : Sobolev1JetLp (volume : Measure (X d)) D 2))
  · refine hui.ae_mono (fun n => (Lp.memLp (g n)).aestronglyMeasurable) ?_
    intro n
    filter_upwards [hJet (u (ns (ms n))), Lp.coeFn_smul (K : ℝ) (f n)] with x hx hs
    change ‖g n x‖ₑ ≤ ‖((K : ℝ) • f n) x‖ₑ
    rw [show g n x = J (f n x) from hx, hs, Pi.smul_apply, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm _)
  · filter_upwards [hae, ae_all_iff.mpr (fun n => hJet (u (ns (ms n)))), hJet v]
      with x hx hg hv
    rw [hv]
    exact ((hJ.tendsto _).comp hx).congr' (Eventually.of_forall fun n => (hg n).symm)

private theorem trace_comp_of_continuous {d : ℕ} {D : Opens (X d)} {σ : Measure (X d)}
    (T : W1p (volume : Measure (X d)) D 2 →L[ℝ] Lp ℝ 2 σ)
    (hT : ∀ (u : W1p (volume : Measure (X d)) D 2) (f : X d → ℝ),
      ContinuousOn f (closure (D : Set (X d))) →
      W1p.value u =ᵐ[(volume.restrict (D : Set (X d)))] f → T u =ᵐ[σ] f)
    (hdense : DenseRange fun φ : 𝓓((⊤ : Opens (X d)), ℝ) =>
      W1p.restrictL (le_top : D ≤ ⊤) (W1p.ofTestFunctionₗ (volume : Measure (X d)) ⊤ 2 φ))
    {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (hF0 : F 0 = 0)
    {C : W1p (volume : Measure (X d)) D 2 → W1p (volume : Measure (X d)) D 2} (hC : Continuous C)
    (hvalue : ∀ u, W1p.value (C u) =ᵐ[(volume.restrict (D : Set (X d)))] F ∘ W1p.value u)
    (u : W1p (volume : Measure (X d)) D 2) :
    T (C u) =ᵐ[σ] F ∘ T u := by
  have hEq : T ∘ C = hF.compLp hF0 ∘ T := by
    apply hdense.equalizer (T.continuous.comp hC) ((hF.continuous_compLp hF0).comp T.continuous)
    funext φ
    let v := W1p.restrictL (le_top : D ≤ ⊤) (W1p.ofTestFunctionₗ (volume : Measure (X d)) ⊤ 2 φ)
    change T (C v) = hF.compLp hF0 (T v)
    have hv := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := (volume : Measure (X d))) (p := 2)
      (le_top : D ≤ ⊤) φ
    apply Lp.ext
    have hl := hT (C v) (F ∘ φ) (hF.continuous.comp φ.continuous).continuousOn
      ((hvalue v).trans (hv.fun_comp F))
    have hr := (hF.coeFn_compLp hF0 (T v)).trans
      ((hT v φ φ.continuous.continuousOn hv).fun_comp F)
    exact hl.trans hr.symm
  have hu : T (C u) = hF.compLp hF0 (T u) := congr_fun hEq u
  rw [hu]
  exact hF.coeFn_compLp hF0 (T u)

private theorem real_clip_eq_sub (M t : ℝ) (hM : 0 ≤ M) :
    min M (max 0 t) = max t 0 - max (t - M) 0 := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_left ht, min_eq_right hM, max_eq_right ht,
      max_eq_right (sub_nonpos.mpr (ht.trans hM)), sub_zero]
  · rcases le_total t M with h | h
    · rw [max_eq_right ht, min_eq_right h, max_eq_left ht,
        max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right ht, min_eq_left h, max_eq_left ht,
        max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]

private def clipW1p {d : ℕ} {D : Opens (X d)} {M : ℝ} (hM : 0 ≤ M)
    (u : W1p (volume : Measure (X d)) D 2) : W1p (volume : Measure (X d)) D 2 :=
  W1p.posPart (mu := (volume : Measure (X d))) (p := 2) ENNReal.ofNat_ne_top u -
    W1p.posPartAbove (mu := (volume : Measure (X d))) (p := 2) ENNReal.ofNat_ne_top hM u

private theorem continuous_clipW1p {d : ℕ} {D : Opens (X d)} {M : ℝ} (hM : 0 ≤ M) :
    Continuous (clipW1p (D := D) hM) :=
  (W1p.continuous_posPart (mu := (volume : Measure (X d))) (Omega := D) (p := 2)
    ENNReal.ofNat_ne_top).sub
    (W1p.continuous_posPartAbove ENNReal.ofNat_ne_top hM)

private theorem value_clipW1p {d : ℕ} {D : Opens (X d)} {M : ℝ} (hM : 0 ≤ M)
    (u : W1p (volume : Measure (X d)) D 2) :
    W1p.value (clipW1p hM u) =ᵐ[(volume.restrict (D : Set (X d)))]
      (fun t => min M (max 0 t)) ∘ W1p.value u := by
  filter_upwards [W1p.value_sub_ae (W1p.posPart ENNReal.ofNat_ne_top u)
      (W1p.posPartAbove ENNReal.ofNat_ne_top hM u),
    Lp.coeFn_posPart (W1p.value u), W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hM u]
    with x hsub hpos habove
  rw [← W1p.value_posPart ENNReal.ofNat_ne_top u] at hpos
  change (W1p.value (W1p.posPart ENNReal.ofNat_ne_top u -
    W1p.posPartAbove ENNReal.ofNat_ne_top hM u) x) = min M (max 0 (W1p.value u x))
  rw [hsub, Pi.sub_apply, hpos, habove, real_clip_eq_sub M _ hM]

private theorem trace_compositions {d : ℕ} {D : Opens (X d)}
    [IsFiniteMeasure ((volume.restrict (D : Set (X d))))]
    {σ : Measure (X d)} (T : W1p (volume : Measure (X d)) D 2 →L[ℝ] Lp ℝ 2 σ)
    (hT : ∀ (u : W1p (volume : Measure (X d)) D 2) (f : X d → ℝ),
      ContinuousOn f (closure (D : Set (X d))) →
      W1p.value u =ᵐ[(volume.restrict (D : Set (X d)))] f → T u =ᵐ[σ] f)
    (hdense : DenseRange fun φ : 𝓓((⊤ : Opens (X d)), ℝ) =>
      W1p.restrictL (le_top : D ≤ ⊤) (W1p.ofTestFunctionₗ (volume : Measure (X d)) ⊤ 2 φ))
    (u : W1p (volume : Measure (X d)) D 2) (Φ : ℝ → ℝ)
    (hΦ : Φ = (fun t => max (-t) 0) ∨ Φ = (fun t => max t 0) ∨
      Φ = (fun t => min 1 (max 0 t)) ∨
      ∃ (M α : ℝ), 1 ≤ α ∧ Φ = (fun t => t ^ α) ∧
        ∀ᵐ x ∂(volume.restrict (D : Set (X d))), 0 ≤ W1p.value u x ∧ W1p.value u x ≤ M) :
    ∃ v : W1p (volume : Measure (X d)) D 2,
      W1p.value v =ᵐ[(volume.restrict (D : Set (X d)))] Φ ∘ W1p.value u ∧
      T v =ᵐ[σ] Φ ∘ T u := by
  let htrace := @trace_comp_of_continuous d D σ T hT hdense
  have hposCont := W1p.continuous_posPart (mu := (volume : Measure (X d))) (Omega := D) (p := 2)
    ENNReal.ofNat_ne_top
  have hposValue (w : W1p (volume : Measure (X d)) D 2) :
      W1p.value (W1p.posPart ENNReal.ofNat_ne_top w) =ᵐ[(volume.restrict (D : Set (X d)))]
        (fun t => max t 0) ∘ W1p.value w := by
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart _
  have hclipTrace {M : ℝ} (hM : 0 ≤ M) (w : W1p (volume : Measure (X d)) D 2) :
      T (clipW1p hM w) =ᵐ[σ] (fun t => min M (max 0 t)) ∘ T w :=
    htrace (lipschitzWith_clip M) (by simp only [max_self, min_eq_right hM])
      (continuous_clipW1p hM) (value_clipW1p hM) w
  rcases hΦ with rfl | rfl | rfl | ⟨M, α, hα, rfl, hM⟩
  · have hnegValue (w : W1p (volume : Measure (X d)) D 2) :
        W1p.value (W1p.posPart ENNReal.ofNat_ne_top (-w)) =ᵐ[(volume.restrict (D : Set (X d)))]
          (fun t => max (-t) 0) ∘ W1p.value w :=
      (hposValue (-w)).trans ((W1p.value_neg_ae w).fun_comp (fun t => max t 0))
    exact ⟨W1p.posPart ENNReal.ofNat_ne_top (-u), hnegValue u,
      htrace (LipschitzWith.id.neg.max_const 0) (by simp)
        (hposCont.comp continuous_neg) hnegValue u⟩
  · exact ⟨W1p.posPart ENNReal.ofNat_ne_top u, hposValue u,
      htrace (LipschitzWith.id.max_const 0) (max_self 0)
        hposCont hposValue u⟩
  · exact ⟨clipW1p zero_le_one u, value_clipW1p zero_le_one u, hclipTrace zero_le_one u⟩
  · let m := max M 0
    have hm : 0 ≤ m := le_max_right _ _
    have hurange : ∀ᵐ x ∂(volume.restrict (D : Set (X d))),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ m :=
      hM.mono fun _ hx => ⟨hx.1, hx.2.trans (le_max_left M 0)⟩
    -- Clipping fixes the interior representative and therefore fixes the trace.
    have hclip : clipW1p hm u = u := by
      apply W1p.ext_value
      apply Lp.ext
      filter_upwards [value_clipW1p hm u, hurange] with x hx hrange
      rw [hx, Function.comp_apply, max_eq_right hrange.1, min_eq_right hrange.2]
    have hTrange : ∀ᵐ x ∂σ, 0 ≤ T u x ∧ T u x ≤ m := by
      have he := hclipTrace hm u
      rw [hclip] at he
      filter_upwards [he] with x hx
      rw [hx, Function.comp_apply]
      exact ⟨le_min hm (le_max_left _ _), min_le_left _ _⟩
    have hr : ContDiff ℝ 1 (fun t : ℝ => t ^ α) :=
      Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hα)
    obtain ⟨F, K, hF, hK, heq, hFzero⟩ := hr.exists_contDiff_bdd_deriv_eventuallyEq m
    have hF0 : F 0 = 0 := hFzero.trans (Real.zero_rpow (ne_of_gt (zero_lt_one.trans_le hα)))
    let C := W1p.contDiffComp (mu := (volume : Measure (X d))) (Omega := D) (p := 2)
      ENNReal.ofNat_ne_top hF hK hF0
    have hvalue (w : W1p (volume : Measure (X d)) D 2) :
        W1p.value (C w) =ᵐ[(volume.restrict (D : Set (X d)))] F ∘ W1p.value w :=
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 w
    have hLip := lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hK
    refine ⟨C u, (hvalue u).trans ?_, ?_⟩
    · filter_upwards [hurange] with x hx
      exact (heq _ (by simpa only [abs_of_nonneg hx.1] using hx.2)).eq_of_nhds
    · refine (htrace hLip hF0 (continuous_contDiffComp hF hK hF0) hvalue u).trans ?_
      filter_upwards [hTrange] with x hx
      exact (heq _ (by simpa only [abs_of_nonneg hx.1] using hx.2)).eq_of_nhds

end Trace

/-- Positive and negative parts, clipping, and bounded nonnegative powers preserve local `H¹`.
The gradient vanishes almost everywhere on the zero set. On bounded smooth open sets,
the intrinsic trace commutes with these compositions. -/
theorem sobolev_parts_clip_powers {d : ℕ} (hd : 1 ≤ d)
    (W : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hw : Poisson.MemH1LocOn W w g) :
    (Poisson.MemH1LocOn W (fun x => max (-w x) 0) (fun x => {x | w x < 0}.indicator (-g) x) ∧
      Poisson.MemH1LocOn W (fun x => max (w x) 0) (fun x => {x | 0 < w x}.indicator g x) ∧
      Poisson.MemH1LocOn W (fun x => min 1 (max 0 (w x)))
        (fun x => {x | 0 < w x ∧ w x < 1}.indicator g x) ∧
      ((∃ M : ℝ,
          ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ w x ∧ w x ≤ M) →
        ∀ (p : ℝ), 2 ≤ p → ∀ α ∈ ({p - 1, p / 2} : Set ℝ),
        Poisson.MemH1LocOn W (fun x => w x ^ α)
          (fun x => (α * w x ^ (α - 1)) • g x)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Poisson.MemH1LocOn W v k →
        ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))), v x = 0 → k x = 0) ∧
    ∀ (D : Opens (EuclideanSpace ℝ (Fin d))),
      IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ T : TauCeti.W1p volume D 2 →L[ℝ]
        Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (D : Set (EuclideanSpace ℝ (Fin d))))),
        (∀ (w : TauCeti.W1p volume D 2) (v : EuclideanSpace ℝ (Fin d) → ℝ),
          ContinuousOn v (closure (D : Set (EuclideanSpace ℝ (Fin d)))) →
          TauCeti.W1p.value w =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] v →
          T w =ᵐ[((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (frontier (D : Set (EuclideanSpace ℝ (Fin d)))))] v) ∧
        ∀ (u : TauCeti.W1p volume D 2) (Φ : ℝ → ℝ),
          (Φ = (fun t => max (-t) 0) ∨ Φ = (fun t => max t 0) ∨
            Φ = (fun t => min 1 (max 0 t)) ∨
            (∃ (M α : ℝ), 1 ≤ α ∧ Φ = (fun t => t ^ α) ∧
              ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))),
                0 ≤ TauCeti.W1p.value u x ∧ TauCeti.W1p.value u x ≤ M)) →
          ∃ v : TauCeti.W1p volume D 2,
            TauCeti.W1p.value v =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))]
              Φ ∘ TauCeti.W1p.value u ∧
            (T v : (EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[
              ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                (frontier (D : Set (EuclideanSpace ℝ (Fin d)))))]
              Φ ∘ (T u : (EuclideanSpace ℝ (Fin d)) → ℝ) := by
  obtain ⟨hn, hp, hc⟩ := memH1LocOn_truncations hd hw
  refine ⟨⟨hn, hp, hc, ?_, fun _ _ hv => gradient_eq_zero_on_level hv 0⟩, ?_⟩
  · rintro ⟨M, hM⟩ p hp α hα
    simp only [mem_insert_iff, mem_singleton_iff] at hα
    have hα' : 1 ≤ α := by
      rcases hα with rfl | rfl
      · linarith only [hp]
      · linarith only [hp]
    exact memH1LocOn_rpow hd hw hα' hM
  · intro D hD
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    have hσ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[(n + 1) - 1] := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← hσ]
    let _ : IsFiniteMeasure (volume.restrict (D : Set (X (n + 1)))) :=
      isFiniteMeasure_restrict.mpr hD.2.1.measure_lt_top.ne
    have hLip := hD.isLipschitzDomain
    obtain ⟨T, hT, -⟩ := TauCeti.W1p.exists_frontierTrace_of_isLipschitzDomain
      (mu := (volume : Measure (X (n + 1)))) (Ω := D) (p := 2)
      ENNReal.ofNat_ne_top hLip hD.2.1
    have hdense := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
      (mu := (volume : Measure (X (n + 1)))) (Ω := D) (p := 2)
      ENNReal.ofNat_ne_top hLip hD.2.1
    exact ⟨T, hT, trace_compositions T hT hdense⟩

/-- The mean-subtracted `L¹` Poincaré estimate with an `L²` gradient on a smooth bounded
connected domain. -/
theorem smooth_domain_poincare_l1_l2 {d : ℕ} (hd : 1 ≤ d)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : IsSmoothBoundedDomain Q) :
    ∃ C > 0, ∀ w : TauCeti.W1p volume ⟨Q, hQ.1⟩ 2,
      (∫ x in Q, |TauCeti.W1p.value w x - (⨍ y in Q, TauCeti.W1p.value w y)|) ≤
        C * Real.sqrt (∫ x in Q, ‖TauCeti.W1p.gradient w x‖ ^ 2) := by
  obtain ⟨C, hC, _, hP⟩ := Localization.smooth_domain_poincare_l1_l2 hd Q hQ
  refine ⟨C, hC, fun w => ?_⟩
  have hw : Poisson.MemH1LocOn ⟨Q, hQ.1⟩
      (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) := by
    refine ⟨TauCeti.W1p.hasWeakFDerivOn w, fun K _ hKQ => ?_⟩
    exact ⟨(Lp.memLp (TauCeti.W1p.value w)).mono_measure
        (Measure.restrict_mono hKQ le_rfl),
      (Lp.memLp (TauCeti.W1p.gradient w)).mono_measure
        (Measure.restrict_mono hKQ le_rfl)⟩
  exact hP _ _ hw (Lp.memLp (TauCeti.W1p.value w)) (Lp.memLp (TauCeti.W1p.gradient w))

/-- The Dirichlet Poincaré estimate with constant `2 * R` on open subsets of a ball and for
whole-space Sobolev variations supported in a saddle box compactly contained in the ball. -/
theorem dirichlet_poincare_on_ball {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) (_hR : 0 < R) :
    (∀ D : Opens (EuclideanSpace ℝ (Fin d)),
      (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball c R →
      ∀ w : TauCeti.W1p0 volume D 2,
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume D 2)‖ ≤
          2 * R * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume D 2)‖) ∧
    ∀ (V : MorsePotential d) (L : CommonHeight V) (z : HeightSaddle L) (N : SaddleBox z),
      IsCompact (closure N.domain) → closure N.domain ⊆ Metric.ball c R →
      ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsWeakGradient w g → MemLp w 2 volume → MemLp g 2 volume →
        (∀ᵐ x ∂volume, x ∉ N.domain → w x = 0) →
        (eLpNorm w 2 (volume.restrict N.domain)).toReal ≤
          2 * R * (eLpNorm g 2 (volume.restrict N.domain)).toReal := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  constructor
  · intro D hD w
    exact TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hD w.property
  · intro V L z N hCompact hClosure w g hw hwLp hgLp hwZero
    let D : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball c R, Metric.isOpen_ball⟩
    obtain ⟨u, hValue, hGradient⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
        (hwLp.restrict D) (hgLp.restrict D) (hw.hasWeakFDerivOn D)
    have hValueZero :
        ∀ᵐ x ∂volume.restrict D, x ∉ N.domain → TauCeti.W1p.value u x = 0 := by
      filter_upwards [hValue, ae_restrict_of_ae hwZero] with x hx hZero hOut
      exact hx.trans (hZero hOut)
    have hTwo : (2 : ENNReal) ≠ ⊤ := by norm_num
    have hu := TauCeti.W1p.mem_w1p0Submodule_of_isCompact hTwo hCompact hClosure
      (hValueZero.mono fun _ hx hOut => hx fun hIn => hOut (subset_closure hIn))
    have hGradientZero : ∀ᵐ x ∂volume.restrict D, x ∉ N.domain → g x = 0 := by
      filter_upwards [hGradient, hValueZero,
        TauCeti.W1p.gradient_ae_eq_zero_on_level_set hTwo u 0] with x hx hZero hLevel hOut
      exact hx.symm.trans (hLevel (hZero hOut))
    have hPoincare := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (c := c) (R := R) (show (D : Set _) ⊆ Metric.ball c R from Subset.rfl) hu
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hValue, eLpNorm_congr_ae hGradient,
      ← eLpNorm_restrict_eq_of_ae_compl_eq_zero (ae_restrict_of_ae hwZero),
      ← eLpNorm_restrict_eq_of_ae_compl_eq_zero hGradientZero] at hPoincare
    have hBox : N.domain ⊆ (D : Set _) := subset_closure.trans hClosure
    simpa only [Measure.restrict_restrict_of_subset hBox] using hPoincare

/-- Hölder bounds for the nonnegative power test and for the `L²` norm on the radius-two ball. -/
theorem holder_powers_and_l2_on_ball {d : ℕ} (p : ℝ) (hp : 2 ≤ p) :
    (∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
      ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᵐ x ∂μ, 0 ≤ w x) → MemLp w (ENNReal.ofReal p) μ →
      (∫ x, w x ^ (p - 1) ∂μ) ≤
        (eLpNorm w (ENNReal.ofReal p) μ).toReal ^ (p - 1) *
          (μ univ).toReal ^ (1 / p)) ∧
    ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp w (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) →
      (eLpNorm w 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)).toReal ^
        (1 / 2 - 1 / p) *
          (eLpNorm w (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 < p := lt_of_lt_of_le one_lt_two hp
  have ha : 0 < p - 1 := sub_pos.mpr hp1
  constructor
  · intro μ _ w hnonneg hw
    have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ ha).2 (by linarith)
    have he : 1 - 1 / (p / (p - 1)) = 1 / p := by
      field_simp
      ring
    have hm : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) =
        ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_mul (le_trans zero_le_one hq), div_mul_cancel₀ _ ha.ne']
    have hwq := hw.norm_rpow_div (ENNReal.ofReal (p - 1))
    rw [← ENNReal.ofReal_div_of_pos ha, ENNReal.toReal_ofReal ha.le] at hwq
    have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.one_le_ofReal.mpr hq) hwq.aestronglyMeasurable
    simp only [ENNReal.toReal_one, div_one,
      ENNReal.toReal_ofReal (zero_le_one.trans hq), he] at hb
    have hf := ENNReal.mul_ne_top hwq.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / p) (measure_ne_top μ univ))
    have hnorm : eLpNorm (fun x => ‖w x‖ ^ (p - 1))
        (ENNReal.ofReal (p / (p - 1))) μ =
        eLpNorm w (ENNReal.ofReal p) μ ^ (p - 1) := by
      rw [eLpNorm_norm_rpow w hw.aestronglyMeasurable ha, hm]
    have hr := ENNReal.toReal_mono hf hb
    simp only [ENNReal.toReal_mul, hnorm, ← ENNReal.toReal_rpow] at hr
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hwq.aestronglyMeasurable] at hr
    convert hr using 1
    apply integral_congr_ae
    filter_upwards [hnonneg] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (w x)) _),
      Real.norm_of_nonneg hx]
  · intro w hw
    let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : X d) 2)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have h2p : (2 : ENNReal) ≤ ENNReal.ofReal p := by
      exact_mod_cast ENNReal.ofReal_le_ofReal hp
    have hexp : 0 ≤ 1 / 2 - 1 / p :=
      sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hp)
    have hfinite := ENNReal.mul_ne_top hw.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp
        (measure_ne_top (volume.restrict (Metric.ball (0 : X d) 2)) univ))
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2p hw.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp0.le] at hle
    have hreal := ENNReal.toReal_mono hfinite hle
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, Measure.restrict_apply_univ,
      mul_comm] using hreal

end EyringKramer.Multiwell.Analytic

end
