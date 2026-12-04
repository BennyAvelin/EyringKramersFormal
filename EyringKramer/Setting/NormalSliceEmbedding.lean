/-
Copyright (c) 2026 Benny Avelin and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Hyperplane
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-!
# Normal slices of whole-space Sobolev functions

Normal slices on `[-1, 1]`, regarded as continuous functions, have a square-integrable
supremum norm controlled by the whole-space `H¹` norm. This estimate extends slicing to
all whole-space Sobolev functions.
The line estimate adapts Tau Ceti's hyperplane trace argument to the
supremum over a normal interval.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped Distributions

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The compact interval on which normal slices are read. -/
abbrev NormalSliceInterval := {t : ℝ // t ∈ Icc (-1 : ℝ) 1}

/-- The normal slice of a smooth compactly supported function as a continuous map. -/
@[expose] def normalTestSlice
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (y : E) :
    C(NormalSliceInterval, ℝ) :=
  ⟨fun t => φ (WithLp.toLp 2 ((t : ℝ), y)), by fun_prop⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_normalTestSlice
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Continuous (normalTestSlice φ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : E × NormalSliceInterval => φ (WithLp.toLp 2 ((p.2 : ℝ), p.1)))
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_normalTestSlice
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    HasCompactSupport (normalTestSlice φ) := by
  apply HasCompactSupport.intro
    (φ.hasCompactSupport.image (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
  intro y hy
  ext t
  change φ (WithLp.toLp 2 ((t : ℝ), y)) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hy ⟨WithLp.toLp 2 ((t : ℝ), y), h, rfl⟩

private theorem memLp_normalTestSlice
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    MemLp (normalTestSlice φ) 2 (volume : Measure E) :=
  (continuous_normalTestSlice φ).memLp_of_hasCompactSupport
    (hasCompactSupport_normalTestSlice φ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem point_sq_le_normalEnergy
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (y : E) (a : ℝ) :
    |φ (WithLp.toLp 2 (a, y))| ^ 2 ≤
      ∫ t : ℝ, |φ (WithLp.toLp 2 (t, y))| ^ 2 +
        ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2 := by
  have hφ : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  let g : ℝ → ℝ := fun t => φ (WithLp.toLp 2 (t, y))
  have hg : ContDiff ℝ 1 g :=
    hφ.comp (WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const))
  have he : IsClosedEmbedding (fun t : ℝ => WithLp.toLp 2 (t, y)) :=
    WithLp.isClosedEmbedding_toLp_prodMk_right 2 y
  have hgc : HasCompactSupport g := φ.hasCompactSupport.comp_isClosedEmbedding he
  have hd (t : ℝ) : deriv g t = fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ)
      (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) :=
    (TauCeti.hasDerivAt_comp_toLp_fst (hφ.differentiable one_ne_zero _)).deriv
  have hk := hg.norm_rpow_le_integral hgc a (r := 2) (by norm_num)
  simp only [Real.rpow_two, Real.norm_eq_abs, show (2 : ℝ) - 1 = 1 by norm_num,
    one_mul] at hk
  apply hk.trans
  have henergy := hφ.continuous_rpow_energy (r := 2) (by norm_num)
  have hsupp := φ.hasCompactSupport.rpow_energy 2
  have hint : Integrable (fun t : ℝ =>
      (2 - 1) * ‖φ (WithLp.toLp 2 (t, y))‖ ^ (2 : ℝ) +
        ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ (2 : ℝ)) :=
    (henergy.comp he.continuous).integrable_of_hasCompactSupport
      (hsupp.comp_isClosedEmbedding he)
  simp only [Real.rpow_two, Real.norm_eq_abs, show (2 : ℝ) - 1 = 1 by norm_num,
    one_mul] at hint
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hint
  apply ae_of_all
  intro t
  change |g t| ^ 2 + |deriv g t| ^ 2 ≤ |g t| ^ 2 +
    ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2
  rw [hd]
  apply add_le_add le_rfl
  apply pow_le_pow_left₀ (by positivity)
  have hnorm := (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))).le_opNorm
    (WithLp.toLp 2 (1, (0 : E)))
  simpa only [Real.norm_eq_abs, WithLp.norm_toLp_fst, norm_one, mul_one] using hnorm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The supremum over the normal interval is bounded by the energy on the full normal line. -/
theorem normalTestSlice_norm_sq_le_energy
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (y : E) :
    ‖normalTestSlice φ y‖ ^ 2 ≤
      ∫ t : ℝ, |φ (WithLp.toLp 2 (t, y))| ^ 2 +
        ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2 := by
  let A := ∫ t : ℝ, |φ (WithLp.toLp 2 (t, y))| ^ 2 +
    ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  have hnorm : ‖normalTestSlice φ y‖ ≤ Real.sqrt A := by
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2
    intro t
    apply (Real.le_sqrt (norm_nonneg _) hA).2
    exact point_sq_le_normalEnergy φ y t
  exact (pow_le_pow_left₀ (by positivity) hnorm 2).trans_eq (Real.sq_sqrt hA)

/-- Integrated control of the normal supremum by the whole-space Sobolev energy. -/
theorem integral_normalTestSlice_norm_sq_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (∫ y : E, ‖normalTestSlice φ y‖ ^ 2) ≤
      ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2 := by
  have hφ : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  let Q : WithLp 2 (ℝ × E) → ℝ := fun z =>
    |φ z| ^ 2 + ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) z‖ ^ 2
  have hQc : Continuous Q := by
    simpa only [Q, Real.rpow_two, Real.norm_eq_abs,
      show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
      hφ.continuous_rpow_energy (r := 2) (by norm_num)
  have hQs : HasCompactSupport Q := by
    simpa only [Q, Real.rpow_two, Real.norm_eq_abs,
      show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using φ.hasCompactSupport.rpow_energy 2
  have hint : Integrable Q volume := hQc.integrable_of_hasCompactSupport hQs
  have hprod : Integrable (fun p : ℝ × E => Q (WithLp.toLp 2 p)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hint.aestronglyMeasurable |>.mpr hint
  calc
    _ ≤ ∫ y : E, ∫ t : ℝ, Q (WithLp.toLp 2 (t, y)) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        hprod.integral_prod_right (ae_of_all _ fun y => normalTestSlice_norm_sq_le_energy φ y)
    _ = ∫ z, Q z := by
      rw [← integral_prod_symm _ hprod]
      exact (WithLp.volume_preserving_toLp ℝ E).integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding Q
    _ = ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2 := by
      have henergy := TauCeti.integral_rpow_energy_eq_of_ae_eq (p := 2)
        (μ := (volume : Measure (WithLp 2 (ℝ × E))).restrict
          ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))))
        (u := (φ : WithLp 2 (ℝ × E) → ℝ))
        (V := TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
        (G := TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
        ENNReal.ofNat_ne_top
        (TauCeti.W1p.value_ofTestFunctionₗ_ae φ)
        (by rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
            exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ)
      simp only [Opens.coe_top, Measure.restrict_univ, ENNReal.toReal_ofNat, Real.rpow_two,
        show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at henergy
      exact henergy.trans
        (TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _).symm

private def normalSliceTestₗ :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) →ₗ[ℝ]
      Lp C(NormalSliceInterval, ℝ) 2 (volume : Measure E) where
  toFun φ := (memLp_normalTestSlice φ).toLp (normalTestSlice φ)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply ae_of_all
    intro y
    ext t
    rfl
  map_smul' c φ := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply ae_of_all
    intro y
    ext t
    rfl

private theorem norm_normalSliceTest_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖normalSliceTestₗ φ‖ ≤ ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  change ‖(memLp_normalTestSlice φ).toLp (normalTestSlice φ)‖ ^ 2 ≤ _
  rw [MemLp.norm_toLp_sq]
  exact integral_normalTestSlice_norm_sq_le φ

/-- Normal slicing extends continuously from test functions to whole-space `H¹`,
with values in `L²` of continuous functions on the normal interval. -/
def normalSliceEmbedding :
    TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 →L[ℝ]
      Lp C(NormalSliceInterval, ℝ) 2 (volume : Measure E) :=
  (normalSliceTestₗ (E := E)).extendOfNorm (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2)

/-- The extended slicing operator agrees almost everywhere with the actual slices of
a test function. -/
theorem normalSliceEmbedding_ofTestFunction_ae
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    normalSliceEmbedding (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      =ᵐ[(volume : Measure E)] normalTestSlice φ := by
  rw [normalSliceEmbedding, LinearMap.extendOfNorm_eq
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (p := 2)
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) ENNReal.ofNat_ne_top)
    ⟨1, fun φ => by simpa only [one_mul] using norm_normalSliceTest_le φ⟩]
  exact (memLp_normalTestSlice φ).coeFn_toLp

/-- The normal slicing operator is a contraction in the whole-space `H¹` norm. -/
theorem norm_normalSliceEmbedding_le
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ‖normalSliceEmbedding w‖ ≤ ‖w‖ := by
  have h := normalSliceTestₗ.norm_extendOfNorm_apply_le
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (p := 2)
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) ENNReal.ofNat_ne_top)
    1 (fun φ => by simpa only [one_mul] using norm_normalSliceTest_le φ) w
  simpa only [normalSliceEmbedding, one_mul] using h

/-- Evaluation of the continuous normal slices agrees with Tau Ceti's flat trace. -/
theorem normalSliceEmbedding_eval_ae
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2)
    (a : NormalSliceInterval) :
    (fun y => normalSliceEmbedding w y a) =ᵐ[(volume : Measure E)]
      TauCeti.W1p.hyperplaneTrace ENNReal.ofNat_ne_top (a : ℝ) w := by
  let ev : C(NormalSliceInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ a
  let T := (ev.compLpL 2 (volume : Measure E)).comp (normalSliceEmbedding (E := E))
  have hT : T = TauCeti.W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top (a : ℝ) := by
    apply TauCeti.W1p.hyperplaneTrace_unique (p := 2)
    intro φ
    have hcoe := ev.coeFn_compLpL
      (normalSliceEmbedding (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
    filter_upwards [hcoe, normalSliceEmbedding_ofTestFunction_ae φ] with y hy hslice
    change (ev.compLpL 2 volume
      (normalSliceEmbedding (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))) y = _
    rw [hy, hslice]
    rfl
  have hw := congrArg (fun A => A w) hT
  rw [← hw]
  exact (ev.coeFn_compLpL (normalSliceEmbedding w)).symm

/-- The extended slices represent the original Sobolev value almost everywhere
inside the normal strip. This identifies the extension as an actual representative,
rather than just an abstract family of continuous functions. -/
theorem normalSliceEmbedding_represents
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∀ᵐ z ∂(volume : Measure (WithLp 2 (ℝ × E))),
      ∀ h : z.fst ∈ Icc (-1 : ℝ) 1,
        TauCeti.W1p.value w z = normalSliceEmbedding w z.snd ⟨z.fst, h⟩ := by
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (p := 2)
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) ENNReal.ofNat_ne_top w)
  choose φ hφ using hv
  let W : ℕ → TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    fun k => TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)
  have hlim : Tendsto W atTop (𝓝 w) := by simpa only [W, hφ] using hvlim
  have hSlim := (normalSliceEmbedding.continuous.tendsto w).comp hlim
  obtain ⟨ns, hns, haeS⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hSlim).exists_seq_tendsto_ae
  have hVlim := ((TauCeti.W1p.valueL (mu := volume) (Omega := ⊤) (p := 2)).continuous.tendsto w)
    |>.comp (hlim.comp hns.tendsto_atTop)
  simp only [TauCeti.W1p.valueL_apply] at hVlim
  obtain ⟨ms, hms, haeV⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hVlim).exists_seq_tendsto_ae
  simp only [Opens.coe_top, Measure.restrict_univ] at haeV
  have hSall : ∀ᵐ y ∂(volume : Measure E), ∀ k : ℕ,
      normalSliceEmbedding (W (ns (ms k))) y = normalTestSlice (φ (ns (ms k))) y :=
    ae_all_iff.2 fun k => normalSliceEmbedding_ofTestFunction_ae (φ (ns (ms k)))
  have hVall : ∀ᵐ z ∂(volume : Measure (WithLp 2 (ℝ × E))), ∀ k : ℕ,
      TauCeti.W1p.value (W (ns (ms k))) z = φ (ns (ms k)) z :=
    ae_all_iff.2 fun k => TauCeti.W1p.value_ofTestFunctionₗ_top_ae (φ (ns (ms k)))
  have hY : ∀ᵐ y ∂(volume : Measure E),
      Tendsto (fun k => normalSliceEmbedding (W (ns (ms k))) y) atTop
        (𝓝 (normalSliceEmbedding w y)) ∧
      ∀ k : ℕ, normalSliceEmbedding (W (ns (ms k))) y =
        normalTestSlice (φ (ns (ms k))) y := by
    filter_upwards [haeS, hSall] with y hy hs
    exact ⟨hy.comp hms.tendsto_atTop, hs⟩
  have hproj : QuasiMeasurePreserving (fun z : WithLp 2 (ℝ × E) => z.snd)
      (volume : Measure (WithLp 2 (ℝ × E))) (volume : Measure E) :=
    Measure.quasiMeasurePreserving_snd.comp
      (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving
  filter_upwards [haeV, hVall, hproj.ae hY] with z hz hvz hsz
  intro h
  let a : NormalSliceInterval := ⟨z.fst, h⟩
  let ev : C(NormalSliceInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ a
  have heval := (ev.continuous.tendsto (normalSliceEmbedding w z.snd)).comp hsz.1
  have hpoint (k : ℕ) : ev (normalSliceEmbedding (W (ns (ms k))) z.snd) =
      φ (ns (ms k)) z := by
    rw [hsz.2 k]
    rfl
  have h1 : Tendsto (fun k => φ (ns (ms k)) z) atTop (𝓝 (TauCeti.W1p.value w z)) := by
    apply hz.congr
    intro k
    exact (congrArg (fun f : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) => f z)
      (TauCeti.W1p.valueL_apply (W (ns (ms k))))).trans (hvz k)
  have h2 : Tendsto (fun k => φ (ns (ms k)) z) atTop
      (𝓝 (normalSliceEmbedding w z.snd a)) := by
    have h2' := heval.congr hpoint
    simpa only [ev, ContinuousMap.evalCLM_apply] using h2'
  exact tendsto_nhds_unique h1 h2

end EyringKramer

end
