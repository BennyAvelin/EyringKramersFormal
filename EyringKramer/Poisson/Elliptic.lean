/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Poisson.LocalMinimumPrinciple
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Normed.Lp.GraphDomain
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.PDE.Regularity.Boundary.ScalarBootstrap
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Drift
import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import EyringKramer.Setting.SmoothDomainDefiningFunction
import EyringKramer.Setting.SmoothDomainBoundary
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Local adapters for scalar elliptic regularity

The weak scalar equation is transferred to Tau Ceti's Sobolev spaces to obtain interior and
boundary regularity. On bounded smooth domains, the drift Dirichlet problem has a unique smooth
solution. The minimum principle applies to locally bounded drift.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace Matrix ContDiff Laplacian

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem exists_precompact_neighborhood
    {W : Opens 𝓔} {K : Set 𝓔}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ O : Opens 𝓔, K ⊆ O ∧
      IsCompact (closure (O : Set 𝓔)) ∧
      closure (O : Set 𝓔) ⊆ (W : Set 𝓔) := by
  obtain ⟨O, hO, hKO, hOW, hOc⟩ :=
    exists_open_between_and_isCompact_closure hK W.isOpen hKW
  exact ⟨⟨O, hO⟩, hKO, hOc, hOW⟩

private theorem exists_uniformlyEllipticOn_scalar
    {W : Opens 𝓔} {a : 𝓔 → ℝ}
    (ha : ContinuousOn a W) (hpos : ∀ x ∈ W, 0 < a x)
    {K : Set 𝓔} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn K
      (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) lam Lam := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hxmin⟩ := hK.exists_isMinOn hne (ha.mono hKW)
    obtain ⟨y, hy, hymax⟩ := hK.exists_isMaxOn hne (ha.mono hKW)
    exact ⟨a x, a y, TauCeti.PDE.uniformlyEllipticOn_smul_one K a
      (hpos x (hKW hx)) (hymax hx) (fun {_} hz => ⟨hxmin hz, hymax hz⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst K
    exact ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_smul_one ∅ a zero_lt_one le_rfl
      (fun {_} hx => False.elim (Set.notMem_empty _ hx))⟩

private theorem memH1LocOn_exists_w1p
    {W O : Opens 𝓔}
    {u : 𝓔 → ℝ}
    {g : 𝓔 → 𝓔}
    (hu : MemH1LocOn W u g)
    (hO : IsCompact (closure (O : Set 𝓔)))
    (hOW : closure (O : Set 𝓔) ⊆ (W : Set 𝓔)) :
    ∃ U : TauCeti.W1p volume O 2,
      (TauCeti.W1p.value U : 𝓔 → ℝ)
        =ᵐ[volume.restrict (O : Set 𝓔)] u ∧
      (TauCeti.W1p.gradient U : 𝓔 → 𝓔)
        =ᵐ[volume.restrict (O : Set 𝓔)] g := by
  obtain ⟨huLp, hgLp⟩ := hu.2 _ hO hOW
  have huO := huLp.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hgO := hgLp.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hd := hu.1.mono (show O ≤ W from subset_closure.trans hOW)
  have hd' := (hd.congr_ae huO.coeFn_toLp.symm).congr_ae_deriv
    (hgO.coeFn_toLp.symm.fun_comp (innerSL ℝ))
  exact ⟨TauCeti.W1p.mk (huO.toLp u) (hgO.toLp g) hd',
    by simpa only [TauCeti.W1p.value_mk] using huO.coeFn_toLp,
    by simpa only [TauCeti.W1p.gradient_mk] using hgO.coeFn_toLp⟩

private theorem scalar_weak_equation_on_subdomain
    {W O : Opens 𝓔} (hOW : O ≤ W)
    {a f u : 𝓔 → ℝ}
    {g : 𝓔 → 𝓔}
    (hu : IsWeakEllipticSolution W a f u g)
    (φ : TestFunction O ℝ ⊤) :
    (∫ x in O, a x * ⟪g x, gradient (φ : 𝓔 → ℝ) x⟫) =
      ∫ x in O, f x * φ x := by
  have hleft : ∀ S : Set 𝓔, tsupport (φ : _ → ℝ) ⊆ S →
      (∫ x in S, a x * ⟪g x, gradient (φ : 𝓔 → ℝ) x⟫) =
        ∫ x, a x * ⟪g x, gradient (φ : 𝓔 → ℝ) x⟫ := by
    intro S hS
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxφ : x ∉ tsupport (φ : _ → ℝ) := fun h => hx (hS h)
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hxφ, map_zero, inner_zero_right,
      mul_zero]
  have hright : ∀ S : Set 𝓔, tsupport (φ : _ → ℝ) ⊆ S →
      (∫ x in S, f x * φ x) = ∫ x, f x * φ x := by
    intro S hS
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), mul_zero]
  have hφW := φ.tsupport_subset.trans hOW
  have heq := hu.2 φ φ.contDiff φ.hasCompactSupport hφW
  rw [hleft _ hφW, hright _ hφW] at heq
  rw [hleft _ φ.tsupport_subset, hright _ φ.tsupport_subset]
  exact heq

private theorem scalar_energyFormH1_eq
    {W O : Opens 𝓔} (hOW : O ≤ W)
    {a f u : 𝓔 → ℝ}
    {g : 𝓔 → 𝓔}
    (hu : IsWeakEllipticSolution W a f u g)
    (hcoeff : MemLp (fun x => TauCeti.PDE.energyIntegrand
      (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0) ⊤ (volume.restrict (O : Set 𝓔)))
    (hf : MemLp f 2 (volume.restrict (O : Set 𝓔)))
    {U : TauCeti.W1p volume O 2}
    (hg : (TauCeti.W1p.gradient U : _ → _) =ᵐ[volume.restrict (O : Set 𝓔)] g) :
    ∀ v : TauCeti.W1p0 volume O 2,
      TauCeti.PDE.energyFormH1 (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        U (v : TauCeti.W1p volume O 2) =
          ∫ x in O, f x * TauCeti.W1p.value (v : TauCeti.W1p volume O 2) x := by
  intro v
  have htest := (TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (b := 0) (c := 0) hcoeff (hf.toLp f) U).2 (fun φ => ?_) v
  · refine htest.trans (integral_congr_ae ?_)
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  · rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    calc
      _ = ∫ x in O, a x * ⟪g x, gradient (φ : _ → ℝ) x⟫ := by
        apply integral_congr_ae
        filter_upwards [hg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ]
          with x hx hφ
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hφ, hx,
          TauCeti.PDE.matrixBilinearForm_smul_one_apply]
        congr 1
      _ = ∫ x in O, f x * φ x := scalar_weak_equation_on_subdomain hOW hu φ
      _ = ∫ x in O, (hf.toLp f) x * φ x := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]

private theorem w1p_value_norm_eq_sqrt_integral
    {O : Opens 𝓔} {U : TauCeti.W1p volume O 2}
    {u : 𝓔 → ℝ}
    (hU : (TauCeti.W1p.value U : _ → ℝ) =ᵐ[volume.restrict (O : Set 𝓔)] u) :
    ‖TauCeti.W1p.value U‖ = Real.sqrt (∫ x in O, u x ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (TauCeti.W1p.value U)),
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  congr 1
  exact integral_congr_ae (hU.mono fun _ hx => congrArg (fun t : ℝ => t ^ 2) hx)

private theorem sSup_norm_image_nonneg
    {F : Type*} [NormedAddCommGroup F] {S : Set 𝓔} {q : 𝓔 → F}
    (hS : IsCompact S) (hq : ContinuousOn q S) :
    0 ≤ sSup ((fun x => ‖q x‖) '' S) := by
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp only [he, Set.image_empty, Real.sSup_empty, le_refl]
  · exact (norm_nonneg (q x)).trans
      (le_csSup (hS.image_of_continuousOn hq.norm).bddAbove ⟨x, hx, rfl⟩)

private theorem lpNorm_le_volume_mul_sSup
    {F : Type*} [NormedAddCommGroup F]
    {O : Opens 𝓔} {q : 𝓔 → F}
    (hO : IsCompact (closure (O : Set 𝓔)))
    (hq : ContinuousOn q (closure (O : Set 𝓔))) :
    lpNorm q 2 (volume.restrict (O : Set 𝓔)) ≤
      (volume (O : Set 𝓔)).toReal ^ ((2 : ENNReal).toReal)⁻¹ *
        sSup ((fun x => ‖q x‖) '' closure (O : Set 𝓔)) := by
  have hb := (hO.image_of_continuousOn hq.norm).bddAbove
  have hs : 0 ≤ sSup ((fun x => ‖q x‖) '' closure (O : Set 𝓔)) :=
    sSup_norm_image_nonneg hO hq
  have hfinite : volume (O : Set 𝓔) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hO.measure_lt_top).ne
  have hbound := eLpNorm_le_of_ae_bound (p := 2)
    (μ := volume.restrict (O : Set 𝓔))
    ((hq.mono subset_closure).aestronglyMeasurable O.isOpen.measurableSet)
    (ae_restrict_of_forall_mem O.isOpen.measurableSet fun x hx =>
      le_csSup hb ⟨x, subset_closure hx, rfl⟩)
  have hright : (volume.restrict (O : Set 𝓔)) Set.univ ^ ((2 : ENNReal).toReal)⁻¹ *
      ENNReal.ofReal (sSup ((fun x => ‖q x‖) '' closure (O : Set 𝓔))) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      simpa only [Measure.restrict_apply_univ] using hfinite
    · exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hright hbound
  simpa only [lpNorm, Measure.restrict_apply_univ, ENNReal.toReal_mul,
    ENNReal.toReal_rpow, ENNReal.toReal_ofReal hs] using hreal

private theorem exists_forcing_wkp_norm_le
    {W O : Opens 𝓔}
    (hO : IsCompact (closure (O : Set 𝓔)))
    (hOW : closure (O : Set 𝓔) ⊆ (W : Set 𝓔))
    {f : 𝓔 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (m : ℕ) :
    ∃ F : TauCeti.Wkp volume O 2 m,
      (TauCeti.Wkp.value m F : _ → ℝ) =ᵐ[volume.restrict (O : Set 𝓔)] f ∧
      ‖F‖ ≤ (volume (O : Set 𝓔)).toReal ^ ((2 : ENNReal).toReal)⁻¹ *
        ∑ j ∈ Finset.range (m + 1),
          sSup ((fun x => ‖iteratedFDeriv ℝ j f x‖) '' closure (O : Set 𝓔)) := by
  have hfm : ContDiffOn ℝ m f W := hf.of_le (by exact_mod_cast le_top)
  obtain ⟨F, hF⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) m W.isOpen hfm hO subset_closure hOW
  refine ⟨F, hF, (TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn
    m F (hfm.mono (subset_closure.trans hOW)) hF).trans ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact lpNorm_le_volume_mul_sSup hO
    ((ContinuousOn.continuousOn_iteratedFDeriv hfm W.isOpen
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono hOW)

private theorem scalar_weak_solution_local_data
    {W O : Opens 𝓔}
    {a f u : 𝓔 → ℝ}
    {g : 𝓔 → 𝓔}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a W) (hpos : ∀ x ∈ W, 0 < a x)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (hu : IsWeakEllipticSolution W a f u g)
    (hO : IsCompact (closure (O : Set 𝓔)))
    (hOW : closure (O : Set 𝓔) ⊆ W) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (O : Set _)
        (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) lam Lam ∧
      ∃ U : TauCeti.W1p volume O 2,
        (TauCeti.W1p.value U : _ → ℝ) =ᵐ[volume.restrict (O : Set _)] u ∧
        ∀ v : TauCeti.W1p0 volume O 2,
          TauCeti.PDE.energyFormH1 (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ))
            0 0 U (v : TauCeti.W1p volume O 2) =
              ∫ x in O, f x * TauCeti.W1p.value (v : TauCeti.W1p volume O 2) x := by
  obtain ⟨lam, Lam, hell⟩ :=
    exists_uniformlyEllipticOn_scalar ha.continuousOn hpos hO hOW
  have hellO := hell.mono_set (show (O : Set 𝓔) ⊆ closure (O : Set 𝓔) from subset_closure)
  have hOW' : O ≤ W := subset_closure.trans hOW
  have hac : AEStronglyMeasurable (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ))
      (volume.restrict (O : Set 𝓔)) :=
    ((ha.continuousOn.mono hOW').aestronglyMeasurable O.isOpen.measurableSet).smul_const _
  have hcoeff := hellO.memLp_energyIntegrand_zero_zero
    hac
  have hfO : MemLp f 2 (volume.restrict (O : Set _)) :=
    (hf.continuousOn.mono hOW).memLp_restrict_of_subset_isCompact
      hO O.isOpen.measurableSet subset_closure 2
  obtain ⟨U, hU, hg⟩ := memH1LocOn_exists_w1p hu.1 hO hOW
  exact ⟨lam, Lam, hellO, U, hU, scalar_energyFormH1_eq hOW' hu hcoeff hfO hg⟩

private theorem scalar_exists_smooth_representative
    {W : Opens 𝓔} {a f u : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a W) (hpos : ∀ x ∈ W, 0 < a x)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (hu : IsWeakEllipticSolution W a f u g) :
    ∃ v : 𝓔 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v W ∧
      v =ᵐ[volume.restrict (W : Set 𝓔)] u := by
  suffices hs : ∃ v : 𝓔 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v W ∧
      u =ᵐ[volume.restrict (W : Set 𝓔)] v from
    hs.imp fun v hv => ⟨hv.1, hv.2.symm⟩
  apply TauCeti.exists_contDiffOn_ae_eq_of_locally (𝕜 := ℝ) (μ := volume)
  intro x hx
  obtain ⟨O, hxO, hO, hOW⟩ := exists_precompact_neighborhood
    (isCompact_singleton (x := x)) (Set.singleton_subset_iff.mpr hx)
  obtain ⟨lam, Lam, hell, U, hU, hweak⟩ :=
    scalar_weak_solution_local_data ha hpos hf hu hO hOW
  have hOW' : (O : Set 𝓔) ⊆ W := subset_closure.trans hOW
  have hmatrix : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) O := by
    intro i j
    exact (ha.mono hOW').mul contDiffOn_const
  obtain ⟨v, hv, hUv⟩ := hell.exists_contDiffOn_ae_eq_of_contDiffOn hmatrix
    (contDiffOn_const (c := (0 : 𝓔))) (contDiffOn_const (c := (0 : ℝ)))
    (fun y hy => ⟨O, hy, fun m =>
      TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
        m W.isOpen (hf.of_le (by exact_mod_cast le_top)) hO subset_closure hOW⟩) hweak
  exact ⟨(O : Set 𝓔), O.isOpen.mem_nhds (hxO (Set.mem_singleton x)),
    v, hv, hU.symm.trans hUv⟩

/-- Transfer the quantitative embedding through Tau Ceti's Sobolev–Bessel map. -/
private theorem exists_global_sobolev_derivative_bound (N k : ℕ)
    (hNk : (d : ℝ) < 2 * ((N : ℝ) - k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TauCeti.Wkp volume (⊤ : Opens 𝓔) 2 N) (v : 𝓔 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) v → (TauCeti.Wkp.value N U : 𝓔 → ℝ) =ᵐ[volume] v →
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * ‖U‖ := by
  let S := TauCeti.Wkp.toBesselPotentialSpace (E := 𝓔) (p := 2)
    (by norm_num) ENNReal.ofNat_ne_top N
  obtain ⟨C, hC, hbound⟩ :=
    TemperedDistribution.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace
      (E := 𝓔) (F := ℂ) (s := N) (k := k) (by simpa using hNk)
  refine ⟨C * ‖S‖, mul_nonneg hC (norm_nonneg S), fun U v hv hUv x => ?_⟩
  have hmem : MemLp (TauCeti.Wkp.value N U : 𝓔 → ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (TauCeti.Wkp.value N U)
  let r : Lp ℝ 2 (volume : Measure 𝓔) := hmem.toLp _
  have hr : (TauCeti.Wkp.value N U : 𝓔 → ℝ) =ᵐ[volume] r :=
    Filter.EventuallyEq.symm hmem.coeFn_toLp
  have hSr : (S U).toDistr = Lp.toTemperedDistribution (Complex.ofRealCLM.compLp r) :=
    TauCeti.Wkp.toDistr_toBesselPotentialSpace_of_ae_eq
      (by norm_num) ENNReal.ofNat_ne_top hr
  have hm : TemperedDistribution.MemSobolev N 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp r)) := by
    rw [← hSr]
    exact (S U).memSobolev_toDistr
  have hS : hm.toBesselPotentialSpace = S U := by
    apply BesselPotentialSpace.ext
    rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr, hSr]
  have hrep : (Complex.ofRealCLM.compLp r : 𝓔 → ℂ) =ᵐ[volume]
      (fun x => (v x : ℂ)) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp r, hr, hUv] with x hx hxr hxU
    rw [hx, ← hxr, hxU, Complex.ofRealCLM_apply]
  have hc := hbound hm (Complex.continuous_ofReal.comp hv.continuous) hrep k le_rfl x
  rw [hS] at hc
  have heq := Complex.ofRealLI.norm_iteratedFDeriv_comp_left hv.contDiffAt
    (x := x) (i := k) (by exact_mod_cast le_top)
  calc
    ‖iteratedFDeriv ℝ k v x‖ =
        ‖iteratedFDeriv ℝ k (fun x => (v x : ℂ)) x‖ := heq.symm
    _ ≤ C * ‖S U‖ := hc
    _ ≤ C * (‖S‖ * ‖U‖) := mul_le_mul_of_nonneg_left (S.le_opNorm U) hC
    _ = (C * ‖S‖) * ‖U‖ := (mul_assoc _ _ _).symm

private theorem exists_local_sobolev_derivative_bound
    {V : Opens 𝓔} {K : Set 𝓔} (hK : IsCompact K) (hKV : K ⊆ V) (N k : ℕ)
    (hNk : (d : ℝ) < 2 * ((N : ℝ) - k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TauCeti.Wkp volume V 2 N) (v : 𝓔 → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) v V →
      (TauCeti.Wkp.value N U : 𝓔 → ℝ) =ᵐ[volume.restrict (V : Set 𝓔)] v →
        ∀ x ∈ K, ‖iteratedFDeriv ℝ k v x‖ ≤ C * ‖U‖ := by
  obtain ⟨Cg, hCg, hglobal⟩ := exists_global_sobolev_derivative_bound N k hNk
  obtain ⟨ψ, hψ, -, hψone, hψc, hψV⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one V.isOpen hKV
  obtain ⟨M, hM, hψM⟩ := hψc.exists_bound_iteratedFDeriv hψ N
  refine ⟨Cg * (2 ^ (N + 1) * M), by positivity, fun U v hv hUv x hx => ?_⟩
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ y * v y) := by
    simpa only [smul_eq_mul] using
      hv.contDiff_smul_of_tsupport_subset V.isOpen hψ.contDiffOn hψV
  let Φ : TestFunction V ℝ ⊤ := ⟨fun y => ψ y * v y, hprod, hψc.mul_right,
    tsupport_mul_subset_left.trans hψV⟩
  let w := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) N Φ
  let wglobal := TauCeti.Wkp0.extendByZeroₗᵢ (show V ≤ ⊤ from le_top) N w
  have hwrep : (TauCeti.Wkp.value N
      (wglobal : TauCeti.Wkp volume (⊤ : Opens 𝓔) 2 N) : 𝓔 → ℝ) =ᵐ[volume] Φ := by
    dsimp only [wglobal, w]
    rw [TauCeti.Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ, TauCeti.Wkp0.coe_ofTestFunctionₗ]
    simpa only [TestFunction.coe_monoCLM_of_le le_rfl le_top] using
      TauCeti.Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) N
        (TestFunction.monoCLM ℝ Φ)
  have hwnorm : ‖(wglobal : TauCeti.Wkp volume (⊤ : Opens 𝓔) 2 N)‖ =
      ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) N Φ‖ := by
    rw [← TauCeti.Wkp0.coe_ofTestFunctionₗ (mu := volume) (p := 2) N Φ]
    exact (TauCeti.Wkp0.extendByZeroₗᵢ (show V ≤ ⊤ from le_top) N).norm_map w
  have hcut := TauCeti.Wkp.norm_ofTestFunctionₗ_le_of_eqOn_mul (mu := volume) (p := 2)
    N hψ (fun i hi y _ => hψM i hi y) U (hv.of_le (by exact_mod_cast le_top))
      hUv Φ (fun _ _ => rfl)
  have hevent : (Φ : 𝓔 → ℝ) =ᶠ[𝓝 x] v := by
    filter_upwards [hψone x hx] with y hy
    change ψ y * v y = v y
    rw [hy, one_mul]
  have hderiv := (hevent.iteratedFDeriv ℝ k).eq_of_nhds
  calc
    ‖iteratedFDeriv ℝ k v x‖ = ‖iteratedFDeriv ℝ k (Φ : 𝓔 → ℝ) x‖ :=
      congrArg norm hderiv.symm
    _ ≤ Cg * ‖(wglobal : TauCeti.Wkp volume (⊤ : Opens 𝓔) 2 N)‖ :=
      hglobal _ Φ Φ.contDiff hwrep x
    _ = Cg * ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) N Φ‖ := by rw [hwnorm]
    _ ≤ Cg * (2 ^ (N + 1) * M * ‖U‖) := mul_le_mul_of_nonneg_left hcut hCg
    _ = (Cg * (2 ^ (N + 1) * M)) * ‖U‖ := (mul_assoc _ _ _).symm

/-- A weak solution of `-div (a • ∇u) = f` with smooth positive coefficient `a` and smooth
forcing `f` on `W` has a smooth representative on `W`. On each compact subset, its
derivatives of order `k` are bounded by the local `L²` norm of `u` and the sup norms of
derivatives of `f` through order `k + d + 1` on a relatively compact neighborhood.
The neighborhood and the bound's constant can be chosen independently of `u` and `f`. -/
public theorem scalar_elliptic_interior_regularity
    (W : Opens 𝓔) (a : 𝓔 → ℝ)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a W) (hpos : ∀ x ∈ W, 0 < a x) :
    ∀ K : Set 𝓔, IsCompact K → K ⊆ (W : Set 𝓔) → ∀ k : ℕ,
      ∃ O : Opens 𝓔, K ⊆ (O : Set 𝓔) ∧ IsCompact (closure (O : Set 𝓔)) ∧
        closure (O : Set 𝓔) ⊆ (W : Set 𝓔) ∧ ∃ C : ℝ, 0 < C ∧
          ∀ (f u : 𝓔 → ℝ) (g : 𝓔 → 𝓔), ContDiffOn ℝ (⊤ : ℕ∞) f W →
            IsWeakEllipticSolution W a f u g → ∃ v : 𝓔 → ℝ,
              ContDiffOn ℝ (⊤ : ℕ∞) v W ∧ v =ᵐ[volume.restrict (W : Set 𝓔)] u ∧
                ∀ x ∈ K, ‖iteratedFDeriv ℝ k v x‖ ≤ C *
                  (Real.sqrt (∫ y in O, u y ^ 2) +
                    ∑ j ∈ Finset.range (k + d + 2),
                      sSup ((fun y => ‖iteratedFDeriv ℝ j f y‖) ''
                        closure (O : Set 𝓔))) := by
  intro K hK hKW k
  obtain ⟨O, hKO, hO, hOW⟩ := exists_precompact_neighborhood hK hKW
  obtain ⟨V, hKV, hV, hVO⟩ := exists_precompact_neighborhood hK hKO
  obtain ⟨lam, Lam, hell⟩ :=
    exists_uniformlyEllipticOn_scalar ha.continuousOn hpos hO hOW
  have hellO := hell.mono_set (show (O : Set 𝓔) ⊆ closure (O : Set 𝓔) from subset_closure)
  have hOW' : (O : Set 𝓔) ⊆ W := subset_closure.trans hOW
  have hVO' : V ≤ O := subset_closure.trans hVO
  let m : ℕ := k + d + 1
  have hd : ∀ i j, ContDiffOn ℝ (m + 1)
      (fun x => (a x • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) O := by
    intro i j
    exact ((ha.mono hOW').of_le (by exact_mod_cast le_top)).mul contDiffOn_const
  obtain ⟨Ce, hCe, hEstimate⟩ :=
    hellO.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn
      (mu := volume) (b := 0) (c := 0) m hd
      (contDiffOn_const (c := (0 : 𝓔))) (contDiffOn_const (c := (0 : ℝ))) hV hVO
  obtain ⟨Cs, hCs, hSobolev⟩ := exists_local_sobolev_derivative_bound hK hKV (m + 2) k
    (by dsimp only [m]; push_cast; linarith only [show (0 : ℝ) ≤ d from Nat.cast_nonneg d])
  let D : ℝ := (volume (O : Set 𝓔)).toReal ^ ((2 : ENNReal).toReal)⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (ENNReal.toReal_nonneg) _
  let C : ℝ := Cs * Ce * max D 1 + 1
  refine ⟨O, hKO, hO, hOW, C, by dsimp only [C]; positivity, ?_⟩
  intro f u g hf hu
  obtain ⟨v, hv, hvu⟩ := scalar_exists_smooth_representative ha hpos hf hu
  obtain ⟨_, _, _, U, hU, hweak⟩ := scalar_weak_solution_local_data ha hpos hf hu hO hOW
  obtain ⟨F, hF, hFnorm⟩ := exists_forcing_wkp_norm_le hO hOW hf m
  have hweakF : ∀ w : TauCeti.W1p0 volume O 2,
      TauCeti.PDE.energyFormH1 (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        U (w : TauCeti.W1p volume O 2) =
          ∫ x in O, TauCeti.Wkp.value m F x *
            TauCeti.W1p.value (w : TauCeti.W1p volume O 2) x := by
    intro w
    refine (hweak w).trans (integral_congr_ae ?_)
    filter_upwards [hF] with x hx
    rw [hx]
  obtain ⟨Z, hZ⟩ := hellO.exists_value_eq_value_restrictL_of_contDiffOn
    (mu := volume) m hd (contDiffOn_const (c := (0 : 𝓔)))
      (contDiffOn_const (c := (0 : ℝ))) hweakF hV hVO
  have hZnorm := hEstimate F U hweakF Z hZ
  have hUv : (TauCeti.W1p.value U : 𝓔 → ℝ) =ᵐ[volume.restrict (O : Set 𝓔)] v :=
    hU.trans (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hOW' hvu))
  have hZv : (TauCeti.Wkp.value (m + 2) Z : 𝓔 → ℝ)
      =ᵐ[volume.restrict (V : Set 𝓔)] v := by
    rw [hZ]
    exact (TauCeti.W1p.value_restrictL_ae hVO' U).trans
      (ae_restrict_of_ae_restrict_of_subset hVO' hUv)
  have hvV := hv.mono ((show (V : Set 𝓔) ⊆ O from hVO').trans hOW')
  have hUnorm := w1p_value_norm_eq_sqrt_integral hU
  let B : ℝ := ∑ j ∈ Finset.range (k + d + 2),
    sSup ((fun y => ‖iteratedFDeriv ℝ j f y‖) '' closure (O : Set 𝓔))
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro j _
    exact sSup_norm_image_nonneg hO
      ((ContinuousOn.continuousOn_iteratedFDeriv hf W.isOpen
        (by exact_mod_cast le_top)).mono hOW)
  have hFbound : ‖F‖ ≤ D * B := hFnorm
  have hsize : D * B + Real.sqrt (∫ y in O, u y ^ 2) ≤
      max D 1 * (Real.sqrt (∫ y in O, u y ^ 2) + B) := by
    calc
      _ ≤ max D 1 * B + max D 1 * Real.sqrt (∫ y in O, u y ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left D 1) hB)
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right D 1))
      _ = _ := by ring
  refine ⟨v, hv, hvu, fun x hx => ?_⟩
  calc
    ‖iteratedFDeriv ℝ k v x‖ ≤ Cs * ‖Z‖ := hSobolev Z v hvV hZv x hx
    _ ≤ Cs * (Ce * (‖F‖ + ‖TauCeti.W1p.value U‖)) :=
      mul_le_mul_of_nonneg_left hZnorm hCs
    _ ≤ Cs * (Ce * (D * B + Real.sqrt (∫ y in O, u y ^ 2))) := by
      rw [hUnorm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hFbound le_rfl) hCe) hCs
    _ = (Cs * Ce) * (D * B + Real.sqrt (∫ y in O, u y ^ 2)) := (mul_assoc _ _ _).symm
    _ ≤ (Cs * Ce) * (max D 1 * (Real.sqrt (∫ y in O, u y ^ 2) + B)) :=
      mul_le_mul_of_nonneg_left hsize (mul_nonneg hCs hCe)
    _ = (Cs * Ce * max D 1) * (Real.sqrt (∫ y in O, u y ^ 2) + B) :=
      (mul_assoc _ _ _).symm
    _ ≤ C * (Real.sqrt (∫ y in O, u y ^ 2) + B) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (add_nonneg (Real.sqrt_nonneg _) hB)

/-- Rigid coordinates with a prescribed inward unit vector. -/
private theorem exists_affineIsometryEquiv_normal {n : 𝓔} (hn : ‖n‖ = 1) (p : 𝓔) :
    ∃ e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ↥((ℝ ∙ n)ᗮ)),
      e p = 0 ∧ e.symm.linearIsometryEquiv (WithLp.toLp 2 (1, 0)) = n := by
  let L := (TauCeti.lineOrthogonalIsometry n hn).symm
  refine ⟨(AffineIsometryEquiv.vaddConst ℝ p).symm.trans L.toAffineIsometryEquiv,
    by simp, ?_⟩
  change TauCeti.lineOrthogonalIsometry n hn (WithLp.toLp 2 (1, 0)) = n
  simp

/-- A regular defining function gives a smooth graph in rigid coordinates. -/
private theorem exists_contDiff_graph_of_defining_function {W : Opens 𝓔} {O : Set 𝓔}
    {ψ : 𝓔 → ℝ} {p n : 𝓔} (hO : IsOpen O) (hp : p ∈ O) (hψ : ContDiff ℝ ∞ ψ)
    (hψp : ψ p = 0) (hn : ‖n‖ = 1) (hneg : fderiv ℝ ψ p n < 0)
    (hside : ∀ x ∈ O, x ∈ W ↔ ψ x < 0) :
    ∃ (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ↥((ℝ ∙ n)ᗮ)))
      (γ : ↥((ℝ ∙ n)ᗮ) → ℝ)
      (a r : ℝ), e p = 0 ∧ 0 < a ∧ 0 < r ∧ γ 0 = 0 ∧ ContDiff ℝ ∞ γ ∧
      ∀ z ∈ TauCeti.normalCylinder a r, e.symm z ∈ O ∧
        (e.symm z ∈ W ↔ γ z.snd < z.fst) := by
  let E := ↥((ℝ ∙ n)ᗮ)
  obtain ⟨e, he, hen⟩ := exists_affineIsometryEquiv_normal hn p
  have hzero : e.symm 0 = p := by rw [← he, e.symm_apply_apply]
  let l := e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
  let H : ℝ × E → ℝ := fun z => ψ (e.symm (WithLp.toLp 2 z))
  have hEl (z : ℝ × E) : e.symm (WithLp.toLp 2 z) = l z + p := by
    calc
      e.symm (WithLp.toLp 2 z) =
          e.symm.linearIsometryEquiv (WithLp.toLp 2 z) + e.symm 0 := by
        simpa only [vadd_eq_add, add_zero] using e.symm.map_vadd 0 (WithLp.toLp 2 z)
      _ = l z + p := by rw [hzero]; rfl
  have hH : ContDiff ℝ ∞ H := by
    simpa only [H, hEl, Function.comp_def] using hψ.comp (l.contDiff.add (contDiff_const (c := p)))
  have hH0 : H (0 : ℝ × E) = 0 := by simpa [H, hzero] using hψp
  let A := fderiv ℝ ψ p ∘L l
  have hA : HasFDerivAt H A 0 := by
    have hl := l.hasFDerivAt.add_const p (x := (0 : ℝ × E))
    have hp' : HasFDerivAt ψ (fderiv ℝ ψ p) (l 0 + p) := by
      simpa only [map_zero, zero_add] using (hψ.differentiable (by simp) p).hasFDerivAt
    simpa only [H, hEl, Function.comp_def] using hp'.comp 0 hl
  have hAneg : A (1, 0) < 0 := by
    change fderiv ℝ ψ p (e.symm.linearIsometryEquiv (WithLp.toLp 2 (1, 0))) < 0
    rwa [hen]
  let ℓ : ℝ →L[ℝ] ℝ := (A (1, 0))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hℓ : ℓ (A (1, 0)) = 1 := by
    change (A (1, 0))⁻¹ * A (1, 0) = 1
    exact inv_mul_cancel₀ hAneg.ne
  obtain ⟨γ₀, V, hV, h0V, hγ₀, hγ₀0, -, hroot, -⟩ :=
    hH.contDiffOn.exists_isOpen_contDiffOn_implicitParameter isOpen_univ (mem_univ _)
      (by simp) hA hH0 ℓ hℓ
  obtain ⟨γ, hγ, -, hγeq⟩ := hγ₀.exists_contDiff_eventuallyEq_of_finiteDimensional
    (hV.mem_nhds h0V)
  have hγ0 : γ 0 = 0 := hγeq.eq_of_nhds.trans hγ₀0
  have hneg0 : fderiv ℝ H 0 (1, 0) < 0 := hA.fderiv.symm ▸ hAneg
  have hcont : Continuous fun z : ℝ × E => fderiv ℝ H z (1, 0) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hemp : ∀ᶠ z : ℝ × E in 𝓝 0,
      e.symm (WithLp.toLp 2 z) ∈ O ∧ fderiv ℝ H z (1, 0) < 0 := by
    have hc : ContinuousAt (fun z : ℝ × E => e.symm (WithLp.toLp 2 z)) 0 :=
      (e.symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ E)).continuousAt
    have hmem : O ∈ 𝓝 (e.symm (WithLp.toLp 2 (0 : ℝ × E))) := by
      simpa only [WithLp.toLp_zero, hzero] using hO.mem_nhds hp
    exact (hc.eventually_mem hmem).and (hcont.continuousAt.eventually_lt continuousAt_const hneg0)
  obtain ⟨a, ha, hbox⟩ := Metric.eventually_nhds_iff_ball.mp hemp
  have htend : ∀ᶠ y : E in 𝓝 0, y ∈ V ∧ γ y = γ₀ y ∧ |γ y| < a := by
    filter_upwards [hV.mem_nhds h0V, hγeq,
      hγ.continuous.continuousAt.eventually_mem
        (show Ioo (-a) a ∈ 𝓝 (γ 0) by rw [hγ0]; exact Ioo_mem_nhds (neg_neg_of_pos ha) ha)]
      with y hy hyeq hyI
    exact ⟨hy, hyeq, abs_lt.mpr hyI⟩
  obtain ⟨r, hr, hyr⟩ := Metric.eventually_nhds_iff_ball.mp htend
  refine ⟨e, γ, a, min r a, he, ha, lt_min hr ha, hγ0, hγ, fun z hz => ?_⟩
  rw [TauCeti.mem_normalCylinder] at hz
  have hzE : z.snd ∈ Metric.ball (0 : E) r :=
    mem_ball_zero_iff.mpr (hz.2.2.trans_le (min_le_left _ _))
  have hzEa : ‖z.snd‖ < a := hz.2.2.trans_le (min_le_right _ _)
  have hta (t : ℝ) (ht : t ∈ Ioo (-a) a) : (t, z.snd) ∈ Metric.ball (0 : ℝ × E) a := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨abs_lt.mpr ht, hzEa⟩
  have hzO : e.symm z ∈ O := (hbox _ (hta z.fst ⟨hz.1, hz.2.1⟩)).1
  have hmono : StrictAntiOn (fun t : ℝ => H (t, z.snd)) (Ioo (-a) a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (hH.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    intro t ht
    have hdt : HasDerivAt (fun s : ℝ => (s, z.snd)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z.snd)
    have hd := ((hH.differentiable (by simp) (t, z.snd)).hasFDerivAt.comp_hasDerivAt t hdt).deriv
    simpa only [← hd, Function.comp_def, id_eq] using (hbox _ (hta t (interior_subset ht))).2
  obtain ⟨hyV, hγy, hyabs⟩ := hyr _ hzE
  have hroot' : H (γ z.snd, z.snd) = 0 := by
    rw [hγy]
    have h := (hroot _ hyV).2
    change (A (1, 0))⁻¹ * H (γ₀ z.snd, z.snd) = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hAneg.ne)
  refine ⟨hzO, (hside _ hzO).trans ?_⟩
  change H (z.fst, z.snd) < 0 ↔ _
  rw [← hroot']
  exact hmono.lt_iff_gt ⟨hz.1, hz.2.1⟩ (abs_lt.mp hyabs)

open TauCeti TauCeti.PDE in
/-- Subtract the smooth datum on a bounded patch where a Sobolev cutoff equals one. -/
private theorem scalar_boundary_weak_data {W V : Opens 𝓔} {a f b u A F B : 𝓔 → ℝ}
    {g : 𝓔 → 𝓔} (hu : IsWeakEllipticSolution W a f u g)
    (hV : IsCompact (closure (V : Set 𝓔))) (hA : ContDiff ℝ ∞ A)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hAa : EqOn A a (W ⊓ V : Opens 𝓔)) (hFf : EqOn F f (W ⊓ V : Opens 𝓔))
    (hBb : EqOn B b (W ⊓ V : Opens 𝓔))
    {χ : 𝓔 → ℝ} (hχ : ∀ x ∈ V, χ x = 1) {w : W1p0 volume W 2}
    (hw : (W1p.value (w : W1p volume W 2) : 𝓔 → ℝ) =ᵐ[volume.restrict (W : Set 𝓔)]
      fun x => χ x * (u x - b x)) :
    let Ω := W ⊓ V
    let M := fun x => A x • (1 : Matrix (Fin d) (Fin d) ℝ)
    ∃ (U : W1p volume Ω 2) (G : 𝓔 → ℝ), ContDiff ℝ ∞ G ∧
      (W1p.value U : 𝓔 → ℝ) =ᵐ[volume.restrict (Ω : Set 𝓔)] (fun x => u x - B x) ∧
      (∀ v : W1p0 volume Ω 2, energyFormH1 M 0 0 U (v : W1p volume Ω 2) =
        ∫ x in Ω, G x * W1p.value (v : W1p volume Ω 2) x) ∧
      (∀ ψ : 𝓔 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
        ∃ v : W1p0 volume Ω 2,
          (W1p.value (v : W1p volume Ω 2) : 𝓔 → ℝ) =ᵐ[volume.restrict (Ω : Set 𝓔)]
            fun x => ψ x * W1p.value U x) := by
  dsimp only
  let Ω := W ⊓ V
  let M := fun x => A x • (1 : Matrix (Fin d) (Fin d) ℝ)
  let U := W1p.restrictL (show Ω ≤ W from inf_le_left) (w : W1p volume W 2)
  have hΩV : (Ω : Set 𝓔) ⊆ closure (V : Set 𝓔) := inter_subset_right.trans subset_closure
  have hU : (W1p.value U : 𝓔 → ℝ) =ᵐ[volume.restrict (Ω : Set 𝓔)]
      fun x => u x - B x := by
    filter_upwards [W1p.value_restrictL_ae (show Ω ≤ W from inf_le_left) (w : W1p volume W 2),
      ae_restrict_of_ae_restrict_of_subset (show (Ω : Set 𝓔) ⊆ W from inter_subset_left) hw,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxw hxΩ
    rw [hx, hxw, hχ x hxΩ.2, one_mul, hBb hxΩ]
  obtain ⟨VB, hVB, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) isOpen_univ ((hB.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).contDiffOn)
    hV hΩV (subset_univ _)
  have hsum : (W1p.value (U + VB) : 𝓔 → ℝ) =ᵐ[volume.restrict (Ω : Set 𝓔)] u := by
    filter_upwards [W1p.value_add_ae U VB, hU, hVB] with x hx hxU hxB
    rw [hx, Pi.add_apply, hxU, hxB, sub_add_cancel]
  have hgrad := ((W1p.hasWeakFDerivOn (U + VB)).congr_ae hsum).ae_eq
    (hu.1.1.mono (show Ω ≤ W from inf_le_left))
  have hM : Continuous M := hA.continuous.smul continuous_const
  have hcoeff : MemLp (fun x => energyIntegrand (M x) 0 0) ⊤ (volume.restrict (Ω : Set 𝓔)) :=
    memLp_energyIntegrand_of_continuousOn (mu := volume) (Omega := Ω)
      (hV.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right))
      hM.continuousOn (by simpa only [Pi.zero_apply] using continuousOn_const)
      (by simpa only [Pi.zero_apply] using continuousOn_const)
  have hflux (i : Fin d) : ContDiff ℝ ∞
      (fun x => matrixBilinearForm (M x) (EuclideanSpace.basisFun (Fin d) ℝ i)
        (gradient B x)) := by
    simpa only [M, matrixBilinearForm_smul_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using hA.mul ((hB.gradient_right (m := ∞) (by simp)).inner ℝ
        (contDiff_const (c := EuclideanSpace.basisFun (Fin d) ℝ i)))
  let Q := divMatrixGradient M B
  have hQ : ContDiff ℝ ∞ Q := by
    have hdiff (i : Fin d) : ContDiff ℝ ∞ (fun x =>
        fderiv ℝ (fun y => matrixBilinearForm (M y) (EuclideanSpace.basisFun (Fin d) ℝ i)
          (gradient B y)) x (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
      ((hflux i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    simp only [Q]
    have heq : divMatrixGradient M B = fun x =>
        ∑ i, fderiv ℝ (fun y => matrixBilinearForm (M y) (EuclideanSpace.basisFun (Fin d) ℝ i)
          (gradient B y)) x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
      funext x
      rw [divMatrixGradient_def]
      exact Finset.sum_congr rfl fun i _ =>
        ((hflux i).differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact ContDiff.sum fun i _ => hdiff i
  let G := fun x => F x + Q x
  have hG : ContDiff ℝ ∞ G := hF.add hQ
  have hGLp : MemLp G 2 (volume.restrict (Ω : Set 𝓔)) :=
    hG.continuous.continuousOn.memLp_restrict_of_subset_isCompact hV Ω.isOpen.measurableSet hΩV 2
  refine ⟨U, G, hG, hU, ?_, ?_⟩
  · intro v
    have he := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (b := 0) (c := 0) hcoeff (hGLp.toLp G) U).2 (fun φ => ?_) v
    · exact he.trans (integral_congr_ae (hGLp.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx]))
    have hsol : energyFormH1 M 0 0 (U + VB) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, F x * φ x := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      calc
        _ = ∫ x in Ω, a x * ⟪g x, gradient (φ : 𝓔 → ℝ) x⟫ := by
          apply integral_congr_ae
          filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
            ae_restrict_mem Ω.isOpen.measurableSet] with x hx hφ hxΩ
          have hxg := (InnerProductSpace.toDual ℝ 𝓔).injective hx
          rw [W1p.gradient_ofTestFunctionₗ, hφ, hxg, matrixBilinearForm_smul_one_apply,
            hAa hxΩ]
          congr 1
        _ = ∫ x in Ω, f x * φ x := scalar_weak_equation_on_subdomain inf_le_left hu φ
        _ = _ := setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by rw [hFf hx]
    have hB₁ : ContDiffOn ℝ 1 B Ω := (hB.of_le (by simp)).contDiffOn
    have hgreen := hB₁.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
      (fun i => ((hflux i).of_le (by simp)).contDiffOn) hVB φ
    have hadd := energyFormH1_add_left (b := 0) (c := 0) hcoeff U
      (W1p.ofTestFunctionₗ volume Ω 2 φ) VB
    rw [hadd, hgreen, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hsol
    have hI (q : 𝓔 → ℝ) (hq : Continuous q) :
        Integrable (fun x => φ x * q x) (volume.restrict (Ω : Set 𝓔)) :=
      ((φ.continuous.mul hq).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right).restrict
    calc
      _ = (∫ x in Ω, F x * φ x) + ∫ x in Ω, φ x * Q x := hsol
      _ = ∫ x in Ω, G x * φ x := by
        have hIF : Integrable (fun x => F x * φ x) (volume.restrict (Ω : Set 𝓔)) := by
          simpa only [mul_comm] using hI F hF.continuous
        rw [← integral_add hIF (hI Q hQ.continuous)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [G]; ring)
      _ = _ := integral_congr_ae (hGLp.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  · intro ψ hψ hψc hψs
    exact W1p.exists_w1p0_value_ae_eq_mul_restrictL (U := V) subset_rfl
      (fun η hη hηc _ =>
        W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hη hηc w.property)
      hψ hψc hψs

open TauCeti in
/-- The closure of a flat side contains the nonnegative side of each open patch. -/
private theorem inter_nonneg_subset_closure_flat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {V : Set 𝓔}
    (hV : IsOpen V) :
    V ∩ {x | 0 ≤ (e x).fst} ⊆ closure ({x | 0 < (e x).fst} ∩ V) := by
  let l := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let q : 𝓔 → ℝ := Prod.fst ∘ l ∘ e
  have hqo : IsOpenMap q :=
    isOpenMap_fst.comp (l.toHomeomorph.isOpenMap.comp e.toHomeomorph.isOpenMap)
  have hqc : Continuous q := continuous_fst.comp (l.continuous.comp e.continuous)
  have hcl : closure {x : 𝓔 | 0 < (e x).fst} = {x : 𝓔 | 0 ≤ (e x).fst} := by
    change closure (q ⁻¹' Ioi 0) = q ⁻¹' Ici 0
    rw [← hqo.preimage_closure_eq_closure_preimage hqc, closure_Ioi]
  rw [← hcl, inter_comm {x : 𝓔 | 0 < (e x).fst} V]
  exact hV.inter_closure

open TauCeti in
/-- Seeley's extension in flat rigid coordinates. -/
private theorem exists_contDiff_flat_extension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {V : Opens 𝓔} (hp : e.symm 0 ∈ V)
    {r : 𝓔 → ℝ}
    (hr : ContDiffOn ℝ ∞ r (closure ({x | 0 < (e x).fst} ∩ (V : Set 𝓔)))) :
    ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ), e.symm 0 ∈ J ∧ J ≤ V ∧ ContDiff ℝ ∞ q ∧
      EqOn q r ((J : Set 𝓔) ∩ {x | 0 ≤ (e x).fst}) := by
  let l := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let c : ℝ × E → 𝓔 := e.symm ∘ l.symm
  let c' : 𝓔 → ℝ × E := l ∘ e
  have hc : ContDiff ℝ ∞ c :=
    e.symm.toAffineIsometry.toContinuousAffineMap.contDiff.comp l.symm.contDiff
  have hc' : ContDiff ℝ ∞ c' :=
    l.contDiff.comp e.toAffineIsometry.toContinuousAffineMap.contDiff
  have hc0 : c 0 = e.symm 0 := by simp [c]
  have hcc (x : 𝓔) : c (c' x) = x := by simp [c, c']
  have hc'0 : c' (e.symm 0) = 0 := by simp [c']
  let S := c ⁻¹' (V : Set 𝓔)
  have hS : S ∈ 𝓝 (0 : ℝ × E) :=
    (V.isOpen.preimage hc.continuous).mem_nhds (show c 0 ∈ V from hc0 ▸ hp)
  have hr' : ContDiffOn ℝ ∞ (r ∘ c) (S ∩ HalfSpaceExtension.upperHalfSpace E) :=
    hr.comp hc.contDiffOn fun y hy => inter_nonneg_subset_closure_flat e V.isOpen
      ⟨hy.1, by simpa [c, l] using HalfSpaceExtension.mem_upperHalfSpace.mp hy.2⟩
  obtain ⟨v, δ, hδ, hsub, hv, heq⟩ :=
    HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace hr' hS
  let J : Opens 𝓔 := ⟨c' ⁻¹' ball 0 δ, isOpen_ball.preimage hc'.continuous⟩
  refine ⟨J, v ∘ c', show c' (e.symm 0) ∈ ball 0 δ from hc'0 ▸ mem_ball_self hδ,
    fun x hx => ?_, hv.comp hc', fun x hx => ?_⟩
  · have h := hsub hx
    change c (c' x) ∈ V at h
    rwa [hcc] at h
  · have hm : c' x ∈ HalfSpaceExtension.upperHalfSpace E :=
      HalfSpaceExtension.mem_upperHalfSpace.mpr hx.2
    exact (heq ⟨hx.1, hm⟩).trans (congrArg r (hcc x))

/-- The positive half-space in the given affine coordinates. -/
private def flatHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) : Opens 𝓔 :=
  ⟨{x | 0 < (e x).fst},
    isOpen_Ioi.preimage ((WithLp.fstL 2 ℝ ℝ E).continuous.comp e.continuous)⟩

open TauCeti in
/-- A smooth representative of a local zero-trace function vanishes on the flat face. -/
private theorem eq_zero_of_flat_dirichlet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {V J : Opens 𝓔}
    (hp : e.symm 0 ∈ J) (hJV : J ≤ V)
    {U : W1p volume (flatHalfSpace e ⊓ V) 2} {q : 𝓔 → ℝ} (hq : Continuous q) :
    let H := flatHalfSpace e
    (∀ ψ : 𝓔 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∃ v : W1p0 volume (H ⊓ V) 2,
        W1p.value (v : W1p volume (H ⊓ V) 2) =ᵐ[volume.restrict (H ⊓ V)]
          fun x => ψ x * W1p.value U x) →
    (W1p.value U : 𝓔 → ℝ) =ᵐ[volume.restrict (H ⊓ J : Opens 𝓔)] q →
      q (e.symm 0) = 0 := by
  dsimp only
  let H := flatHalfSpace e
  intro htrace hU
  obtain ⟨χ, hχ, -, hχone, hχc, hχs⟩ :=
    (isCompact_singleton (x := e.symm 0)).exists_contDiff_cutoff_eventuallyEq_one J.isOpen
      (singleton_subset_iff.mpr hp)
  have hχp : χ (e.symm 0) = 1 := mem_of_mem_nhds (hχone _ (mem_singleton _))
  obtain ⟨w, hw⟩ := htrace χ hχ hχc (hχs.trans hJV)
  let wH := W1p0.extendByZeroL (show H ⊓ V ≤ H from inf_le_left) w
  have hχq : (W1p.value (wH : W1p volume H 2) : 𝓔 → ℝ) =ᵐ[volume.restrict (H : Set 𝓔)]
      fun x => χ x * q x := by
    have hw' := (ae_restrict_iff' (H ⊓ V).isOpen.measurableSet).mp hw
    have hu' := (ae_restrict_iff' (H ⊓ J).isOpen.measurableSet).mp hU
    filter_upwards [W1p0.value_extendByZeroL_ae (show H ⊓ V ≤ H from inf_le_left) w,
      ae_restrict_of_ae hw', ae_restrict_of_ae hu', ae_restrict_mem H.isOpen.measurableSet]
      with x hx hwx hux hxH
    by_cases hxV : x ∈ V
    · rw [hx, indicator_of_mem (show x ∈ (H ⊓ V : Opens 𝓔) from ⟨hxH, hxV⟩),
        hwx ⟨hxH, hxV⟩]
      by_cases hxJ : x ∈ J
      · rw [hux ⟨hxH, hxJ⟩]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hxJ (hχs h)), zero_mul, zero_mul]
    · rw [hx, indicator_of_notMem (show x ∉ (H ⊓ V : Opens 𝓔) from fun h => hxV h.2),
        image_eq_zero_of_notMem_tsupport (fun h => hxV (hJV (hχs h))), zero_mul]
  let H' := normalHalfSpace (E := E) 0
  have hHH : (H' : Set _) = e.symm ⁻¹' (H : Set 𝓔) := by
    ext x
    change x ∈ normalHalfSpace (E := E) 0 ↔ 0 < (e (e.symm x)).fst
    rw [mem_normalHalfSpace, e.apply_symm_apply]
  let v := W1p.compAffineIsometryEquivL e.symm hHH (wH : W1p volume H 2)
  have hv0 := W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.symm hHH wH.property
  let f : WithLp 2 (ℝ × E) → ℝ := fun x => χ (e.symm x) * q (e.symm x)
  have hf : Continuous f := (hχ.continuous.comp e.symm.continuous).mul (hq.comp e.symm.continuous)
  have hfv : (W1p.value v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (H' : Set _)] f := by
    refine (W1p.value_compAffineIsometryEquivL_ae e.symm hHH _).trans ?_
    have he := e.symm.measurePreserving.quasiMeasurePreserving.ae
      ((ae_restrict_iff' H.isOpen.measurableSet).mp hχq)
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem H'.isOpen.measurableSet]
      with x hx hxH
    apply hx
    change x ∈ e.symm ⁻¹' (H : Set 𝓔)
    rwa [← hHH]
  have ha := W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top 0
    hf.continuousOn hfv
  have hz := W1p.halfSpaceTrace_eq_zero_of_w1p0 ENNReal.ofNat_ne_top 0 ⟨v, hv0⟩
  have hzero : (fun y : E => f (WithLp.toLp 2 (0, y))) =ᵐ[volume] (0 : E → ℝ) := by
    filter_upwards [ha, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy hy0
    rw [← hy]
    change W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y = 0
    simpa only [hz, Pi.zero_apply] using hy0
  have heq := Measure.eq_of_ae_eq hzero
    (hf.comp ((WithLp.prod_continuous_toLp 2 ℝ E).comp (continuous_const.prodMk continuous_id)))
    continuous_const
  have h0 := congrFun heq (0 : E)
  simpa only [f, show ((0 : ℝ), (0 : E)) = 0 from rfl, WithLp.toLp_zero, hχp, one_mul,
    Pi.zero_apply] using h0

/-- The flat half-space as an affine half-space of the ambient space. -/
private theorem mem_flatHalfSpace_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (x : 𝓔) :
    x ∈ flatHalfSpace e ↔ -(e 0).fst <
      ⟪x, e.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))⟫ := by
  change 0 < (e x).fst ↔ _
  rw [e.fst_apply_eq_inner_add, neg_lt_iff_pos_add, add_comm]

open TauCeti TauCeti.PDE in
/-- Straighten the graph, take every Sobolev order on a flat half-ball from `hflat`, and use
Seeley extension; the zero trace gives the boundary value. The callback `hflat` receives the
flattening chart, its restricted changes of variables, the pulled-back solution `U'` with its
localized zero trace, and a relatively compact patch `K` of the flat chart domain. -/
private theorem exists_contDiff_ae_eq_of_contDiff_graph_of_flat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω V : Opens 𝓔}
    {e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ ∞ γ)
    (hgraph : ∀ z ∈ normalCylinder a r, e.symm z ∈ Ω ↔ γ z.snd < z.fst)
    (hpV : e.symm 0 ∈ V) {U : W1p volume Ω 2}
    (htrace : ∀ ψ : 𝓔 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
      ∃ v : W1p0 volume Ω 2, W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
        fun x => ψ x * W1p.value U x)
    (hflat : ∀ (Φ Ψ : 𝓔 → 𝓔) (S S' : Opens 𝓔) (L : ℝ), (∀ x, Ψ (Φ x) = x) →
      (∀ x, Φ (Ψ x) = x) → ContDiff ℝ ∞ Φ → ContDiff ℝ ∞ Ψ → e.symm 0 ∈ S' →
      Wkp.IsChangeOfVariables 1 S' S Φ L 1 → Wkp.IsChangeOfVariables 1 S S' Ψ L 1 →
      ∀ hΦD : Wkp.IsChangeOfVariables 1 (flatHalfSpace e ⊓ S') (Ω ⊓ S) Φ L 1,
      Wkp.IsChangeOfVariables 1 (Ω ⊓ S) (flatHalfSpace e ⊓ S') Ψ L 1 →
      ∀ U' : W1p volume (flatHalfSpace e ⊓ S') 2,
      U' = hΦD.w1pCompL ENNReal.ofNat_ne_top
        (W1p.restrictL (show Ω ⊓ S ≤ Ω from inf_le_left) U) →
      (∀ ψ : 𝓔 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ S' →
        ∃ v : W1p0 volume (flatHalfSpace e ⊓ S') 2,
          W1p.value (v : W1p volume (flatHalfSpace e ⊓ S') 2)
            =ᵐ[volume.restrict (flatHalfSpace e ⊓ S')] fun x => ψ x * W1p.value U' x) →
      (W1p.value U' : 𝓔 → ℝ) =ᵐ[volume.restrict (flatHalfSpace e ⊓ S')]
        (fun x => W1p.value U (Φ x)) →
      ∀ K : Opens 𝓔, IsCompact (closure (K : Set 𝓔)) → closure (K : Set 𝓔) ⊆ S' →
      ∀ m, ∃ w : Wkp volume (flatHalfSpace e ⊓ S' ⊓ K) 2 m,
        Wkp.value m w =ᵐ[volume.restrict ((flatHalfSpace e ⊓ S' ⊓ K : Opens 𝓔) : Set 𝓔)]
          W1p.value U') :
    ∃ (O : Opens 𝓔) (q : 𝓔 → ℝ), e.symm 0 ∈ O ∧ O ≤ V ∧ ContDiff ℝ ∞ q ∧
      q (e.symm 0) = 0 ∧ (W1p.value U : 𝓔 → ℝ)
        =ᵐ[volume.restrict (Ω ⊓ O : Opens 𝓔)] q := by
  let H := flatHalfSpace e
  let p := e.symm 0
  let F := graphFlattening γ hγ.continuous
  let Φ : 𝓔 → 𝓔 := e.symm ∘ F.symm ∘ e
  let Ψ : 𝓔 → 𝓔 := e.symm ∘ F ∘ e
  have hΨΦ (x : 𝓔) : Ψ (Φ x) = x := by
    simp [Ψ, Φ, -graphFlattening_apply, -graphFlattening_symm_apply]
  have hΦΨ (x : 𝓔) : Φ (Ψ x) = x := by
    simp [Ψ, Φ, -graphFlattening_apply, -graphFlattening_symm_apply]
  have hΨp : Ψ p = p := by simp [Ψ, p, F, hγ0]
  have hΦp : Φ p = p := by simpa only [hΨp] using hΦΨ p
  have he := e.toAffineIsometry.toContinuousAffineMap.contDiff (n := ∞)
  have he' := e.symm.toAffineIsometry.toContinuousAffineMap.contDiff (n := ∞)
  have hΦd : ContDiff ℝ ∞ Φ := he'.comp ((contDiff_graphFlattening_symm hγ).comp he)
  have hΨd : ContDiff ℝ ∞ Ψ := he'.comp ((contDiff_graphFlattening hγ).comp he)
  obtain ⟨A', A, L, hpA, -, hΦA, hΨA, himage⟩ :=
    exists_isChangeOfVariables_of_contDiff (k := 1) le_rfl ha hr hγ0 (hγ.of_le (by simp)) hgraph
  -- Restrict the curved chart to the patch where the zero trace condition is available.
  let T : Opens 𝓔 := ⟨Φ ⁻¹' (V : Set 𝓔), V.isOpen.preimage hΦd.continuous⟩
  let S' := A' ⊓ T
  let S := A ⊓ V
  have hpS' : p ∈ S' := ⟨hΨp ▸ hΨA.mapsTo hpA, show Φ p ∈ V by rw [hΦp]; exact hpV⟩
  have hpS : p ∈ S := ⟨hpA, hpV⟩
  have hmaps : MapsTo Φ (S' : Set 𝓔) S := fun x hx => ⟨hΦA.mapsTo hx.1, hx.2⟩
  have hmaps' : MapsTo Ψ (S : Set 𝓔) S' := fun x hx =>
    ⟨hΨA.mapsTo hx.1, show Φ (Ψ x) ∈ V from (hΦΨ x).symm ▸ hx.2⟩
  have hΦS : Wkp.IsChangeOfVariables 1 S' S Φ L 1 := hΦA.mono_set inf_le_left hmaps
  have hΨS : Wkp.IsChangeOfVariables 1 S S' Ψ L 1 := hΨA.mono_set inf_le_left hmaps'
  have hΦside : MapsTo Φ (H ⊓ S' : Opens 𝓔) (Ω ⊓ S : Opens 𝓔) := fun x hx =>
    ⟨(himage.subset ⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩).1, hmaps hx.2⟩
  have hΨside : MapsTo Ψ (Ω ⊓ S : Opens 𝓔) (H ⊓ S' : Opens 𝓔) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := himage.superset ⟨hx.1, hx.2.1⟩
    have heq : y = Ψ x := (hΨΦ y).symm.trans (congrArg Ψ hyx)
    exact ⟨heq ▸ hy.1, hmaps' hx.2⟩
  let D := H ⊓ S'
  have hΦD : Wkp.IsChangeOfVariables 1 D (Ω ⊓ S) Φ L 1 := hΦS.mono_set inf_le_right hΦside
  have hΨD : Wkp.IsChangeOfVariables 1 (Ω ⊓ S) D Ψ L 1 := hΨS.mono_set inf_le_right hΨside
  let U' := hΦD.w1pCompL ENNReal.ofNat_ne_top (W1p.restrictL inf_le_left U)
  have htrace' (ψ : 𝓔 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ S') :
      ∃ v : W1p0 volume D 2, W1p.value (v : W1p volume D 2) =ᵐ[volume.restrict D]
        fun x => ψ x * W1p.value U' x :=
    hΦD.exists_w1p0_value_ae_eq_mul_value_w1pCompL ENNReal.ofNat_ne_top
      hΦd.continuous.continuousOn hΨd.continuous.continuousOn hΨside (fun x _ => hΨΦ x) hmaps
      (fun χ hχ hχc hχs => htrace χ hχ hχc (hχs.trans inter_subset_right)) ψ hψ hψc hψs
  have hrep : (W1p.value U' : 𝓔 → ℝ) =ᵐ[volume.restrict D] fun x => W1p.value U (Φ x) :=
    (hΦD.value_w1pCompL_ae (mu := volume) (p := 2) ENNReal.ofNat_ne_top
      (W1p.restrictL inf_le_left U)).trans
      (hΦD.ae_comp (W1p.value_restrictL_ae inf_le_left U))
  -- The caller supplies every Sobolev order on a convex half-ball.
  obtain ⟨δ, hδ, hδS'⟩ := nhds_basis_closedBall.mem_iff.mp (S'.isOpen.mem_nhds hpS')
  let K : Opens 𝓔 := ⟨ball p δ, isOpen_ball⟩
  have hpK : p ∈ K := mem_ball_self hδ
  have hclK : closure (K : Set 𝓔) ⊆ closedBall p δ := closure_ball_subset_closedBall
  have hK : IsCompact (closure (K : Set 𝓔)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclK
  have hKS' : K ≤ S' := (subset_closure.trans hclK).trans hδS'
  have hz := hflat Φ Ψ S S' L hΨΦ hΦΨ hΦd hΨd hpS' hΦS hΨS hΦD hΨD U' rfl
    htrace' hrep K hK (hclK.trans hδS')
  have hDK : D ⊓ K = H ⊓ K := by
    change (H ⊓ S') ⊓ K = H ⊓ K
    rw [inf_assoc, inf_eq_right.mpr hKS']
  have hconv : Convex ℝ ((D ⊓ K : Opens 𝓔) : Set 𝓔) := by
    rw [hDK]
    exact (convex_of_halfSpace (mem_flatHalfSpace_iff e)).inter (convex_ball _ _)
  obtain ⟨r₀, hr₀, hUr₀⟩ := hconv.exists_contDiffOn_closure_ae_eq_of_forall_wkp
    (u := (W1p.value U' : 𝓔 → ℝ)) hz
  rw [hDK] at hr₀ hUr₀
  obtain ⟨J, q, hpJ, hJK, hq, hqr⟩ := exists_contDiff_flat_extension e hpK hr₀
  have hUq : (W1p.value U' : 𝓔 → ℝ) =ᵐ[volume.restrict (H ⊓ J : Opens 𝓔)] q := by
    have hsub : (H ⊓ J : Opens 𝓔) ≤ H ⊓ K := inf_le_inf_left _ hJK
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hUr₀,
      ae_restrict_mem (H ⊓ J).isOpen.measurableSet] with x hx hxJ
    exact hx.trans (hqr ⟨hxJ.2, (show 0 < (e x).fst from hxJ.1).le⟩).symm
  have hq0 := eq_zero_of_flat_dirichlet e hpJ (hJK.trans hKS') hq.continuous htrace' hUq
  let O : Opens 𝓔 := S ⊓ ⟨Ψ ⁻¹' (J : Set 𝓔), J.isOpen.preimage hΨd.continuous⟩
  have hΨO : MapsTo Ψ (Ω ⊓ O : Opens 𝓔) (H ⊓ J : Opens 𝓔) := fun x hx =>
    ⟨(hΨside ⟨hx.1, hx.2.1⟩).1, hx.2.2⟩
  have hsub : (H ⊓ J : Opens 𝓔) ≤ D := inf_le_inf_left _ (hJK.trans hKS')
  have hΨDO := hΨD.mono_set (show Ω ⊓ O ≤ Ω ⊓ S from inf_le_inf_left _ inf_le_left) hΨO
  refine ⟨O, q ∘ Ψ, ⟨hpS, show Ψ p ∈ J by rw [hΨp]; exact hpJ⟩,
    inf_le_left.trans inf_le_right, hq.comp hΨd, ?_, ?_⟩
  · change q (Ψ p) = 0
    rw [hΨp]
    exact hq0
  · filter_upwards [hΨDO.ae_comp hUq,
      hΨDO.ae_comp (ae_restrict_of_ae_restrict_of_subset hsub hrep)] with x hx hxe
    exact ((congrArg (W1p.value U : 𝓔 → ℝ) (hΦΨ x)).symm.trans hxe.symm).trans hx

open TauCeti TauCeti.PDE in
/-- Straighten the graph, obtain all Sobolev orders on a fixed patch by the flat scalar
bootstrap, and use Seeley extension. -/
private theorem exists_contDiff_ae_eq_of_contDiff_graph [Nonempty (Fin d)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω V : Opens 𝓔}
    {e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ ∞ γ)
    (hgraph : ∀ z ∈ normalCylinder a r, e.symm z ∈ Ω ↔ γ z.snd < z.fst)
    (hpV : e.symm 0 ∈ V) {M : 𝓔 → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hM : UniformlyEllipticOn (Ω : Set 𝓔) M lam Lam)
    (hMd : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j))
    {G : 𝓔 → ℝ} (hG : ContDiff ℝ ∞ G)
    {U : W1p volume Ω 2}
    (hweak : ∀ v : W1p0 volume Ω 2, energyFormH1 M 0 0 U (v : W1p volume Ω 2) =
      ∫ x in Ω, G x * W1p.value (v : W1p volume Ω 2) x)
    (htrace : ∀ ψ : 𝓔 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
      ∃ v : W1p0 volume Ω 2, W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
        fun x => ψ x * W1p.value U x) :
    ∃ (O : Opens 𝓔) (q : 𝓔 → ℝ), e.symm 0 ∈ O ∧ O ≤ V ∧ ContDiff ℝ ∞ q ∧
      q (e.symm 0) = 0 ∧ (W1p.value U : 𝓔 → ℝ)
        =ᵐ[volume.restrict (Ω ⊓ O : Opens 𝓔)] q := by
  refine exists_contDiff_ae_eq_of_contDiff_graph_of_flat ha hr hγ0 hγ hgraph hpV htrace ?_
  intro Φ Ψ S S' L hΨΦ hΦΨ hΦd hΨd hpS' hΦS hΨS hΦD hΨD U' hU' htrace' _ K hK hKS'
  let H := flatHalfSpace e
  let D := H ⊓ S'
  -- The pulled-back solution solves the pulled-back principal equation on the flat side.
  have hweak' : ∀ v : W1p0 volume D 2,
      energyFormH1 (pullbackPrincipal Φ M) 0 0 U' (v : W1p volume D 2) =
        ∫ x in D, G (Φ x) * W1p.value (v : W1p volume D 2) x := by
    intro v
    rw [hU']
    simpa only [pullbackDrift_zero, pullbackDensity_zero] using
      energyFormH1_w1pCompL_restrictL_eq_setIntegral_comp inf_le_left hΦD hΨD
        (fun x _ => hΨΦ x) (fun x _ => hΦΨ x) hweak v
  have hpc : e.symm 0 ∈ closure (D : Set 𝓔) :=
    inter_nonneg_subset_closure_flat e S'.isOpen ⟨hpS', by simp⟩
  have hDne : (D : Set 𝓔).Nonempty := closure_nonempty_iff.mp ⟨_, hpc⟩
  obtain ⟨lam', Lam', hell⟩ := exists_uniformlyEllipticOn_pullbackPrincipal hΦS hΨS
    (fun x _ => hΨΦ x) (fun x _ => hΦΨ x) inter_subset_right hDne
    (hΦD.mapsTo.mono_right inter_subset_left) hM
  have hA' (i j : Fin d) : ContDiffOn ℝ ∞ (fun x => pullbackPrincipal Φ M x i j) S' :=
    contDiffOn_pullbackPrincipal_apply hΦS hΨS (fun x _ => hΨΦ x) (fun x _ => hΦΨ x)
      subset_rfl hΦS.mapsTo hΦd.contDiffOn (by simpa using hΨd.contDiffOn (s := (S : Set 𝓔)))
      (fun i j => (hMd i j).contDiffOn) i j
  have hDS' : (D : Set 𝓔) ∩ S' = (H : Set 𝓔) ∩ S' := by
    change ((H : Set 𝓔) ∩ (S' : Set 𝓔)) ∩ (S' : Set 𝓔) = _
    rw [inter_assoc, inter_self]
  have hweakTest (φ : TestFunction (D ⊓ S') ℝ ⊤) :
      energyFormH1 (pullbackPrincipal Φ M) 0 0 (W1p.restrictL inf_le_left U')
        (W1p.ofTestFunctionₗ volume (D ⊓ S') 2 φ) = ∫ x in D ⊓ S', G (Φ x) * φ x := by
    refine (energyFormH1_restrictL_eq_setIntegral inf_le_left hweak'
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (integral_congr_ae ?_)
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    rw [hx]
  have hcoerce : ∀ x ∈ (D : Set 𝓔) ∩ S', ∀ v : 𝓔,
      lam' * ‖v‖ ^ 2 ≤ matrixBilinearForm (pullbackPrincipal Φ M x) v v := by
    intro x hx v
    rw [matrixBilinearForm_self]
    exact ((uniformlyEllipticOn_iff.mp hell).2.2 hx.1).1 v
  -- The flat bootstrap gives every Sobolev order on the half-ball.
  have hz := forall_exists_value_eq_value_restrictL_of_halfSpace (mem_flatHalfSpace_iff e) hDS'
    (uniformlyEllipticOn_iff.mp hell).1 hcoerce hA' (hG.comp hΦd).contDiffOn hweakTest
    (fun _ => htrace') hK hKS'
  intro m
  obtain ⟨w, hw⟩ := hz m
  exact ⟨w, hw ▸ W1p.value_restrictL_ae (show D ⊓ K ≤ D from inf_le_left) U'⟩

open TauCeti TauCeti.PDE in
/-- Straighten the graph, pull every Sobolev order of `U` back to a flat half-ball, and use
Seeley extension. -/
private theorem exists_contDiff_ae_eq_of_contDiff_graph_of_forall_wkp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω V : Opens 𝓔}
    {e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ ∞ γ)
    (hgraph : ∀ z ∈ normalCylinder a r, e.symm z ∈ Ω ↔ γ z.snd < z.fst)
    (hpV : e.symm 0 ∈ V) {U : W1p volume Ω 2}
    (hreg : ∀ m, ∃ w : Wkp volume Ω 2 m,
      Wkp.value m w =ᵐ[volume.restrict (Ω : Set 𝓔)] W1p.value U)
    (htrace : ∀ ψ : 𝓔 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
      ∃ v : W1p0 volume Ω 2, W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
        fun x => ψ x * W1p.value U x) :
    ∃ (O : Opens 𝓔) (q : 𝓔 → ℝ), e.symm 0 ∈ O ∧ O ≤ V ∧ ContDiff ℝ ∞ q ∧
      q (e.symm 0) = 0 ∧ (W1p.value U : 𝓔 → ℝ)
        =ᵐ[volume.restrict (Ω ⊓ O : Opens 𝓔)] q := by
  refine exists_contDiff_ae_eq_of_contDiff_graph_of_flat ha hr hγ0 hγ hgraph hpV htrace ?_
  intro Φ Ψ S S' L hΨΦ _ hΦd _ _ hΦS _ hΦD _ U' _ _ hrep K hK hKS' m
  -- Pull the global Sobolev witness back along the smooth flattening chart.
  obtain ⟨w, hw⟩ := hreg m
  have hcl : closure ((flatHalfSpace e ⊓ S' ⊓ K : Opens 𝓔) : Set 𝓔) ⊆
    closure (K : Set 𝓔) :=
    closure_mono inter_subset_right
  obtain ⟨w', hw'⟩ := Wkp.exists_value_ae_eq_comp_of_isCompact_closure (Φ := Φ)
    (U := flatHalfSpace e ⊓ S' ⊓ K) (V := Ω) isOpen_univ hΦd.contDiffOn
    (by exact_mod_cast le_top) (by simp) (fun x _ y _ hxy => by rw [← hΨΦ x, hxy, hΨΦ y])
    (fun x hx h0 => by
      have h1 := hΦS.le_abs_det x (hKS' (hcl hx))
      rw [h0, abs_zero] at h1
      exact absurd h1 (by norm_num))
    (hK.of_isClosed_subset isClosed_closure hcl) (subset_univ _)
    (fun x hx => (hΦD.mapsTo hx.1).1) hw
  exact ⟨w', hw'.trans (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset
    (show (flatHalfSpace e ⊓ S' ⊓ K : Opens 𝓔) ≤ flatHalfSpace e ⊓ S' from inf_le_left)
      hrep))⟩

/-- A nonzero gradient gives a unit direction in which the function strictly decreases. -/
private theorem exists_unit_fderiv_neg {ψ : 𝓔 → ℝ} {p : 𝓔}
  (hψnz : gradient ψ p ≠ 0) :
    ∃ ν : 𝓔, ‖ν‖ = 1 ∧ fderiv ℝ ψ p ν < 0 := by
  have hnorm : 0 < ‖gradient ψ p‖ := norm_pos_iff.mpr hψnz
  refine ⟨-(‖gradient ψ p‖⁻¹ • gradient ψ p), ?_, ?_⟩
  · rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hnorm.le, inv_mul_cancel₀ hnorm.ne']
  · rw [← inner_gradient_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (mul_pos (inv_pos.mpr hnorm) (sq_pos_of_pos hnorm))

/-- Two continuous local extensions of one function from the open side `W` agree at every
point of the closure of `W` in their common patch. -/
private theorem eq_of_eqOn_open_side {W J J' : Set 𝓔} (hJ : IsOpen J) (hJ' : IsOpen J')
    {q q' v : 𝓔 → ℝ} (hq : Continuous q) (hq' : Continuous q')
    (he : EqOn q v (W ∩ J)) (he' : EqOn q' v (W ∩ J')) {x : 𝓔}
    (hx : x ∈ J) (hx' : x ∈ J') (hxW : x ∈ closure W) : q x = q' x :=
  EqOn.of_subset_closure (s := (J ∩ J') ∩ W)
    (fun _ hy => (he ⟨hy.2, hy.1.1⟩).trans (he' ⟨hy.2, hy.1.2⟩).symm)
    hq.continuousOn hq'.continuousOn (inter_subset_inter_right _ subset_closure)
    (hJ.inter hJ').inter_closure ⟨⟨hx, hx'⟩, hxW⟩

open TauCeti TauCeti.PDE in
/-- Local boundary representatives of a scalar weak solution with smooth Dirichlet data. -/
private theorem scalar_exists_local_boundary_representative {W : Opens 𝓔} {Γ : Set 𝓔}
    {p : 𝓔} (hpΓ : p ∈ Γ) (hpW : p ∈ frontier (W : Set 𝓔))
    {O : Set 𝓔} (hO : IsOpen O) (hpO : p ∈ O) {ψ : 𝓔 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψnz : gradient ψ p ≠ 0) (hside : ∀ x ∈ O, x ∈ W ↔ ψ x < 0)
    {a f b u : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (haΓ : SmoothUpTo a (W : Set 𝓔) Γ) (hfΓ : SmoothUpTo f (W : Set 𝓔) Γ)
    (hbΓ : SmoothUpTo b (W : Set 𝓔) Γ)
    (hpos : ∃ U ∈ 𝓝 p, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U ∩ (W : Set 𝓔), c ≤ a x)
    (hu : IsWeakEllipticSolution W a f u g) (htrace : HasLocalDirichletData W Γ u b) :
    ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ), p ∈ J ∧ ContDiff ℝ ∞ q ∧ q p = b p ∧
      q =ᵐ[volume.restrict (W ⊓ J : Opens 𝓔)] u := by
  have hd : Nonempty (Fin d) := by
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · let _ := h
      exact (hψnz (Subsingleton.elim _ _)).elim
    · exact h
  have hpcl : p ∈ closure (W : Set 𝓔) := hpW.1
  have hpnW : p ∉ (W : Set 𝓔) := by simpa only [W.isOpen.interior_eq] using hpW.2
  have hψp : ψ p = 0 := by
    have hψle : ψ p ≤ 0 := (closure_minimal (s := O ∩ (W : Set 𝓔))
      (t := ψ ⁻¹' Iic 0) (fun x hx => ((hside x hx.1).mp hx.2).le)
      (isClosed_Iic.preimage hψ.continuous)) (hO.inter_closure ⟨hpO, hpcl⟩)
    exact le_antisymm hψle (le_of_not_gt (fun h => hpnW ((hside p hpO).mpr h)))
  obtain ⟨ν, hν, hνneg⟩ := exists_unit_fderiv_neg hψnz
  obtain ⟨Oa, hOa, hpa, a₀, ha₀, heqa⟩ := haΓ p hpΓ
  obtain ⟨Of, hOf, hpf, f₀, hf₀, heqf⟩ := hfΓ p hpΓ
  obtain ⟨Ob, hOb, hpb, b₀, hb₀, heqb⟩ := hbΓ p hpΓ
  obtain ⟨A, hA, -, hAA⟩ := ha₀.exists_contDiff_eventuallyEq_of_finiteDimensional
    (hOa.mem_nhds hpa)
  obtain ⟨F, hF, -, hFF⟩ := hf₀.exists_contDiff_eventuallyEq_of_finiteDimensional
    (hOf.mem_nhds hpf)
  obtain ⟨B, hB, -, hBB⟩ := hb₀.exists_contDiff_eventuallyEq_of_finiteDimensional
    (hOb.mem_nhds hpb)
  obtain ⟨U, hU, c, hc, hlow⟩ := hpos
  obtain ⟨Ot, hOt, hpt, hwtrace⟩ := htrace p hpΓ
  have hpatch : ∀ᶠ x in 𝓝 p, x ∈ O ∧ x ∈ Ot ∧ x ∈ U ∧
    x ∈ Oa ∧ x ∈ Of ∧ x ∈ Ob ∧
      A x = a₀ x ∧ F x = f₀ x ∧ B x = b₀ x := by
    filter_upwards [hO.mem_nhds hpO, hOt.mem_nhds hpt, hU, hOa.mem_nhds hpa,
      hOf.mem_nhds hpf, hOb.mem_nhds hpb, hAA, hFF, hBB] with x ho ht hu ha hf hb ea ef eb
    exact ⟨ho, ht, hu, ha, hf, hb, ea, ef, eb⟩
  obtain ⟨P, hPsub, hP, hpP⟩ := _root_.mem_nhds_iff.mp hpatch
  obtain ⟨χ, hχ, -, hχone, hχc, hχs⟩ :=
    (isCompact_singleton (x := p)).exists_contDiff_cutoff_eventuallyEq_one hP
      (singleton_subset_iff.mpr hpP)
  obtain ⟨w, hw⟩ := hwtrace χ hχ hχc (hχs.trans (fun _ hx => (hPsub hx).2.1))
  obtain ⟨R, hR, hRP⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hP.mem_nhds hpP) (hχone p (mem_singleton p)))
  let V : Opens 𝓔 := ⟨ball p R, isOpen_ball⟩
  have hpV : p ∈ V := mem_ball_self hR
  have hVP : (V : Set 𝓔) ⊆ P := fun x hx => (hRP (ball_subset_closedBall hx)).1
  have hχV (x : 𝓔) (hx : x ∈ V) : χ x = 1 := (hRP (ball_subset_closedBall hx)).2
  have hV : IsCompact (closure (V : Set 𝓔)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  let Ω := W ⊓ V
  have hAa : EqOn A a (Ω : Set 𝓔) := fun x hx => by
    obtain ⟨_, _, _, ha, _, _, he, _, _⟩ := hPsub (hVP hx.2)
    exact he.trans (heqa ⟨ha, Or.inl hx.1⟩)
  have hFf : EqOn F f (Ω : Set 𝓔) := fun x hx => by
    obtain ⟨_, _, _, _, hf, _, _, he, _⟩ := hPsub (hVP hx.2)
    exact he.trans (heqf ⟨hf, Or.inl hx.1⟩)
  have hBb : EqOn B b (Ω : Set 𝓔) := fun x hx => by
    obtain ⟨_, _, _, _, _, hb, _, _, he⟩ := hPsub (hVP hx.2)
    exact he.trans (heqb ⟨hb, Or.inl hx.1⟩)
  have hBp : B p = b p := hBB.eq_of_nhds.trans (heqb ⟨hpb, Or.inr hpΓ⟩)
  obtain ⟨U₀, G, hG, hU₀, hweak, hzero⟩ :=
    scalar_boundary_weak_data hu hV hA hF hB hAa hFf hBb hχV hw
  obtain ⟨y, _, hmax⟩ := hV.exists_isMaxOn ⟨p, subset_closure hpV⟩
    hA.continuous.continuousOn
  have hell : UniformlyEllipticOn (Ω : Set 𝓔)
      (fun x => A x • (1 : Matrix (Fin d) (Fin d) ℝ)) c (max c (A y)) := by
    refine uniformlyEllipticOn_smul_one _ A hc (le_max_left _ _) (fun {x} hx => ⟨?_, ?_⟩)
    · rw [hAa hx]
      exact hlow x ⟨(hPsub (hVP hx.2)).2.2.1, hx.1⟩
    · exact (hmax (subset_closure hx.2)).trans (le_max_right _ _)
  have hs (x : 𝓔) (hx : x ∈ V) : x ∈ Ω ↔ ψ x < 0 :=
    ⟨fun hx' => (hside x (hPsub (hVP hx)).1).mp hx'.1,
      fun h => ⟨(hside x (hPsub (hVP hx)).1).mpr h, hx⟩⟩
  obtain ⟨e, γ, h, r, he, hh, hr, hγ0, hγ, hgraph⟩ :=
    exists_contDiff_graph_of_defining_function V.isOpen hpV hψ hψp hν hνneg hs
  have hep : e.symm 0 = p := by rw [← he, e.symm_apply_apply]
  obtain ⟨J, q, hpJ, hJV, hq, hq0, hqU⟩ := exists_contDiff_ae_eq_of_contDiff_graph (d := d)
    hh hr hγ0 hγ (fun z hz => (hgraph z hz).2) (hep.symm ▸ hpV) hell
    (fun i j => hA.mul (contDiff_const (c := (1 : Matrix (Fin d) (Fin d) ℝ) i j)))
    hG hweak hzero
  have hsub : W ⊓ J ≤ Ω ⊓ J := fun _ hx => ⟨⟨hx.1, hJV hx.2⟩, hx.2⟩
  refine ⟨J, fun x => q x + B x, hep ▸ hpJ, hq.add hB, ?_, ?_⟩
  · change q p + B p = b p
    rw [← hep, hq0, hep, zero_add, hBp]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hqU,
      ae_restrict_of_ae_restrict_of_subset (hsub.trans inf_le_left) hU₀] with x hx hxU
    rw [← hx, hxU, sub_add_cancel]

/-- A weak solution of `-div (a • ∇u) = f` on `W` with local Dirichlet data `b` on a smooth
boundary portion `Γ` has a representative smooth up to `Γ` from within `W` and equal to `b`
on `Γ`. The coefficient `a` is positive on `W` and locally bounded away from zero near `Γ`.
The coefficient, forcing, and boundary data are smooth up to `Γ`, and `a` and `f` are
smooth on `W`. -/
public theorem scalar_elliptic_boundary_regularity
    (W : Opens 𝓔) (Γ : Set 𝓔) (hΓ : Γ ⊆ frontier (W : Set 𝓔))
    (hbd : ∀ p ∈ Γ, ∃ O : Set 𝓔, IsOpen O ∧ p ∈ O ∧ ∃ ψ : 𝓔 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x ∈ O, gradient ψ x ≠ 0) ∧
      (∀ x ∈ O, (x ∈ W ↔ ψ x < 0)) ∧ (∀ x ∈ O ∩ frontier (W : Set 𝓔), x ∈ Γ))
    (a f b u : 𝓔 → ℝ) (g : 𝓔 → 𝓔) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a W)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (haΓ : SmoothUpTo a (W : Set 𝓔) Γ)
    (hfΓ : SmoothUpTo f (W : Set 𝓔) Γ) (hbΓ : SmoothUpTo b (W : Set 𝓔) Γ)
    (hpos : ∀ x ∈ W, 0 < a x)
    (hposΓ : ∀ p ∈ Γ, ∃ O ∈ 𝓝 p, ∃ c : ℝ,
      0 < c ∧ ∀ x ∈ O ∩ (W : Set 𝓔), c ≤ a x)
    (hu : IsWeakEllipticSolution W a f u g) (htrace : HasLocalDirichletData W Γ u b) :
    ∃ v : 𝓔 → ℝ, v =ᵐ[volume.restrict (W : Set 𝓔)] u ∧
      SmoothUpTo v (W : Set 𝓔) Γ ∧ ∀ x ∈ Γ, v x = b x := by
  classical
  obtain ⟨v₀, hv₀, hv₀u⟩ := scalar_exists_smooth_representative ha hpos hf hu
  have hlocal (p : 𝓔) (hp : p ∈ Γ) : ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ), p ∈ J ∧
      ContDiff ℝ ∞ q ∧ q p = b p ∧ EqOn q v₀ (W ⊓ J : Opens 𝓔) := by
    obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hs, -⟩ := hbd p hp
    obtain ⟨J, q, hpJ, hq, hqp, hqu⟩ := scalar_exists_local_boundary_representative
      hp (hΓ hp) hO hpO hψ (hgrad p hpO) hs haΓ hfΓ hbΓ (hposΓ p hp) hu htrace
    refine ⟨J, q, hpJ, hq, hqp, Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (W ⊓ J).isOpen
      hq.continuous.continuousOn (hv₀.continuousOn.mono inter_subset_left)⟩
    exact hqu.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hv₀u.symm)
  let v := (W : Set 𝓔).piecewise v₀ b
  have hΓW (x : 𝓔) (hx : x ∈ Γ) : x ∉ (W : Set 𝓔) := by
    simpa only [W.isOpen.interior_eq] using (hΓ hx).2
  refine ⟨v, ?_, ?_, fun x hx => piecewise_eq_of_notMem _ _ _ (hΓW x hx)⟩
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet, hv₀u] with x hx he
    exact (piecewise_eq_of_mem _ _ _ hx).trans he
  · intro p hp
    obtain ⟨J, q, hpJ, hq, -, he⟩ := hlocal p hp
    refine ⟨J, J.isOpen, hpJ, q, hq.contDiffOn, fun x hx => ?_⟩
    rcases hx.2 with hxW | hxΓ
    · exact (he ⟨hxW, hx.1⟩).trans (piecewise_eq_of_mem _ _ _ hxW).symm
    · -- Continuity extends agreement from the common interior side to the boundary point.
      obtain ⟨J', q', hxJ', hq', hq'x, he'⟩ := hlocal x hxΓ
      have hxx := eq_of_eqOn_open_side (W := (W : Set 𝓔)) J.isOpen J'.isOpen hq.continuous
        hq'.continuous he he' hx.1 hxJ' (hΓ hxΓ).1
      exact hxx.trans (hq'x.trans (piecewise_eq_of_notMem _ _ _ (hΓW x hxΓ)).symm)

/-- The drift equation in the normalized form `Δ h + ∂_{-b/ε} h = -f/ε`. -/
private theorem laplacian_add_fderiv_eq_of_drift_eq {ε : ℝ} (hε : 0 < ε) {h : 𝓔 → ℝ}
    {x c : 𝓔} {F : ℝ} (heq : -(ε * Δ h x - ⟪c, gradient h x⟫) = F) :
    Δ h x + fderiv ℝ h x (-(ε⁻¹ • c)) = -(ε⁻¹ * F) := by
  rw [map_neg, map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_comm]
  have hεε := mul_inv_cancel₀ hε.ne'
  linear_combination (-ε⁻¹) * heq - Δ h x * hεε

/-- Classical uniqueness for the drift Dirichlet problem on a smooth bounded domain. -/
private theorem eqOn_closure_of_drift_dirichlet [Nontrivial 𝓔] {ε : ℝ} (hε : 0 < ε)
    {W : Opens 𝓔} (hW : IsSmoothBoundedDomain (W : Set 𝓔)) {b : 𝓔 → 𝓔}
    (hb : ContinuousOn b (closure (W : Set 𝓔))) {f u v : 𝓔 → ℝ}
    (hu : ContinuousOn u (closure (W : Set 𝓔))) (hu2 : ContDiffOn ℝ 2 u W)
    (hu0 : ∀ x ∈ frontier (W : Set 𝓔), u x = 0)
    (hueq : ∀ x ∈ W, -(ε * Δ u x - ⟪b x, gradient u x⟫) = f x)
    (hv : ContinuousOn v (closure (W : Set 𝓔))) (hv2 : ContDiffOn ℝ 2 v W)
    (hv0 : ∀ x ∈ frontier (W : Set 𝓔), v x = 0)
    (hveq : ∀ x ∈ W, -(ε * Δ v x - ⟪b x, gradient v x⟫) = f x) :
    EqOn v u (closure (W : Set 𝓔)) := by
  have hK : IsCompact (closure (W : Set 𝓔)) := hW.2.2.1.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb
  have hint : interior (closure (W : Set 𝓔)) ⊆ W := hW.interior_closure.le
  refine TauCeti.eqOn_of_laplacian_add_fderiv_eq_of_eqOn_frontier hK
    (b := fun x => -(ε⁻¹ • b x))
    (β := ε⁻¹ * C) hv hu (fun x hx => hv2.contDiffAt (W.isOpen.mem_nhds (hint hx)))
    (fun x hx => hu2.contDiffAt (W.isOpen.mem_nhds (hint hx))) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    exact mul_le_mul_of_nonneg_left (hC x (interior_subset hx)) (inv_nonneg.2 hε.le)
  · rw [laplacian_add_fderiv_eq_of_drift_eq hε (hveq x (hint hx)),
      laplacian_add_fderiv_eq_of_drift_eq hε (hueq x (hint hx))]
  · have hxW := frontier_closure_subset hx
    rw [hv0 x hxW, hu0 x hxW]

open TauCeti TauCeti.PDE in
/-- A `C²` representative of a weak drift solution satisfies the drift equation pointwise. -/
private theorem drift_eq_of_forall_energyFormH1_eq {ε : ℝ} {W : Opens 𝓔}
    (hWc : IsCompact (closure (W : Set 𝓔))) {b : 𝓔 → 𝓔}
    (hb : ContinuousOn b (closure (W : Set 𝓔))) {f g : 𝓔 → ℝ} (hf : ContinuousOn f W)
    (hg : ContDiffOn ℝ 2 g W) {U : W1p volume W 2}
    (hUg : W1p.value U =ᵐ[volume.restrict (W : Set 𝓔)] g)
    (hU : ∀ φ : TestFunction W ℝ ⊤, energyFormH1
      (fun _ => ε • (1 : Matrix (Fin d) (Fin d) ℝ)) b 0 U
        (W1p.ofTestFunctionₗ volume W 2 φ) =
        ∫ x in W, f x * φ x) :
    ∀ x ∈ W, -(ε * Δ g x - ⟪b x, gradient g x⟫) = f x := by
  let A : Matrix (Fin d) (Fin d) ℝ := ε • 1
  have hA : MemLp (fun _ : 𝓔 => energyIntegrand A 0 0) ⊤ (volume.restrict (W : Set 𝓔)) :=
    memLp_top_const _
  have hbm : MemLp b ⊤ (volume.restrict (W : Set 𝓔)) :=
    hb.memLp_top_restrict_of_subset_isCompact hWc W.isOpen.measurableSet subset_closure
  have hc : MemLp (0 : 𝓔 → ℝ) ⊤ (volume.restrict (W : Set 𝓔)) :=
    memLp_top_const (0 : ℝ)
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn U (hg.of_le one_le_two) hUg
  have hgc : ContinuousOn (gradient g) W := by
    intro x hx
    exact ((hg.contDiffAt (W.isOpen.mem_nhds hx)).gradient_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  let F : 𝓔 → ℝ := fun x => f x - ⟪b x, gradient g x⟫
  have hbg : ContinuousOn (fun x => ⟪b x, gradient g x⟫) W :=
    (hb.mono subset_closure).inner hgc
  have hF : ContinuousOn F W := hf.sub hbg
  have hI (q : 𝓔 → ℝ) (hq : ContinuousOn q W) (φ : TestFunction W ℝ ⊤) :
      Integrable (fun x => q x * φ x) (volume.restrict (W : Set 𝓔)) := by
    have h := φ.integrable_smul (hq.locallyIntegrableOn W.isOpen.measurableSet) (μ := volume)
    simpa only [smul_eq_mul, mul_comm] using h.restrict
  have hweak (φ : TestFunction W ℝ ⊤) :
      energyFormH1 (fun _ => A) 0 0 U (W1p.ofTestFunctionₗ volume W 2 φ) =
        ∫ x in W, F x * φ x := by
    have hsplit := energyFormH1_eq_principal_add_setIntegral hA hbm hc U
      (W1p.ofTestFunctionₗ volume W 2 φ)
    have hI2 : ∫ x in W, (⟪b x, W1p.gradient U x⟫ + (0 : 𝓔 → ℝ) x * W1p.value U x) *
        W1p.value (W1p.ofTestFunctionₗ volume W 2 φ) x =
          ∫ x in W, ⟪b x, gradient g x⟫ * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
        with x hx hφx
      rw [hx, hφx, Pi.zero_apply, zero_mul, add_zero]
    calc
      _ = energyFormH1 (fun _ => A) b 0 U (W1p.ofTestFunctionₗ volume W 2 φ) -
          ∫ x in W, ⟪b x, gradient g x⟫ * φ x := by rw [hsplit, hI2]; ring
      _ = (∫ x in W, f x * φ x) - ∫ x in W, ⟪b x, gradient g x⟫ * φ x := by rw [hU φ]
      _ = _ := by
        rw [← integral_sub (hI f hf φ) (hI _ hbg φ)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only [F]; ring)
  have hpoint := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq (A := A) hg hF hUg hweak
  intro x hx
  have hΔ : divMatrixGradient (fun _ => A) g x = ε * Δ g x := by
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hg hx,
      laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
        (((hg.fderiv_of_isOpen W.isOpen (by norm_num)).differentiableOn
          one_ne_zero).differentiableAt (W.isOpen.mem_nhds hx)), Finset.mul_sum]
    simp [A, Matrix.smul_apply, Matrix.one_apply]
  have h := hpoint x hx
  rw [hΔ] at h
  simp only [F] at h
  linarith

/-- A `C¹` graph chart of `W` is a `C^∞` graph chart after shrinking its tangential radius,
when `W` has a smooth defining function near the base point: the defining function vanishes on
the `C¹` graph, which is therefore its smooth implicit graph. -/
private theorem exists_contDiff_graph_of_graph_chart {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W V : Set 𝓔}
    {φ : 𝓔 → ℝ} {p : 𝓔}
    (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {ψ : E → ℝ} {a b : ℝ}
    (he : e p = 0) (ha : 0 < a)
    (hb : 0 < b) (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ 1 ψ 0)
    (hgraph : ∀ z ∈ TauCeti.normalCylinder a b, (e.symm z ∈ W ↔ ψ z.snd < z.fst))
    (hV : IsOpen V) (hpV : p ∈ V) (hφ : ContDiff ℝ ∞ φ) (hφp : φ p = 0)
    (hder : fderiv ℝ φ p ≠ 0) (hside : ∀ y ∈ V, (y ∈ W ↔ φ y < 0)) :
    ∃ (γ : E → ℝ) (r : ℝ), 0 < r ∧ γ 0 = 0 ∧ ContDiff ℝ ∞ γ ∧
      ∀ z ∈ TauCeti.normalCylinder a r, (e.symm z ∈ W ↔ γ z.snd < z.fst) := by
  -- The defining function in chart coordinates, with the normal coordinate second.
  let Q : E × ℝ →L[ℝ] WithLp 2 (ℝ × E) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm :
      ℝ × E →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      (ContinuousLinearEquiv.prodComm ℝ E ℝ : E × ℝ →L[ℝ] ℝ × E)
  let T := e.symm.toAffineIsometry.toContinuousAffineMap
  have hQ (y : E) (t : ℝ) : Q (y, t) = WithLp.toLp 2 (t, y) := rfl
  have hT0 : T (Q 0) = p := by
    change e.symm 0 = p
    rw [← he, e.symm_apply_apply]
  let L := fderiv ℝ φ p
  let M : E × ℝ →L[ℝ] ℝ := L ∘L T.contLinear ∘L Q
  let H : E × ℝ → ℝ := fun q => φ (T (Q q))
  have hH : ContDiff ℝ ∞ H := hφ.comp (T.contDiff.comp Q.contDiff)
  have hH0 : H 0 = 0 := by
    change φ (T (Q 0)) = 0
    rw [hT0, hφp]
  have hM : HasFDerivAt H M 0 := by
    have hφd : HasFDerivAt φ L (T (Q 0)) := by
      rw [hT0]; exact (hφ.differentiable (by simp) p).hasFDerivAt
    have hTQ : HasFDerivAt (fun q => T (Q q)) (T.contLinear ∘L Q) 0 :=
      T.hasFDerivAt.comp 0 Q.hasFDerivAt
    exact HasFDerivAt.comp (x := (0 : E × ℝ)) (f := fun q => T (Q q)) hφd hTQ
  -- A sup-norm ball of `E × ℝ` lies in the cylinder and in the defining patch.
  have hS : {q : E × ℝ | Q q ∈ TauCeti.normalCylinder a b ∧ T (Q q) ∈ V} ∈ 𝓝 0 := by
    have h1 : TauCeti.normalCylinder (E := E) a b ∈ 𝓝 (Q 0) :=
      (TauCeti.isOpen_normalCylinder a b).mem_nhds (by simp [Q, ha, hb])
    have h2 : V ∈ 𝓝 (T (Q 0)) := hT0 ▸ hV.mem_nhds hpV
    exact Filter.inter_mem (Q.continuous.continuousAt.preimage_mem_nhds h1)
      ((T.continuous.comp Q.continuous).continuousAt.preimage_mem_nhds h2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  have hneg {y : E} {t : ℝ} (hy : ‖y‖ < δ) (ht : |t| < δ) :
    (H (y, t) < 0 ↔ ψ y < t) := by
    have hmem : (y, t) ∈ ball (0 : E × ℝ) δ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      exact ⟨hy, ht⟩
    obtain ⟨hc, hv⟩ := hball hmem
    exact (hside _ hv).symm.trans (hgraph _ hc)
  -- The defining function vanishes on the `C¹` graph.
  have hzero : ∀ᶠ y in 𝓝 (0 : E), H (y, ψ y) = 0 := by
    have hψc : ∀ᶠ y in 𝓝 (0 : E), |ψ y| < δ := by
      have := hψ.continuousAt.eventually (Metric.ball_mem_nhds (ψ 0) hδ)
      simpa only [hψ0, mem_ball, Real.dist_eq, sub_zero] using this
    filter_upwards [hψc, Metric.ball_mem_nhds (0 : E) hδ] with y hyψ hyδ
    rw [mem_ball_zero_iff] at hyδ
    refine le_antisymm ?_ (not_lt.1 fun h => lt_irrefl _ ((hneg hyδ hyψ).1 h))
    have htend : Tendsto (fun t => H (y, t)) (𝓝[>] (ψ y)) (𝓝 (H (y, ψ y))) :=
      ((hH.continuous.comp (continuous_const.prodMk continuous_id)).tendsto _).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_lt.1 hyψ).2] with t ht
    exact ((hneg hyδ (abs_lt.2 ⟨(abs_lt.1 hyψ).1.trans ht.1, ht.2⟩)).2 ht.1).le
  -- Hence the defining function is transversal to the normal axis.
  have hgr (y : E) : M (y, fderiv ℝ ψ 0 y) = 0 := by
    have hG : HasFDerivAt H M (0, ψ 0) := by rw [hψ0]; exact hM
    have hgraphd := HasFDerivAt.comp (x := (0 : E)) (g := H) (f := fun y : E => (y, ψ y)) hG
      ((hasFDerivAt_id 0).prodMk (hψ.differentiableAt one_ne_zero).hasFDerivAt)
    have hM0 := hgraphd.unique ((hasFDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq hzero)
    simpa using congrArg (fun A : E →L[ℝ] ℝ => A y) hM0
  have hM01 : M (0, 1) ≠ 0 := by
    intro hc
    apply hder
    refine ContinuousLinearMap.ext fun x => ?_
    have hdecomp (q : E × ℝ) : M q = (q.2 - fderiv ℝ ψ 0 q.1) * M (0, 1) := by
      have hq : q = (q.2 - fderiv ℝ ψ 0 q.1) • ((0 : E), (1 : ℝ)) +
        (q.1, fderiv ℝ ψ 0 q.1) := by
        ext <;> simp
      conv_lhs => rw [hq]
      rw [map_add, map_smul, hgr, add_zero, smul_eq_mul]
    let w := e.symm.linearIsometryEquiv.symm x
    have hx : L x = M (w.snd, w.fst) := by
      change L x = L (e.symm.linearIsometryEquiv w)
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [zero_apply, hx, hdecomp, hc, mul_zero]
  -- The smooth implicit graph of the defining function agrees with the `C¹` graph near `0`.
  have hi : (fderiv ℝ H 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hM.fderiv, ContinuousLinearMap.isInvertible_iff_ne_zero]
    intro h0
    apply hM01
    simpa using congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h0
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨U, hU, h0U, hsmooth⟩ :=
    hH.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (mem_univ 0) hn hi
  have hiff := (hH.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (mem_univ (0 : E × ℝ)))
    ).eventually_apply_eq_iff_implicitFunction hn hi
  obtain ⟨γ, hγ, -, hγeq⟩ := hsmooth.exists_contDiff_eventuallyEq_of_finiteDimensional
    (hU.mem_nhds h0U)
  have hlim : Tendsto (fun y : E => (y, ψ y)) (𝓝 0) (𝓝 (0 : E × ℝ)) := by
    have h := tendsto_id.prodMk_nhds hψ.continuousAt.tendsto
    rwa [hψ0] at h
  have hagree : ∀ᶠ y in 𝓝 (0 : E), γ y = ψ y := by
    filter_upwards [hγeq, hzero, hlim.eventually hiff] with y hy hz hyi
    rw [hy]
    exact hyi.1 (hz.trans hH0.symm)
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hagree
  refine ⟨γ, min b r, lt_min hb hr, (hrball 0 (mem_ball_self hr)).trans hψ0, hγ, ?_⟩
  intro z hz
  have hzr : ‖z.snd‖ < r := ((TauCeti.mem_normalCylinder.1 hz).2.2).trans_le (min_le_right _ _)
  rw [hrball _ (mem_ball_zero_iff.2 hzr)]
  exact hgraph z (TauCeti.normalCylinder_mono le_rfl (min_le_left _ _) hz)

/-- A smooth defining function upgrades the `C¹` boundary chart with Euclidean tangential
factor to a smooth chart. -/
private theorem exists_euclidean_graph_chart (hd : 1 ≤ d) {W : Opens 𝓔}
    (hW : IsSmoothBoundedDomain (W : Set 𝓔)) {p : 𝓔} (hp : p ∈ frontier (W : Set 𝓔)) :
    ∃ (e : 𝓔 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
      (γ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (a r : ℝ), e p = 0 ∧ 0 < a ∧ 0 < r ∧
      γ 0 = 0 ∧ ContDiff ℝ ∞ γ ∧
      ∀ z ∈ TauCeti.normalCylinder a r, (e.symm z ∈ W ↔ γ z.snd < z.fst) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e, ψ, a, b, he, ha, hb, hψ0, hψ, hgraph⟩ := hW.exists_contDiffAt_graph hp
  obtain ⟨V, hV, hpV, φ, hφ, hφp, hder, hside⟩ := hW.exists_open_definingFunction hp
  obtain ⟨γ, r, hr, hγ0, hγ, hgraph'⟩ := exists_contDiff_graph_of_graph_chart
    e he ha hb hψ0 hψ
    hgraph hV hpV hφ hφp (hder p hpV) hside
  exact ⟨e, γ, a, r, he, ha, hr, hγ0, hγ, hgraph'⟩

open TauCeti TauCeti.PDE in
/-- In positive dimension, on a smooth bounded domain `W`, the Dirichlet problem
`-(ε Δu - ⟪b, ∇u⟫) = f` with `ε > 0` and zero boundary values has a solution in `H¹₀(W)`
with a representative smooth in `W` and up to the boundary. The drift `b` and forcing `f`
are smooth on an open neighborhood of the closure. The solution is unique on the closure
among solutions that are `C²` in `W` and continuous on the closure. -/
public theorem smooth_dirichlet_solvable (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (W : Opens (EuclideanSpace ℝ (Fin d)))
    (hW : IsSmoothBoundedDomain (W : Set (EuclideanSpace ℝ (Fin d))))
    (N : Set (EuclideanSpace ℝ (Fin d))) (hN : IsOpen N)
    (hcl : closure (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ N)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f N) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn u (closure (W : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u W ∧
      SmoothUpTo u (W : Set (EuclideanSpace ℝ (Fin d)))
        (frontier (W : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin d))), u x = 0) ∧
      (∀ x ∈ W, -(ε * Δ u x - ⟪b x, gradient u x⟫) = f x) ∧
      (∃ w : TauCeti.W1p0 volume W 2,
        (TauCeti.W1p.value (w : TauCeti.W1p volume W 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
            (W : Set (EuclideanSpace ℝ (Fin d)))] u) ∧
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin d)))) →
        ContDiffOn ℝ 2 v W →
        (∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin d))), v x = 0) →
        (∀ x ∈ W, -(ε * Δ v x - ⟪b x, gradient v x⟫) = f x) →
        EqOn v u (closure (W : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let K := closure (W : Set 𝓔)
  have hWb : Bornology.IsBounded (W : Set 𝓔) := hW.2.2.1
  have hKc : IsCompact K := hWb.isCompact_closure
  have hWK : (W : Set 𝓔) ⊆ N := subset_closure.trans hcl
  let No : Opens 𝓔 := ⟨N, hN⟩
  let A : 𝓔 → Matrix (Fin d) (Fin d) ℝ := fun _ => ε • 1
  have hell : UniformlyEllipticOn (W : Set 𝓔) A ε ε :=
    uniformlyEllipticOn_smul_one _ (fun _ => ε) hε le_rfl fun _ _ => ⟨le_rfl, le_rfl⟩
  have hbK : ContinuousOn b K := hb.continuousOn.mono hcl
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hbK
  have hfL : MemLp f 2 (volume.restrict (W : Set 𝓔)) :=
    (hf.continuousOn.mono hcl).memLp_restrict_of_subset_isCompact hKc W.isOpen.measurableSet
      subset_closure 2
  obtain ⟨w, hw, -⟩ := hell.existsUnique_isWeakSolutionDirichlet_of_mass_nonneg (mu := volume)
    (b := b) (c := 0) (beta := C) (gamma := 0) aestronglyMeasurable_const
    ((hb.continuousOn.mono hWK).aestronglyMeasurable W.isOpen.measurableSet)
    aestronglyMeasurable_const (fun x hx => hC x (subset_closure hx)) (fun x _ => by simp)
    (fun x _ => le_rfl) hWb (hfL.toLp f)
  have hweak : ∀ v : W1p0 volume W 2,
      energyFormH1 A b 0 (w : W1p volume W 2) (v : W1p volume W 2) =
        ∫ x in W, f x * W1p.value (v : W1p volume W 2) x := by
    intro v
    refine ((isWeakSolutionDirichlet_iff _ _).1 hw v).trans (integral_congr_ae ?_)
    filter_upwards [hfL.coeFn_toLp] with x hx
    rw [hx]
  have hforce (m : ℕ) : ∃ F : Wkp volume W 2 m,
      (Wkp.value m F : 𝓔 → ℝ) =ᵐ[volume.restrict (W : Set 𝓔)] f :=
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m hN
      (hf.of_le (by exact_mod_cast le_top)) hKc subset_closure hcl
  -- Global `H^{m+2}` regularity up to the smooth boundary, for every `m`.
  have hreg (m : ℕ) : ∃ z : Wkp volume W 2 m,
      Wkp.value m z =ᵐ[volume.restrict (W : Set 𝓔)] W1p.value (w : W1p volume W 2) := by
    obtain ⟨F, hF⟩ := hforce m
    obtain ⟨z, hz⟩ := hell.exists_value_eq_value_of_contDiff_graph
      (E := EuclideanSpace ℝ (Fin (d - 1))) (W := No) hWb m
      (fun x hx => by
        obtain ⟨e, γ, a, r, he, ha, hr, hγ0, hγ, hgraph⟩ :=
          exists_euclidean_graph_chart hd hW hx
        exact ⟨e, γ, a, r, he, ha, hr, hγ0, hγ.of_le (by simp), hgraph⟩)
      hcl (fun i j => contDiffOn_const) (hb.of_le (by exact_mod_cast le_top))
      contDiffOn_const (F := F) w.property fun v => (hweak v).trans (integral_congr_ae
        (hF.mono fun x hx => by dsimp only; rw [hx]))
    exact ⟨Wkp.lowerOrder m (Wkp.lowerOrder (m + 1) z), by
      rw [← Wkp.value_succ, ← Wkp.value_succ, hz]⟩
  -- Interior smoothness and the classical equation.
  obtain ⟨u₀, hu₀, hwu₀⟩ := TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp hreg
  have hu₀eq := drift_eq_of_forall_energyFormH1_eq hKc hbK
    (hf.continuousOn.mono hWK) (hu₀.of_le (by simp)) hwu₀ fun φ =>
      (hweak ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (integral_congr_ae
        ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono fun x hx => by
          dsimp only
          rw [hx]))
  -- Local smooth extensions across the boundary, vanishing there.
  have hlocal (p : 𝓔) (hp : p ∈ frontier (W : Set 𝓔)) :
    ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ),
      p ∈ J ∧ ContDiff ℝ ∞ q ∧ q p = 0 ∧ EqOn q u₀ (W ⊓ J : Opens 𝓔) := by
    obtain ⟨e, γ, a, r, he, ha, hr, hγ0, hγ, hgraph⟩ := exists_euclidean_graph_chart hd hW hp
    have hep : e.symm 0 = p := by rw [← he, e.symm_apply_apply]
    obtain ⟨O, q, hpO, -, hq, hq0, hqU⟩ :=
      exists_contDiff_ae_eq_of_contDiff_graph_of_forall_wkp (V := ⊤) ha hr hγ0 hγ hgraph
        (show e.symm 0 ∈ (⊤ : Opens 𝓔) from trivial) hreg
        fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule
          hψ hψc w.property
    refine ⟨O, q, by rw [← hep]; exact hpO, hq, by rw [← hep]; exact hq0,
      Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (W ⊓ O).isOpen hq.continuous.continuousOn
        (hu₀.continuousOn.mono inter_subset_left)⟩
    exact hqU.symm.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hwu₀)
  let u : 𝓔 → ℝ := (W : Set 𝓔).piecewise u₀ 0
  have hfrW (x : 𝓔) (hx : x ∈ frontier (W : Set 𝓔)) : x ∉ (W : Set 𝓔) := by
    simpa only [W.isOpen.interior_eq] using hx.2
  have hu0 (x : 𝓔) (hx : x ∈ frontier (W : Set 𝓔)) : u x = 0 :=
    piecewise_eq_of_notMem _ _ _ (hfrW x hx)
  have huW (x : 𝓔) (hx : x ∈ W) : u x = u₀ x := piecewise_eq_of_mem _ _ _ hx
  have hext (p : 𝓔) (hp : p ∈ frontier (W : Set 𝓔)) :
    ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ),
      p ∈ J ∧ ContDiff ℝ ∞ q ∧ EqOn q u ((J : Set 𝓔) ∩ K) := by
    obtain ⟨J, q, hpJ, hq, -, he⟩ := hlocal p hp
    refine ⟨J, q, hpJ, hq, fun x hx => ?_⟩
    by_cases hxW : x ∈ (W : Set 𝓔)
    · exact (he ⟨hxW, hx.1⟩).trans (huW x hxW).symm
    · have hxf : x ∈ frontier (W : Set 𝓔) := by
        rw [W.isOpen.frontier_eq]
        exact ⟨hx.2, hxW⟩
      -- Continuity extends agreement from the common interior side to the boundary point.
      obtain ⟨J', q', hxJ', hq', hq'x, he'⟩ := hlocal x hxf
      have hxx := eq_of_eqOn_open_side (W := (W : Set 𝓔)) J.isOpen J'.isOpen hq.continuous
        hq'.continuous he he' hx.1 hxJ' hx.2
      exact hxx.trans (hq'x.trans (hu0 x hxf).symm)
  have hucont : ContinuousOn u K := by
    intro x hx
    by_cases hxW : x ∈ (W : Set 𝓔)
    · have hev : u₀ =ᶠ[𝓝 x] u := by
        filter_upwards [W.isOpen.mem_nhds hxW] with y hy
        exact (huW y hy).symm
      exact ((hu₀.continuousOn.continuousAt (W.isOpen.mem_nhds hxW)).congr
        hev).continuousWithinAt
    · have hxf : x ∈ frontier (W : Set 𝓔) := by
        rw [W.isOpen.frontier_eq]
        exact ⟨hx, hxW⟩
      obtain ⟨J, q, hxJ, hq, he⟩ := hext x hxf
      refine hq.continuous.continuousWithinAt.congr_of_eventuallyEq ?_ (he ⟨hxJ, hx⟩).symm
      filter_upwards [nhdsWithin_le_nhds (J.isOpen.mem_nhds hxJ), self_mem_nhdsWithin]
        with y hyJ hyK
      exact (he ⟨hyJ, hyK⟩).symm
  have hucd : ContDiffOn ℝ (⊤ : ℕ∞) u W := hu₀.congr huW
  have hev (x : 𝓔) (hx : x ∈ W) : u =ᶠ[𝓝 x] u₀ := by
    filter_upwards [W.isOpen.mem_nhds hx] with y hy
    exact huW y hy
  have hueq : ∀ x ∈ W, -(ε * Δ u x - ⟪b x, gradient u x⟫) = f x := by
    intro x hx
    rw [(InnerProductSpace.laplacian_congr_nhds (hev x hx)).eq_of_nhds, (hev x hx).gradient_eq]
    exact hu₀eq x hx
  refine ⟨u, hucont, hucd, fun p hp => ?_, hu0, hueq, ⟨w, ?_⟩, fun v hv hv2 hv0 hveq => ?_⟩
  · obtain ⟨J, q, hpJ, hq, he⟩ := hext p hp
    refine ⟨J, J.isOpen, hpJ, q, hq.contDiffOn, fun x hx => he ⟨hx.1, ?_⟩⟩
    rcases hx.2 with hxW | hxf
    · exact subset_closure hxW
    · exact frontier_subset_closure hxf
  · filter_upwards [hwu₀, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
    rw [hx, huW x hxW]
  · exact eqOn_closure_of_drift_dirichlet hε hW hbK hucont
      (hucd.of_le (by simp)) hu0 hueq hv hv2 hv0 hveq

/-- On a nonempty bounded open set in positive dimension, a `C²` function continuous on the
closure and satisfying `ε Δw - ⟪b, ∇w⟫ ≤ 0` with `ε > 0` attains its minimum on the boundary.
The drift is locally bounded in the open set. Nonnegative boundary values imply nonnegativity
throughout the set. -/
public theorem classical_minimum_principle (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsOpen D) (hne : D.Nonempty)
    (hbounded : Bornology.IsBounded D)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hb : ∀ x ∈ D, ∃ O ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ O ∩ D, ‖b y‖ ≤ C)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ContDiffOn ℝ 2 w D)
    (hc : ContinuousOn w (closure D))
    (hL : ∀ x ∈ D, ε * Δ w x - ⟪b x, gradient w x⟫ ≤ 0) :
    (∃ p ∈ frontier D, ∀ x ∈ closure D, w p ≤ w x) ∧
      ((∀ x ∈ frontier D, 0 ≤ w x) → ∀ x ∈ D, 0 ≤ w x) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hb' : ∀ x ∈ D, ∃ O ∈ 𝓝 x, ∃ C : ℝ,
      ∀ y ∈ O ∩ D, ‖-(ε⁻¹ • b y)‖ ≤ C := by
    intro x hx
    obtain ⟨O, hO, C, hC⟩ := hb x hx
    refine ⟨O, hO, ε⁻¹ * C, fun y hy => ?_⟩
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    exact mul_le_mul_of_nonneg_left (hC y hy) (inv_nonneg.2 hε.le)
  have hL' (x : 𝓔) (hx : x ∈ D) :
      Δ w x + fderiv ℝ w x (-(ε⁻¹ • b x)) ≤ 0 := by
    have heq : Δ w x + fderiv ℝ w x (-(ε⁻¹ • b x)) =
        ε⁻¹ * (ε * Δ w x - ⟪b x, gradient w x⟫) := by
      rw [map_neg, map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_comm]
      have hcancel := inv_mul_cancel₀ hε.ne'
      linear_combination -(Δ w x) * hcancel
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hε.le) (hL x hx)
  have hbound {m : ℝ} (hm : ∀ x ∈ frontier D, m ≤ w x) :
      ∀ x ∈ closure D, m ≤ w x :=
    ge_of_laplacian_add_fderiv_nonpos_of_locally_bounded hD hbounded hb' hw hc hL' hm
  have hfront : (frontier D).Nonempty := nonempty_frontier_iff.2 ⟨hne, fun heq =>
    NormedSpace.unbounded_univ ℝ 𝓔 (heq ▸ hbounded)⟩
  have hcompact : IsCompact (frontier D) :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨p, hp, hpmin⟩ := hcompact.exists_isMinOn hfront (hc.mono frontier_subset_closure)
  exact ⟨⟨p, hp, hbound (fun x hx => hpmin hx)⟩,
    fun hm x hx => hbound hm x (subset_closure hx)⟩

end EyringKramer.Poisson

end
