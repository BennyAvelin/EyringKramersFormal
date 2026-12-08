/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Poisson.Objects
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Multiwell.Analytic.SobolevEmbedding
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import EyringKramer.Multiwell.Analytic.ExteriorIntervals
import EyringKramer.Multiwell.Analytic.ExteriorWeakEquation
import EyringKramer.Multiwell.Analytic.ExteriorLocalization
import EyringKramer.Multiwell.Analytic.ExteriorLocalizationGeometry
import EyringKramer.Multiwell.Foundations.FrozenBridges
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Poisson.Elliptic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Interior and boundary regularity of exterior variational solutions -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped RealInnerProductSpace Laplacian ENNReal

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

/-- Exterior variational solutions have smooth representatives solving the Gibbs equation. -/
theorem exterior_exists_smooth (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (_hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (_hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    let F := closedBallUnion m r univ
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, v =ᵐ[volume.restrict Fᶜ] w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v Fᶜ ∧ ∀ x ∈ Fᶜ, -gibbsGenerator U ε v x = c := by
  classical
  let F := closedBallUnion m r univ
  let W : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Fᶜ, (isCompact_closedBallUnion m r univ).isClosed.isOpen_compl⟩
  have hweak : Poisson.IsWeakEllipticSolution W
      (fun x => (ε : ℝ) * gibbsDensity U ε x) (fun x => c * gibbsDensity U ε x) w g := by
    apply weak_elliptic_exterior hU hw c
    change ∀ φ k, MemWeightedH1ZeroOn U ε Fᶜᶜ φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂(gibbs U ε).restrict Fᶜ
    rw [compl_compl]
    exact he
  by_cases hd : 1 ≤ d
  · obtain ⟨_, _, _, _, _, _, hreg⟩ := scalar_gibbs_interior_estimate hd W U
      hU.contDiffOn ε ε.property.1 ∅ isCompact_empty (empty_subset _) 0
    obtain ⟨v, hvw, hv, hpoint, _⟩ := hreg (fun x => c * gibbsDensity U ε x) w g
      (contDiff_const.mul ((hU.neg.div_const _).exp)).contDiffOn hweak
    refine ⟨v, hvw, hv, fun x hx => ?_⟩
    let a : (EuclideanSpace ℝ (Fin d)) → ℝ := fun y => (ε : ℝ) * gibbsDensity U ε y
    have hU' := (hU.differentiable (by simp) x).hasFDerivAt
    have ha : HasFDerivAt a ((ε : ℝ) • (gibbsDensity U ε x •
        ((ε : ℝ)⁻¹ • -fderiv ℝ U x))) x := by
      simpa only [a, gibbsDensity, div_eq_mul_inv, Pi.neg_apply] using
        ((hU'.neg.mul_const (ε : ℝ)⁻¹).exp).const_mul (ε : ℝ)
    have hDa : fderiv ℝ a x = -(gibbsDensity U ε x) • fderiv ℝ U x := by
      rw [ha.fderiv]
      ext z
      simp only [smul_apply, neg_apply, smul_eq_mul]
      field_simp [ε.property.1.ne']
    have hga : gradient a x = -(gibbsDensity U ε x) • gradient U x := by
      rw [gradient, hDa, map_smul]
      rfl
    have hp := hpoint x hx
    change -(a x * Δ v x + ⟪gradient a x, gradient v x⟫) =
      c * gibbsDensity U ε x at hp
    rw [hga, real_inner_smul_left] at hp
    apply (mul_left_cancel₀ (gibbsDensity_pos U ε x).ne')
    dsimp only [gibbsGenerator, a] at *
    nlinarith only [hp]
  · have hd0 : d = 0 := by omega
    subst d
    have hwconst : w = fun _ => w 0 := funext fun x => congrArg w (Subsingleton.elim x 0)
    refine ⟨w, Filter.EventuallyEq.rfl, ?_, ?_⟩
    · rw [hwconst]
      exact contDiffOn_const
    · intro x hx
      have hW : (W : Set (EuclideanSpace ℝ (Fin 0))) = univ := eq_univ_of_forall fun y => by
        exact (Subsingleton.elim x y) ▸ hx
      have htest := hweak.2 (fun _ => 1) contDiff_const
        (HasCompactSupport.of_compactSpace _) (by rw [hW]; exact subset_univ _)
      simp only [mul_one] at htest
      have hρconst : (fun y : EuclideanSpace ℝ (Fin 0) => c * gibbsDensity U ε y) =
          fun _ => c * gibbsDensity U ε x := funext fun y =>
        congrArg (fun z => c * gibbsDensity U ε z) (Subsingleton.elim y x)
      rw [hρconst, hW] at htest
      have hc0 : c = 0 := by
        simpa [integral_const, measureReal_univ_ne_zero,
          (gibbsDensity_pos U ε x).ne'] using htest.symm
      rw [hwconst, hc0]
      simp [gibbsGenerator]

/-- A smooth function vanishing on a bounded open set's frontier represents a zero-boundary
jet and solves the scalar equation with its smooth divergence as forcing. -/
private theorem smooth_localized_zero_trace (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d))))
    {a H : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hz : ∀ x ∈ frontier (D : Set (EuclideanSpace ℝ (Fin d))), H x = 0) :
    ∃ (f : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (z : TauCeti.W1p0 volume D 2), ContDiff ℝ (⊤ : ℕ∞) f ∧
      TauCeti.W1p.value (z : TauCeti.W1p volume D 2)
        =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] H ∧
      Poisson.IsWeakEllipticSolution D a f
        (TauCeti.W1p.value (z : TauCeti.W1p volume D 2))
        (TauCeti.W1p.gradient (z : TauCeti.W1p volume D 2)) := by
  let M := fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  let f := fun x => -TauCeti.PDE.divMatrixGradient M H x
  have hM (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => M x i j) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => a x * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    exact ha.mul contDiff_const
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (TauCeti.PDE.contDiff_divMatrixGradient
      (fun i j => (hM i j).of_le (by norm_cast))
      (hH.of_le (by norm_cast))).neg
  obtain ⟨v, hv, hvg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) isOpen_univ ((hH.of_le (by simp)).contDiffOn)
    hD.isCompact_closure subset_closure (subset_univ _)
  have hvzero : v ∈ TauCeti.w1p0Submodule volume D 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      hD hH.continuous.continuousOn hz hv
  refine ⟨f, ⟨v, hvzero⟩, hf, hv, ⟨?_, ?_⟩⟩
  · refine ⟨TauCeti.W1p.hasWeakFDerivOn v, fun K _ hKD => ?_⟩
    exact ⟨(Lp.memLp (TauCeti.W1p.value v)).mono_measure
        (Measure.restrict_mono hKD le_rfl),
      (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
        (Measure.restrict_mono hKD le_rfl)⟩
  · intro φ hφ hc hs
    let test : TestFunction D ℝ ⊤ := ⟨φ, hφ, hc, hs⟩
    have hgrad : ContDiff ℝ (⊤ : ℕ∞) (gradient H) := hH.gradient_right (by simp)
    have hflux (i : Fin d) : ContDiffOn ℝ 1
        (fun y => TauCeti.PDE.matrixBilinearForm (M y)
          (EuclideanSpace.basisFun (Fin d) ℝ i) (gradient H y)) D := by
      simpa only [M, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        (ha.mul (hgrad.inner ℝ contDiff_const)).contDiffOn.of_le (by simp)
    have he := TauCeti.PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
      (mu := volume) hflux test
    change (∫ y, TauCeti.PDE.matrixBilinearForm (M y) (gradient φ y) (gradient H y)) =
      -(∫ y, φ y * TauCeti.PDE.divMatrixGradient M H y) at he
    calc
      _ = ∫ y in D, a y * ⟪gradient H y, gradient φ y⟫ := by
        apply integral_congr_ae
        filter_upwards [hvg] with y hy
        rw [hy]
      _ = ∫ y, a y * ⟪gradient H y, gradient φ y⟫ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [TauCeti.gradient_of_notMem_tsupport (fun h => hy (hs h)),
            inner_zero_right, mul_zero]
      _ = -(∫ y, φ y * TauCeti.PDE.divMatrixGradient M H y) := by
        simpa only [M, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using he
      _ = ∫ y, f y * φ y := by rw [← integral_neg]; congr 1; funext y; dsimp [f]; ring
      _ = ∫ y in D, f y * φ y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), mul_zero]).symm

/-- The localized forcing admits a globally smooth representative. -/
private theorem exterior_exists_localized_zero_trace_with_smooth_forcing
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    let F := closedBallUnion m r univ
    ∀ i, ∀ x ∈ frontier (Metric.closedBall (m i) (r i)),
      ∃ (D : Opens (EuclideanSpace ℝ (Fin d)))
        (η b₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (z : TauCeti.W1p0 volume D 2),
        IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))) ∧
        (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ Fᶜ ∧
        (∃ O ∈ 𝓝 x, EqOn η 1 O ∧ EqOn b₀ (fun _ => b i) O ∧
          O ∩ (D : Set (EuclideanSpace ℝ (Fin d))) = O ∩ Fᶜ) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ ContDiff ℝ (⊤ : ℕ∞) b₀ ∧
        ContDiff ℝ (⊤ : ℕ∞) f ∧
        TauCeti.W1p.value (z : TauCeti.W1p volume D 2)
          =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))]
            (fun y => η y * (w y - b₀ y)) ∧
        Poisson.IsWeakEllipticSolution D (fun y => (ε : ℝ) * gibbsDensity U ε y) f
          (TauCeti.W1p.value (z : TauCeti.W1p volume D 2))
          (TauCeti.W1p.gradient (z : TauCeti.W1p volume D 2)) := by
  dsimp only
  classical
  let F := closedBallUnion m r univ
  let W : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Fᶜ, (isCompact_closedBallUnion m r univ).isClosed.isOpen_compl⟩
  let Γ := frontier (W : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨vInt, hvIntw, hvInt, -⟩ :=
    exterior_exists_smooth U hU ε m r hr hF b c hc w g hw hb he
  obtain ⟨L, hL, hcL, hLb⟩ := exists_smooth_ball_lifting m r hF b
  have hbL (i : ι) : w =ᵐ[volume.restrict (Metric.closedBall (m i) (r i))] L := by
    filter_upwards [hb i, ae_restrict_mem Metric.isClosed_closedBall.measurableSet]
      with y hy hyB
    exact hy.trans (Filter.EventuallyEq.eq_of_nhds (hLb i y hyB)).symm
  have htrace : Poisson.HasLocalDirichletData W Γ w L := by
    intro p _
    exact ⟨univ, isOpen_univ, mem_univ p, fun χ hχ hχc _ =>
      ball_lifting_localization_exists_w1p0 U hU m r hr hF ε hw hL hcL hbL W rfl χ hχ hχc⟩
  let a := fun y => (ε : ℝ) * gibbsDensity U ε y
  let f₀ := fun y => c * gibbsDensity U ε y
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (gibbsDensity U ε) := (hU.neg.div_const _).exp
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul hρ
  have hf₀ : ContDiff ℝ (⊤ : ℕ∞) f₀ := contDiff_const.mul hρ
  have hpos (y : EuclideanSpace ℝ (Fin d)) : 0 < a y :=
    mul_pos ε.property.1 (gibbsDensity_pos U ε y)
  have hup (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) s) :
      Poisson.SmoothUpTo s (W : Set (EuclideanSpace ℝ (Fin d))) Γ :=
    fun p _ => ⟨univ, isOpen_univ, mem_univ p, s, hs.contDiffOn, fun _ _ => rfl⟩
  have hlow : ∀ p ∈ Γ, ∃ O ∈ 𝓝 p, ∃ C : ℝ,
      0 < C ∧ ∀ y ∈ O ∩ (W : Set (EuclideanSpace ℝ (Fin d))), C ≤ a y := by
    intro p _
    refine ⟨{y | a p / 2 < a y}, ?_, a p / 2, half_pos (hpos p), fun _ hy => hy.1.le⟩
    exact ha.continuous.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (hpos p)))
  have hcharts : ∀ p ∈ Γ, ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ p ∈ O ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        (∀ y ∈ O, gradient ψ y ≠ 0) ∧ (∀ y ∈ O, y ∈ W ↔ ψ y < 0) ∧
        (∀ y ∈ O ∩ frontier (W : Set (EuclideanSpace ℝ (Fin d))), y ∈ Γ) := by
    intro p hp
    obtain ⟨O, hO, hpO, ψ, hψ, hg, hs⟩ :=
      ball_union_exterior_boundary_charts m r hr hF p hp
    exact ⟨O, hO, hpO, ψ, hψ, hg, hs, fun _ hy => hy.2⟩
  have hweak : Poisson.IsWeakEllipticSolution W a f₀ w g := by
    apply weak_elliptic_exterior hU hw c
    change ∀ φ k, MemWeightedH1ZeroOn U ε Fᶜᶜ φ k →
      gibbsEnergy U ε g k = c * ∫ y, φ y ∂(gibbs U ε).restrict Fᶜ
    rw [compl_compl]
    exact he
  obtain ⟨v, hvw, hvup, hvL⟩ := Poisson.scalar_elliptic_boundary_regularity W Γ
    (Subset.refl _) hcharts a f₀ L w g ha.contDiffOn hf₀.contDiffOn
    (hup a ha) (hup f₀ hf₀) (hup L hL) (fun y _ => hpos y) hlow hweak htrace
  obtain ⟨D, V, hD, hDW, hV, hFV, hVD⟩ := exists_bounded_smooth_ball_exterior m r hr hF
  have hfront : frontier (D : Set (EuclideanSpace ℝ (Fin d))) ∩ V = Γ ∩ V := by
    calc
      _ = frontier ((D : Set (EuclideanSpace ℝ (Fin d))) ∩ V) ∩ V :=
        (frontier_inter_open_inter hV).symm
      _ = frontier (Fᶜ ∩ V) ∩ V := by
        rw [inter_comm (D : Set (EuclideanSpace ℝ (Fin d))) V, hVD, inter_comm V]
      _ = _ := frontier_inter_open_inter hV
  intro i x hx
  have hxB : x ∈ Metric.closedBall (m i) (r i) := by
    have hx' := frontier_subset_closure hx
    rwa [Metric.isClosed_closedBall.closure_eq] at hx'
  have hxF : x ∈ F := mem_closedBallUnion.mpr ⟨i, mem_univ i, hxB⟩
  have hxΓ : x ∈ Γ := ball_frontier_subset_exterior_frontier m r hF i hx
  obtain ⟨O, hO, hxO, q, hq, hqv⟩ := hvup x hxΓ
  -- The boundary germ agrees pointwise with the chosen smooth interior representative.
  have hqInt : EqOn q vInt (O ∩ (W : Set (EuclideanSpace ℝ (Fin d)))) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (hO.inter W.isOpen)
      (hq.continuousOn.mono inter_subset_left) (hvInt.continuousOn.mono inter_subset_right)
    filter_upwards [ae_restrict_mem (hO.inter W.isOpen).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hvw,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hvIntw] with y hy hyv hyi
    exact (hqv ⟨hy.1, Or.inl hy.2⟩).trans (hyv.trans hyi.symm)
  obtain ⟨q', hq', -, hq'q⟩ := hq.exists_contDiff_eventuallyEq_of_finiteDimensional
    (hO.mem_nhds hxO)
  obtain ⟨P, hPsub, hP, hxP⟩ := mem_nhds_iff.mp hq'q
  let K := O ∩ P ∩ V
  have hK : IsOpen K := (hO.inter hP).inter hV
  have hxK : x ∈ K := ⟨⟨hxO, hxP⟩, hFV hxF⟩
  obtain ⟨η, hη, -, hηone, hcη, hηsupp⟩ :=
    (isCompact_singleton (x := x)).exists_contDiff_cutoff_eventuallyEq_one hK
      (singleton_subset_iff.mpr hxK)
  let H := fun y => η y * (q' y - L y)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := hη.mul (hq'.sub hL)
  have hHz : ∀ y ∈ frontier (D : Set (EuclideanSpace ℝ (Fin d))), H y = 0 := by
    intro y hy
    by_cases hys : y ∈ tsupport η
    · have hyK := hηsupp hys
      have hyΓ : y ∈ Γ := ((Set.ext_iff.mp hfront y).mp ⟨hy, hyK.2⟩).1
      have hq'L : q' y = L y :=
        (hPsub hyK.1.2).trans ((hqv ⟨hyK.1.1, Or.inr hyΓ⟩).trans (hvL y hyΓ))
      dsimp only [H]
      rw [hq'L, sub_self, mul_zero]
    · dsimp only [H]
      rw [image_eq_zero_of_notMem_tsupport hys, zero_mul]
  obtain ⟨f, z, hf, hz, hzeq⟩ := smooth_localized_zero_trace D hD.2.1 ha hH hHz
  refine ⟨D, η, L, f, z, hD, hDW, ?_, hη, hcη, hL, hf, ?_, hzeq⟩
  · have hnear := (hηone x (mem_singleton x)).and (hLb i x hxB)
    refine ⟨V ∩ {y | η y = 1 ∧ L y = b i},
      inter_mem (hV.mem_nhds (hFV hxF)) hnear,
      fun y hy => hy.2.1, fun y hy => hy.2.2, ?_⟩
    ext y
    have hvside : y ∈ V → (y ∈ D ↔ y ∈ Fᶜ) := fun hy =>
      ⟨fun h => ((Set.ext_iff.mp hVD y).mp ⟨hy, h⟩).2,
        fun h => ((Set.ext_iff.mp hVD y).mpr ⟨hy, h⟩).2⟩
    exact and_congr_right fun hy => hvside hy.1
  · apply hz.trans
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDW hvIntw,
      ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
    by_cases hys : y ∈ tsupport η
    · have hyK := hηsupp hys
      have hq'w : q' y = w y :=
        (hPsub hyK.1.2).trans ((hqInt ⟨hyK.1.1, hDW hyD⟩).trans hy)
      dsimp only [H]
      rw [hq'w]
    · dsimp only [H]
      rw [image_eq_zero_of_notMem_tsupport hys, zero_mul, zero_mul]

/-- At each prescribed sphere, subtract a smooth lifting and localize to a bounded
smooth exterior domain, obtaining a zero-boundary jet with smooth elliptic forcing. -/
theorem exterior_exists_localized_zero_trace (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    let F := closedBallUnion m r univ
    ∀ i, ∀ x ∈ frontier (Metric.closedBall (m i) (r i)),
      ∃ (D : Opens (EuclideanSpace ℝ (Fin d)))
        (η b₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (z : TauCeti.W1p0 volume D 2),
        IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))) ∧
        (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ Fᶜ ∧
        (∃ O ∈ 𝓝 x, EqOn η 1 O ∧ EqOn b₀ (fun _ => b i) O ∧
          O ∩ (D : Set (EuclideanSpace ℝ (Fin d))) = O ∩ Fᶜ) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ ContDiff ℝ (⊤ : ℕ∞) b₀ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) f (closure (D : Set (EuclideanSpace ℝ (Fin d)))) ∧
        TauCeti.W1p.value (z : TauCeti.W1p volume D 2)
          =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))]
            (fun y => η y * (w y - b₀ y)) ∧
        Poisson.IsWeakEllipticSolution D (fun y => (ε : ℝ) * gibbsDensity U ε y) f
          (TauCeti.W1p.value (z : TauCeti.W1p volume D 2))
          (TauCeti.W1p.gradient (z : TauCeti.W1p volume D 2)) := by
  dsimp only
  intro i x hx
  obtain ⟨D, η, b₀, f, z, hD, hsub, hnear, hη, hηc, hb₀, hf, hz, hweak⟩ :=
    exterior_exists_localized_zero_trace_with_smooth_forcing U hU ε m r hr hF b c hc w g
      hw hb he i x hx
  exact ⟨D, η, b₀, f, z, hD, hsub, hnear, hη, hηc, hb₀, hf.contDiffOn, hz, hweak⟩

-- The implicit-coordinate construction follows BoundedDirichlet's private data extension.
/-- Smooth closure data have ambient extensions in the boundary charts of the localized
exterior domain. -/
private theorem localized_forcing_smooth_up_to
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (closure (D : Set (EuclideanSpace ℝ (Fin d))))) :
    Poisson.SmoothUpTo f D (frontier (D : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro p hp
  obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hside⟩ := hD.2.2 p hp
  let F := -ψ
  let A := fderiv ℝ F p
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hψ.neg
  have hAnonzero : A ≠ 0 := by
    change fderiv ℝ (-ψ) p ≠ 0
    rw [fderiv_neg, neg_ne_zero]
    intro hzero
    exact hgrad p hpO (by simp only [gradient, hzero, map_zero])
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr
    (ContinuousLinearMap.surjective_iff_ne_zero.mpr hAnonzero)
  have hker := A.ker_closedComplemented_of_finiteDimensional_range
  have hstrict : HasStrictFDerivAt F A p :=
    hF.contDiffAt.hasStrictFDerivAt (hF.differentiable (by simp) p).hasFDerivAt (by simp)
  let e := hstrict.implicitToOpenPartialHomeomorphOfComplemented F A hA hker
  let V := O ∩ hstrict.implicitCoordSource hA hker
  let S := e.target ∩ e.symm ⁻¹' V
  have heps : p ∈ e.source :=
    hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hA hker
  have hpV : p ∈ V := ⟨hpO, hstrict.mem_implicitCoordSource hA hker⟩
  have hepS : e p ∈ S := ⟨e.map_source heps, by
    change e.symm (e p) ∈ V
    rwa [e.left_inv heps]⟩
  have hV : IsOpen V := hO.inter (hstrict.isOpen_implicitCoordSource hA hker)
  have hS : IsOpen S := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have heF (x : EuclideanSpace ℝ (Fin d)) : (e x).1 = F x :=
    hstrict.implicitToOpenPartialHomeomorphOfComplemented_fst hA hker x
  have hpos (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ O) :
      x ∈ (D : Set (EuclideanSpace ℝ (Fin d))) ↔ 0 < F x := by
    simpa only [F, Pi.neg_apply, neg_pos] using hside x hx
  have hSpos : MapsTo e.symm (S ∩ (Ioi 0 ×ˢ (univ : Set A.ker))) D := by
    intro y hy
    apply (hpos _ hy.1.2.1).2
    rw [← heF, e.right_inv hy.1.1]
    exact hy.2.1
  have hScl : MapsTo e.symm (S ∩ TauCeti.HalfSpaceExtension.upperHalfSpace A.ker)
      (closure (D : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro y hy
    have hy' : y ∈ closure (Ioi (0 : ℝ) ×ˢ (univ : Set A.ker)) := by
      rw [closure_prod_eq, closure_Ioi, closure_univ]
      exact ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hy.2, mem_univ _⟩
    exact (e.continuousOn_symm y hy.1.1 |>.mono
      (show S ∩ (Ioi 0 ×ˢ (univ : Set A.ker)) ⊆ e.target from fun _ hz => hz.1.1)
      ).mem_closure (hS.inter_closure ⟨hy.1, hy'⟩) hSpos
  have hsymm : ContDiffOn ℝ (⊤ : ℕ∞) e.symm S := by
    intro y hy
    exact (hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem
      hA hker hy.1 hy.2.2 hF.contDiffAt).contDiffWithinAt
  obtain ⟨g, r, hr, _, hg, hge⟩ :=
    TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace
      (hf.comp (hsymm.mono inter_subset_left) hScl) (hS.mem_nhds hepS)
  have he : ContDiff ℝ (⊤ : ℕ∞) e := contDiff_iff_contDiffAt.2 fun _ =>
    hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented hF.contDiffAt hA hker
  let P := (e.source ∩ O) ∩ e ⁻¹' Metric.ball (e p) r
  have hP : IsOpen P := (e.open_source.inter hO).inter
    (Metric.isOpen_ball.preimage he.continuous)
  have hpP : p ∈ P := ⟨⟨heps, hpO⟩, Metric.mem_ball_self hr⟩
  refine ⟨P, hP, hpP, g ∘ e, (hg.comp he).contDiffOn, fun x hx => ?_⟩
  have hxcl : x ∈ closure (D : Set (EuclideanSpace ℝ (Fin d))) :=
    hx.2.elim (fun h => subset_closure h) (fun h => frontier_subset_closure h)
  have hxOcl := hO.inter_closure ⟨hx.1.1.2, hxcl⟩
  have hFx : 0 ≤ F x :=
    closure_minimal (s := O ∩ (D : Set (EuclideanSpace ℝ (Fin d))))
      (fun y hy => ((hpos y hy.1).1 hy.2).le)
      (isClosed_le continuous_const hF.continuous) hxOcl
  have hexH : e x ∈ TauCeti.HalfSpaceExtension.upperHalfSpace A.ker :=
    TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr (by rw [heF]; exact hFx)
  have h := hge ⟨hx.1.2, hexH⟩
  change g (e x) = f (e.symm (e x)) at h
  change g (e x) = f x
  exact h.trans (congrArg f (e.left_inv hx.1.1.1))

/-- At fixed positive noise, an exterior variational solution has a continuous
representative that is smooth up to the prescribed balls and solves the classical equation. -/
theorem exterior_exists_smooth_up_to (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, v =ᵐ[volume] w ∧ Continuous v ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (closedBallUnion m r univ)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo v (closedBallUnion m r univ)ᶜ
        (frontier ((closedBallUnion m r univ)ᶜ)) ∧
      ∀ i, EqOn v (fun _ => b i) (Metric.closedBall (m i) (r i)) ∧
      ∀ x ∈ (closedBallUnion m r univ)ᶜ, -gibbsGenerator U ε v x = c := by
  classical
  let F := closedBallUnion m r univ
  let W := Fᶜ
  let Γ := frontier W
  have hFclosed : IsClosed F := (isCompact_closedBallUnion m r univ).isClosed
  have hW : IsOpen W := hFclosed.isOpen_compl
  have hΓ : Γ = F \ interior F := by
    change frontier Fᶜ = F \ interior F
    rw [frontier_compl, hFclosed.frontier_eq]
  have hΓF : Γ ⊆ F := hΓ.symm ▸ sdiff_subset
  have hball (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ Γ) :
      ∃ i, p ∈ frontier (Metric.closedBall (m i) (r i)) := by
    obtain ⟨i, -, hpi⟩ := mem_closedBallUnion.mp (hΓF hp)
    have hsub : Metric.closedBall (m i) (r i) ⊆ F :=
      fun x hx => mem_closedBallUnion.mpr ⟨i, mem_univ i, hx⟩
    exact ⟨i, subset_closure hpi, fun h => (hΓ ▸ hp).2 (interior_mono hsub h)⟩
  obtain ⟨u, huw, hu, hueq⟩ := exterior_exists_smooth U hU ε m r hr hF b c hc w g hw hb he
  obtain ⟨L, hL, _, hLb⟩ := exists_smooth_ball_lifting m r hF b
  have hLb' (i : ι) : EqOn L (fun _ => b i) (Metric.closedBall (m i) (r i)) :=
    fun p hp => Filter.EventuallyEq.eq_of_nhds (hLb i p hp)
  let v := W.piecewise u L
  have hvu : EqOn v u W := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hvL : EqOn v L F := fun _ hx => piecewise_eq_of_notMem _ _ _ (fun hxW => hxW hx)
  have hvb (i : ι) : EqOn v (fun _ => b i) (Metric.closedBall (m i) (r i)) :=
    fun x hx => (hvL (mem_closedBallUnion.mpr ⟨i, mem_univ i, hx⟩)).trans (hLb' i hx)
  have hvae : v =ᵐ[volume] w := by
    apply ae_of_ae_restrict_of_ae_restrict_compl F
    · have hballs : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ i,
          x ∈ Metric.closedBall (m i) (r i) → w x = b i :=
        ae_all_iff.mpr fun i =>
          (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp (hb i)
      filter_upwards [ae_restrict_of_ae hballs, ae_restrict_mem hFclosed.measurableSet]
        with x h hx
      obtain ⟨i, -, hxi⟩ := mem_closedBallUnion.mp hx
      exact (hvb i hxi).trans (h i hxi).symm
    · filter_upwards [huw, ae_restrict_mem hW.measurableSet] with x h hx
      exact (hvu hx).trans h
  have hvW : ContDiffOn ℝ (⊤ : ℕ∞) v W := hu.congr hvu
  have hvup : Poisson.SmoothUpTo v W Γ := by
    by_cases hdim : d = 1
    · subst d
      obtain ⟨q, hqw, hq, hqup, hqb⟩ :=
        exterior_exists_smooth_up_to_one U hU ε m r hr hF b c hc w g hw hb he
      have hqwa : q =ᵐ[volume.restrict W] w := ae_restrict_of_ae hqw
      have hvwa : v =ᵐ[volume.restrict W] w := ae_restrict_of_ae hvae
      have hqv : EqOn q v W :=
        Measure.eqOn_open_of_ae_eq (hqwa.trans hvwa.symm) hW
          hq.continuousOn hvW.continuousOn
      intro p hp
      obtain ⟨O, hO, hpO, s, hs, hsq⟩ := hqup p hp
      refine ⟨O, hO, hpO, s, hs, fun x hx => (hsq hx).trans ?_⟩
      rcases hx.2 with hxW | hxΓ
      · exact hqv hxW
      · obtain ⟨i, -, hxi⟩ := mem_closedBallUnion.mp (hΓF hxΓ)
        exact (hqb i hxi).trans (hvb i hxi).symm
    intro p hp
    by_cases hd : 1 ≤ d
    · obtain ⟨i, hpi⟩ := hball p hp
      have hpi' : p ∈ Metric.closedBall (m i) (r i) := by
        simpa only [Metric.isClosed_closedBall.closure_eq] using frontier_subset_closure hpi
      obtain ⟨D, η, b₀, f, z, hD, _, ⟨N, hN, hηone, hb₀const, hND⟩, _, _, hb₀, hf, hz,
          hweak⟩ := exterior_exists_localized_zero_trace U hU ε m r hr hF
            b c hc w g hw hb he i p hpi
      let ΓD := frontier (D : Set (EuclideanSpace ℝ (Fin d)))
      have htrace : Poisson.HasLocalDirichletData D ΓD (TauCeti.W1p.value z.val) 0 := by
        intro x _
        refine ⟨univ, isOpen_univ, mem_univ x, fun χ hχ hχc _ => ?_⟩
        simpa only [Pi.zero_apply, sub_zero] using
          TauCeti.W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc z.property
      have hsmooth {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
          Poisson.SmoothUpTo k D ΓD :=
        fun x _ => ⟨univ, isOpen_univ, mem_univ x, k, hk.contDiffOn, fun _ _ => rfl⟩
      obtain ⟨q, hqz, _, hqup, hqzero⟩ := scalar_gibbs_boundary_regularity hd D ΓD Subset.rfl
        hD.2.2 ε ε.property.1 U f 0 (TauCeti.W1p.value z.val) (TauCeti.W1p.gradient z.val)
        hU.contDiffOn (hf.mono subset_closure) (hsmooth hU)
        (localized_forcing_smooth_up_to D hD hf) (hsmooth contDiff_const) hweak htrace
      obtain ⟨O, hOsub, hO, hpO⟩ := mem_nhds_iff.mp
        (inter_mem hN (hLb i p hpi') : N ∩ {y | L y = b i} ∈ 𝓝 p)
      have hside : O ∩ (D : Set (EuclideanSpace ℝ (Fin d))) = O ∩ W := by
        ext x
        refine and_congr_right fun hx => ?_
        exact ⟨fun hxD => ((Set.ext_iff.mp hND x).mp ⟨(hOsub hx).1, hxD⟩).2,
          fun hxW => ((Set.ext_iff.mp hND x).mpr ⟨(hOsub hx).1, hxW⟩).2⟩
      have hfront : ΓD ∩ O = Γ ∩ O := by
        calc
          _ = frontier ((D : Set (EuclideanSpace ℝ (Fin d))) ∩ O) ∩ O :=
            (frontier_inter_open_inter hO).symm
          _ = frontier (W ∩ O) ∩ O := by
            rw [inter_comm (D : Set (EuclideanSpace ℝ (Fin d))) O, hside, inter_comm O W]
          _ = _ := frontier_inter_open_inter hO
      have hpD : p ∈ ΓD := ((Set.ext_iff.mp hfront p).mpr ⟨hp, hpO⟩).1
      obtain ⟨J₀, hJ₀, hpJ₀, s₀, hs₀, hsq₀⟩ := hqup p hpD
      obtain ⟨sExt, hsExt, hcExt, hExt⟩ :=
        hs₀.exists_contDiff_eventuallyEq_of_finiteDimensional (hJ₀.mem_nhds hpJ₀)
      have hSob (k : ℕ) :
          sExt ∈ TemperedDistribution.realSobolevFunctions
            (EuclideanSpace ℝ (Fin d)) (k : ℝ) 2 := by
        apply TemperedDistribution.mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv
          ENNReal.one_lt_two ENNReal.ofNat_ne_top (hsExt.of_le (by simp))
        intro j _
        exact (hsExt.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
          (hcExt.iteratedFDeriv j)
      obtain ⟨s, hsGlobal, hsExtEq⟩ := (localized_sobolev_exists_contDiff hd).2 sExt hSob
      have hssExt : s = sExt :=
        Measure.eq_of_ae_eq hsExtEq hsGlobal.continuous hsExt.continuous
      obtain ⟨K, hKsub, hK, hpK⟩ := mem_nhds_iff.mp hExt
      let J := J₀ ∩ K
      have hJ : IsOpen J := hJ₀.inter hK
      have hpJ : p ∈ J := ⟨hpJ₀, hpK⟩
      have hs : ContDiffOn ℝ (⊤ : ℕ∞) s J := hsGlobal.contDiffOn
      have hsq : EqOn s q (J ∩ ((D : Set (EuclideanSpace ℝ (Fin d))) ∪ ΓD)) := by
        intro x hx
        rw [hssExt, hKsub hx.1.2]
        exact hsq₀ ⟨hx.1.1, hx.2⟩
      let P := O ∩ J
      have hP : IsOpen P := hO.inter hJ
      have hPD : P ∩ (D : Set (EuclideanSpace ℝ (Fin d))) = P ∩ W := by
        rw [inter_right_comm O J, hside, inter_right_comm]
      have hsP : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => s x + b₀ x) P :=
        (hs.mono inter_subset_right).add hb₀.contDiffOn
      have hqv : EqOn (fun x => s x + b₀ x) v (P ∩ W) := by
        apply Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (hP.inter hW)
          (hsP.continuousOn.mono inter_subset_left)
          (hvW.continuousOn.mono inter_subset_right)
        rw [← hPD]
        filter_upwards [ae_restrict_mem (hP.inter D.isOpen).measurableSet,
          ae_restrict_of_ae_restrict_of_subset inter_subset_right (hqz.trans hz),
          ae_restrict_of_ae hvae] with x hx hqxa hvxa
        have hηx := hηone (hOsub hx.1.1).1
        change η x = 1 at hηx
        change s x + b₀ x = v x
        rw [hsq ⟨hx.1.2, Or.inl hx.2⟩, hqxa, hηx, one_mul, sub_add_cancel, hvxa]
      refine ⟨P, hP, ⟨hpO, hpJ⟩, fun x => s x + b₀ x, hsP, fun x hx => ?_⟩
      rcases hx.2 with hxW | hxΓ
      · exact hqv ⟨hx.1, hxW⟩
      · have hxD : x ∈ ΓD := ((Set.ext_iff.mp hfront x).mpr ⟨hxΓ, hx.1.1⟩).1
        have hb₀x : b₀ x = b i := hb₀const (hOsub hx.1.1).1
        change s x + b₀ x = v x
        rw [hsq ⟨hx.1.2, Or.inr hxD⟩, hqzero hxD, Pi.zero_apply, zero_add, hb₀x,
          hvL (hΓF hxΓ)]
        exact (hOsub hx.1.1).2.symm
    · have hd0 : d = 0 := by omega
      subst d
      have hFfull : F = univ := eq_univ_of_forall fun x =>
        (Subsingleton.elim p x) ▸ hΓF hp
      simp only [Γ, W, hFfull, compl_univ, frontier_empty, notMem_empty] at hp
  have hvcl : ContinuousOn v (closure W) := by
    refine continuousOn_of_locally_continuousOn fun p hp => ?_
    by_cases hpW : p ∈ W
    · exact ⟨W, hW, hpW, hvW.continuousOn.mono inter_subset_right⟩
    have hpΓ : p ∈ Γ := ⟨hp, hW.interior_eq.symm ▸ hpW⟩
    obtain ⟨O, hO, hpO, s, hs, hsq⟩ := hvup p hpΓ
    rw [← closure_eq_self_union_frontier] at hsq
    exact ⟨O, hO, hpO, (hs.continuousOn.mono inter_subset_right).congr
      (fun x hx => (hsq ⟨hx.2, hx.1⟩).symm)⟩
  have hvcont : Continuous v := by
    have hcover : closure W ∪ F = univ := by
      apply univ_subset_iff.mp
      rw [← compl_union_self F]
      exact union_subset_union_left F subset_closure
    exact continuousOn_univ.mp (hcover ▸
      hvcl.union_of_isClosed (hL.continuous.continuousOn.congr hvL) isClosed_closure hFclosed)
  refine ⟨v, hvae, hvcont, hvW, hvup, fun i => ⟨hvb i, ?_⟩⟩
  intro x hx
  have hnear := hvu.eventuallyEq_of_mem (hW.mem_nhds hx)
  simpa only [gibbsGenerator, (InnerProductSpace.laplacian_congr_nhds hnear).eq_of_nhds,
    hnear.gradient_eq] using hueq x hx

/-- A variational Poisson solution has a continuous zero extension, smooth up to the
target boundary from the exterior, and satisfies the classical Poisson equation. -/
theorem variational_poisson_exists_classical {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U B ε T g) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, v =ᵐ[volume] T ∧ Continuous v ∧ EqOn v 0 B ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v Bᶜ ∧ EyringKramer.Poisson.SmoothUpTo v Bᶜ (frontier B) ∧
      (∀ x ∈ Bᶜ, -gibbsGenerator U.U ε v x = 1) := by
  obtain ⟨M, radius, hM, hradius, hpair, htarget⟩ := isMinimumBallTarget_iff.mp hB
  have hdata (i : ↥M) :
      ∀ᵐ x ∂volume.restrict (Metric.closedBall i.val (radius i)), T x = 0 := by
    apply (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
    filter_upwards [hT.1.2] with x hx hxi
    apply hx
    rw [htarget]
    exact mem_closedBallUnion.mpr ⟨i, mem_univ i, hxi⟩
  have he : ∀ φ k, MemWeightedH1ZeroOn U.U ε
      (closedBallUnion Subtype.val radius univ) φ k →
      gibbsEnergy U.U ε g k =
        1 * ∫ x, φ x ∂exteriorGibbs U.U ε (closedBallUnion Subtype.val radius univ) := by
    simpa only [← htarget, one_mul] using hT.2
  obtain ⟨v, hvae, hv, hsmooth, hup, hvalues⟩ :=
    exterior_exists_smooth_up_to U.U U.smooth ε Subtype.val radius
      (fun i => (hradius i).2) hpair (fun _ => 0) 1 (Or.inr rfl) T g hT.1.1 hdata he
  refine ⟨v, hvae, hv, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [htarget] at hx
    obtain ⟨i, -, hxi⟩ := mem_closedBallUnion.mp hx
    exact (hvalues i).1 hxi
  · simpa only [← htarget] using hsmooth
  · simpa only [← htarget, frontier_compl] using hup
  · obtain ⟨m, hm⟩ := hM
    simpa only [← htarget] using (hvalues ⟨m, hm⟩).2

/-- The ball committor has a continuous representative with the prescribed values, smooth
up to the exterior boundary and harmonic for the Gibbs generator on the exterior. -/
theorem committor_exists_classical {d : ℕ} (U : MorsePotential d)
    (m : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (hdisj : Disjoint (Metric.closedBall m r) B) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (Metric.closedBall m r) B q g) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, v =ᵐ[volume] q ∧ Continuous v ∧
      EqOn v 1 (Metric.closedBall m r) ∧ EqOn v 0 B ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (Metric.closedBall m r ∪ B)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo v (Metric.closedBall m r ∪ B)ᶜ
        (frontier ((Metric.closedBall m r ∪ B)ᶜ)) ∧
      (∀ x ∈ (Metric.closedBall m r ∪ B)ᶜ, gibbsGenerator U.U ε v x = 0) := by
  obtain ⟨hw, hstart, hzero⟩ := hq.isBallCommittorAdmissible
  have hstationary : ∀ φ k, MemWeightedH1ZeroOn U.U ε
      (Metric.closedBall m r ∪ B) φ k → gibbsEnergy U.U ε g k = 0 := by
    intro φ k hφ
    have hquad : ∀ t : ℝ, 0 ≤ gibbsEnergy U.U ε k k * (t * t) +
        (2 * gibbsEnergy U.U ε g k) * t + 0 := by
      intro t
      have hadm : IsBallCommittorAdmissible U.U ε (Metric.closedBall m r) B
          (q + t • φ) (g + t • k) := by
        refine ⟨⟨hw.1.add (hφ.1.1.const_smul t), hw.2.1.add (hφ.1.2.1.const_smul t),
          hw.2.2.add (hφ.1.2.2.const_smul t)⟩, ?_, ?_⟩
        · filter_upwards [hstart, hφ.2] with x hx hzero hxA
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx hxA,
            hzero (Or.inl hxA), mul_zero, add_zero]
        · filter_upwards [hzero, hφ.2] with x hx hzero hxB
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx hxB,
            hzero (Or.inr hxB), mul_zero, add_zero]
      have henergy := hq.energy_le hadm
      rw [gibbsEnergy_add_add_self U.U ε hw.2.2 (hφ.1.2.2.const_smul t)] at henergy
      have hcross : gibbsEnergy U.U ε g (t • k) = t * gibbsEnergy U.U ε g k := by
        simp only [gibbsEnergy, Pi.smul_apply, inner_smul_right, integral_const_mul]
        ring
      have hself : gibbsEnergy U.U ε (t • k) (t • k) =
          t * t * gibbsEnergy U.U ε k k := by
        simp only [gibbsEnergy, Pi.smul_apply, real_inner_smul_left, inner_smul_right,
          integral_const_mul]
        ring
      rw [hcross, hself] at henergy
      linarith
    have hd := discrim_le_zero hquad
    simp only [discrim, mul_zero, sub_zero, sq_nonpos_iff] at hd
    exact (mul_eq_zero.mp hd).resolve_left two_ne_zero
  obtain ⟨M, radius, _, hradius, hpair, htarget⟩ := isMinimumBallTarget_iff.mp hB
  -- The index `none` is the starting ball, and `some i` ranges over the target balls.
  let centers : Option ↥M → EuclideanSpace ℝ (Fin d) := fun i =>
    i.elim m Subtype.val
  let radii : Option ↥M → ℝ := fun i => i.elim r radius
  let values : Option ↥M → ℝ := fun i => i.elim 1 (fun _ => 0)
  have htargetBall (i : ↥M) : Metric.closedBall i.val (radius i) ⊆ B := by
    rw [htarget]
    exact fun _ hx => mem_closedBallUnion.mpr ⟨i, mem_univ i, hx⟩
  have hunion : closedBallUnion centers radii univ = Metric.closedBall m r ∪ B := by
    rw [htarget]
    simp only [closedBallUnion, mem_univ, iUnion_true, iUnion_option]
    rfl
  have hpos : ∀ i, 0 < radii i := by
    intro i
    cases i with
    | none => exact hr
    | some i => exact (hradius i).2
  have hpair' : Pairwise fun i j =>
      Disjoint (Metric.closedBall (centers i) (radii i))
        (Metric.closedBall (centers j) (radii j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hdisj.mono_right (htargetBall j)
    | some i =>
      cases j with
      | none => exact hdisj.symm.mono_left (htargetBall i)
      | some j => exact hpair (fun h => hij (congrArg some h))
  have hdata (i : Option ↥M) :
      ∀ᵐ x ∂volume.restrict (Metric.closedBall (centers i) (radii i)), q x = values i := by
    apply (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
    cases i with
    | none => exact hstart
    | some i => exact hzero.mono fun _ hx hi => hx (htargetBall i hi)
  obtain ⟨v, hvae, hv, hsmooth, hup, hvalues⟩ :=
    exterior_exists_smooth_up_to U.U U.smooth ε centers radii hpos hpair'
      values 0 (Or.inl rfl) q g hw hdata (by simpa only [hunion, zero_mul] using hstationary)
  refine ⟨v, hvae, hv, (hvalues none).1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [htarget] at hx
    obtain ⟨i, -, hxi⟩ := mem_closedBallUnion.mp hx
    exact (hvalues (some i)).1 hxi
  · simpa only [hunion] using hsmooth
  · simpa only [hunion] using hup
  · intro x hx
    exact neg_eq_zero.mp ((hvalues none).2 x (hunion.symm ▸ hx))

end EyringKramer.Multiwell.Analytic

end
