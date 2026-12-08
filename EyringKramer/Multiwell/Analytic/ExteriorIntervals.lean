/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Poisson.Objects

import EyringKramer.Multiwell.Analytic.ExteriorWeakEquation
import EyringKramer.Multiwell.Analytic.ExteriorLocalization
import EyringKramer.Multiwell.Analytic.ExteriorLocalizationGeometry
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.Elliptic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Exterior Dirichlet regularity in dimension one

A shared smooth lifting and the zero-trace localization theorem supply Dirichlet data.
Scalar Gibbs boundary regularity gives interior smoothness and smooth extensions at
every exterior endpoint.
Alternatively, integration of the scalar flux gives smooth extensions of the continuous
representative on each closed exterior interval.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

-- The statement fixes the two forcing values in `hc`; regularity holds for any constant `c`.
set_option linter.unusedVariables false in
/-- A weak exterior solution in dimension one is smooth off the prescribed balls and has
smooth one-sided extensions at their endpoints, with the prescribed values on the balls. -/
theorem exterior_exists_smooth_up_to_one_elliptic (U : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin 1)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, v =ᵐ[volume] w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (closedBallUnion m r univ)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo v (closedBallUnion m r univ)ᶜ
        (frontier ((closedBallUnion m r univ)ᶜ)) ∧
      ∀ i, EqOn v (fun _ => b i) (Metric.closedBall (m i) (r i)) := by
  classical
  let F := closedBallUnion m r univ
  let W : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Fᶜ, (isCompact_closedBallUnion m r univ).isClosed.isOpen_compl⟩
  let Γ := frontier (W : Set (EuclideanSpace ℝ (Fin 1)))
  obtain ⟨L, hL, hcL, hLnear⟩ := exists_smooth_ball_lifting m r hF b
  have hLb (i : ι) : EqOn L (fun _ => b i) (closedBall (m i) (r i)) :=
    fun x hx => Filter.EventuallyEq.eq_of_nhds (hLnear i x hx)
  have hbL (i : ι) : w =ᵐ[volume.restrict (closedBall (m i) (r i))] L := by
    filter_upwards [hb i, ae_restrict_mem isClosed_closedBall.measurableSet] with x hx hxi
    exact hx.trans (hLb i hxi).symm
  have htrace : Poisson.HasLocalDirichletData W Γ w L := by
    intro p _
    exact ⟨univ, isOpen_univ, mem_univ p, fun χ hχ hχc _ =>
      ball_lifting_localization_exists_w1p0 U hU m r hr hF ε hw hL hcL hbL W rfl χ hχ hχc⟩
  let a : (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x => (ε : ℝ) * gibbsDensity U ε x
  let f : (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x => c * gibbsDensity U ε x
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (gibbsDensity U ε) := (hU.neg.div_const _).exp
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.mul hρ
  have hweak : Poisson.IsWeakEllipticSolution W a f w g := by
    apply weak_elliptic_exterior hU hw c
    change ∀ φ k, MemWeightedH1ZeroOn U ε Fᶜᶜ φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂(gibbs U ε).restrict Fᶜ
    rw [compl_compl]
    exact he
  have hbd := ball_union_exterior_boundary_charts m r hr hF
  have hup {k : (EuclideanSpace ℝ (Fin 1)) → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
      Poisson.SmoothUpTo k W Γ :=
    fun p _ => ⟨univ, isOpen_univ, mem_univ p, k, hk.contDiffOn, fun _ _ => rfl⟩
  obtain ⟨u, huw, hu, hq, hqL⟩ := scalar_gibbs_boundary_regularity (by decide) W Γ
    Subset.rfl hbd ε ε.property.1 U f L w g hU.contDiffOn hf.contDiffOn
    (hup hU) (hup hf) (hup hL) hweak htrace
  let v := (W : Set (EuclideanSpace ℝ (Fin 1))).piecewise u L
  have hvu : EqOn v u W := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hvL : EqOn v L (W : Set (EuclideanSpace ℝ (Fin 1)))ᶜ :=
    fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hva : v =ᵐ[volume] w := by
    apply ae_of_ae_restrict_of_ae_restrict_compl (W : Set (EuclideanSpace ℝ (Fin 1)))
    · filter_upwards [huw, ae_restrict_mem W.isOpen.measurableSet] with x hx hxi
      exact (hvu hxi).trans hx
    · have hballs : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∀ i,
          x ∈ closedBall (m i) (r i) → w x = L x :=
        ae_all_iff.mpr fun i => (ae_restrict_iff' isClosed_closedBall.measurableSet).mp (hbL i)
      filter_upwards [ae_restrict_of_ae hballs, ae_restrict_mem W.isOpen.measurableSet.compl]
        with x hx hxF
      change x ∈ Fᶜᶜ at hxF
      have hxF' : x ∈ F := compl_compl F ▸ hxF
      obtain ⟨i, -, hi⟩ := mem_closedBallUnion.mp hxF'
      exact (hvL hxF).trans (hx i hi).symm
  refine ⟨v, hva, hu.congr hvu, ?_, fun i x hx => ?_⟩
  · intro p hp
    obtain ⟨O, hO, hpO, s, hs, hsq⟩ := hq p hp
    refine ⟨O, hO, hpO, s, hs, fun x hx => ?_⟩
    rcases hx.2 with hxW | hxΓ
    · exact (hsq ⟨hx.1, Or.inl hxW⟩).trans (hvu hxW).symm
    · have hxΓ' : x ∉ (W : Set (EuclideanSpace ℝ (Fin 1))) := by
        have hxi : x ∉ interior (W : Set (EuclideanSpace ℝ (Fin 1))) := hxΓ.2
        rwa [W.isOpen.interior_eq] at hxi
      exact (hsq ⟨hx.1, Or.inr hxΓ⟩).trans ((hqL hxΓ).trans (hvL hxΓ').symm)
  · have hxF : x ∈ F := mem_closedBallUnion.mpr ⟨i, mem_univ i, hx⟩
    have hxW : x ∈ (W : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
      change x ∈ Fᶜᶜ
      rwa [compl_compl]
    exact (hvL hxW).trans (hLb i hx)

/-- A weak exterior solution in dimension one admits a smooth representative up to
the endpoints, by scalar elliptic regularity. -/
theorem exterior_exists_smooth_up_to_one (U : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin 1)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, v =ᵐ[volume] w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (closedBallUnion m r univ)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo v (closedBallUnion m r univ)ᶜ
        (frontier ((closedBallUnion m r univ)ᶜ)) ∧
      ∀ i, EqOn v (fun _ => b i) (Metric.closedBall (m i) (r i)) := by
  exact exterior_exists_smooth_up_to_one_elliptic U hU ε m r hr hF b c hc w g hw hb he

/-- Integrating the flux and then the derivative gives an ambient smooth extension on the
closed interval, including both endpoint values by continuity. -/
private theorem exists_smooth_eqOn_Icc_of_weak_flux {l u : ℝ} (hlu : l < u)
    {a f v D : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ha₀ : ∀ t, a t ≠ 0) (hv : Continuous v)
    (hD : TauCeti.HasWeakLineDerivOn volume ⊤ v D 1)
    (hflux : TauCeti.HasWeakLineDerivOn volume ⟨Ioo l u, isOpen_Ioo⟩
      (fun t => a t * D t) (fun t => -f t) 1) :
    ∃ s : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) s ∧ EqOn s v (Icc l u) := by
  let t₀ := (l + u) / 2
  have ht₀ : t₀ ∈ Ioo l u := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  obtain ⟨C, hC⟩ := hflux.exists_ae_eq_add_intervalIntegral ht₀
  let q : ℝ → ℝ := fun t => (C + ∫ y in t₀..t, -f y) / a t
  have hprim : ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ y in t₀..t, -f y) :=
    (hf.neg.contDiff_add_one_integral t₀).of_le (le_add_of_nonneg_right zero_le_one)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := (contDiff_const.add hprim).div ha ha₀
  have hDq : D =ᵐ[volume.restrict (Ioo l u)] q := by
    filter_upwards [hC] with t ht
    exact (eq_div_iff (ha₀ t)).2 ((mul_comm _ _).trans ht)
  let J : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
  obtain ⟨K, hK⟩ := ((hD.mono (Ω' := J) le_top).congr_ae_deriv
    hDq).exists_ae_eq_add_intervalIntegral ht₀
  let s : ℝ → ℝ := fun t => K + ∫ y in t₀..t, q y
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := contDiff_const.add
    ((hq.contDiff_add_one_integral t₀).of_le (le_add_of_nonneg_right zero_le_one))
  refine ⟨s, hs, ?_⟩
  rw [← closure_Ioo hlu.ne]
  exact (Measure.eqOn_open_of_ae_eq hK.symm isOpen_Ioo hs.continuous.continuousOn
    hv.continuousOn).closure hs.continuous hv

/-- In a neighborhood of a boundary point, the exterior of disjoint closed intervals
agrees with one open interval ending at that point. -/
private theorem exists_exterior_interval_at_frontier {ι : Type} [Finite ι] (m : ι → ℝ)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    {p : ℝ} (hp : p ∈ frontier (closedBallUnion m r univ)ᶜ) :
    ∃ O : Set ℝ, IsOpen O ∧ p ∈ O ∧ ∃ l u : ℝ, l < u ∧
      O ∩ (closedBallUnion m r univ)ᶜ = Ioo l u := by
  let F := closedBallUnion m r univ
  have hFc : IsClosed F := (isCompact_closedBallUnion m r univ).isClosed
  have hpF : p ∈ F \ interior F := by
    rwa [frontier_compl, hFc.frontier_eq] at hp
  obtain ⟨i, -, hi⟩ := mem_closedBallUnion.mp hpF.1
  let F' := closedBallUnion m r {j | j ≠ i}
  have hF'open : IsOpen F'ᶜ := (isCompact_closedBallUnion m r _).isClosed.isOpen_compl
  have hp' : p ∈ F'ᶜ := by
    intro h
    obtain ⟨j, hj, hjp⟩ := mem_closedBallUnion.mp h
    exact Set.disjoint_left.mp (hF (Ne.symm hj)) hi hjp
  have hlocal {x : ℝ} (hx : x ∈ F'ᶜ) :
      x ∈ Fᶜ ↔ x ∉ Icc (m i - r i) (m i + r i) := by
    rw [← Real.closedBall_eq_Icc]
    refine ⟨fun h hxi => h (mem_closedBallUnion.mpr ⟨i, mem_univ i, hxi⟩), ?_⟩
    intro hn h
    obtain ⟨j, -, hj⟩ := mem_closedBallUnion.mp h
    by_cases hji : j = i
    · exact hn (hji ▸ hj)
    · exact hx (mem_closedBallUnion.mpr ⟨j, hji, hj⟩)
  have hi' : p ∈ Icc (m i - r i) (m i + r i) := Real.closedBall_eq_Icc ▸ hi
  have hpball : p ∉ Ioo (m i - r i) (m i + r i) := by
    rw [← Real.ball_eq_Ioo]
    exact fun h => hpF.2 (interior_maximal (fun _ hx =>
      mem_closedBallUnion.mpr ⟨i, mem_univ i, ball_subset_closedBall hx⟩) isOpen_ball h)
  rcases eq_or_lt_of_le hi'.1 with hl | hl
  · have hpr : p < m i + r i := by linarith [hr i]
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hF'open.inter isOpen_Iio).mem_nhds (show p ∈ F'ᶜ ∩ Iio _ from ⟨hp', hpr⟩))
    refine ⟨Ioo a b, isOpen_Ioo, hab, a, p, hab.1, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      have h := hsub hx
      exact ⟨hx.1, lt_of_not_ge fun hxp => (hlocal h.1).mp hxF ⟨hl.trans_le hxp, h.2.le⟩⟩
    · intro hx
      have hx' : x ∈ Ioo a b := ⟨hx.1, hx.2.trans hab.2⟩
      exact ⟨hx', (hlocal (hsub hx').1).mpr fun h => (hx.2.trans_le hl.ge).not_ge h.1⟩
  · have hu : p = m i + r i := (eq_or_lt_of_le hi'.2).resolve_right fun h => hpball ⟨hl, h⟩
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hF'open.inter isOpen_Ioi).mem_nhds (show p ∈ F'ᶜ ∩ Ioi _ from ⟨hp', hl⟩))
    refine ⟨Ioo a b, isOpen_Ioo, hab, p, b, hab.2, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      have h := hsub hx
      exact ⟨lt_of_not_ge fun hxp => (hlocal h.1).mp hxF ⟨h.2.le, hxp.trans hu.le⟩, hx.2⟩
    · intro hx
      have hx' : x ∈ Ioo a b := ⟨hab.1.trans hx.1, hx.2⟩
      exact ⟨hx', (hlocal (hsub hx').1).mpr fun h => (not_lt_of_ge h.2)
        (hu ▸ (show p < x from hx.1))⟩

/-- In the isometric real coordinate, the weak divergence equation is the weak derivative
identity for the scalar flux. -/
private theorem hasWeakLineDerivOn_exterior_flux {W : Opens (EuclideanSpace ℝ (Fin 1))}
    {J : Opens ℝ} (e : ℝ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 1)))
    (hJ : (J : Set ℝ) = e ⁻¹' (W : Set (EuclideanSpace ℝ (Fin 1))))
    {a f w : (EuclideanSpace ℝ (Fin 1)) → ℝ}
    {g : (EuclideanSpace ℝ (Fin 1)) → (EuclideanSpace ℝ (Fin 1))}
    (ha : Continuous a) (hf : Continuous f)
    (hweak : Poisson.IsWeakEllipticSolution W a f w g)
    (hg : LocallyIntegrableOn (fun t => e.symm (g (e t))) (J : Set ℝ) volume) :
    TauCeti.HasWeakLineDerivOn volume J (fun t => a (e t) * e.symm (g (e t)))
      (fun t => -f (e t)) 1 := by
  apply TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨inferInstance, ?_, (hf.comp e.continuous).neg.continuousOn.locallyIntegrableOn
    J.isOpen.measurableSet, fun φ => ?_⟩
  · exact hg.continuousOn_smul J.isOpen.isLocallyClosed (ha.comp e.continuous).continuousOn
  · let L := e.toContinuousLinearEquiv
    have hmaps : MapsTo L (J : Set ℝ) (W : Set (EuclideanSpace ℝ (Fin 1))) :=
      hJ ▸ mapsTo_preimage e (W : Set (EuclideanSpace ℝ (Fin 1)))
    let ψ := L.transportTestFunction ℝ hmaps φ
    have htest := hweak.2 ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
    have he := e.measurePreserving
    have hemb := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← he.setIntegral_preimage_emb hemb, ← he.setIntegral_preimage_emb hemb, ← hJ] at htest
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ,
      ← TauCeti.setIntegral_smul_eq_integral_smul φ]
    have hgrad (t : ℝ) : ⟪g (e t), gradient (ψ : (EuclideanSpace ℝ (Fin 1)) → ℝ) (e t)⟫ =
        e.symm (g (e t)) * deriv (φ : ℝ → ℝ) t := by
      calc
        _ = ⟪L.symm (g (L t)), gradient (φ : ℝ → ℝ) (L.symm (L t))⟫ :=
          L.inner_gradient_transportTestFunction hmaps φ (L t) (g (L t))
        _ = _ := by
          rw [L.symm_apply_apply, gradient_eq_deriv', Real.inner_apply]
          simp only [L, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have htestval (t : ℝ) : ψ (e t) = φ t := by
      calc
        _ = φ (L.symm (L t)) := L.transportTestFunction_apply (𝕜 := ℝ) hmaps φ (L t)
        _ = φ t := by rw [L.symm_apply_apply]
    simpa only [TauCeti.lineDeriv_one, smul_eq_mul, mul_neg, integral_neg, neg_neg, hgrad, htestval,
      mul_assoc, mul_comm, mul_left_comm] using htest

-- The statement fixes the two forcing values in `hc`; the ODE integration allows any constant.
set_option linter.unusedVariables false in
/-- Integrating the one-dimensional divergence equation gives a smooth representative on
the exterior and smooth one-sided extensions with the prescribed values at the endpoints. -/
theorem exterior_exists_smooth_up_to_one_ode (U : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : Ioc (0 : ℝ) 1) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin 1)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j =>
      Disjoint (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (b : ι → ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hw : MemWeightedH1 U ε w g)
    (hb : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.closedBall (m i) (r i)), w x = b i)
    (he : ∀ φ k, MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂exteriorGibbs U ε (closedBallUnion m r univ)) :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, v =ᵐ[volume] w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (closedBallUnion m r univ)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo v (closedBallUnion m r univ)ᶜ
        (frontier ((closedBallUnion m r univ)ᶜ)) ∧
      ∀ i, EqOn v (fun _ => b i) (Metric.closedBall (m i) (r i)) := by
  let e : ℝ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 1)) := (stdOrthonormalBasis ℝ ℝ).equiv
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 1)))
    (finCongr (by simp))
  let F := closedBallUnion m r univ
  let W : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Fᶜ, (isCompact_closedBallUnion m r univ).isClosed.isOpen_compl⟩
  let J : Opens ℝ := ⟨e ⁻¹' (W : Set (EuclideanSpace ℝ (Fin 1))), W.isOpen.preimage e.continuous⟩
  change ∃ v : (EuclideanSpace ℝ (Fin 1)) → ℝ, v =ᵐ[volume] w ∧
    ContDiffOn ℝ (⊤ : ℕ∞) v (W : Set (EuclideanSpace ℝ (Fin 1))) ∧
    Poisson.SmoothUpTo v W (frontier (W : Set (EuclideanSpace ℝ (Fin 1)))) ∧
    ∀ i, EqOn v (fun _ => b i) (closedBall (m i) (r i))
  let a : (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x => (ε : ℝ) * gibbsDensity U ε x
  let f : (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x => c * gibbsDensity U ε x
  let D : ℝ → ℝ := fun t => e.symm (g (e t))
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (gibbsDensity U ε) := (hU.neg.div_const _).exp
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul hρ
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.mul hρ
  have hweak : Poisson.IsWeakEllipticSolution W a f w g := by
    apply weak_elliptic_exterior hU hw c
    change ∀ φ k, MemWeightedH1ZeroOn U ε Fᶜᶜ φ k →
      gibbsEnergy U ε g k = c * ∫ x, φ x ∂(gibbs U ε).restrict Fᶜ
    rw [compl_compl]
    exact he
  have hcoord (x : (EuclideanSpace ℝ (Fin 1))) : ⟪x, e 1⟫ = e.symm x := by
    calc
      _ = ⟪e.symm x, (1 : ℝ)⟫ := by rw [← e.inner_map_map, e.apply_symm_apply]
      _ = _ := by simp
  have hwD : TauCeti.HasWeakLineDerivOn volume ⊤ (w ∘ e) D 1 := by
    have h := (hw.1.hasWeakFDerivOn ⊤).comp_continuousLinearEquiv
      (U := (⊤ : Opens ℝ)) e.toContinuousLinearEquiv e.measurePreserving (fun _ _ => trivial)
    exact (h.hasWeakLineDerivOn 1).congr_ae_deriv (ae_of_all _ fun t => hcoord (g (e t)))
  obtain ⟨C, hC⟩ := hwD.exists_ae_eq_add_intervalIntegral_top 0
  let v : ℝ → ℝ := fun t => C + ∫ y in 0..t, D y
  have hv : Continuous v := continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hwD.locallyIntegrableOn_deriv.intervalIntegrable (subset_univ _)) 0)
  have hvD := hwD.congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using hC)
  have hflux := hasWeakLineDerivOn_exterior_flux e (J := J) rfl ha.continuous hf.continuous
    hweak (hwD.locallyIntegrableOn_deriv.mono_set (subset_univ _))
  have hext {l u : ℝ} (hlu : l < u) (hsub : Ioo l u ⊆ (J : Set ℝ)) :
      ∃ s : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) s ∧ EqOn s v (Icc l u) :=
    exists_smooth_eqOn_Icc_of_weak_flux hlu (ha.comp e.toContinuousLinearEquiv.contDiff)
      (hf.comp e.toContinuousLinearEquiv.contDiff)
      (fun t => (mul_pos ε.property.1 (gibbsDensity_pos U ε (e t))).ne') hv hvD
      (hflux.mono (Ω' := ⟨Ioo l u, isOpen_Ioo⟩) hsub)
  have hvJ : ContDiffOn ℝ (⊤ : ℕ∞) v J := by
    apply contDiffOn_of_locally_contDiffOn
    intro t ht
    obtain ⟨l, u, hltu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (J.isOpen.mem_nhds ht)
    obtain ⟨s, hs, hsv⟩ := hext (hltu.1.trans hltu.2) hsub
    exact ⟨Ioo l u, isOpen_Ioo, hltu,
      hs.contDiffOn.congr fun _ hx => (hsv (Ioo_subset_Icc_self hx.2)).symm⟩
  have hve : v ∘ e.symm =ᵐ[volume] w := by
    simpa only [Function.comp_def, e.apply_symm_apply] using
      e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hC.symm
  refine ⟨v ∘ e.symm, hve, hvJ.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn
    (fun x hx => show e (e.symm x) ∈ (W : Set (EuclideanSpace ℝ (Fin 1))) by
      simpa only [e.apply_symm_apply] using hx),
    ?_, ?_⟩
  · have hball (i : ι) : e ⁻¹' closedBall (m i) (r i) = closedBall (e.symm (m i)) (r i) :=
      e.toIsometryEquiv.preimage_closedBall _ _
    have hJ : (J : Set ℝ) = (closedBallUnion (e.symm ∘ m) r univ)ᶜ := by
      change (e ⁻¹' F)ᶜ = _
      congr 1
      ext t
      change e t ∈ F ↔ _
      simp only [F, mem_closedBallUnion, Function.comp_apply]
      exact exists_congr fun i => and_congr_right fun _ => by
        change t ∈ e ⁻¹' closedBall (m i) (r i) ↔ _
        rw [hball]
    have hdisj : Pairwise fun i j =>
        Disjoint (closedBall (e.symm (m i)) (r i)) (closedBall (e.symm (m j)) (r j)) := by
      intro i j hij
      rw [← hball i, ← hball j]
      exact (hF hij).preimage e
    have hclosure : (J : Set ℝ) ∪ frontier (J : Set ℝ) = closure (J : Set ℝ) :=
      (closure_eq_self_union_frontier (J : Set ℝ)).symm
    have hfront : e ⁻¹' frontier (W : Set (EuclideanSpace ℝ (Fin 1))) = frontier (J : Set ℝ) :=
      e.toHomeomorph.preimage_frontier (W : Set (EuclideanSpace ℝ (Fin 1)))
    intro p hp
    have hpJ : e.symm p ∈ frontier (J : Set ℝ) := hfront ▸
      (show e.symm p ∈ e ⁻¹' frontier (W : Set (EuclideanSpace ℝ (Fin 1))) by
        simpa only [mem_preimage, e.apply_symm_apply] using hp)
    obtain ⟨O, hO, hpO, l, u, hlu, hOeq⟩ :=
      exists_exterior_interval_at_frontier (e.symm ∘ m) r hr hdisj (hJ ▸ hpJ)
    rw [← hJ] at hOeq
    obtain ⟨s, hs, hsv⟩ := hext hlu (hOeq ▸ inter_subset_right)
    have hsub : O ∩ closure (J : Set ℝ) ⊆ Icc l u := by
      intro t ht
      by_contra ht'
      obtain ⟨z, hz, hzJ⟩ := mem_closure_iff.mp ht.2 (O ∩ (Icc l u)ᶜ)
        (hO.inter isClosed_Icc.isOpen_compl) ⟨ht.1, ht'⟩
      exact hz.2 (Ioo_subset_Icc_self (hOeq ▸ (show z ∈ O ∩ (J : Set ℝ) from ⟨hz.1, hzJ⟩)))
    refine ⟨e.symm ⁻¹' O, hO.preimage e.symm.continuous, hpO, s ∘ e.symm,
      (hs.comp e.symm.toContinuousLinearEquiv.contDiff).contDiffOn, fun x hx => hsv
        (hsub ⟨hx.1, hclosure ▸ ?_⟩)⟩
    rcases hx.2 with hxW | hxΓ
    · exact Or.inl (show e (e.symm x) ∈ (W : Set (EuclideanSpace ℝ (Fin 1))) by
        simpa only [e.apply_symm_apply] using hxW)
    · exact Or.inr (hfront ▸ (show e.symm x ∈ e ⁻¹' frontier (W : Set (EuclideanSpace ℝ (Fin 1))) by
        simpa only [mem_preimage, e.apply_symm_apply] using hxΓ))
  · intro i
    have hballae : w =ᵐ[volume.restrict (closedBall (m i) (r i))] (fun _ => b i) := hb i
    apply Measure.eqOn_of_ae_eq (hve.restrict.trans hballae)
      (hv.comp e.symm.continuous).continuousOn continuousOn_const
    rw [interior_closedBall', closure_ball _ (ne_of_gt (hr i))]

end EyringKramer.Multiwell.Analytic

end
