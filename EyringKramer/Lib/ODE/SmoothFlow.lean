/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import TauCeti.Analysis.ODE.ForwardSemiflow.Basic
public import TauCeti.Analysis.ODE.LocalFlow
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.ODE.Gluing

/-! # Smooth maximal forward flows on open sets

Local smooth flows are identified with the canonical forward semiflow by uniqueness.
Cocycle continuation gives uniform smoothness along each compact time interval.
The cocycle closure argument is adapted from `TauCeti.Analysis.ODE.InwardSemiflow.Smooth`
(Tau Ceti contributors, Apache 2.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace EyringKramer

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {S : Set E} {X : E → E}

omit [CompleteSpace E] in
private theorem smooth_locallyLipschitzOn (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) : LocallyLipschitzOn S X := by
  exact (hX.of_le (WithTop.le_coe_top.mpr WithTop.one_ne_top)).locallyLipschitzOn_of_isOpen hS

private theorem smooth_local_data (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) {a : E} (ha : a ∈ S) :
    ∃ (Φ : E → ℝ → E) (r : ℝ), 0 < r ∧
      (∀ x, Φ x 0 = x) ∧
      (∀ x ∈ ball a r, ∀ t ∈ Ioo (-r) r, Φ x t ∈ S ∧
        HasDerivAt (Φ x) (X (Φ x t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ => Φ p.1 p.2)
        (ball a r ×ˢ Ioo (-r) r) := by
  obtain ⟨Φ, U, hU, haU, hcd, h0, _, hd⟩ :=
    ODE.exists_contDiffOn_localFlow (n := ⊤) X
      (by simpa only [ENat.coe_top_add_one] using hX) (hS.mem_nhds ha)
  have hcd' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ => Φ p.1 p.2) U := by
    simpa only [ENat.coe_top_add_one] using hcd
  have hc : ContinuousAt (fun p : E × ℝ => Φ p.1 p.2) (a, 0) :=
    (hcd'.contDiffAt (hU.mem_nhds haU)).continuousAt
  have hm : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), Φ p.1 p.2 ∈ S := by
    have ht : Tendsto (fun p : E × ℝ => Φ p.1 p.2) (𝓝 (a, 0)) (𝓝 a) := by
      simpa only [h0] using hc.tendsto
    exact ht.eventually (hS.eventually_mem ha)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hU.eventually_mem haU).and (hm.and hd))
  have hsub : ball a r ×ˢ Ioo (-r) r ⊆ ball (a, (0 : ℝ)) r := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hp.1, abs_lt.mpr hp.2⟩
  refine ⟨Φ, r, hr, h0, ?_, hcd'.mono ?_⟩
  · intro x hx t ht
    have hp : (x, t) ∈ ball (a, (0 : ℝ)) r :=
      hsub (show (x, t) ∈ ball a r ×ˢ Ioo (-r) r from ⟨hx, ht⟩)
    exact (hball hp).2
  · intro p hp
    exact (hball (hsub hp)).1

private theorem smooth_local_box (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) {a : E} (ha : a ∈ S) :
    ∃ r > 0, ∃ τ > 0,
      (∀ x ∈ ball a r ∩ S,
        Ico 0 (2 * τ) ⊆ TauCeti.forwardSemiflowInterval X S x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (TauCeti.forwardSemiflow X S))
        (Icc 0 τ ×ˢ (ball a r ∩ S)) := by
  obtain ⟨Φ, r, hr, h0, hd, hcd⟩ := smooth_local_data hS hX ha
  have htime : Ico 0 (r / 2) ⊆ Ioo (-r) r := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hm (x : E) (hx : x ∈ ball a r) : MapsTo (Φ x) (Ico 0 (r / 2)) S :=
    fun t ht => (hd x hx t (htime ht)).1
  have hd' (x : E) (hx : x ∈ ball a r) :
      ∀ t ∈ Ico 0 (r / 2),
        HasDerivWithinAt (Φ x) (X (Φ x t)) (Ico 0 (r / 2)) t :=
    fun t ht => (hd x hx t (htime ht)).2.hasDerivWithinAt
  have heq (x : E) (hx : x ∈ ball a r) :=
    (smooth_locallyLipschitzOn hS hX).eqOn_forwardSemiflow
      (by positivity : 0 < r / 2) (h0 x) (hm x hx) (hd' x hx)
  refine ⟨r, hr, r / 4, by positivity, ?_, ?_⟩
  · intro x hx
    have he : 2 * (r / 4) = r / 2 := by ring
    rw [he]
    exact TauCeti.Ico_subset_forwardSemiflowInterval
      (by positivity : 0 < r / 2) (h0 x) (hm x hx.1) (hd' x hx.1)
  · have hc := hcd.comp (contDiffOn_snd.prodMk contDiffOn_fst)
      (s := Icc 0 (r / 4) ×ˢ (ball a r ∩ S))
      (fun p hp => ⟨hp.2.1, by constructor <;> linarith [hp.1.1, hp.1.2]⟩)
    exact hc.congr fun p hp =>
      (heq p.2 hp.2.1 ⟨hp.1.1, by linarith [hp.1.2]⟩).symm

omit [CompleteSpace E] in
private theorem smooth_cocycle_closed :
    TauCeti.IsForwardSemiflowCocycleClosed X S
      (ContDiffWithinAt ℝ (⊤ : ℕ∞) (uncurry (TauCeti.forwardSemiflow X S))) := by
  refine ⟨fun _ _ _ _ hsub h => h.mono hsub,
    fun _ h p hp => (h p hp).continuousWithinAt,
    fun _ _ _ _ hmem h => h.mono_of_mem_nhdsWithin hmem, ?_⟩
  intro s δ τ B₁ B₂ hQ₁ hQ₂ hs0 hδ hmaps hcocycle
  have hΦs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × E => TauCeti.forwardSemiflow X S s p.2)
      (Icc s (s + τ) ×ˢ B₁) :=
    ContDiffOn.comp (g := uncurry (TauCeti.forwardSemiflow X S)) hQ₁
      (contDiffOn_const.prodMk contDiffOn_snd)
      fun _ hq => ⟨⟨hs0, by linarith⟩, hq.2⟩
  exact (ContDiffOn.comp (g := uncurry (TauCeti.forwardSemiflow X S)) hQ₂
    ((contDiffOn_fst.sub contDiffOn_const).prodMk hΦs)
    fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      hmaps q.2 hq.2⟩).congr hcocycle

private theorem smooth_forward_box (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) {x₀ : E} {t₀ : ℝ}
    (ht₀ : t₀ ∈ TauCeti.forwardSemiflowInterval X S x₀) :
    ∃ W ∈ 𝓝 x₀, ∃ δ > 0,
      (∀ x ∈ W, Icc 0 (t₀ + δ) ⊆ TauCeti.forwardSemiflowInterval X S x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (TauCeti.forwardSemiflow X S))
        (Icc 0 (t₀ + δ) ×ˢ W) := by
  have hx₀ := TauCeti.mem_of_mem_forwardSemiflowInterval ht₀
  obtain ⟨r, hr, δ, hδ, hsub, hcd⟩ :=
    (smooth_locallyLipschitzOn hS hX).forwardSemiflow_prod_induction
      smooth_cocycle_closed (fun x hx => smooth_local_box hS hX hx) hx₀ ht₀
  refine ⟨ball x₀ r ∩ S, inter_mem (ball_mem_nhds x₀ hr) (hS.mem_nhds hx₀),
    δ, hδ, ?_, hcd⟩
  intro x hx t ht
  exact hsub x hx ⟨ht.1, by linarith [ht.2]⟩

private theorem smooth_forward_reverse (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) {x : E} {t : ℝ}
    (ht : t ∈ TauCeti.forwardSemiflowInterval X S x) :
    t ∈ TauCeti.forwardSemiflowInterval (-X) S (TauCeti.forwardSemiflow X S t x) ∧
      TauCeti.forwardSemiflow (-X) S t (TauCeti.forwardSemiflow X S t x) = x := by
  have hx := TauCeti.mem_of_mem_forwardSemiflowInterval ht
  have ht0 := TauCeti.nonneg_of_mem_forwardSemiflowInterval ht
  have hlip := smooth_locallyLipschitzOn hS hX
  have hnlip := smooth_locallyLipschitzOn hS hX.neg
  obtain ⟨Φ, r, hr, h0, hd, _⟩ := smooth_local_data hS hX hx
  let γ₁ : ℝ → E := fun u => TauCeti.forwardSemiflow X S (t - u) x
  let γ₂ : ℝ → E := fun u => Φ x (-u)
  have hd₁ : ∀ u ∈ Icc 0 t,
      HasDerivWithinAt γ₁ ((-X) (γ₁ u)) (Icc 0 t) u := by
    intro u hu
    have htu : t - u ∈ Icc 0 t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hdtu := (hlip.hasDerivWithinAt_forwardSemiflow
      (TauCeti.Icc_subset_forwardSemiflowInterval_of_mem ht htu)).mono
      (TauCeti.Icc_subset_forwardSemiflowInterval_of_mem ht)
    have hcomp := hdtu.scomp u
      ((hasDerivAt_const u t).sub (hasDerivAt_id u)).hasDerivWithinAt
      (fun v (hv : v ∈ Icc 0 t) =>
        (⟨by linarith [hv.2], by linarith [hv.1]⟩ : t - v ∈ Icc 0 t))
    simpa only [γ₁, Function.comp_def, sub_zero, zero_sub, neg_one_smul,
      Pi.neg_apply] using hcomp
  have hd₂ : ∀ u ∈ Ico 0 r,
      HasDerivWithinAt γ₂ ((-X) (γ₂ u)) (Ico 0 r) u := by
    intro u hu
    have hdu := (hd x (mem_ball_self hr) (-u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
    simpa only [γ₂, Function.comp_def, neg_one_smul, Pi.neg_apply] using
      (hdu.scomp u (hasDerivAt_neg u)).hasDerivWithinAt
  have he : γ₂ 0 = γ₁ t := by simp only [γ₂, γ₁, neg_zero, h0, sub_self,
    TauCeti.forwardSemiflow_zero]
  let γ : ℝ → E := fun u => if u ≤ t then γ₁ u else γ₂ (u - t)
  have hγ0 : γ 0 = TauCeti.forwardSemiflow X S t x := by
    simp only [γ, ht0, ↓reduceIte, γ₁, sub_zero]
  have hγS : MapsTo γ (Ico 0 (t + r)) S := by
    intro u hu
    dsimp only [γ]
    split_ifs with hut
    · exact TauCeti.forwardSemiflow_mem
        (TauCeti.Icc_subset_forwardSemiflowInterval_of_mem ht
          ⟨by linarith, by linarith [hu.1]⟩)
    · exact (hd x (mem_ball_self hr) (-(u - t))
        ⟨by linarith [hu.2], by linarith [not_le.mp hut]⟩).1
  have hγd : ∀ u ∈ Ico 0 (t + r),
      HasDerivWithinAt γ ((-X) (γ u)) (Ico 0 (t + r)) u := by
    intro u hu
    exact TauCeti.hasDerivWithinAt_ite_Ico (fun _ y => (-X) y) he hd₁ hd₂ hu
  have htr : t ∈ Ico 0 (t + r) := ⟨ht0, by linarith⟩
  refine ⟨TauCeti.Ico_subset_forwardSemiflowInterval
    (by linarith : 0 < t + r) hγ0 hγS hγd htr, ?_⟩
  have heq := hnlip.eqOn_forwardSemiflow (by linarith : 0 < t + r)
    hγ0 hγS hγd htr
  exact heq.symm.trans (by
    simp only [γ, le_refl, ↓reduceIte, γ₁, sub_self, TauCeti.forwardSemiflow_zero])

private theorem smooth_forward_differentiableAt (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) {x : E} {t : ℝ}
    (ht : t ∈ TauCeti.forwardSemiflowInterval X S x) :
    DifferentiableAt ℝ (TauCeti.forwardSemiflow X S t) x := by
  obtain ⟨W, hW, δ, hδ, _, hcd⟩ := smooth_forward_box hS hX ht
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (TauCeti.forwardSemiflow X S t) W :=
    hcd.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy => ⟨⟨TauCeti.nonneg_of_mem_forwardSemiflowInterval ht, by linarith⟩, hy⟩)
  exact (hc.contDiffAt hW).differentiableAt (by simp only [ne_eq, WithTop.coe_eq_zero,
    ENat.top_ne_zero, not_false_eq_true])

private theorem smooth_forward_derivative_equiv [FiniteDimensional ℝ E] (hS : IsOpen S)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) {x : E} {t : ℝ}
    (ht : t ∈ TauCeti.forwardSemiflowInterval X S x) :
    ∃ L : E ≃L[ℝ] E, HasFDerivAt (TauCeti.forwardSemiflow X S t) (L : E →L[ℝ] E) x := by
  have hf := (smooth_forward_differentiableAt hS hX ht).hasFDerivAt
  have hg := (smooth_forward_differentiableAt hS hX.neg
    (smooth_forward_reverse hS hX ht).1).hasFDerivAt
  obtain ⟨W, hW, δ, hδ, hsub, _⟩ := smooth_forward_box hS hX ht
  have heq : (TauCeti.forwardSemiflow (-X) S t ∘ TauCeti.forwardSemiflow X S t)
      =ᶠ[𝓝 x] id := by
    filter_upwards [hW] with y hy
    exact (smooth_forward_reverse hS hX
      (hsub y hy ⟨TauCeti.nonneg_of_mem_forwardSemiflowInterval ht, by linarith⟩)).2
  have hcomp := (hg.comp x hf).congr_of_eventuallyEq heq.symm
  have hlin := hcomp.unique (hasFDerivAt_id x)
  have hinj : Injective (fderiv ℝ (TauCeti.forwardSemiflow X S t) x) := by
    intro v w hvw
    have hv := congrArg (fun A : E →L[ℝ] E => A v) hlin
    have hw := congrArg (fun A : E →L[ℝ] E => A w) hlin
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      hv.symm.trans ((congrArg (fderiv ℝ (TauCeti.forwardSemiflow (-X) S t)
        (TauCeti.forwardSemiflow X S t x)) hvw).trans hw)
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (TauCeti.forwardSemiflow X S t) x).toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  exact ⟨L, hf⟩

end Helpers

/-- The maximal forward semiflow of a smooth vector field on an open finite-dimensional
set agrees with every forward solution on its interval. Its own trajectories solve
the equation and exist for all forward times if they stay in a compact subset of the
open set. The semiflow is jointly smooth near each initial point through any
admissible time. At such times the reverse field recovers the initial point and
the time map has invertible derivative. -/
theorem forwardSemiflow_smooth_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsOpen S) {X : E → E}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X S) :
    (∀ (x : E) (γ : ℝ → E) (b : ℝ), 0 < b → γ 0 = x → MapsTo γ (Ico 0 b) S →
      (∀ t ∈ Ico 0 b, HasDerivWithinAt γ (X (γ t)) (Ico 0 b) t) →
      Ico 0 b ⊆ TauCeti.forwardSemiflowInterval X S x ∧
        ∀ t ∈ Ico 0 b, γ t = TauCeti.forwardSemiflow X S t x) ∧
    (∀ x ∈ S, ∀ t ∈ TauCeti.forwardSemiflowInterval X S x,
      TauCeti.forwardSemiflow X S t x ∈ S ∧
        HasDerivWithinAt (fun τ => TauCeti.forwardSemiflow X S τ x)
          (X (TauCeti.forwardSemiflow X S t x)) (Ici t) t) ∧
    (∀ x ∈ S, ∀ K ⊆ S, IsCompact K →
      (∀ t ∈ TauCeti.forwardSemiflowInterval X S x, TauCeti.forwardSemiflow X S t x ∈ K) →
      TauCeti.forwardSemiflowInterval X S x = Ici 0) ∧
    (∀ x₀, ∀ t₀ ∈ TauCeti.forwardSemiflowInterval X S x₀,
      ∃ W ∈ 𝓝 x₀, ∃ δ > 0,
        (∀ x ∈ W, Icc 0 (t₀ + δ) ⊆ TauCeti.forwardSemiflowInterval X S x) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E => TauCeti.forwardSemiflow X S q.1 q.2)
          (Icc 0 (t₀ + δ) ×ˢ W)) ∧
    (∀ x, ∀ t ∈ TauCeti.forwardSemiflowInterval X S x,
      t ∈ TauCeti.forwardSemiflowInterval (-X) S (TauCeti.forwardSemiflow X S t x) ∧
        TauCeti.forwardSemiflow (-X) S t (TauCeti.forwardSemiflow X S t x) = x ∧
        ∃ L : E ≃L[ℝ] E, HasFDerivAt (TauCeti.forwardSemiflow X S t) (L : E →L[ℝ] E) x) := by
  have hlip := smooth_locallyLipschitzOn hS hX
  have hzero (x : E) (hx : x ∈ S) :
      (0 : ℝ) ∈ TauCeti.forwardSemiflowInterval X S x := by
    obtain ⟨r, hr, τ, hτ, hsub, _⟩ := smooth_local_box hS hX hx
    exact hsub x ⟨mem_ball_self hr, hx⟩ ⟨le_rfl, by positivity⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x γ b hb h0 hmem hd
    exact ⟨TauCeti.Ico_subset_forwardSemiflowInterval hb h0 hmem hd,
      hlip.eqOn_forwardSemiflow hb h0 hmem hd⟩
  · intro x _ t ht
    exact ⟨TauCeti.forwardSemiflow_mem ht, hlip.hasDerivWithinAt_forwardSemiflow_Ici ht⟩
  · intro x hx K hKS hK hmem
    apply hlip.forwardSemiflowInterval_eq_Ici_of_isCompact_of_mapsTo (hzero x hx) hK
      (hmem := hmem)
    intro z hz
    obtain ⟨r, hr, τ, hτ, hsub, _⟩ := smooth_local_box hS hX (hKS hz)
    exact ⟨ball z r, ball_mem_nhds z hr, τ, hτ,
      fun y hy => hsub y hy ⟨hτ.le, by linarith⟩⟩
  · intro x₀ t₀ ht₀
    exact smooth_forward_box hS hX ht₀
  · intro x t ht
    exact ⟨(smooth_forward_reverse hS hX ht).1, (smooth_forward_reverse hS hX ht).2,
      smooth_forward_derivative_equiv hS hX ht⟩

end EyringKramer
