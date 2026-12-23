/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleGeometry
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SeparatingEdge
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Multiwell.Hierarchy.Geometry.CriticalCharts
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Orientation of local sides at an index-one saddle -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Filter Matrix Set
open scoped Topology

/-- The two short canonical half-rays lie in opposite local lower components. -/
theorem canonical_axis_orients_local_sides {d : ℕ} {U : MorsePotential d} (a : IndexOnePoint U) :
    let z := a.val
    let e := (saddleGeometry a).1
    ∃ (W Lneg Lpos : Set (Spectral.Point d)), IsOpen W ∧ z ∈ W ∧
      let V := W ∩ {x | U.U x < U.U z}
      Lneg ≠ Lpos ∧ (∃ x ∈ V, Lneg = connectedComponentIn V x) ∧
        (∃ x ∈ V, Lpos = connectedComponentIn V x) ∧ V = Lneg ∪ Lpos ∧
        z ∈ closure Lneg ∧ z ∈ closure Lpos ∧
        ∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) r, z - t • e ∈ Lneg ∧ z + t • e ∈ Lpos := by
  classical
  intro z e
  obtain ⟨ψ, O, ν, C, hsource, hzero, _, _, _, _, hψ, _, _, hOtO, _, hdiag,
    hroots, hnz, hC, hsigned, _⟩ := exists_normalized_critical_chart U z a.property.1
  obtain ⟨δ, hδ, hchart⟩ :=
    critical_local_lower_components_in_chart U z a.property.1 ψ ν C
      hsource hzero hroots hnz hsigned
  let W := (z + ·) '' (ψ.source ∩ ψ ⁻¹' (C ⁻¹' Metric.ball 0 δ))
  let V := W ∩ {x | U.U x < U.U z}
  obtain ⟨hW, hzW, _, hsides, _, _⟩ := hchart δ ⟨hδ, le_rfl⟩
  obtain ⟨k, hk, L₁, L₂, hL₁, hL₂, hne, hc₁, hc₂, hunion, hz₁, hz₂⟩ := hsides a.property.2
  have hcount : (Finset.univ.val.filter fun i => ν i < 0).card = 1 := by
    have h := a.property.2
    change ((hessianMatrix U.U U.smooth z).charpoly.roots.filter (· < 0)).card = 1 at h
    rwa [hroots, Multiset.filter_map, Multiset.card_map] at h
  obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp hcount
  have hnegIndex (i : Fin d) (hi : ν i < 0) : i = j := by
    have hm : i ∈ Finset.univ.val.filter (fun i => ν i < 0) :=
      Multiset.mem_filter.mpr ⟨Finset.mem_val.mpr (Finset.mem_univ _), hi⟩
    rwa [hj, Multiset.mem_singleton] at hm
  -- In the normalized frame the axis is supported on the unique negative coordinate.
  let lam := (saddleGeometry a).2.1
  let u := O.transpose *ᵥ WithLp.ofLp e
  obtain ⟨he, hlam, heig, _, _, _, _⟩ := saddle_geometry_spec a
  change ‖e‖ = 1 at he
  change 0 < lam at hlam
  change (hessianMatrix U.U U.smooth z) *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e at heig
  have hu : Matrix.diagonal ν *ᵥ u = (-lam) • u := by
    have h := congrArg (O.transpose *ᵥ ·) heig
    rw [hdiag, Matrix.mulVec_mulVec, Matrix.mul_assoc O (Matrix.diagonal ν) O.transpose,
      ← Matrix.mul_assoc O.transpose O, hOtO, Matrix.one_mul, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec] at h
    exact h
  have haxis (i : Fin d) (hi : i ≠ k) : C e i = 0 := by
    have hνi : 0 ≤ ν i := le_of_not_gt fun h => hi ((hnegIndex i h).trans (hnegIndex k hk).symm)
    have h := congrFun hu i
    rw [Matrix.mulVec_diagonal] at h
    change ν i * u i = -lam * u i at h
    have hfactor : (ν i + lam) * u i = 0 := by
      rw [add_mul, h, neg_mul, neg_add_cancel]
    rw [hC, show (∑ j, O j i * e j) = u i from rfl,
      (mul_eq_zero.mp hfactor).resolve_left (add_pos_of_nonneg_of_pos hνi hlam).ne', mul_zero]
  have hcoord : C e k ≠ 0 := by
    intro hz
    have hCe : C e = 0 := by
      ext i
      rw [PiLp.zero_apply]
      by_cases hi : i = k
      · simpa only [hi] using hz
      · exact haxis i hi
    have he0 : e = 0 := C.injective (hCe.trans C.map_zero.symm)
    exact zero_ne_one (by simpa only [he0, norm_zero] using he)
  let Q : Spectral.Point d → ℝ :=
    fun v => ∑ i, (if ν i < 0 then (-1 : ℝ) else 1) * (v i) ^ 2
  have hQcont : Continuous Q := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((EuclideanSpace.proj i).continuous.pow 2)
  have hQe : Q (C e) < 0 := by
    change (∑ i, (if ν i < 0 then (-1 : ℝ) else 1) * (C e i) ^ 2) < 0
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [haxis i hi, zero_pow two_ne_zero, mul_zero])
      (fun h => (h (Finset.mem_univ k)).elim), ite_eq_left hk, neg_one_mul]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hcoord)
  have hQsmul (t : ℝ) (v : Spectral.Point d) : Q (t • v) = t ^ 2 * Q v := by
    simp only [Q, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, mul_pow]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  -- Divide the chart displacement by the signed ray parameter before taking the limit.
  let q : ℝ → Spectral.Point d := fun t => t⁻¹ • C (ψ (t • e))
  have hray : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hchartDeriv : HasDerivAt (ψ ∘ fun t : ℝ => t • e) e 0 := by
    simpa only [ContinuousLinearMap.id_apply] using
      hψ.comp_hasDerivAt_of_eq 0 hray (zero_smul ℝ e).symm
  have hq : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 (C e)) := by
    refine (C.continuous.continuousAt.tendsto.comp hchartDeriv.tendsto_slope_zero).congr ?_
    intro t
    change C (t⁻¹ • (ψ ((0 + t) • e) - ψ ((0 : ℝ) • e))) = _
    rw [zero_add, zero_smul, hzero, sub_zero, map_smul]
  have hbelow : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Q (q t) < 0 :=
    (hQcont.continuousAt.tendsto.comp hq).eventually (gt_mem_nhds hQe)
  have hsign : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < q t k * C e k :=
    (((EuclideanSpace.proj k).continuous.mul continuous_const).continuousAt.tendsto.comp hq)
      |>.eventually (lt_mem_nhds (mul_self_pos.mpr hcoord))
  have hinW : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z + t • e ∈ W := by
    have hcont : ContinuousAt (fun t : ℝ => z + t • e) 0 :=
      continuousAt_const.add hray.continuousAt
    have hWmem : W ∈ 𝓝 (z + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact hW.mem_nhds hzW
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually hWmem
  obtain ⟨r, hr, hgerm⟩ := Metric.mem_nhdsWithin_iff.mp (hinW.and (hbelow.and hsign))
  have hmem (t : ℝ) (ht : t ≠ 0) (hrt : |t| < r) :
      z + t • e ∈ V ∧ 0 < C (ψ (t • e)) k * (t * C e k) := by
    obtain ⟨htW, htQ, htSign⟩ := hgerm (show t ∈ Metric.ball 0 r ∩ {0}ᶜ from
      ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hrt,
        mem_compl_singleton_iff.mpr ht⟩)
    have htSource : t • e ∈ ψ.source := by
      obtain ⟨v, hv, heq⟩ := htW
      exact add_left_cancel heq ▸ hv.1
    have hscale : t • q t = C (ψ (t • e)) := by
      change t • (t⁻¹ • C (ψ (t • e))) = _
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    have hstrict : U.U (z + t • e) < U.U z := by
      apply sub_neg.mp
      rw [hsigned _ htSource]
      change (2 : ℝ)⁻¹ * Q (C (ψ (t • e))) < 0
      rw [← hscale, hQsmul]
      exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) htQ)
    refine ⟨⟨htW, hstrict⟩, ?_⟩
    rw [← hscale, PiLp.smul_apply, smul_eq_mul, mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.mpr ht) htSign
  have hpair (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) :
      (z - t • e ∈ V ∧ 0 < C (ψ ((z - t • e) - z)) k * (-t * C e k)) ∧
        (z + t • e ∈ V ∧ 0 < C (ψ ((z + t • e) - z)) k * (t * C e k)) := by
    have htAbs : |t| < r := by simpa only [abs_of_pos ht.1] using ht.2
    refine ⟨?_, ?_⟩
    · rw [sub_eq_add_neg, ← neg_smul, add_sub_cancel_left]
      exact hmem (-t) (neg_ne_zero.mpr ht.1.ne') (by rwa [abs_neg])
    · simpa only [add_sub_cancel_left] using hmem t ht.1.ne' htAbs
  rcases hcoord.lt_or_gt with hneg | hpos
  · refine ⟨W, L₂, L₁, hW, hzW, hne.symm, hc₂, hc₁, hunion.trans (union_comm _ _),
      hz₂, hz₁, r, hr, ?_⟩
    intro t ht
    obtain ⟨⟨hnV, hn⟩, hpV, hp⟩ := hpair t ht
    rw [hL₂, hL₁]
    have hn' := mul_pos_of_neg_of_neg (neg_neg_of_pos ht.1) hneg
    exact ⟨⟨hnV, pos_of_mul_pos_left hn hn'.le⟩,
      ⟨hpV, neg_of_mul_pos_left hp (mul_neg_of_pos_of_neg ht.1 hneg).le⟩⟩
  · refine ⟨W, L₁, L₂, hW, hzW, hne, hc₁, hc₂, hunion, hz₁, hz₂, r, hr, ?_⟩
    intro t ht
    obtain ⟨⟨hnV, hn⟩, hpV, hp⟩ := hpair t ht
    rw [hL₁, hL₂]
    have hn' := mul_neg_of_neg_of_pos (neg_neg_of_pos ht.1) hpos
    exact ⟨⟨hnV, neg_of_mul_pos_left hn hn'.le⟩,
      ⟨hpV, pos_of_mul_pos_left hp (mul_pos ht.1 hpos).le⟩⟩

/-- Every sufficiently small original ball has two lower components, labelled by the
canonical half-rays. -/
theorem canonical_axis_round_ball_sides {d : ℕ} {U : MorsePotential d} (a : IndexOnePoint U) :
    let z := a.val
    let e := (saddleGeometry a).1
    ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
      let V := Metric.ball z r ∩ {x | U.U x < U.U z}
      ∃ Lneg Lpos : Set (Spectral.Point d), Lneg ≠ Lpos ∧
        (∃ x ∈ V, Lneg = connectedComponentIn V x) ∧
        (∃ x ∈ V, Lpos = connectedComponentIn V x) ∧ V = Lneg ∪ Lpos ∧
        z ∈ closure Lneg ∧ z ∈ closure Lpos ∧
        ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∀ t ∈ Ioo (0 : ℝ) ρ, z - t • e ∈ Lneg ∧ z + t • e ∈ Lpos := by
  classical
  intro z e
  obtain ⟨W, N, P, hW, hzW, hNP, ⟨n, _, hn⟩, ⟨p, _, hp⟩, _, _, _, τ, hτ, haxis⟩ :=
    canonical_axis_orients_local_sides a
  let V₀ := W ∩ {x | U.U x < U.U z}
  obtain ⟨R₀, hR₀, hR₀W⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hzW)
  obtain ⟨ψ, _, ν, C, hsource, hzero, _, _, _, hsmooth, _, hderiv, hquad, _, _, _,
    hroots, hnz, _, hsigned, _⟩ := exists_normalized_critical_chart U z a.property.1
  obtain ⟨δ₀, hδ₀, hchart⟩ := critical_local_lower_components_in_chart U z a.property.1 ψ ν C
    hsource hzero hroots hnz hsigned
  obtain ⟨_, _, _, _, R₁, hR₁, hround⟩ :=
    normalized_chart_round_balls a ψ C hsource hzero hsmooth hderiv
  refine ⟨min R₀ R₁, lt_min hR₀ hR₁, ?_⟩
  intro r hr V
  have hrW : Metric.ball z r ⊆ W :=
    (Metric.ball_subset_ball (hr.2.le.trans (min_le_left _ _))).trans hR₀W
  have hVV₀ : V ⊆ V₀ := inter_subset_inter_left _ hrW
  obtain ⟨hsourceBall, _, hDnhds, hstar⟩ :=
    hround r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  let D := C '' (ψ '' ((fun x : Spectral.Point d => x - z) '' Metric.ball z r))
  let f : Spectral.Point d → Spectral.Point d := fun q => z + ψ.symm (C.symm q)
  let g : Spectral.Point d → Spectral.Point d := fun x => C (ψ (x - z))
  have hsrc {x : Spectral.Point d} (hx : x ∈ Metric.ball z r) : x - z ∈ ψ.source :=
    hsourceBall (mem_image_of_mem _ hx)
  have htgt {q : Spectral.Point d} (hq : q ∈ D) : C.symm q ∈ ψ.target := by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hq
    simpa only [C.symm_apply_apply] using ψ.map_source (hsourceBall hv)
  have hfg {x : Spectral.Point d} (hx : x ∈ Metric.ball z r) : f (g x) = x := by
    simp only [f, g, C.symm_apply_apply, ψ.left_inv (hsrc hx), add_sub_cancel]
  have hfBall {q : Spectral.Point d} (hq : q ∈ D) : f q ∈ Metric.ball z r := by
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
    change f (g x) ∈ Metric.ball z r
    rwa [hfg hx]
  obtain ⟨δ₁, hδ₁, hδ₁D⟩ := Metric.mem_nhds_iff.mp hDnhds
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδD : Metric.ball 0 δ ⊆ D :=
    (Metric.ball_subset_ball (min_le_right δ₀ δ₁)).trans hδ₁D
  let Wδ := (z + ·) '' (ψ.source ∩ ψ ⁻¹' (C ⁻¹' Metric.ball 0 δ))
  let Vδ := Wδ ∩ {x | U.U x < U.U z}
  have hVδV : Vδ ⊆ V := by
    refine inter_subset_inter_left _ ?_
    rintro _ ⟨v, ⟨hv, hvδ⟩, rfl⟩
    have h := hfBall (hδD (show C (ψ v) ∈ Metric.ball 0 δ from hvδ))
    simpa only [f, C.symm_apply_apply, ψ.left_inv hv] using h
  obtain ⟨_, _, _, hsides, _, _⟩ := hchart δ ⟨hδ, min_le_left δ₀ δ₁⟩
  obtain ⟨_, _, A, B, _, _, _, ⟨u, hu, hA⟩, ⟨v, hv, hB⟩, hAB, hzA, hzB⟩ :=
    hsides a.property.2
  -- The inverse image of a positive radial segment stays below the saddle level.
  have hreach (x : Spectral.Point d) (hx : x ∈ V) :
      ∃ y ∈ Vδ, y ∈ connectedComponentIn V x := by
    let q := g x
    have hq : q ∈ D := ⟨ψ (x - z), ⟨x - z, ⟨x, hx.1, rfl⟩, rfl⟩, rfl⟩
    let γ : ℝ → Spectral.Point d := fun t => f (t • q)
    have hscale {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • q ∈ D :=
      starConvex_zero_iff.mp hstar hq ht.1 ht.2
    have hcont : Continuous fun t : ℝ => t • q := continuous_id.smul continuous_const
    have hγ : ContinuousOn γ (Icc (0 : ℝ) 1) := continuousOn_const.add
      (ψ.symm.continuousOn.comp (C.symm.continuous.comp hcont).continuousOn
        (fun _ ht => htgt (hscale ht)))
    have hlower {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : γ t ∈ V := by
      have htD := hscale ⟨ht.1.le, ht.2⟩
      refine ⟨hfBall htD, sub_neg.mp ?_⟩
      change U.U (z + ψ.symm (C.symm (t • q))) - U.U z < 0
      rw [hquad _ (ψ.map_target (htgt htD)), ψ.right_inv (htgt htD), C.symm.map_smul,
        show C.symm q = ψ (x - z) from C.symm_apply_apply _]
      have hxq := hquad (x - z) (hsrc hx.1)
      rw [add_sub_cancel] at hxq
      simp only [map_smul, smul_apply, smul_eq_mul]
      let b := fderiv ℝ (fderiv ℝ U.U) z (ψ (x - z)) (ψ (x - z))
      change U.U x - U.U z = (2 : ℝ)⁻¹ * b at hxq
      calc
        (2 : ℝ)⁻¹ * (t * (t * b)) = t ^ 2 * ((2 : ℝ)⁻¹ * b) := by ring
        _ = t ^ 2 * (U.U x - U.U z) := by rw [← hxq]
        _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) (sub_neg.mpr hx.2)
    have hsmall : (fun t : ℝ => t • q) ⁻¹' Metric.ball 0 δ ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact Metric.ball_mem_nhds _ hδ)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hsmall
    let s := min (ε / 2) 1
    have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hε) zero_lt_one, min_le_right _ _⟩
    have hsδ : s • q ∈ Metric.ball 0 δ := hεsub (mem_ball_zero_iff.mpr (by
      rw [Real.norm_of_nonneg hs.1.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)))
    have hsW : γ s ∈ Wδ := by
      have ht := htgt (hδD hsδ)
      have hcoord : C (ψ (ψ.symm (C.symm (s • q)))) ∈ Metric.ball 0 δ := by
        rwa [ψ.right_inv ht, C.apply_symm_apply]
      exact ⟨ψ.symm (C.symm (s • q)), ⟨ψ.map_target ht, hcoord⟩, rfl⟩
    refine ⟨γ s, ⟨hsW, (hlower hs).2⟩, ?_⟩
    have hγone : γ 1 = x := by simpa only [γ, one_smul] using hfg hx.1
    have hγV : γ '' Ioc (0 : ℝ) 1 ⊆ V := by
      rintro _ ⟨t, ht, rfl⟩
      exact hlower ht
    exact (isPreconnected_Ioc.image γ (hγ.mono Ioc_subset_Icc_self)).subset_connectedComponentIn
      ⟨1, ⟨zero_lt_one, le_rfl⟩, hγone⟩ hγV (mem_image_of_mem γ hs)
  have hAV : A ⊆ connectedComponentIn V u :=
    hA ▸ connectedComponentIn_mono u hVδV
  have hBV : B ⊆ connectedComponentIn V v :=
    hB ▸ connectedComponentIn_mono v hVδV
  have hcover : V = connectedComponentIn V u ∪ connectedComponentIn V v := by
    refine Subset.antisymm ?_ (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _))
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hreach x hx
    rcases (show y ∈ A ∪ B from hAB ▸ hy) with hyA | hyB
    · exact Or.inl (((connectedComponentIn_eq hyx).trans
        (connectedComponentIn_eq (hAV hyA)).symm) ▸ mem_connectedComponentIn hx)
    · exact Or.inr (((connectedComponentIn_eq hyx).trans
        (connectedComponentIn_eq (hBV hyB)).symm) ▸ mem_connectedComponentIn hx)
  -- Components of the round lower set cannot cross between the oriented local sides.
  have hsplit {x y w : Spectral.Point d} (hx : x ∈ N) (hy : y ∈ P)
      (hxw : x ∈ connectedComponentIn V w) (hyw : y ∈ connectedComponentIn V w) : False := by
    have hxN : x ∈ connectedComponentIn V₀ n := hn ▸ hx
    have hyP : y ∈ connectedComponentIn V₀ p := hp ▸ hy
    have hyx : y ∈ connectedComponentIn V₀ x :=
      connectedComponentIn_mono x hVV₀ ((connectedComponentIn_eq hxw) ▸ hyw)
    have hnp := (connectedComponentIn_eq hxN).trans
      ((connectedComponentIn_eq hyx).trans (connectedComponentIn_eq hyP).symm)
    exact hNP ((hn.trans hnp).trans hp.symm)
  have he : ‖e‖ = 1 := (saddle_geometry_spec a).1
  let ρ := min r τ
  have hρ : 0 < ρ := lt_min hr.1 hτ
  have hρr : ρ ≤ r := min_le_left _ _
  have hrays (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) ρ) :
      (z - t • e ∈ V ∧ z - t • e ∈ N) ∧ (z + t • e ∈ V ∧ z + t • e ∈ P) := by
    obtain ⟨htN, htP⟩ := haxis t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have htNorm : ‖t • e‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le, he, mul_one]
      exact ht.2.trans_le hρr
    refine ⟨⟨⟨?_, (connectedComponentIn_subset V₀ n (hn ▸ htN)).2⟩, htN⟩,
      ⟨⟨?_, (connectedComponentIn_subset V₀ p (hp ▸ htP)).2⟩, htP⟩⟩
    · rwa [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    · rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  let t₀ := ρ / 2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) ρ := ⟨half_pos hρ, half_lt_self hρ⟩
  obtain ⟨⟨hnV, hnN⟩, hpV, hpP⟩ := hrays t₀ ht₀
  have horient {x y : Spectral.Point d}
      (hcov : V = connectedComponentIn V x ∪ connectedComponentIn V y)
      (hneg : z - t₀ • e ∈ connectedComponentIn V x) :
      connectedComponentIn V x ≠ connectedComponentIn V y ∧
        ∀ t ∈ Ioo (0 : ℝ) ρ, z - t • e ∈ connectedComponentIn V x ∧
          z + t • e ∈ connectedComponentIn V y := by
    have hpos : z + t₀ • e ∈ connectedComponentIn V y :=
      (show z + t₀ • e ∈ connectedComponentIn V x ∪ connectedComponentIn V y from
        hcov ▸ hpV).resolve_left (hsplit hnN hpP hneg)
    refine ⟨fun h => hsplit hnN hpP hneg (h.symm ▸ hpos), ?_⟩
    intro t ht
    obtain ⟨⟨htnV, htnN⟩, htpV, htpP⟩ := hrays t ht
    exact ⟨(show z - t • e ∈ connectedComponentIn V x ∪ connectedComponentIn V y from
      hcov ▸ htnV).resolve_right (fun h => hsplit htnN hpP h hpos),
      (show z + t • e ∈ connectedComponentIn V x ∪ connectedComponentIn V y from
      hcov ▸ htpV).resolve_left (hsplit hnN htpP hneg)⟩
  rcases (show z - t₀ • e ∈ connectedComponentIn V u ∪ connectedComponentIn V v from
      hcover ▸ hnV) with h | h
  · obtain ⟨hne, hgerm⟩ := horient hcover h
    exact ⟨_, _, hne, ⟨u, hVδV hu, rfl⟩, ⟨v, hVδV hv, rfl⟩, hcover,
      closure_mono hAV hzA, closure_mono hBV hzB, ρ, hρ, hρr, hgerm⟩
  · have hcover' := hcover.trans (union_comm _ _)
    obtain ⟨hne, hgerm⟩ := horient hcover' h
    exact ⟨_, _, hne, ⟨v, hVδV hv, rfl⟩, ⟨u, hVδV hu, rfl⟩, hcover',
      closure_mono hBV hzB, closure_mono hAV hzA, ρ, hρ, hρr, hgerm⟩

/-- The oriented local sides determine exactly the incident global strict-sublevel clusters. -/
theorem incident_strict_sublevel_clusters {d : ℕ} {U : MorsePotential d}
    (a : IndexOnePoint U) (W Lneg Lpos : Set (Spectral.Point d))
    (hW : IsOpen W) (hz : a.val ∈ W)
    (hneg : ∃ x ∈ W ∩ {x | U.U x < U.U a.val},
      Lneg = connectedComponentIn (W ∩ {x | U.U x < U.U a.val}) x)
    (hpos : ∃ x ∈ W ∩ {x | U.U x < U.U a.val},
      Lpos = connectedComponentIn (W ∩ {x | U.U x < U.U a.val}) x)
    (hdistinct : Lneg ≠ Lpos)
    (hcover : W ∩ {x | U.U x < U.U a.val} = Lneg ∪ Lpos)
    (hrays : ∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) r,
      a.val - t • (saddleGeometry a).1 ∈ Lneg ∧
        a.val + t • (saddleGeometry a).1 ∈ Lpos) :
    let V := {x | U.U x < U.U a.val}
    let cluster := fun v => ∃ x ∈ V, v = connectedComponentIn V x
    ∃ vneg vpos : Set (Spectral.Point d), cluster vneg ∧ cluster vpos ∧
      Lneg ⊆ vneg ∧ Lpos ⊆ vpos ∧
      (∀ v, cluster v → (a.val ∈ closure v ↔ v = vneg ∨ v = vpos)) ∧
      ∀ v w, SeparatingEdge U a.val v w ↔
        v = vneg ∧ w = vpos ∧ vneg ≠ vpos := by
  classical
  intro V cluster
  have _localSidesDistinct := hdistinct
  obtain ⟨xn, hxn, hn⟩ := hneg
  obtain ⟨xp, hxp, hp⟩ := hpos
  let N := connectedComponentIn V xn
  let P := connectedComponentIn V xp
  have hN : cluster N := ⟨xn, hxn.2, rfl⟩
  have hP : cluster P := ⟨xp, hxp.2, rfl⟩
  have hnsub : Lneg ⊆ N := hn ▸ connectedComponentIn_mono xn inter_subset_right
  have hpsub : Lpos ⊆ P := hp ▸ connectedComponentIn_mono xp inter_subset_right
  -- A common point identifies two global components.
  have hshared {v w : Set (Spectral.Point d)} (hv : cluster v) (hw : cluster w)
      {x : Spectral.Point d} (hxv : x ∈ v) (hxw : x ∈ w) : v = w := by
    obtain ⟨y, _, rfl⟩ := hv
    obtain ⟨z, _, rfl⟩ := hw
    exact (connectedComponentIn_eq hxv).trans (connectedComponentIn_eq hxw).symm
  -- Promote any local component using a point already in its global component.
  have hpromote {S L v : Set (Spectral.Point d)} (hS : S ⊆ V)
      (hL : ∃ y ∈ S, L = connectedComponentIn S y) (hv : cluster v)
      {x : Spectral.Point d} (hxL : x ∈ L) (hxv : x ∈ v) : L ⊆ v := by
    obtain ⟨y, _, rfl⟩ := hL
    obtain ⟨z, _, rfl⟩ := hv
    rw [connectedComponentIn_eq hxv]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxL
      ((connectedComponentIn_subset S y).trans hS)
  obtain ⟨τ, hτ, haxis⟩ := hrays
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) τ) := by
    rw [closure_Ioo hτ.ne]
    exact ⟨le_rfl, hτ.le⟩
  have hzN : a.val ∈ closure N := by
    have hc : Continuous (fun t : ℝ => a.val - t • (saddleGeometry a).1) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa only [zero_smul, sub_zero] using hc.continuousWithinAt.mem_closure hzero
      (fun t ht => hnsub (haxis t ht).1)
  have hzP : a.val ∈ closure P := by
    have hc : Continuous (fun t : ℝ => a.val + t • (saddleGeometry a).1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hc.continuousWithinAt.mem_closure hzero
      (fun t ht => hpsub (haxis t ht).2)
  refine ⟨N, P, hN, hP, hnsub, hpsub, ?_, ?_⟩
  · intro v hv
    constructor
    · intro hzv
      obtain ⟨x, hxW, hxv⟩ := mem_closure_iff.mp hzv W hW hz
      have hxV : x ∈ V := by
        obtain ⟨y, _, hy⟩ := hv
        exact connectedComponentIn_subset V y (hy ▸ hxv)
      rcases (show x ∈ Lneg ∪ Lpos from hcover ▸ ⟨hxW, hxV⟩) with hxn | hxp
      · exact Or.inl (hshared hv hN hxv (hnsub hxn))
      · exact Or.inr (hshared hv hP hxv (hpsub hxp))
    · rintro (rfl | rfl)
      · exact hzN
      · exact hzP
  · intro v w
    constructor
    · rintro ⟨b, hb, hne, hv, hw, R, hR, hballs⟩
      have hba : b = a := Subtype.ext hb
      subst b
      obtain ⟨A, B, _, _, _, _, _, _, hAv, hBw, ρ, hρ, hgerm⟩ :=
        hballs (R / 2) ⟨half_pos hR, half_lt_self hR⟩
      let t := min τ ρ / 2
      have ht : 0 < t := half_pos (lt_min hτ hρ)
      have htτ : t < τ := (half_lt_self (lt_min hτ hρ)).trans_le (min_le_left _ _)
      have htρ : t < ρ := (half_lt_self (lt_min hτ hρ)).trans_le (min_le_right _ _)
      have hvN : v = N := hshared hv hN (hAv (hgerm t ⟨ht, htρ⟩).1)
        (hnsub (haxis t ⟨ht, htτ⟩).1)
      have hwP : w = P := hshared hw hP (hBw (hgerm t ⟨ht, htρ⟩).2)
        (hpsub (haxis t ⟨ht, htτ⟩).2)
      exact ⟨hvN, hwP, hvN ▸ hwP ▸ hne⟩
    · rintro ⟨rfl, rfl, hNP⟩
      obtain ⟨R, hR, hballs⟩ := canonical_axis_round_ball_sides a
      refine ⟨a, rfl, hNP, hN, hP, R, hR, ?_⟩
      intro r hr
      obtain ⟨A, B, hAB, hA, hB, hcov, hzA, hzB, ρ, hρ, _, hgerm⟩ := hballs r hr
      let t := min τ ρ / 2
      have ht : 0 < t := half_pos (lt_min hτ hρ)
      have htτ : t < τ := (half_lt_self (lt_min hτ hρ)).trans_le (min_le_left _ _)
      have htρ : t < ρ := (half_lt_self (lt_min hτ hρ)).trans_le (min_le_right _ _)
      have hAN : A ⊆ N := hpromote inter_subset_right hA hN
        (hgerm t ⟨ht, htρ⟩).1 (hnsub (haxis t ⟨ht, htτ⟩).1)
      have hBP : B ⊆ P := hpromote inter_subset_right hB hP
        (hgerm t ⟨ht, htρ⟩).2 (hpsub (haxis t ⟨ht, htτ⟩).2)
      exact ⟨A, B, hAB, hA, hB, hcov, hzA, hzB, hAN, hBP, ρ, hρ, hgerm⟩

end EyringKramer.Multiwell.Hierarchy

end
