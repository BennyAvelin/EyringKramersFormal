/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.Orientation
public import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Poisson.Sobolev
import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Multiwell.Comparison.TrialEstimates
import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Sobolev.Leibniz

/-! # Sobolev admissibility of the comparison trial -/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
  {A : MinimumBalls L} {h : ℝ}

private theorem trial_inactive_endpoints (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (z : HeightSaddle L) (hz : z ∉ G.E) :
    clusterValue G c (G.tail z) = clusterValue G c (G.head z) := by
  classical
  by_cases heq : G.tail z = G.head z
  · rw [heq]
  · have hnot : ¬ (G.tail z ∈ G.V ∨ G.head z ∈ G.V) :=
      fun hv => hz (G.complete z heq hv)
    simp only [clusterValue, dite_eq_right (fun ht => hnot (Or.inl ht)),
      dite_eq_right (fun hh => hnot (Or.inr hh))]

private theorem trial_affine_range {a b t : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : a + (b - a) * t ∈ Icc 0 1 := by
  simpa only [AffineMap.lineMap_apply_ring', mul_comm t (b - a), add_comm] using
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).lineMap_mem ha hb ht

private theorem trial_smooth_h1 (ε : Ioc (0 : ℝ) 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) : MemWeightedH1 U.U ε f (gradient f) := by
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  exact ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hf.of_le (by simp)).contDiffOn),
    hf.continuous.memLp_of_hasCompactSupport hfc, hfc.memLp_gradient (hf.of_le (by simp))⟩

private theorem trial_cutoff_variation (ε : Ioc (0 : ℝ) 1)
    {ψ v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hv : IsWeakGradient v g) (hv2 : MemLp v 2 volume) (hg2 : MemLp g 2 volume) :
    MemWeightedH1 U.U ε (fun x => ψ x * v x)
      (fun x => ψ x • g x + v x • gradient ψ x) := by
  have hvw := memLp_two_gibbs_of_volume (U := U) ε hv2
  have hgw := memLp_two_gibbs_of_volume (U := U) ε hg2
  have hψtop := hψ.continuous.memLp_top_of_hasCompactSupport hcψ (gibbs U.U ε)
  have hgψtop := ((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_gradient one_ne_zero
    ).memLp_top_of_hasCompactSupport hcψ.gradient (gibbs U.U ε)
  refine ⟨?_, hψtop.mul hvw, ?_⟩
  · exact Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      ((Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hv).contDiff_smul_gradient hψ)
  · exact (hψtop.smul hgw).add (by
      exact hvw.smul hgψtop)

private theorem trial_patch_h1 (N : SaddleNeighborhoods A h) (B : ClusterBumps N)
    (G : ClusterGraph L) (c : ↥G.V → ℝ) (ε : Ioc (0 : ℝ) 1)
    (z : HeightSaddle L) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : LocalSaddle.IsBoxCutoff (N.box z) ψ)
    (w : ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ↥G.E → ℝ)
    (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
      IsSaddleConductance (N.box e.val) ε (k e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = k e) :
    ∃ g, MemWeightedH1 U.U ε
      (fun x => ψ x * (boxInterpolation G c
        (fun e x => LocalSaddle.lifting (N.box e.val) x + w e x) z x -
          exteriorLift B G c x)) g := by
  classical
  have hF := exteriorLift_contDiff B G c
  by_cases hz : z ∈ G.E
  · let e : ↥G.E := ⟨z, hz⟩
    let f := fun x => ψ x *
      (localInterpolation G c z (LocalSaddle.lifting (N.box z)) x - exteriorLift B G c x)
    have hlift : ContDiff ℝ (⊤ : ℕ∞) (LocalSaddle.lifting (N.box z)) :=
      (N.box z).smooth.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
      have hψsmooth := hψ.1
      unfold f localInterpolation orientProfile
      split <;> fun_prop
    have hfc : HasCompactSupport f := hψ.2.2.2.1.mul_right
    have hs := trial_smooth_h1 (U := U) ε hf hfc
    let σ := (G.orientation z).val
    let p := fun x => orientProfile G z (LocalSaddle.lifting (N.box z) x)
    have hp : ContDiff ℝ (⊤ : ℕ∞) p := by
      unfold p orientProfile
      split <;> fun_prop
    have hpweak : IsWeakGradient p (gradient p) :=
      Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hp.of_le (by simp)).contDiffOn)
    have hpgrad (x) : gradient p x = σ • gradient (LocalSaddle.lifting (N.box z)) x := by
      rcases (G.orientation z).property with hs | hs
      · simp only [p, σ, orientProfile, hs, ite_true, one_smul]
      · simp only [p, σ, orientProfile, hs, show (-1 : ℝ) ≠ 1 by norm_num, ite_false,
          sub_eq_add_neg, TauCeti.gradient_const_add, neg_one_smul]
        exact TauCeti.gradient_neg
    have hq := (oriented_interpolation_energy z (N.box z) c ε (w e) (gw e) (k e) (hw e)).1
    have hσ : IsWeakGradient (fun x => σ * w e x) (fun x => σ • gw e x) := by
      apply (hq.sub hpweak).congr_ae
      · apply ae_of_all
        intro x
        rcases (G.orientation z).property with hs | hs <;>
          simp only [Pi.sub_apply, p, σ, orientProfile, hs, ite_true,
            show (-1 : ℝ) ≠ 1 by norm_num, ite_false] <;> ring
      · apply ae_of_all
        intro x
        simp only [Pi.sub_apply, hpgrad, orientGradient, smul_add, σ, add_sub_cancel_left]
    have hv := trial_cutoff_variation (U := U) ε hψ.1 hψ.2.2.2.1 hσ
      ((hw e).1.2.1.const_smul σ) ((hw e).1.2.2.1.const_smul σ)
    let a := clusterDifference G c z
    have hv' : MemWeightedH1 U.U ε (fun x => a * (ψ x * (σ * w e x)))
        (a • (fun x => ψ x • (σ • gw e x) + (σ * w e x) • gradient ψ x)) :=
      ⟨hv.1.const_smul a, hv.2.1.const_smul a, hv.2.2.const_smul a⟩
    have heq : (fun x => ψ x * (boxInterpolation G c
        (fun e x => LocalSaddle.lifting (N.box e.val) x + w e x) z x -
          exteriorLift B G c x)) = f + (fun x => a * (ψ x * (σ * w e x))) := by
      funext x
      simp only [boxInterpolation, dite_eq_left hz, Pi.add_apply, f, localInterpolation,
        orientProfile, a, σ]
      rcases (G.orientation z).property with hs | hs <;> rw [hs] <;> norm_num <;> ring
    rw [heq]
    exact ⟨_, hs.1.add hv'.1, hs.2.1.add hv'.2.1, hs.2.2.add hv'.2.2⟩
  · have heq : (fun x => ψ x * (boxInterpolation G c
        (fun e x => LocalSaddle.lifting (N.box e.val) x + w e x) z x -
          exteriorLift B G c x)) =
        (fun x => ψ x * (clusterValue G c (G.tail z) - exteriorLift B G c x)) := by
      simp only [boxInterpolation, dite_eq_right hz]
    rw [heq]
    exact ⟨_, trial_smooth_h1 (U := U) ε
      (hψ.1.mul (contDiff_const.sub hF)) hψ.2.2.2.1.mul_right⟩

private theorem trial_local_range (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (hc : ∀ v, c v ∈ Icc 0 1) (N : SaddleNeighborhoods A h)
    (ε : Ioc (0 : ℝ) 1) (e : ↥G.E)
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (hw : LocalSaddle.MemVariation (N.box e.val) w gw ∧
      IsSaddleConductance (N.box e.val) ε k ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x) = k) :
    ∀ᵐ x ∂volume, localInterpolation G c e.val
      (fun x => LocalSaddle.lifting (N.box e.val) x + w x) x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hN, _, _, hconductance⟩ := LocalSaddle.affine_trace_class (N.box e.val)
  have hmin := ((hconductance ε k).mp hw.2.1).2
  have hin := LocalSaddle.box_minimizer_mem_Icc (N.box e.val) ε w gw hw.1
    (fun v g hv => hw.2.2.symm ▸ hmin v g hv)
  have hq : ∀ᵐ x ∂volume,
      LocalSaddle.lifting (N.box e.val) x + w x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [(ae_restrict_iff' hN.measurableSet).mp hin, hw.1.2.2.2]
      with x hx hzero
    by_cases hxin : x ∈ (N.box e.val).domain
    · exact hx hxin
    · rw [hzero hxin, add_zero]
      exact (N.box e.val).bounds _
  filter_upwards [hq] with x hx
  apply trial_affine_range (clusterValue_mem_Icc G c hc _)
    (clusterValue_mem_Icc G c hc _)
  unfold orientProfile
  split
  · exact hx
  · exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

private theorem trial_on_clusterBalls (N : SaddleNeighborhoods A h) (B : ClusterBumps N)
    (G : ClusterGraph L) (c : ↥G.V → ℝ) (v : ↥G.V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A.clusterBalls v.val) :
    exteriorLift B G c x = c v ∧ ∀ z, x ∉ (N.box z).domain := by
  classical
  obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hx
  have hout (z) : x ∉ (N.box z).domain := fun hdom =>
    Set.disjoint_left.mp (N.avoids_balls z m) (subset_closure hdom) hxm
  have hv := G.vertex_cluster v.val v.property
  have hnear := exteriorLift_eq_near_label B G c hv
    (clusterBalls_subset_labeledPiece N hv hx)
  refine ⟨?_, hout⟩
  simpa only [clusterValue, dite_eq_left v.property] using hnear.eq_of_nhds

/-- The finite saddle patches give an admissible trial with its prescribed range and values. -/
theorem glued_trial_memWeightedH1 {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (B : ClusterBumps N) (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) (c : ↥G.V → ℝ)
    (hc : ∀ v, c v ∈ Icc 0 1) (ε : Ioc (0 : ℝ) 1)
    (w : ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ↥G.E → ℝ)
    (hw : ∀ e : ↥G.E, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
      IsSaddleConductance (N.box e.val) ε (k e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = k e) :
    let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
    let _gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
    let Φ := gluedTrial N B G c χ qz
    (∃ gΦ, MemWeightedH1 U.U ε Φ gΦ) ∧
      (∀ᵐ x ∂volume, Φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ v : ↥G.V, ∀ᵐ x ∂volume.restrict (A.clusterBalls v.val), Φ x = c v) ∧
      (∀ z, z ∉ G.E → ∀ x,
        boxInterpolation G c qz z x = clusterValue G c (G.head z)) ∧
      (∀ e : ↥G.E, ∀ᵐ x ∂volume,
        localInterpolation G c e.val (qz e) x ∈ Icc (0 : ℝ) 1) := by
  classical
  intro qz _gz Φ
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Fintype (HeightSaddle L) := hfinite.fintype
  let F := exteriorLift B G c
  let P := fun (z : HeightSaddle L) x => χ z x * (boxInterpolation G c qz z x - F x)
  have hP (z : HeightSaddle L) : ∃ g, MemWeightedH1 U.U ε (P z) g :=
    trial_patch_h1 N B G c ε z (χ z) (hχ z) w gw k hw
  choose gP hgP using hP
  have hsum (s : Finset (HeightSaddle L)) :
      MemWeightedH1 U.U ε (fun x => ∑ z ∈ s, P z x) (fun x => ∑ z ∈ s, gP z x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨isWeakGradient_zero, MemLp.zero, MemLp.zero⟩
    | @insert z s hz ih =>
      simp only [Finset.sum_insert hz]
      exact ⟨(hgP z).1.add ih.1, (hgP z).2.1.add ih.2.1, (hgP z).2.2.add ih.2.2⟩
  have hFw := trial_smooth_h1 (U := U) ε (exteriorLift_contDiff B G c)
    (exteriorLift_hasCompactSupport B G c)
  have hpatch (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin d)) :
      (N.box z).domain.indicator
        (fun y => χ z y * (boxInterpolation G c qz z y - F y)) x = P z x := by
    by_cases hx : x ∈ (N.box z).domain
    · exact indicator_of_mem hx _
    · have hzero : χ z x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxχ => hx ((hχ z).2.2.1 hxχ))
      simp only [indicator_of_notMem hx, P, hzero, zero_mul]
  have hΦ : Φ = F + (fun x => ∑ z : HeightSaddle L, P z x) := by
    funext x
    simp only [Φ, gluedTrial, hpatch, finsum_eq_sum_of_fintype, F, Pi.add_apply]
  have hlocal (e : ↥G.E) : ∀ᵐ x ∂volume,
      localInterpolation G c e.val (qz e) x ∈ Icc (0 : ℝ) 1 :=
    trial_local_range G c hc N ε e (w e) (gw e) (k e) (hw e)
  refine ⟨?_, ?_, ?_, ?_, hlocal⟩
  · rw [hΦ]
    exact ⟨_, hFw.1.add (hsum Finset.univ).1,
      hFw.2.1.add (hsum Finset.univ).2.1, hFw.2.2.add (hsum Finset.univ).2.2⟩
  · have hboxrange : ∀ᵐ x ∂volume, ∀ z, boxInterpolation G c qz z x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_all_iff.mpr hlocal] with x hx z
      unfold boxInterpolation
      split
      · rename_i hz
        exact hx ⟨z, hz⟩
      · exact clusterValue_mem_Icc G c hc _
    filter_upwards [hboxrange] with x hx
    by_cases hxin : ∃ z, x ∈ (N.box z).domain
    · obtain ⟨z, hz⟩ := hxin
      have hother (u : HeightSaddle L) (hu : u ≠ z) :
          (N.box u).domain.indicator
            (fun y => χ u y * (boxInterpolation G c qz u y - F y)) x = 0 := by
        apply indicator_of_notMem
        intro hxu
        exact Set.disjoint_left.mp (N.disjoint hu) (subset_closure hxu) (subset_closure hz)
      have heq : Φ x = χ z x * boxInterpolation G c qz z x + (1 - χ z x) * F x := by
        change F x + ∑ᶠ u : HeightSaddle L, _ = _
        rw [finsum_eq_single _ z hother, indicator_of_mem hz]
        ring
      rw [heq]
      convert trial_affine_range (exteriorLift_mem_Icc B G c hc x) (hx z) ((hχ z).2.1 x)
        using 1; ring
    · have heq : Φ x = F x := by
        change F x + ∑ᶠ z : HeightSaddle L, _ = _
        rw [finsum_eq_zero_of_forall_eq_zero (fun z =>
          indicator_of_notMem (not_exists.mp hxin z) _), add_zero]
      rw [heq]
      exact exteriorLift_mem_Icc B G c hc x
  · intro v
    filter_upwards [ae_restrict_mem (A.measurableSet_clusterBalls v.val)] with x hx
    obtain ⟨hvalue, hout⟩ := trial_on_clusterBalls N B G c v hx
    change F x + ∑ᶠ z : HeightSaddle L, _ = c v
    rw [finsum_eq_zero_of_forall_eq_zero (fun z => indicator_of_notMem (hout z) _), add_zero]
    exact hvalue
  · intro z hz x
    simp only [boxInterpolation, dite_eq_right hz, trial_inactive_endpoints G c z hz]

end EyringKramer.Multiwell.Comparison
