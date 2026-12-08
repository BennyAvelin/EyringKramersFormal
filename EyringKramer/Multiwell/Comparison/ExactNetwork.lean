/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Multiwell.Comparison.GreenLoad
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
import EyringKramer.Multiwell.Analytic.AnalyticTime
import EyringKramer.Multiwell.Comparison.PoissonRatio
import EyringKramer.Multiwell.Comparison.LoadComparison
import EyringKramer.Multiwell.Comparison.CapacityComparison
import EyringKramer.Multiwell.Comparison.References
import EyringKramer.Multiwell.Comparison.TargetSeparation
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Comparison.ReferenceCubes
import EyringKramer.Multiwell.Comparison.QuotientError
import EyringKramer.Multiwell.Geometry.Neighborhoods
import EyringKramer.Multiwell.Geometry.Targets
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.Network.GroundedForm

/-! # The exact grounded Green formula for the mean time

The scalar error calculation uses the shared `product_quotient_error` inequality
with the full network load.
-/

public section

open Filter Matrix MeasureTheory Set Topology

namespace EyringKramer.Multiwell.Comparison

/-- On compacts of the starting cluster, the mean time agrees with the full exact
Green load up to an exponentially small relative error. -/
theorem mean_time_grounded_green_error {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hdet : ∀ ε, IsUnit (groundedLaplacian G P.D (κ ε)).det)
    (hB : IsMinimumBallTarget U (absorbingSet P))
    (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hT : ∀ ε, IsNetworkMeanHittingTime U hB ε (T ε))
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKu : K ⊆ P.u.val.val) :
    ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x / ((groundedGreen G P.D (κ ε) (hdet ε) *ᵥ
        (fun v => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)) P.u) - 1| ≤
          C * Real.exp (-δ / ε) := by
  classical
  have hweight (ε : Ioc (0 : ℝ) 1) (e : ↥G.E) : 0 < κ ε e :=
    LocalSaddle.saddle_conductance_pos (N.box e.val) ε (κ ε e) (hκ ε e)
  choose cstar hu hmin hrest using fun ε => Network.exists_unique_network_committor
    G P.D P.targets_subset P.targets_nonempty P.u (κ ε) (hweight ε)
  choose q gq hq hqrest using fun ε => Analytic.committor_exists_unique U P.m.val
    (A.radius P.m) (A.radius_pos P.m) (absorbingSet P) hB
    (Geometry.starting_ball_disjoint_absorbingSet P) ε
  obtain ⟨Cf, δf, εf, hCf, hδf, hεf, hflat⟩ :=
    mean_time_committor_capacity_ratio P N hB T hT q gq hq K hK hKu
  obtain ⟨_, Cl, δl, εl, hCl, hδl, hεl, hload⟩ :=
    committor_integral_network_load P N κ hκ q gq hq cstar hu hmin
  obtain ⟨hgreen, _⟩ := green_load_pos_and_comparable P N κ hκ hdet cstar hu hmin
  obtain ⟨ref, hminRef, hstart, _⟩ := exists_reference_minima P N
  obtain ⟨η₀, hη₀, hcapacity⟩ := capacity_and_committor_network_error P N ref hminRef
    hstart κ hκ q gq hq cstar hu hmin
  obtain ⟨Cc, δc, εc, hCc, hδc, hεc, hcapacity⟩ :=
    hcapacity (η₀ / 2) (half_pos hη₀) (half_lt_self hη₀)
      (fun v => (exists_reference_cube (ref v).val (η₀ / 2) (half_pos hη₀)).some)
  let D := max Cf (max (Cl * Cl) Cc)
  let δ := min δf (min δl δc)
  have hD : 0 < D := hCf.trans_le (le_max_left _ _)
  have hδ : 0 < δ := lt_min hδf (lt_min hδl hδc)
  have hdecay : Tendsto (fun e : ℝ => D * Real.exp (-δ / e)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ)).const_mul D
  obtain ⟨εs, hεs, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨8 * D, δ, min εf (min εl (min εc εs)),
    mul_pos (by norm_num) hD, hδ, lt_min hεf (lt_min hεl (lt_min hεc hεs)), ?_⟩
  intro ε hε x hx
  have hεls := hε.trans (min_le_right _ _)
  have hεcs := hεls.trans (min_le_right _ _)
  let k := networkEnergy G P.D (κ ε) (cstar ε)
  let load := ∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * cstar ε v
  let I := ∫ y, q ε y ∂gibbs U.U ε
  let a := gibbsEnergy U.U ε (gq ε) (gq ε) / k
  let b := I / load
  let f := T ε x / (I / gibbsEnergy U.U ε (gq ε) (gq ε))
  let r := D * Real.exp (-δ / (ε : ℝ))
  have hr : r ≤ 1 / 2 :=
    (hsmall ⟨ε.property.1, hεcs.trans (min_le_right _ _)⟩).le
  have hrate (t : ℝ) (ht : δ ≤ t) :
      Real.exp (-t / (ε : ℝ)) ≤ Real.exp (-δ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ht) ε.property.1.le)
  have hk : 0 < k := (hrest ε).2.2.2
  have hpos : 0 < load := by
    have hg := (hgreen ε).2
    rw [(hgreen ε).1] at hg
    exact ((div_pos_iff.mp hg).resolve_right (fun h => (not_lt_of_ge hk.le) h.2)).1
  have hf : |f - 1| ≤ r :=
    (hflat ε (hε.trans (min_le_left _ _)) x hx).trans
      (mul_le_mul (le_max_left _ _) (hrate δf (min_le_left _ _))
        (Real.exp_pos _).le hD.le)
  have ha : |a - 1| ≤ r :=
    ((hcapacity ε (hεcs.trans (min_le_left _ _))).1).trans
      (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (hrate δc ((min_le_right _ _).trans (min_le_right _ _)))
        (Real.exp_pos _).le hD.le)
  have hb : |b - 1| ≤ r := by
    obtain ⟨herror, hlower⟩ := hload ε (hεls.trans (min_le_left _ _))
    change |I / load - 1| ≤ r
    rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    calc
      |I - load| ≤ Cl *
          ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) * Real.exp (-δl / ε) := herror
      _ ≤ Cl * (Cl * load) * Real.exp (-δl / ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlower hCl.le)
          (Real.exp_pos _).le
      _ ≤ r * load := by
        have hbound := mul_le_mul
          ((le_max_left (Cl * Cl) Cc).trans (le_max_right _ _))
          (hrate δl ((min_le_right _ _).trans (min_le_left _ _)))
          (Real.exp_pos _).le hD.le
        calc
          _ = (Cl * Cl * Real.exp (-δl / (ε : ℝ))) * load := by ring
          _ ≤ r * load := mul_le_mul_of_nonneg_right hbound hpos.le
  have haLower : (1 / 2 : ℝ) ≤ a := by linarith only [(abs_le.mp ha).1, hr]
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) haLower
  have hbPos : 0 < b := by linarith only [(abs_le.mp hb).1, hr]
  have hI : I ≠ 0 := (div_ne_zero_iff.mp hbPos.ne').1
  have hcap : gibbsEnergy U.U ε (gq ε) (gq ε) ≠ 0 :=
    (div_ne_zero_iff.mp haPos.ne').1
  have heq : T ε x / ((groundedGreen G P.D (κ ε) (hdet ε) *ᵥ
      (fun v => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)) P.u) =
      f * b / a := by
    rw [(hgreen ε).1]
    dsimp only [f, b, a, I, load, k] at *
    field_simp
  rw [heq]
  simpa only [r, mul_assoc] using (product_quotient_error hr hf hb ha)

/-- Every compatible saddle-box family gives a positive grounded Green load that
approximates the mean hitting time with exponential accuracy on starting-cluster compacts. -/
theorem mean_time_network {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let B := absorbingSet P
    Nonempty (SaddleNeighborhoods A P.h) ∧
    ∃ hB : IsMinimumBallTarget U B, ∀ N : SaddleNeighborhoods A P.h,
      ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
          (Q : ∀ ε, IsUnit (groundedLaplacian G P.D (κ ε)).det)
          (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) ∧
        (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
        let S := fun ε => (groundedGreen G P.D (κ ε) (Q ε) *ᵥ fun v =>
          clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
        (∀ ε, 0 < S ε) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
          ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            ∀ x ∈ K, |T ε x / S ε - 1| ≤ C * Real.exp (-c / ε)) := by
  classical
  have hB := Geometry.absorbingSet_isMinimumBallTarget P
  refine ⟨Geometry.exists_saddle_neighborhoods A P.h P.h_lt_H, hB, ?_⟩
  intro N
  choose κ hκ using fun (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) =>
    (LocalSaddle.conductance_exists_unique (N.box z.val) ε).1.exists
  have hweight (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) : 0 < κ ε z :=
    (LocalSaddle.conductance_exists_unique (N.box z.val) ε).2 (κ ε z) (hκ ε z)
  have hdet (ε : Ioc (0 : ℝ) 1) : IsUnit (groundedLaplacian G P.D (κ ε)).det :=
    (Network.grounded_laplacian_posDef G P.D P.targets_subset P.targets_nonempty
      (κ ε) (hweight ε)).2.2
  choose T hT using fun ε =>
    (Analytic.network_mean_hitting_time_existsUnique U (absorbingSet P) hB ε).exists
  choose cstar hu hmin _ using fun ε => Network.exists_unique_network_committor
    G P.D P.targets_subset P.targets_nonempty P.u (κ ε) (hweight ε)
  have hgreen := (green_load_pos_and_comparable P N κ hκ hdet cstar hu hmin).1
  refine ⟨κ, hdet, T, hκ, hT, fun ε => (hgreen ε).2, ?_⟩
  intro K hK hKu
  obtain ⟨C, c, ε₀, _, hc, hε₀, herror⟩ :=
    mean_time_grounded_green_error P N κ hκ hdet hB T hT K hK hKu
  exact ⟨C, c, ε₀, hc, hε₀, herror⟩

end EyringKramer.Multiwell.Comparison
