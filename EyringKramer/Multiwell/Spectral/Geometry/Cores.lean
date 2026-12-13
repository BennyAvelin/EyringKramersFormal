/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Spectral.Analytic.GaussianBounds
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Slow cores and the off-core gap

Slow cores are unions of balls around minima at the reference height. The off-core gap
measures how far the potential stays above the reference height outside the core interiors
and target clusters.
-/

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The minimum balls in one cluster whose centers have the specified height. -/
def slowCore (A : MinimumBalls L) (h : ℝ) (v : Set (Point d)) : Set (Point d) :=
  ⋃ m : ↥A.minima, ⋃ _ : m.val ∈ v ∧ U.U m.val = h, A.ball m

/-- The union of the cores of all slow vertices. -/
def slowCores (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) : Set (Point d) :=
  ⋃ v : SlowVertex G A D h, slowCore A h v.val.val.val

/-- The union of the target clusters, as distinct from the target balls. -/
def targetClusters (D : Finset (Set (Point d))) : Set (Point d) :=
  ⋃ v ∈ D, v

/-- Points outside the target clusters and the interiors of the slow cores. -/
def offCoreSet (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) : Set (Point d) :=
  (targetClusters D ∪ interior (slowCores G A D h))ᶜ

open Classical in
/-- The infimum of `U(x) - h` over the off-core set, capped at one.
The value is one when the set is empty. -/
def offCoreGap (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) : ℝ :=
  if offCoreSet G A D h = ∅ then 1
  else min 1 (sInf ((fun x => U.U x - h) '' offCoreSet G A D h))

/-- The fixed quarter-gap rate used in localization. -/
def coreRate (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) : ℝ :=
  offCoreGap G A D h / 4

/-- A point belongs to the slow core exactly when it lies in a ball centered
at a minimum of height `h` in the cluster. -/
@[simp] theorem mem_slowCore (A : MinimumBalls L) (h : ℝ) (v : Set (Point d))
    (x : Point d) : x ∈ slowCore A h v ↔
      ∃ m : ↥A.minima, (m.val ∈ v ∧ U.U m.val = h) ∧ x ∈ A.ball m := by
  simp only [slowCore, mem_iUnion, exists_prop]

/-- The slow cores are compact unions of height-zero minimum balls inside their clusters. -/
theorem slowCore_eq_union (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) :
    (∀ v : SlowVertex G A D 0, slowCore A 0 v.val.val.val =
      (⋃ m : ↥A.minima, ⋃ _ : m.val ∈ v.val.val.val ∧ U.U m.val = 0, A.ball m)) ∧
    slowCores G A D 0 = (⋃ v : SlowVertex G A D 0, slowCore A 0 v.val.val.val) ∧
    (∀ v : SlowVertex G A D 0, IsCompact (slowCore A 0 v.val.val.val) ∧
      slowCore A 0 v.val.val.val ⊆ v.val.val.val ∧
      slowCore A 0 v.val.val.val ⊆ A.clusterBalls v.val.val.val) := by
  refine ⟨fun _ => rfl, rfl, fun v => ⟨?_, ?_, ?_⟩⟩
  · exact isCompact_closedBallUnion Subtype.val A.radius
      {m | m.val ∈ v.val.val.val ∧ U.U m.val = 0}
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := (mem_slowCore A 0 _ x).mp hx
    obtain ⟨q, _, hv⟩ := G.vertex_cluster _ v.val.val.property
    have hmq : m.val ∈ connectedComponentIn {y | U.U y < L.H} q := hv ▸ hm.1
    have hmH : U.U m.val < L.H := connectedComponentIn_subset _ _ hmq
    have hcomp : connectedComponentIn {y | U.U y < L.H} m.val = v.val.val.val :=
      (connectedComponentIn_eq hmq).symm.trans hv.symm
    exact hcomp ▸ A.below m hmH hxm
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := (mem_slowCore A 0 _ x).mp hx
    exact A.mem_clusterBalls.mpr ⟨m, hm.1, hxm⟩

set_option linter.unusedVariables false in
open Classical in
/-- The off-core set is closed, with the prescribed gap and quarter-gap rate. -/
theorem offCoreGap_eq (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty) :
    offCoreSet G A D 0 = (targetClusters D ∪ interior (slowCores G A D 0))ᶜ ∧
    offCoreGap G A D 0 = (if offCoreSet G A D 0 = ∅ then 1
      else min 1 (sInf ((fun x => U.U x - 0) '' (offCoreSet G A D 0)))) ∧
    coreRate G A D 0 = offCoreGap G A D 0 / 4 ∧ IsClosed (offCoreSet G A D 0) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hTargets : IsOpen (targetClusters D) := by
    unfold targetClusters
    refine isOpen_biUnion (s := (D : Set (Set (Point d)))) ?_
    intro v hv
    obtain ⟨x, _, rfl⟩ := G.vertex_cluster v (hD hv)
    exact (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  exact (hTargets.union isOpen_interior).isClosed_compl

set_option linter.unusedVariables false in
open MeasureTheory in
/-- The Gibbs mass of each minimum ball has a common lower bound at the Gaussian scale. -/
theorem minimum_ball_mass_lower (A : MinimumBalls L) :
    ∃ cA > (0 : ℝ), ∀ (m : ↥A.minima) (ε : Noise),
      cA * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε) ≤
        (∫ x in A.ball m, (1 : ℝ) ∂gibbs U.U ε) := by
  have hmass (m : ↥A.minima) : ∃ c > (0 : ℝ), ∀ ε : Noise,
      c * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε) ≤
        (∫ x in A.ball m, (1 : ℝ) ∂gibbs U.U ε) := by
    let r := A.radius m
    have hr : 0 < r := A.radius_pos m
    have hcrit := ((A.mem_minima m.val).mp m.property).fderiv_eq_zero
    have hsmooth : ContDiff ℝ 2 U.U := U.smooth.of_le (by simp)
    let Λ := (1 / 2 : ℝ) * sSup ((fun x => ‖iteratedFDeriv ℝ 2 U.U x‖) '' A.ball m)
    have hquad : ∀ x ∈ A.ball m, U.U x ≤ U.U m.val + Λ * ‖x - m.val‖ ^ 2 :=
      Analytic.taylor_upper_at_critical U.dim_pos U.U hsmooth m.val hcrit r hr.le
    let C := max 0 Λ
    have hC : 0 ≤ C := le_max_left _ _
    let v := volume.real (Metric.closedBall (0 : Point d) r)
    have hv : 0 < v := ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
    refine ⟨v * Real.exp (-(C * r ^ 2)), mul_pos hv (Real.exp_pos _), fun ε => ?_⟩
    -- Shrink the ball by √ε, so its quadratic potential increment is at most C r² ε.
    have hε : 0 < (ε : ℝ) := ε.property.1
    let δ := Real.sqrt (ε : ℝ)
    have hδ : 0 < δ := Real.sqrt_pos.mpr hε
    have hδone : δ ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
    let B := Metric.closedBall m.val (δ * r)
    have hsub : B ⊆ A.ball m :=
      Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hδone)
    have hweight (x : Point d) (hx : x ∈ B) :
        Real.exp (-U.U m.val / ε - C * r ^ 2) ≤ gibbsDensity U.U ε x := by
      have hdist : ‖x - m.val‖ ≤ δ * r := by
        simpa only [Metric.mem_closedBall, dist_eq_norm, B] using hx
      have hsq : ‖x - m.val‖ ^ 2 ≤ (ε : ℝ) * r ^ 2 := by
        simpa only [mul_pow, δ, Real.sq_sqrt hε.le] using
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hU : U.U x ≤ U.U m.val + C * r ^ 2 * (ε : ℝ) := by
        calc
          U.U x ≤ U.U m.val + Λ * ‖x - m.val‖ ^ 2 := hquad x (hsub hx)
          _ ≤ U.U m.val + C * ‖x - m.val‖ ^ 2 :=
            add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right 0 Λ) (sq_nonneg _)) _
          _ ≤ U.U m.val + C * ((ε : ℝ) * r ^ 2) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hsq hC) _
          _ = U.U m.val + C * r ^ 2 * (ε : ℝ) := by ring
      apply Real.exp_le_exp.mpr
      calc
        -U.U m.val / ε - C * r ^ 2 = -(U.U m.val + C * r ^ 2 * (ε : ℝ)) / ε := by
          rw [neg_add, add_div, ← neg_mul, mul_div_cancel_right₀ _ hε.ne', sub_eq_add_neg]
        _ ≤ -U.U x / ε := div_le_div_of_nonneg_right (neg_le_neg hU) hε.le
    have hvol : volume.real B = (ε : ℝ) ^ ((d : ℝ) / 2) * v := by
      change volume.real (Metric.closedBall m.val (δ * r)) = _
      rw [measureReal_def, Measure.addHaar_closedBall_mul_of_pos volume m.val hδ r,
        finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hδ.le _), ← measureReal_def,
        Real.rpow_div_two_eq_sqrt _ hε.le, Real.rpow_natCast]
    have hcont := continuous_gibbsDensity U.smooth.continuous ε
    have hint : IntegrableOn (gibbsDensity U.U ε) (A.ball m) :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    calc
      _ = Real.exp (-U.U m.val / ε - C * r ^ 2) * volume.real B := by
        rw [hvol, sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ ∫ x in B, gibbsDensity U.U ε x :=
        setIntegral_ge_of_const_le_real measurableSet_closedBall measure_closedBall_lt_top.ne
          hweight (hint.mono_set hsub)
      _ ≤ ∫ x in A.ball m, gibbsDensity U.U ε x :=
        setIntegral_mono_set hint (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)
          (Filter.Eventually.of_forall hsub)
      _ = ∫ x in A.ball m, (1 : ℝ) ∂gibbs U.U ε := by
        have hmeas : Measurable fun x => ENNReal.ofReal (gibbsDensity U.U ε x) :=
          ENNReal.measurable_ofReal.comp hcont.measurable
        have hball : MeasurableSet (A.ball m) := measurableSet_closedBall
        rw [gibbs_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ)) hball]
        simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul, mul_one]
  choose c hc hbound using hmass
  by_cases hm : Nonempty ↥A.minima
  · have hne : (univ : Set ↥A.minima).Nonempty := hm.elim fun m => ⟨m, mem_univ m⟩
    obtain ⟨m₀, _, hmin⟩ := Set.exists_min_image univ c (Set.toFinite _) hne
    refine ⟨c m₀, hc m₀, fun m ε => ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hmin m (mem_univ m))
        (Real.rpow_nonneg ε.property.1.le _)) (Real.exp_pos _).le).trans (hbound m ε)
  · exact ⟨1, zero_lt_one, fun m => (hm ⟨m⟩).elim⟩

/-- Off-core membership excludes the target clusters and the interiors of the slow cores. -/
@[simp] theorem mem_offCoreSet (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (x : Point d) :
    x ∈ offCoreSet G A D h ↔
      x ∉ targetClusters D ∧ x ∉ interior (slowCores G A D h) := by
  simp only [offCoreSet, mem_compl_iff, mem_union, not_or]

/-- Under the depth condition, the potential has a strictly positive gap off the slow cores. -/
theorem offCoreGap_pos (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hH : 0 < L.H) (h₁ : DepthCondition G A D 0) : 0 < offCoreGap G A D 0 := by
  classical
  obtain ⟨_, hgap, _, hclosed⟩ := offCoreGap_eq G A D hD hne
  rw [hgap]
  split_ifs with hempty
  · exact zero_lt_one
  · obtain ⟨a, ha, b, hbound⟩ := U.quadratic_lower
    obtain ⟨x, hx, hmin⟩ := Interfaces.coercive_exists_min U.U U.smooth.continuous
      a b ha hbound (offCoreSet G A D 0) hclosed (ne_empty_iff_nonempty.mp hempty)
    have hxpos : 0 < U.U x := by
      by_contra hpos
      have hxle : U.U x ≤ 0 := le_of_not_gt hpos
      have hxH : U.U x < L.H := hxle.trans_lt hH
      have hxC : x ∈ connectedComponentIn {y | U.U y < L.H} x :=
        mem_connectedComponentIn hxH
      have hfree : ∀ y ∈ connectedComponentIn {z | U.U z < L.H} x,
          ∀ v ∈ D, y ∉ v := by
        intro y hy v hv hyv
        obtain ⟨q, _, hvq⟩ := G.vertex_cluster v (hD hv)
        have hCy : connectedComponentIn {z | U.U z < L.H} y = v :=
          (connectedComponentIn_eq (hvq ▸ hyv)).symm.trans hvq.symm
        have hCv : connectedComponentIn {z | U.U z < L.H} x = v :=
          (connectedComponentIn_eq hy).trans hCy
        exact ((mem_offCoreSet G A D 0 x).mp hx).1
          (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hCv ▸ hxC⟩⟩)
      obtain ⟨m, hm, hlocal, hmmin⟩ := ((Interfaces.sublevel_components U L.H).1 x hxH).2.2.2
      let m' : ↥A.minima := ⟨m, (A.mem_minima m).mpr hlocal⟩
      have hmnonneg : 0 ≤ U.U m := (h₁ m' (hfree m hm)).1
      have hnonneg : ∀ y ∈ connectedComponentIn {z | U.U z < L.H} x, 0 ≤ U.U y :=
        fun y hy => hmnonneg.trans (hmmin y hy)
      have hxzero : U.U x = 0 := le_antisymm hxle (hnonneg x hxC)
      have hxlocal : IsLocalMin U.U x := by
        have hxMin : IsMinOn U.U (connectedComponentIn {z | U.U z < L.H} x) x := by
          intro y hy
          rw [hxzero]
          exact hnonneg y hy
        exact hxMin.isLocalMin
          ((isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn.mem_nhds hxC)
      let x' : ↥A.minima := ⟨x, (A.mem_minima x).mpr hxlocal⟩
      obtain ⟨v, hv, hvD, hxv⟩ := (h₁ x' (hfree x hxC)).2 hxzero
      let w : FreeVertex G D := ⟨⟨v, hv⟩, hvD⟩
      have hw : w ∈ slowVertices G A D 0 := by
        simp only [slowVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x', hxv, hxzero⟩
      let s : SlowVertex G A D 0 := ⟨w, hw⟩
      have hball : A.ball x' ⊆ slowCores G A D 0 := by
        intro y hy
        apply mem_iUnion.mpr
        exact ⟨s, (mem_slowCore A 0 _ y).mpr ⟨x', ⟨hxv, hxzero⟩, hy⟩⟩
      have hxint : x ∈ interior (A.ball x') :=
        Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (A.radius_pos x'))
      exact ((mem_offCoreSet G A D 0 x).mp hx).2 (interior_mono hball hxint)
    have hinf : sInf ((fun y => U.U y - 0) '' offCoreSet G A D 0) = U.U x := by
      apply IsLeast.csInf_eq
      refine ⟨⟨x, hx, sub_zero _⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      simpa only [sub_zero] using hmin y hy
    rw [hinf]
    exact lt_min zero_lt_one hxpos

set_option linter.unusedVariables false in
open MeasureTheory in
/-- The excess cluster mass over the slow core mass is exponentially small. -/
theorem slowCore_mass_comparison (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hH : 0 < L.H) (h₁ : DepthCondition G A D 0) :
    ∃ C : ℝ, ∀ (v : SlowVertex G A D 0) (ε : Noise),
      (∫ x in slowCore A 0 v.val.val.val, (1 : ℝ) ∂gibbs U.U ε) ≤
        clusterMass A (G.vertex_cluster v.val.val.val v.val.val.property) ε ∧
      clusterMass A (G.vertex_cluster v.val.val.val v.val.val.property) ε ≤
        (1 + C * (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-offCoreGap G A D 0 / ε)) *
          (∫ x in slowCore A 0 v.val.val.val, (1 : ℝ) ∂gibbs U.U ε) := by
  classical
  obtain ⟨c, hc, hballMass⟩ := minimum_ball_mass_lower A
  let V := volume.real A.allBalls
  have hV : 0 ≤ V := measureReal_nonneg
  have hVfinite : volume A.allBalls ≠ ⊤ := A.isCompact_allBalls.measure_lt_top.ne
  refine ⟨V / c, fun v ε => ?_⟩
  let w := v.val.val.val
  let S := slowCore A 0 w
  let B := A.clusterBalls w
  let R := B \ S
  let ρ := gibbsDensity U.U ε
  have hw := G.vertex_cluster w v.val.val.property
  obtain ⟨hScompact, _, hSB⟩ := (slowCore_eq_union G A D).2.2 v
  have hS : MeasurableSet S := hScompact.measurableSet
  have hR : MeasurableSet R := (A.measurableSet_clusterBalls w).diff hS
  have hRall : R ⊆ A.allBalls := by
    intro x hx
    obtain ⟨m, _, hxm⟩ := A.mem_clusterBalls.mp hx.1
    exact A.mem_allBalls.mpr ⟨m, hxm⟩
  -- The remainder is in a free cluster and cannot meet any slow minimum ball.
  have hRoff : R ⊆ offCoreSet G A D 0 := by
    intro x hx
    obtain ⟨m, hmw, hxm⟩ := A.mem_clusterBalls.mp hx.1
    have hxw : x ∈ w := by
      obtain ⟨y, _, hwy⟩ := hw
      have hmy : m.val ∈ connectedComponentIn {z | U.U z < L.H} y := hwy ▸ hmw
      have hmH : U.U m.val < L.H := connectedComponentIn_subset _ _ hmy
      rw [hwy, connectedComponentIn_eq hmy]
      exact A.below m hmH hxm
    refine (mem_offCoreSet G A D 0 x).mpr ⟨?_, ?_⟩
    · intro hxt
      obtain ⟨t, ht⟩ := mem_iUnion.mp hxt
      obtain ⟨htD, hxt⟩ := mem_iUnion.mp ht
      obtain ⟨y, _, hwy⟩ := hw
      obtain ⟨z, _, htz⟩ := G.vertex_cluster t (hD htD)
      have heq : w = t :=
        (hwy.trans (connectedComponentIn_eq (hwy ▸ hxw))).trans
          (htz.trans (connectedComponentIn_eq (htz ▸ hxt))).symm
      have hwD : w ∈ D := heq.symm ▸ htD
      exact v.val.property hwD
    · intro hxint
      obtain ⟨u, hxu⟩ := mem_iUnion.mp (interior_subset hxint : x ∈ slowCores G A D 0)
      obtain ⟨n, ⟨_, hnzero⟩, hxn⟩ := (mem_slowCore A 0 _ x).mp hxu
      have hmn : m = n := by
        by_contra hne
        exact disjoint_left.mp (A.disjoint hne) hxm hxn
      exact hx.2 ((mem_slowCore A 0 w x).mpr ⟨m, ⟨hmw, hmn ▸ hnzero⟩, hxm⟩)
  obtain ⟨_, hgap, _, _⟩ := offCoreGap_eq G A D hD hne
  obtain ⟨a, ha, b, hquad⟩ := U.quadratic_lower
  have hbdd : BddBelow ((fun x => U.U x - 0) '' offCoreSet G A D 0) := by
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    change -b ≤ U.U x - 0
    rw [sub_zero]
    have hnonneg : 0 ≤ a * ‖x‖ ^ 2 := mul_nonneg ha.le (sq_nonneg ‖x‖)
    exact (by simpa only [zero_sub] using sub_le_sub_right hnonneg b :
      -b ≤ a * ‖x‖ ^ 2 - b).trans (hquad x)
  have hε : 0 < (ε : ℝ) := ε.property.1
  let q := Real.exp (-offCoreGap G A D 0 / ε)
  have hρbound : ∀ x ∈ R, ρ x ≤ q := by
    intro x hx
    have hxoff := hRoff hx
    have hgap_le : offCoreGap G A D 0 ≤ U.U x := by
      rw [hgap, ite_eq_right (Nonempty.ne_empty ⟨x, hxoff⟩)]
      exact (min_le_right _ _).trans
        (csInf_le hbdd ⟨x, hxoff, sub_zero _⟩)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hgap_le) hε.le)
  have hcont : Continuous ρ := continuous_gibbsDensity U.smooth.continuous ε
  have hBint : IntegrableOn ρ B :=
    hcont.continuousOn.integrableOn_compact (A.isCompact_clusterBalls w)
  have hρnonneg := ae_of_all (volume : Measure (Point d))
    (fun x => (gibbsDensity_pos U.U ε x).le)
  have hmass (T : Set (Point d)) (hT : MeasurableSet T) :
      (∫ _ in T, (1 : ℝ) ∂gibbs U.U ε) = ∫ x in T, ρ x := by
    rw [gibbs_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun x => ENNReal.ofReal (gibbsDensity U.U ε x))
      (ENNReal.measurable_ofReal.comp hcont.measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ)) hT]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul, mul_one, ρ]
  rw [hmass S hS, clusterMass_eq_integral]
  refine ⟨setIntegral_mono_set hBint (ae_restrict_of_ae hρnonneg)
    (Filter.Eventually.of_forall hSB), ?_⟩
  have hRbound : (∫ x in R, ρ x) ≤ V * q := by
    calc
      _ ≤ ∫ _ in R, q :=
        setIntegral_mono_on (hBint.mono_set sdiff_subset)
          (integrableOn_const (ne_top_of_le_ne_top hVfinite (measure_mono hRall))) hR hρbound
      _ = volume.real R * q := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ V * q :=
        mul_le_mul_of_nonneg_right (measureReal_mono hRall hVfinite) (Real.exp_pos _).le
  obtain ⟨m, hmw, hmzero⟩ : ∃ m : ↥A.minima, m.val ∈ w ∧ U.U m.val = 0 := by
    simpa only [slowVertices, Finset.mem_filter, Finset.mem_univ, true_and] using v.property
  have hballS : A.ball m ⊆ S := fun x hx =>
    (mem_slowCore A 0 w x).mpr ⟨m, ⟨hmw, hmzero⟩, hx⟩
  have hlower : c * (ε : ℝ) ^ ((d : ℝ) / 2) ≤ ∫ x in S, ρ x := by
    have hm := hballMass m ε
    rw [hmzero, neg_zero, zero_div, Real.exp_zero, mul_one,
      hmass (A.ball m) measurableSet_closedBall] at hm
    exact hm.trans (setIntegral_mono_set (hBint.mono_set hSB) (ae_restrict_of_ae hρnonneg)
      (Filter.Eventually.of_forall hballS))
  let k := V / c * (ε : ℝ) ^ (-(d : ℝ) / 2) * q
  have hk : 0 ≤ k :=
    mul_nonneg (mul_nonneg (div_nonneg hV hc.le) (Real.rpow_nonneg hε.le _)) (Real.exp_pos _).le
  have hcancel : (ε : ℝ) ^ (-(d : ℝ) / 2) * (ε : ℝ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hε, neg_div, neg_add_cancel, Real.rpow_zero]
  have hscaled : V * q ≤ k * (∫ x in S, ρ x) := by
    calc
      V * q = V / c * c * ((ε : ℝ) ^ (-(d : ℝ) / 2) * (ε : ℝ) ^ ((d : ℝ) / 2)) * q := by
        rw [div_mul_cancel₀ _ hc.ne', hcancel, mul_one]
      _ = k * (c * (ε : ℝ) ^ ((d : ℝ) / 2)) := by
        dsimp only [k]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hk
  calc
    (∫ x in B, ρ x) = (∫ x in R, ρ x) + (∫ x in S, ρ x) := by
      rw [setIntegral_sdiff hS hBint hSB, sub_add_cancel]
    _ ≤ k * (∫ x in S, ρ x) + (∫ x in S, ρ x) := add_le_add_left (hRbound.trans hscaled) _
    _ = (1 + k) * (∫ x in S, ρ x) := by rw [add_mul, one_mul, add_comm]

set_option linter.unusedVariables false in
open MeasureTheory in
/-- The off-core gap is positive, with uniform mass bounds for minimum balls and slow cores. -/
theorem offcore (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hH : 0 < L.H) (h₁ : DepthCondition G A D 0) :
    0 < offCoreGap G A D 0 ∧
    (∃ cA > (0 : ℝ), ∀ (m : ↥A.minima) (ε : Noise),
      cA * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε) ≤
        (∫ x in A.ball m, (1 : ℝ) ∂gibbs U.U ε)) ∧
    (∃ C : ℝ, ∀ (v : SlowVertex G A D 0) (ε : Noise),
      (∫ x in slowCore A 0 v.val.val.val, (1 : ℝ) ∂gibbs U.U ε) ≤
        clusterMass A (G.vertex_cluster v.val.val.val v.val.val.property) ε ∧
      clusterMass A (G.vertex_cluster v.val.val.val v.val.val.property) ε ≤
        (1 + C * (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-offCoreGap G A D 0 / ε)) *
          (∫ x in slowCore A 0 v.val.val.val, (1 : ℝ) ∂gibbs U.U ε)) :=
  ⟨offCoreGap_pos G A D hD hne hH h₁, minimum_ball_mass_lower A,
    slowCore_mass_comparison G A D hD hne hH h₁⟩

end EyringKramer.Multiwell.Spectral

end
