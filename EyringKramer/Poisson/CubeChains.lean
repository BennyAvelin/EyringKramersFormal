/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Poisson.Topology
import EyringKramer.Setting.HessianTests
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.ConnectedComponents

/-!
# Polygonal connectivity and Poincaré estimates on cubes

Polygonal reachability is relatively clopen: a small ball in the open set allows
one more segment to be appended to any finite sequence of vertices.

For cubes, Tau Ceti's convex-domain Poincaré–Wirtinger inequality gives a constant
that depends only on dimension. An inscribed ball bounds the cube's volume below,
and a containing ball bounds its diameter above. These estimates also apply in
dimension zero.

A low polygonal path to a well minimum is compact and is thickened inside its strict
sublevel set. Equal small cubes centred along the path then form a low cube chain.

The conversion from the `eLpNorm` estimate to square integrals follows
`TauCeti.W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset` by the
Tau Ceti contributors (Apache 2.0).
-/

public section

open Set

namespace EyringKramer.Poisson

private theorem polygonallyJoinedIn_refl {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ W) : PolygonallyJoinedIn W x x := by
  refine ⟨0, fun _ => x, rfl, rfl, hx, ?_⟩
  intro i
  exact Fin.elim0 i

private theorem polygonallyJoinedIn_append_segment {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {x y z : EuclideanSpace ℝ (Fin d)}
    (hxy : PolygonallyJoinedIn W x y)
    (hyz : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • y + t • z ∈ W) :
    PolygonallyJoinedIn W x z := by
  obtain ⟨n, p, hp0, hpn, hx, hp⟩ := hxy
  refine ⟨n + 1, Fin.snoc p z, ?_, Fin.snoc_last _ _, hx, ?_⟩
  · simpa only [Fin.snoc_apply_zero] using hp0
  · intro i t ht
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hpn] using hyz t ht
    · simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hp j t ht

/-- Any two points of an open connected Euclidean set admit a polygonal path in that set. -/
theorem open_connected_polygonally_joined {d : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW : IsOpen W) (hc : IsConnected W)
    (x y : EuclideanSpace ℝ (Fin d)) (hx : x ∈ W) (hy : y ∈ W) :
    PolygonallyJoinedIn W x y := by
  classical
  let R := {z ∈ W | PolygonallyJoinedIn W x z}
  let N := {z ∈ W | ¬ PolygonallyJoinedIn W x z}
  have hR : IsOpen R := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨hzW, hxz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW z hzW
    refine ⟨r, hr, ?_⟩
    intro w hw
    refine ⟨hball hw, polygonallyJoinedIn_append_segment hxz ?_⟩
    intro t ht
    exact hball ((convex_ball z r) (Metric.mem_ball_self hr) hw
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have hN : IsOpen N := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨hzW, hxz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW z hzW
    refine ⟨r, hr, ?_⟩
    intro w hw
    refine ⟨hball hw, ?_⟩
    intro hxw
    apply hxz
    apply polygonallyJoinedIn_append_segment hxw
    intro t ht
    exact hball ((convex_ball z r) hw (Metric.mem_ball_self hr)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have hdisj : Disjoint R N := by
    apply Set.disjoint_left.mpr
    rintro z ⟨_, hz⟩ ⟨_, hnz⟩
    exact hnz hz
  have hcover : W ⊆ R ∪ N := by
    intro z hz
    by_cases h : PolygonallyJoinedIn W x z
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hsubset : W ⊆ R := hc.isPreconnected.subset_left_of_subset_union
    hR hN hdisj hcover ⟨x, hx, hx, polygonallyJoinedIn_refl hx⟩
  exact (hsubset hy).2

/-- A component of the strict sublevel `{V.U < t}` has compact closure, boundary value `t`,
and contains a well minimum that minimizes `V.U` on the closure. For every `x` and `η > 0`,
there is a polygonal path from `x` to one of the well minima in `{V.U < V.U x + η / 8}`. -/
theorem sublevel_minima_and_polygonal_paths {d : ℕ} (V : EKPotential d) :
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), V.U x < t →
      IsCompact (closure (connectedComponentIn {y : EuclideanSpace ℝ (Fin d) | V.U y < t} x)) ∧
      (∀ y ∈ frontier (connectedComponentIn {y : EuclideanSpace ℝ (Fin d) | V.U y < t} x),
        V.U y = t) ∧
      ∃ m ∈ connectedComponentIn {y : EuclideanSpace ℝ (Fin d) | V.U y < t} x,
        IsLocalMin V.U m ∧ (m = V.mA ∨ m = V.mB) ∧
        ∀ y ∈ closure (connectedComponentIn {y : EuclideanSpace ℝ (Fin d) | V.U y < t} x),
          V.U m ≤ V.U y) ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), 0 < η →
      PolygonallyJoinedIn {y | V.U y < V.U x + η / 8} x V.mA ∨
      PolygonallyJoinedIn {y | V.U y < V.U x + η / 8} x V.mB := by
  have hV := potential_assumptions V
  have hU := hV.smooth.continuous
  have hsaddle : ¬ IsLocalMin V.U V.z := by
    intro hmin
    let H := hessianMatrix V.U hV.smooth V.z
    have htest := hessian_tests V.U V.z (hV.smooth.of_le (by simp)).contDiffAt
    have hH : H.IsHermitian := htest.1
    have hpsd : H.PosSemidef := (htest.2 hmin).1
    have hfilter : (H.charpoly.roots.filter fun r => r < 0) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      rw [hH.roots_charpoly_eq_eigenvalues]
      intro r hr
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr
      have hi : 0 ≤ hH.eigenvalues i := hpsd.eigenvalues_nonneg i
      simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
        not_lt_of_ge hi
    have hcard : (H.charpoly.roots.filter fun r => r < 0).card = 1 := hV.index_one
    rw [hfilter, Multiset.card_zero] at hcard
    exact Nat.zero_ne_one hcard
  let S (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {y | V.U y < t}
  have hS (t : ℝ) : IsOpen (S t) := isOpen_lt hU continuous_const
  have hcomponent (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S t) :
      IsCompact (closure (connectedComponentIn (S t) x)) ∧
      (∀ y ∈ frontier (connectedComponentIn (S t) x), V.U y = t) ∧
      ∃ m ∈ connectedComponentIn (S t) x, IsLocalMin V.U m ∧ (m = V.mA ∨ m = V.mB) ∧
        ∀ y ∈ closure (connectedComponentIn (S t) x), V.U m ≤ V.U y := by
    let C := connectedComponentIn (S t) x
    have hC : IsOpen C := (hS t).connectedComponentIn
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hclosure : closure C ⊆ {y | V.U y ≤ t} :=
      closure_minimal (fun y hy => (show V.U y < t from connectedComponentIn_subset _ _ hy).le)
        (isClosed_le hU continuous_const)
    have hcompact : IsCompact (closure C) := by
      obtain ⟨c, hc, b, hb⟩ := hV.quadratic_lower
      apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
        (Real.sqrt (max 0 ((t + b) / c)))).of_isClosed_subset isClosed_closure
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
      apply le_max_of_le_right
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm]
      exact sub_le_iff_le_add.mp ((hb y).trans (hclosure hy))
    have hfrontier : ∀ y ∈ frontier C, V.U y = t := by
      intro y hy
      have hnot : ¬ V.U y < t :=
        TauCeti.frontier_connectedComponentIn_subset_compl (hS t) x hy
      exact le_antisymm (hclosure (frontier_subset_closure hy)) (le_of_not_gt hnot)
    obtain ⟨m, hm, _, _, hbounds, _⟩ :=
      compact_extrema (closure C) hcompact ⟨x, subset_closure hxC⟩ V.U hU.continuousOn
    have hmin : IsMinOn V.U (closure C) m := isMinOn_iff.mpr fun y hy => (hbounds y hy).1
    have hmt : V.U m < t := lt_of_le_of_lt (hmin (subset_closure hxC)) hx
    have hmC : m ∈ C := by
      by_contra hmC
      exact (ne_of_lt hmt) (hfrontier m ⟨hm, fun hi => hmC (interior_subset hi)⟩)
    have hlocal := hmin.isLocalMin (Filter.mem_of_superset (hC.mem_nhds hmC) subset_closure)
    have hwell : m = V.mA ∨ m = V.mB := by
      rcases (hV.fderiv_eq_zero_iff m).mp hlocal.fderiv_eq_zero with hA | hB | hz
      · exact Or.inl hA
      · exact Or.inr hB
      · exact (hsaddle (hz ▸ hlocal)).elim
    exact ⟨hcompact, hfrontier, m, hmC, hlocal, hwell, fun _ hy => hmin hy⟩
  refine ⟨hcomponent, ?_⟩
  intro x η hη
  let t := V.U x + η / 8
  have hx : x ∈ S t := lt_add_of_pos_right _ (div_pos hη (by norm_num))
  obtain ⟨_, _, m, hm, _, hwell, _⟩ := hcomponent t x hx
  obtain ⟨n, p, hp0, hpn, hpx, hp⟩ := open_connected_polygonally_joined
    (connectedComponentIn (S t) x) (hS t).connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) x m (mem_connectedComponentIn hx) hm
  have hsub := connectedComponentIn_subset (S t) x
  have hpath : PolygonallyJoinedIn (S t) x m :=
    ⟨n, p, hp0, hpn, hsub hpx, fun i s hs => hsub (hp i s hs)⟩
  exact hwell.elim (fun h => Or.inl (h ▸ hpath)) (fun h => Or.inr (h ▸ hpath))

open MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal

private theorem ball_subset_cube {d : ℕ} (Q : Cube d) :
    ball Q.center Q.radius ⊆ Q.set := by
  intro x hx i
  have h := PiLp.norm_apply_le (x - Q.center) i
  exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h)
    (by simpa only [mem_ball, dist_eq_norm] using hx)

private theorem cube_subset_closedBall {d : ℕ} (Q : Cube d) :
    Q.set ⊆ closedBall Q.center (((d : ℝ) + 1) * Q.radius) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  have hs : ‖x - Q.center‖ ^ 2 ≤ d * Q.radius ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d, Q.radius ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs, PiLp.sub_apply] using
          (sq_le_sq₀ (abs_nonneg _) Q.radius_pos.le).2 (hx i).le
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
    nlinarith only [hd, sq_nonneg (d : ℝ)]
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg Q.radius))
  nlinarith only [hs', norm_nonneg (x - Q.center), Q.radius_pos,
    mul_nonneg (by positivity : 0 ≤ (d : ℝ) + 1) Q.radius_pos.le]

private theorem convex_cube {d : ℕ} (Q : Cube d) : Convex ℝ Q.set := by
  have heq : Q.set = ⋂ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
        Ioo (Q.center i - Q.radius) (Q.center i + Q.radius) := by
    ext x
    simp only [Cube.set, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo, abs_lt]
    congr! 1
    constructor <;> intro h <;> constructor <;> linarith
  rw [heq]
  exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage
    ((PiLp.proj (p := 2) (fun _ : Fin d => ℝ) i).toLinearMap)

private theorem cube_poincare_constant_le {d : ℕ} (Q : Cube d) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        diam Q.set ^ (d + 1) / volume.real Q.set ≤
      (2 * ((d : ℝ) + 1)) ^ (d + 1) * Q.radius := by
  have hr := Q.radius_pos
  have hb : Bornology.IsBounded Q.set := isBounded_closedBall.subset (cube_subset_closedBall Q)
  have hv := measureReal_mono (μ := volume) (ball_subset_cube Q) hb.measure_lt_top.ne
  have hp : 0 < volume.real (ball Q.center Q.radius) :=
    ENNReal.toReal_pos (measure_ball_pos volume Q.center Q.radius_pos).ne'
      measure_ball_lt_top.ne
  have hdiam : diam Q.set ≤ (2 * ((d : ℝ) + 1)) * Q.radius := by
    convert diam_le_of_subset_closedBall
      (by positivity : 0 ≤ ((d : ℝ) + 1) * Q.radius) (cube_subset_closedBall Q) using 1
    ring
  apply (div_le_iff₀ (hp.trans_le hv)).2
  calc
    _ ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((2 * ((d : ℝ) + 1)) * Q.radius) ^ (d + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ diam_nonneg hdiam _)
        measureReal_nonneg
    _ = ((2 * ((d : ℝ) + 1)) ^ (d + 1) * Q.radius) *
        volume.real (ball Q.center Q.radius) := by
      rw [volume.addHaar_real_ball_of_pos Q.center Q.radius_pos,
        finrank_euclideanSpace_fin, mul_pow, pow_succ Q.radius]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

/-- The Poincaré–Wirtinger inequality for `H¹` functions on open cubes bounds the squared
`L²` deviation from the cube average by the squared gradient norm times the squared
side length and a positive dimension-dependent constant. -/
theorem cube_poincare (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (Q : Cube d) (W : Opens (EuclideanSpace ℝ (Fin d))),
      (W : Set (EuclideanSpace ℝ (Fin d))) = Q.set →
      ∀ u : TauCeti.W1p volume W 2,
        (∫ x in Q.set, (TauCeti.W1p.value u x - (volume Q.set).toReal⁻¹ *
          ∫ y in Q.set, TauCeti.W1p.value u y) ^ 2) ≤
          C * (2 * Q.radius) ^ 2 * ∫ x in Q.set, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  let A : ℝ := (2 * ((d : ℝ) + 1)) ^ (d + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ 2, by positivity, ?_⟩
  intro Q W hW u
  have hr := Q.radius_pos
  have hb : Bornology.IsBounded Q.set := isBounded_closedBall.subset (cube_subset_closedBall Q)
  have hpos : volume Q.set ≠ 0 := ne_of_gt
    ((measure_ball_pos volume Q.center Q.radius_pos).trans_le (measure_mono (ball_subset_cube Q)))
  have hconv : Convex ℝ (W : Set (EuclideanSpace ℝ (Fin d))) := by rw [hW]; exact convex_cube Q
  have hbW : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin d))) := by rw [hW]; exact hb
  have hsub : Q.set ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := by rw [hW]
  have hP := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex
    hconv hbW hsub hpos u
  simp only [hW, finrank_euclideanSpace_fin] at hP
  have hK : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      diam Q.set ^ (d + 1) / volume.real Q.set ≤ A * (2 * Q.radius) :=
    (cube_poincare_constant_le Q).trans (mul_le_mul_of_nonneg_left (by linarith only [hr]) hA.le)
  have hP' := hP.trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl)
  let m := (volume Q.set).toReal⁻¹ * ∫ y in Q.set, TauCeti.W1p.value u y
  have havg : (⨍ y in Q.set, TauCeti.W1p.value u y) = m := by
    rw [setAverage_eq, smul_eq_mul]
    rfl
  rw [havg] at hP'
  have instFiniteCubeVolume : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hu : MemLp (TauCeti.W1p.value u) 2 (volume.restrict Q.set) := by
    simpa only [hW] using Lp.memLp (TauCeti.W1p.value u)
  have hmem : MemLp (fun x => TauCeti.W1p.value u x - m) 2
      (volume.restrict Q.set) := hu.sub (memLp_const m)
  have hnorm : ‖hmem.toLp _‖ ≤ A * (2 * Q.radius) * ‖TauCeti.W1p.gradient u‖ := by
    rw [Lp.norm_toLp, ← toReal_eNorm (TauCeti.W1p.gradient u),
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ A * (2 * Q.radius)),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) hP'
  have hsq : ∫ x in Q.set, (TauCeti.W1p.value u x - m) ^ 2 = ‖hmem.toLp _‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hgrad : ‖TauCeti.W1p.gradient u‖ ^ 2 =
      ∫ x in Q.set, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    simpa only [hW] using
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm
  change (∫ x in Q.set, (TauCeti.W1p.value u x - m) ^ 2) ≤ _
  rw [hsq, ← hgrad, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The set `Q.set` of an axis-parallel cube is open. -/
theorem Cube.isOpen_set {d : ℕ} (Q : Cube d) : IsOpen Q.set := by
  change IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i - Q.center i| < Q.radius}
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (by fun_prop) continuous_const

private theorem memH1LocOn_cube {d : ℕ} (Q : Cube d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemH1LocOn ⊤ u g) :
    MemLp u 2 (volume.restrict Q.set) ∧ MemLp g 2 (volume.restrict Q.set) := by
  have hLp := hu.2 _ (isCompact_closedBall (x := Q.center)
    (r := ((d : ℝ) + 1) * Q.radius)) (subset_univ _)
  exact ⟨hLp.1.mono_measure (Measure.restrict_mono (cube_subset_closedBall Q) le_rfl),
    hLp.2.mono_measure (Measure.restrict_mono (cube_subset_closedBall Q) le_rfl)⟩

private theorem cube_deviation {d : ℕ} (Q : Cube d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemH1LocOn ⊤ u g → ∃ m : ℝ,
        (∫ x in Q.set, (u x - m) ^ 2) ≤ K * ∫ x in Q.set, ‖g x‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := cube_poincare d
  have hr := Q.radius_pos
  refine ⟨C * (2 * Q.radius) ^ 2, by positivity, ?_⟩
  intro u g hu
  let W : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Q.set, Q.isOpen_set⟩
  obtain ⟨hv, hg⟩ := memH1LocOn_cube Q hu
  have hsub : W ≤ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) := le_top
  obtain ⟨w, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
      (mu := volume) (Omega := W) (p := 2) (u := u) (g := g) hv hg (hu.1.mono hsub)
  refine ⟨(volume Q.set).toReal⁻¹ * ∫ y in Q.set, TauCeti.W1p.value w y, ?_⟩
  convert hP Q W rfl w using 1
  · apply integral_congr_ae
    filter_upwards [hval] with x hx
    rw [hx]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx]

private theorem square_integral_transfer {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S T : Set α)
    [IsFiniteMeasure (μ.restrict S)] [IsFiniteMeasure (μ.restrict T)]
    (hI : 0 < μ.real (S ∩ T)) {u : α → ℝ}
    (huS : MemLp u 2 (μ.restrict S)) (huT : MemLp u 2 (μ.restrict T)) (m : ℝ) :
    (∫ x in S, u x ^ 2 ∂μ) ≤
      (2 + 4 * μ.real S / μ.real (S ∩ T)) * (∫ x in S, (u x - m) ^ 2 ∂μ) +
      (4 * μ.real S / μ.real (S ∩ T)) * (∫ x in T, u x ^ 2 ∂μ) := by
  let I := S ∩ T
  have instFiniteOverlap : IsFiniteMeasure (μ.restrict I) :=
    isFiniteMeasure_of_le (μ.restrict S) (Measure.restrict_mono inter_subset_left le_rfl)
  have hdev : IntegrableOn (fun x => (u x - m) ^ 2) S μ :=
    (huS.sub (memLp_const m)).integrable_sq
  have huI : MemLp u 2 (μ.restrict I) :=
    huT.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hdevI : IntegrableOn (fun x => (u x - m) ^ 2) I μ :=
    hdev.mono_set inter_subset_left
  have hmean : μ.real I * m ^ 2 ≤
      2 * (∫ x in S, (u x - m) ^ 2 ∂μ) + 2 * (∫ x in T, u x ^ 2 ∂μ) := by
    calc
      _ = ∫ _ in I, m ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in I, 2 * (u x - m) ^ 2 + 2 * u x ^ 2 ∂μ := by
        apply integral_mono (integrable_const _) ((hdevI.const_mul 2).add
          (huI.integrable_sq.const_mul 2))
        intro x
        change m ^ 2 ≤ 2 * (u x - m) ^ 2 + 2 * u x ^ 2
        nlinarith only [sq_nonneg (2 * u x - m)]
      _ = 2 * (∫ x in I, (u x - m) ^ 2 ∂μ) +
          2 * (∫ x in I, u x ^ 2 ∂μ) := by
        rw [integral_add (hdevI.const_mul 2) (huI.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (setIntegral_mono_set hdev
          (ae_of_all _ fun x => sq_nonneg _) (Filter.Eventually.of_forall inter_subset_left))
          (by norm_num))
        (mul_le_mul_of_nonneg_left (setIntegral_mono_set huT.integrable_sq
          (ae_of_all _ fun x => sq_nonneg _) (Filter.Eventually.of_forall inter_subset_right))
          (by norm_num))
  have hfirst : (∫ x in S, u x ^ 2 ∂μ) ≤
      2 * (∫ x in S, (u x - m) ^ 2 ∂μ) + 2 * μ.real S * m ^ 2 := by
    calc
      _ ≤ ∫ x in S, 2 * (u x - m) ^ 2 + 2 * m ^ 2 ∂μ := by
        apply integral_mono huS.integrable_sq
          ((hdev.const_mul 2).add (integrable_const _))
        intro x
        change u x ^ 2 ≤ 2 * (u x - m) ^ 2 + 2 * m ^ 2
        nlinarith only [sq_nonneg (u x - 2 * m)]
      _ = _ := by
        rw [integral_add (hdev.const_mul 2) (integrable_const _), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
  have hmul := mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ 2 * μ.real S / μ.real I by positivity)
  have hcancel : (2 * μ.real S / μ.real I) * (μ.real I * m ^ 2) =
      2 * μ.real S * m ^ 2 := by
    field_simp [show μ.real I ≠ 0 from ne_of_gt hI]
  rw [hcancel] at hmul
  calc
    _ ≤ 2 * (∫ x in S, (u x - m) ^ 2 ∂μ) +
        (2 * μ.real S / μ.real I) *
          (2 * (∫ x in S, (u x - m) ^ 2 ∂μ) + 2 * (∫ x in T, u x ^ 2 ∂μ)) :=
      hfirst.trans (add_le_add le_rfl hmul)
    _ = _ := by dsimp [I]; ring

private theorem cube_transfer {d : ℕ} (P Q : Cube d)
    (hI : 0 < volume (P.set ∩ Q.set)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemH1LocOn ⊤ u g →
        (∫ x in P.set, u x ^ 2) ≤ A * (∫ x in P.set, ‖g x‖ ^ 2) +
          B * (∫ x in Q.set, u x ^ 2) := by
  have hbP := isBounded_closedBall.subset (cube_subset_closedBall P)
  have hbQ := isBounded_closedBall.subset (cube_subset_closedBall Q)
  have instFiniteFirstCube : IsFiniteMeasure (volume.restrict P.set) :=
    isFiniteMeasure_restrict.2 hbP.measure_lt_top.ne
  have instFiniteNextCube : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.2 hbQ.measure_lt_top.ne
  have hIreal : 0 < volume.real (P.set ∩ Q.set) :=
    ENNReal.toReal_pos hI.ne'
      ((measure_mono inter_subset_left).trans_lt hbP.measure_lt_top).ne
  have hPpos : 0 < volume.real P.set :=
    hIreal.trans_le (measureReal_mono inter_subset_left hbP.measure_lt_top.ne)
  let R := 4 * volume.real P.set / volume.real (P.set ∩ Q.set)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K, hK, hdev⟩ := cube_deviation P
  refine ⟨(2 + R) * K, R, by positivity, hR, ?_⟩
  intro u g hu
  obtain ⟨m, hm⟩ := hdev u g hu
  have ht := square_integral_transfer volume P.set Q.set hIreal
    (memH1LocOn_cube P hu).1 (memH1LocOn_cube Q hu).1 m
  calc
    _ ≤ (2 + R) * (∫ x in P.set, (u x - m) ^ 2) +
        R * (∫ x in Q.set, u x ^ 2) := ht
    _ ≤ (2 + R) * (K * (∫ x in P.set, ‖g x‖ ^ 2)) +
        R * (∫ x in Q.set, u x ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 + R by positivity)) le_rfl
    _ = _ := by ring

private theorem finite_cube_chain_bound {d : ℕ} (n : ℕ)
    (q : Fin (n + 1) → Cube d)
    (hoverlap : ∀ i : Fin n, 0 < volume ((q i.castSucc).set ∩ (q i.succ).set)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemH1LocOn ⊤ u g →
      (∀ᵐ x ∂volume.restrict (q (Fin.last n)).set, u x = 0) →
      (∫ x in (q 0).set, u x ^ 2) ≤ C * ∑ i, ∫ x in (q i).set, ‖g x‖ ^ 2 := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro u g _ hz
    have hzero : (∫ x in (q 0).set, u x ^ 2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      change u x ^ 2 = 0
      rw [hx, zero_pow (by decide : 2 ≠ 0)]
    rw [hzero]
    exact mul_nonneg zero_le_one (Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
      sq_nonneg _)
  | succ n ih =>
    obtain ⟨C, hC, htail⟩ := ih (fun i => q i.succ) (fun i => hoverlap i.succ)
    obtain ⟨A, B, hA, hB, hstep⟩ := cube_transfer (q 0) (q (0 : Fin (n + 1)).succ)
      (hoverlap 0)
    refine ⟨A + B * C, by positivity, ?_⟩
    intro u g hu hz
    have ht := htail u g hu hz
    have hs := hstep u g hu
    let e : Fin (n + 1 + 1) → ℝ := fun i => ∫ x in (q i).set, ‖g x‖ ^ 2
    have he : ∀ i, 0 ≤ e i := fun i => integral_nonneg fun x => sq_nonneg _
    have het : 0 ≤ ∑ i : Fin (n + 1), e i.succ :=
      Finset.sum_nonneg fun i _ => he i.succ
    have hcross₁ := mul_nonneg (mul_nonneg hB.le hC.le) (he 0)
    have hcross₂ := mul_nonneg hA.le het
    change (∫ x in (q 0).set, u x ^ 2) ≤ (A + B * C) * ∑ i, e i
    rw [Fin.sum_univ_succ]
    have hprop := mul_le_mul_of_nonneg_left ht hB.le
    change B * (∫ x in (q (0 : Fin (n + 1)).succ).set, u x ^ 2) ≤
      B * (C * ∑ i : Fin (n + 1), e i.succ) at hprop
    change (∫ x in (q 0).set, u x ^ 2) ≤ A * e 0 +
      B * (∫ x in (q (0 : Fin (n + 1)).succ).set, u x ^ 2) at hs
    nlinarith only [hs, hprop, hcross₁, hcross₂]

/-- For a fixed cube chain, the `L²` mass on its first cube of a locally `H¹` function
vanishing almost everywhere on its last cube is bounded by a positive constant times the sum
of the squared gradient integrals over the cubes. -/
theorem cube_chain_poincare {d : ℕ} (Q : CubeChain d) : ∃ C : ℝ, 0 < C ∧
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemH1LocOn ⊤ u g →
      (∀ᵐ x ∂volume.restrict (Q.cube (Fin.last Q.length)).set, u x = 0) →
      (∫ x in (Q.cube 0).set, u x ^ 2) ≤
        C * ∑ i, ∫ x in (Q.cube i).set, ‖g x‖ ^ 2 :=
  finite_cube_chain_bound Q.length Q.cube Q.overlap

private theorem cubeChain_snoc {d : ℕ} (Q : CubeChain d) (c : Cube d)
    (h : 0 < volume ((Q.cube (Fin.last Q.length)).set ∩ c.set)) :
    ∃ Q' : CubeChain d, Q'.cube 0 = Q.cube 0 ∧ Q'.cube (Fin.last Q'.length) = c ∧
      ∀ i, Q'.cube i = c ∨ ∃ j, Q'.cube i = Q.cube j := by
  refine ⟨⟨Q.length + 1, Fin.snoc (α := fun _ => Cube d) Q.cube c, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using h
    · simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using Q.overlap j
  · exact Fin.snoc_apply_zero (α := fun _ => Cube d) c Q.cube
  · exact Fin.snoc_last (α := fun _ => Cube d) _ _
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inl (Fin.snoc_last (α := fun _ => Cube d) _ _)
    · exact Or.inr ⟨j, Fin.snoc_castSucc (α := fun _ => Cube d) _ _ _⟩

/-- A polygonal path in a strict sublevel set is thickened into a chain of equal small cubes.
The chain starts at a cube about the initial point and ends inside a given open set
around the final point. -/
private theorem low_chain_of_path {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Continuous U) {x m : EuclideanSpace ℝ (Fin d)} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : IsOpen O) (hm : m ∈ O) {η : ℝ} (hη : 0 < η)
    (hp : PolygonallyJoinedIn {y | U y < U x + η / 8} x m) :
    ∃ Q : CubeChain d, x ∈ (Q.cube 0).set ∧ (Q.cube (Fin.last Q.length)).set ⊆ O ∧
      sSup (U '' Q.set) < sInf (U '' (Q.cube 0).set) + η / 2 := by
  obtain ⟨n, p, hp0, hpn, hx, hseg⟩ := hp
  let W : Set (EuclideanSpace ℝ (Fin d)) := {y | U y < U x + η / 8}
  have hW : IsOpen W := isOpen_lt hU continuous_const
  let K : Set (EuclideanSpace ℝ (Fin d)) := insert x
    (⋃ i : Fin n, (fun t : ℝ => (1 - t) • p i.castSucc + t • p i.succ) '' Icc 0 1)
  have hK : IsCompact K :=
    (isCompact_iUnion fun i => isCompact_Icc.image (by fun_prop)).insert x
  have hKW : K ⊆ W := by
    rintro y (rfl | hy)
    · exact hx
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hy
      exact hseg i t ht
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hW hKW
  have hlow : {y | U x - η / 8 < U y} ∈ nhds x :=
    (isOpen_lt continuous_const hU).mem_nhds (by
      change U x - η / 8 < U x
      linarith)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hlow
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hO m hm
  let ρ := min δ (min ε₁ ε₂)
  have hρ : 0 < ρ := lt_min hδ (lt_min hε₁ hε₂)
  let r := ρ / (2 * ((d : ℝ) + 1))
  have hr : 0 < r := by positivity
  have hcube : ∀ c, (⟨c, r, hr⟩ : Cube d).set ⊆ ball c ρ := by
    intro c y hy
    have hy' := cube_subset_closedBall ⟨c, r, hr⟩ hy
    rw [mem_closedBall] at hy'
    rw [mem_ball]
    have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hrd : ((d : ℝ) + 1) * r = ρ / 2 := by
      dsimp only [r]
      field_simp
    have : dist y c ≤ ρ / 2 := by simpa only [hrd] using hy'
    linarith
  have hG : ∀ c ∈ K, (⟨c, r, hr⟩ : Cube d).set ⊆ W := fun c hc =>
    (hcube c).trans ((ball_subset_ball (min_le_left _ _)).trans
      ((Metric.ball_subset_thickening hc δ).trans hthick))
  let P : EuclideanSpace ℝ (Fin d) → Prop := fun z => ∃ Q : CubeChain d,
    Q.cube 0 = ⟨x, r, hr⟩ ∧ Q.cube (Fin.last Q.length) = ⟨z, r, hr⟩ ∧
      ∀ i, (Q.cube i).set ⊆ W
  have hstep : ∀ z z', P z → z' ∈ K → dist z' z < r → P z' := by
    rintro z z' ⟨Q, h0, hl, hQ⟩ hz' hd
    have hpos :
        0 < volume ((Q.cube (Fin.last Q.length)).set ∩ (⟨z', r, hr⟩ : Cube d).set) := by
      rw [hl]
      exact ((⟨z, r, hr⟩ : Cube d).isOpen_set.inter
        (⟨z', r, hr⟩ : Cube d).isOpen_set).measure_pos volume
        ⟨z', ball_subset_cube _ (mem_ball.2 hd), ball_subset_cube _ (mem_ball_self hr)⟩
    obtain ⟨Q', h0', hl', hQ'⟩ := cubeChain_snoc Q _ hpos
    refine ⟨Q', h0'.trans h0, hl', fun i => ?_⟩
    rcases hQ' i with h | ⟨j, h⟩
    · rw [h]
      exact hG z' hz'
    · rw [h]
      exact hQ j
  have hsegP : ∀ i : Fin n, P (p i.castSucc) → P (p i.succ) := by
    intro i hPi
    have hmemK : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p i.castSucc + t • p i.succ ∈ K :=
      fun t ht => Or.inr (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)
    obtain ⟨N, hN⟩ := exists_nat_gt (‖p i.succ - p i.castSucc‖ / r)
    have hM : (0 : ℝ) < N + 1 := by positivity
    have hlen : ‖p i.succ - p i.castSucc‖ / ((N : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hM]
      rw [div_lt_iff₀ hr] at hN
      nlinarith only [hN, hr]
    have hind : ∀ k : ℕ, k ≤ N + 1 →
        P ((1 - (k : ℝ) / ((N : ℝ) + 1)) • p i.castSucc +
          ((k : ℝ) / ((N : ℝ) + 1)) • p i.succ) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
          using hPi
      | succ k ih =>
        intro hk
        refine hstep _ _ (ih (by omega)) (hmemK _ ⟨by positivity, ?_⟩) ?_
        · rw [div_le_one hM]
          exact_mod_cast hk
        · rw [dist_eq_norm]
          have hdiff : ((1 - ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) • p i.castSucc +
                (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) • p i.succ) -
              ((1 - (k : ℝ) / ((N : ℝ) + 1)) • p i.castSucc +
                ((k : ℝ) / ((N : ℝ) + 1)) • p i.succ) =
              (1 / ((N : ℝ) + 1)) • (p i.succ - p i.castSucc) := by
            push_cast
            module
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          simpa only [one_div, inv_mul_eq_div] using hlen
    have hlast := hind (N + 1) le_rfl
    have hone : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by
      push_cast
      exact div_self hM.ne'
    simpa only [hone, sub_self, zero_smul, one_smul, zero_add] using hlast
  have hbase : P x :=
    ⟨⟨0, fun _ => ⟨x, r, hr⟩, fun i => i.elim0⟩, rfl, rfl,
      fun _ => hG x (mem_insert _ _)⟩
  have hpath : ∀ i : Fin (n + 1), P (p i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hp0]; exact hbase
    | succ i ih => exact hsegP i ih
  obtain ⟨Q, h0, hl, hQ⟩ := hpath (Fin.last n)
  rw [hpn] at hl
  have hx0 : x ∈ (Q.cube 0).set := by
    rw [h0]
    exact ball_subset_cube _ (mem_ball_self hr)
  refine ⟨Q, hx0, ?_, ?_⟩
  · rw [hl]
    exact (hcube m).trans ((ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _))).trans hball₂)
  · have hsup : sSup (U '' Q.set) ≤ U x + η / 8 := by
      refine csSup_le ⟨U x, x, mem_iUnion.mpr ⟨0, hx0⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact (hQ i hi).le
    have hinf : U x - η / 8 ≤ sInf (U '' (Q.cube 0).set) := by
      refine le_csInf ⟨U x, x, hx0, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [h0] at hy
      have hy' : y ∈ ball x ε₁ :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hcube x hy)
      exact (show U x - η / 8 < U y from hball₁ hy').le
    linarith

/-- For each point `x` and `η > 0`, there is a chain with `x` in its first cube and its last
cube inside either terminal's interior. The potential supremum on the chain is less than the
infimum on the first cube plus `η / 2`. -/
theorem low_cube_chain {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (x : EuclideanSpace ℝ (Fin d)) (η : ℝ) (hη : 0 < η) :
    ∃ Q : CubeChain d, x ∈ (Q.cube 0).set ∧
      ((Q.cube (Fin.last Q.length)).set ⊆ interior Tm.A ∨
        (Q.cube (Fin.last Q.length)).set ⊆ interior Tm.B) ∧
      sSup (V.U '' Q.set) < sInf (V.U '' (Q.cube 0).set) + η / 2 := by
  have hU := (potential_assumptions V).smooth.continuous
  obtain ⟨_, _, _, hmA, _, hmB, _, _⟩ := terminals_assumptions Tm
  rcases (sublevel_minima_and_polygonal_paths V).2 x η hη with h | h
  · obtain ⟨Q, h0, hl, hs⟩ := low_chain_of_path hU isOpen_interior hmA hη h
    exact ⟨Q, h0, Or.inl hl, hs⟩
  · obtain ⟨Q, h0, hl, hs⟩ := low_chain_of_path hU isOpen_interior hmB hη h
    exact ⟨Q, h0, Or.inr hl, hs⟩

/-- A closed ball is covered by the first cubes of finitely many chains whose last cubes lie
inside the target interior. One constant bounds the difference between the supremum of the
potential on each chain and its infimum on the first cube. -/
theorem target_cube_cover {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ n : ℕ, ∃ Q : Fin n → CubeChain d, ∃ Cprime : ℝ,
      Metric.closedBall a r ⊆ ⋃ i, ((Q i).cube 0).set ∧
      ∀ i, ((Q i).cube (Fin.last (Q i).length)).set ⊆ interior Tm.B ∧
        sSup (V.U '' (Q i).set) - sInf (V.U '' ((Q i).cube 0).set) ≤ Cprime := by
  have hU := (potential_assumptions V).smooth.continuous
  obtain ⟨_, _, _, _, _, hmB, _, _⟩ := terminals_assumptions Tm
  let R := max r (dist V.mB a) + 1
  have hR : 0 < R :=
    (dist_nonneg.trans (le_max_right r (dist V.mB a))).trans_lt (lt_add_one _)
  have htarget : V.mB ∈ ball a R :=
    mem_ball.mpr ((le_max_right r (dist V.mB a)).trans_lt (lt_add_one _))
  have hsub : closedBall a r ⊆ ball a R :=
    closedBall_subset_ball ((le_max_left r (dist V.mB a)).trans_lt (lt_add_one _))
  obtain ⟨u, hu, v, _, hbounds, _⟩ := compact_extrema (closedBall a R)
    (isCompact_closedBall a R) ⟨a, mem_closedBall_self hR.le⟩ V.U hU.continuousOn
  let η := 8 * (V.U v - V.U u + 1)
  have hη : 0 < η := by
    change 0 < 8 * (V.U v - V.U u + 1)
    linarith only [(hbounds u hu).2]
  have hchain (x : closedBall a r) :
      ∃ Q : CubeChain d, (x : EuclideanSpace ℝ (Fin d)) ∈ (Q.cube 0).set ∧
        (Q.cube (Fin.last Q.length)).set ⊆ interior Tm.B ∧
        sSup (V.U '' Q.set) - sInf (V.U '' (Q.cube 0).set) ≤ η / 2 := by
    have hx : (x : EuclideanSpace ℝ (Fin d)) ∈ ball a R := hsub x.property
    have hheight : ball a R ⊆ {y | V.U y < V.U x + η / 8} := by
      intro y hy
      change V.U y < V.U x + 8 * (V.U v - V.U u + 1) / 8
      linarith only [(hbounds x (ball_subset_closedBall hx)).1,
        (hbounds y (ball_subset_closedBall hy)).2]
    obtain ⟨n, p, hzero, hlast, hstart, hseg⟩ :=
      open_connected_polygonally_joined (ball a R) isOpen_ball (isConnected_ball hR)
        x V.mB hx htarget
    obtain ⟨Q, hxQ, hend, hosc⟩ :=
      low_chain_of_path hU isOpen_interior hmB hη
        ⟨n, p, hzero, hlast, hheight hstart, fun i t ht => hheight (hseg i t ht)⟩
    exact ⟨Q, hxQ, hend, (sub_lt_iff_lt_add'.mpr hosc).le⟩
  choose Q hstart hend hosc using hchain
  have hcover : closedBall a r ⊆ ⋃ x, ((Q x).cube 0).set := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hstart ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := compact_finite_subcover (closedBall a r) (isCompact_closedBall a r)
    (fun x => ((Q x).cube 0).set) (fun x => ((Q x).cube 0).isOpen_set) hcover
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => Q (e.symm i), η / 2, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨e ⟨j, hj⟩, ?_⟩
    exact (congrArg (fun k : s => x ∈ ((Q k).cube 0).set)
      (e.symm_apply_apply ⟨j, hj⟩)).mpr hxj
  · intro i
    exact ⟨hend (e.symm i), hosc (e.symm i)⟩

end EyringKramer.Poisson
