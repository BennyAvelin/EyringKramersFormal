/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects

/-!
# Cube chains following paths in a strict sublevel

The shared geometric construction used by compact coercivity for both potentials.
Extracted from `EyringKramer.Poisson.CubeChains` (Benny Avelin, Apache-2.0).
The height increment is independent of the positive slack.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace EyringKramer.Poisson

/-- The ball with the cube half-side as radius lies inside the cube. -/
theorem ball_subset_cube {d : ℕ} (Q : Cube d) :
    ball Q.center Q.radius ⊆ Q.set := by
  intro x hx i
  have h := PiLp.norm_apply_le (x - Q.center) i
  exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h)
    (by simpa only [mem_ball, dist_eq_norm] using hx)

/-- A cube lies in a fixed multiple of its half-side ball. -/
theorem cube_subset_closedBall {d : ℕ} (Q : Cube d) :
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

/-- The set `Q.set` of an axis-parallel cube is open. -/
theorem cube_isOpen {d : ℕ} (Q : Cube d) : IsOpen Q.set := by
  change IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i - Q.center i| < Q.radius}
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (by fun_prop) continuous_const

/-- Append a cube with positive-volume overlap, recording the endpoint cubes. -/
theorem cubeChain_snoc {d : ℕ} (Q : CubeChain d) (c : Cube d)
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
theorem low_chain_of_path_height {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Continuous U) {x m : EuclideanSpace ℝ (Fin d)} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : IsOpen O) (hm : m ∈ O) {η : ℝ} (hη : 0 < η)
    (J : ℝ)
    (hp : PolygonallyJoinedIn {y | U y < U x + J + η / 8} x m) :
    ∃ Q : CubeChain d, x ∈ (Q.cube 0).set ∧ (Q.cube (Fin.last Q.length)).set ⊆ O ∧
      sSup (U '' Q.set) < sInf (U '' (Q.cube 0).set) + (J + η / 2) := by
  obtain ⟨n, p, hp0, hpn, hx, hseg⟩ := hp
  let W : Set (EuclideanSpace ℝ (Fin d)) := {y | U y < U x + J + η / 8}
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
      exact ((cube_isOpen (⟨z, r, hr⟩ : Cube d)).inter
        (cube_isOpen (⟨z', r, hr⟩ : Cube d))).measure_pos volume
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
  · have hsup : sSup (U '' Q.set) ≤ U x + J + η / 8 := by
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

end EyringKramer.Poisson

end
