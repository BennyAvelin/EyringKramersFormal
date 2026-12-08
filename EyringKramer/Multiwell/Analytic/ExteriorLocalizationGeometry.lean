/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Analytic.DirichletData
import EyringKramer.Multiwell.Analytic.SmoothBallGeometry
import TauCeti.Analysis.Calculus.Gradient

/-! # Bounded smooth neighborhoods on the exterior side of the ball boundaries -/

public noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

/-- Near a point of one closed ball, the finite disjoint union agrees with that ball. -/
theorem ball_union_eq_near_ball {ι : Type} [Finite ι] (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι →
  ℝ)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    (i : ι) {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ closedBall (m i) (r i)) :
    ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ x ∈ O ∧
      O ∩ closedBallUnion m r univ = O ∩ closedBall (m i) (r i) := by
  let K := closedBallUnion m r {j | j ≠ i}
  have hK : IsClosed K := (isCompact_closedBallUnion m r _).isClosed
  have hxK : x ∉ K := by
    rintro h
    obtain ⟨j, hj, hjx⟩ := mem_closedBallUnion.mp h
    exact disjoint_left.mp (hF (Ne.symm hj)) hx hjx
  refine ⟨Kᶜ, hK.isOpen_compl, hxK, ?_⟩
  ext y
  constructor
  · rintro ⟨hyK, hy⟩
    obtain ⟨j, -, hj⟩ := mem_closedBallUnion.mp hy
    by_cases hji : j = i
    · exact ⟨hyK, hji ▸ hj⟩
    · exact (hyK (mem_closedBallUnion.mpr ⟨j, hji, hj⟩)).elim
  · rintro ⟨hyK, hy⟩
    exact ⟨hyK, mem_closedBallUnion.mpr ⟨i, mem_univ i, hy⟩⟩

/-- Every sphere of a disjoint closed-ball family belongs to the exterior frontier. -/
theorem ball_frontier_subset_exterior_frontier {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    (i : ι) : frontier (closedBall (m i) (r i)) ⊆
      frontier (closedBallUnion m r univ)ᶜ := by
  intro x hx
  have hxball : x ∈ closedBall (m i) (r i) := by
    have h := frontier_subset_closure hx
    rwa [isClosed_closedBall.closure_eq] at h
  obtain ⟨O, hO, hxO, he⟩ := ball_union_eq_near_ball m r hF i hxball
  rw [frontier_compl]
  have hlocal : frontier (closedBallUnion m r univ) ∩ O =
      frontier (closedBall (m i) (r i)) ∩ O := by
    calc
      _ = frontier (closedBallUnion m r univ ∩ O) ∩ O :=
        (frontier_inter_open_inter hO).symm
      _ = frontier (closedBall (m i) (r i) ∩ O) ∩ O := by
        rw [inter_comm (closedBallUnion m r univ) O, he, inter_comm O]
      _ = _ := frontier_inter_open_inter hO
  exact ((Set.ext_iff.mp hlocal x).mpr ⟨hx, hxO⟩).1

-- The chart calculation generalizes ExteriorIntervals.exterior_boundary_charts.
/-- The exterior of disjoint positive-radius balls has smooth defining functions. -/
theorem ball_union_exterior_boundary_charts {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j))) :
    ∀ p ∈ frontier (closedBallUnion m r univ)ᶜ,
      ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ p ∈ O ∧ ∃ ψ : (EuclideanSpace ℝ (Fin d)) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x ∈ O, gradient ψ x ≠ 0) ∧
        (∀ x ∈ O, x ∈ (closedBallUnion m r univ)ᶜ ↔ ψ x < 0) := by
  intro p hp
  let F := closedBallUnion m r univ
  have hFc : IsClosed F := (isCompact_closedBallUnion m r univ).isClosed
  have hpF : p ∈ F \ interior F := by
    rwa [frontier_compl, hFc.frontier_eq] at hp
  obtain ⟨i, -, hi⟩ := mem_closedBallUnion.mp hpF.1
  obtain ⟨O, hO, hpO, he⟩ := ball_union_eq_near_ball m r hF i hi
  have hpm : p ≠ m i := by
    intro h
    have hsub : ball (m i) (r i) ⊆ F :=
      fun _ hx => mem_closedBallUnion.mpr ⟨i, mem_univ i, ball_subset_closedBall hx⟩
    exact hpF.2 (interior_maximal hsub isOpen_ball (h ▸ mem_ball_self (hr i)))
  refine ⟨O ∩ {m i}ᶜ, hO.inter isOpen_compl_singleton, ⟨hpO, hpm⟩,
    (fun x => r i ^ 2 - ‖x - m i‖ ^ 2),
    contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ), ?_, ?_⟩
  · intro x hx
    change gradient (fun y => r i ^ 2 + -(fun z : (EuclideanSpace ℝ (Fin d)) => ‖z - m i‖ ^ 2) y) x
      ≠ 0
    rw [TauCeti.gradient_const_add]
    change gradient (-(fun z : (EuclideanSpace ℝ (Fin d)) => ‖z - m i‖ ^ 2)) x ≠ 0
    rw [TauCeti.gradient_neg, TauCeti.gradient_norm_sq_sub]
    exact neg_ne_zero.mpr (smul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.2))
  · intro x hx
    have he' : x ∈ F ↔ x ∈ closedBall (m i) (r i) := by
      exact ⟨fun h => ((Set.ext_iff.mp he x).mp ⟨hx.1, h⟩).2,
        fun h => ((Set.ext_iff.mp he x).mpr ⟨hx.1, h⟩).2⟩
    change x ∉ F ↔ r i ^ 2 - ‖x - m i‖ ^ 2 < 0
    rw [he', mem_closedBall, dist_eq_norm, not_le, sub_neg,
      sq_lt_sq₀ (hr i).le (norm_nonneg _)]

/-- Cutting the exterior by a sphere enclosing all prescribed balls gives a bounded
smooth open set that agrees with the full exterior near all its boundary balls. -/
theorem exists_bounded_smooth_ball_exterior {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j))) :
    ∃ (D : Opens (EuclideanSpace ℝ (Fin d))) (V : Set (EuclideanSpace ℝ (Fin d))),
      IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))) ∧
      (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ (closedBallUnion m r univ)ᶜ ∧ IsOpen V ∧
      closedBallUnion m r univ ⊆ V ∧
      V ∩ (D : Set (EuclideanSpace ℝ (Fin d))) = V ∩ (closedBallUnion m r univ)ᶜ := by
  let F := closedBallUnion m r univ
  have hFclosed : IsClosed F := (isCompact_closedBallUnion m r univ).isClosed
  obtain ⟨R, hR, hFR⟩ := (isCompact_closedBallUnion m r univ).isBounded.exists_pos_norm_lt
  have hsub : F ⊆ ball (0 : (EuclideanSpace ℝ (Fin d))) R := fun x hx => mem_ball_zero_iff.mpr (hFR
    x hx)
  let D : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R ∩ Fᶜ, isOpen_ball.inter
    hFclosed.isOpen_compl⟩
  refine ⟨D, ball 0 R, ⟨D.isOpen, isBounded_ball.subset inter_subset_left, ?_⟩,
    inter_subset_right, isOpen_ball, hsub, ?_⟩
  · intro x hx
    rcases frontier_inter_subset (ball (0 : (EuclideanSpace ℝ (Fin d))) R) Fᶜ hx with ⟨hxR, -⟩ | ⟨-,
      hxF⟩
    · have hxnot : x ∉ F := by
        intro h
        apply hxR.2
        rw [isOpen_ball.interior_eq]
        exact hsub h
      obtain ⟨O, hO, hxO, ψ, hψ, hg, hs⟩ := (isSmoothBoundedOpen_ball (0 : (EuclideanSpace ℝ (Fin
        d))) hR).2.2 x hxR
      refine ⟨O ∩ Fᶜ, hO.inter hFclosed.isOpen_compl, ⟨hxO, hxnot⟩,
        ψ, hψ, fun y hy => hg y hy.1, ?_⟩
      intro y hy
      change (y ∈ ball 0 R ∧ y ∉ F) ↔ ψ y < 0
      exact (and_iff_left hy.2).trans (hs y hy.1)
    · have hxF' : x ∈ F := by
        rw [frontier_compl, hFclosed.frontier_eq] at hxF
        exact hxF.1
      obtain ⟨O, hO, hxO, ψ, hψ, hg, hs⟩ :=
        ball_union_exterior_boundary_charts m r hr hF x hxF
      refine ⟨O ∩ ball 0 R, hO.inter isOpen_ball, ⟨hxO, hsub hxF'⟩,
        ψ, hψ, fun y hy => hg y hy.1, ?_⟩
      intro y hy
      change (y ∈ ball 0 R ∧ y ∉ F) ↔ ψ y < 0
      exact (and_iff_right hy.2).trans (hs y hy.1)
  · ext x
    change (x ∈ ball 0 R ∧ x ∈ ball 0 R ∩ Fᶜ) ↔ (x ∈ ball 0 R ∧ x ∈ Fᶜ)
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h⟩⟩

end EyringKramer.Multiwell.Analytic

end
