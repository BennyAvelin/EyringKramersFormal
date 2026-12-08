/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Geometry.CriticalPoints
import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Poisson.CubeChains
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.ConnectedComponents

/-!
# Sublevel components of a multiwell potential

The proofs adapt `EyringKramer.passage_sublevel_compact` and
`EyringKramer.Poisson.sublevel_minima_and_polygonal_paths`.
-/

public section

open Set

namespace EyringKramer.Multiwell.Geometry

/-- Quadratic growth makes every closed sublevel of a Morse potential compact. -/
theorem isCompact_sublevel {d : ℕ} (U : MorsePotential d) (t : ℝ) :
    IsCompact {x | U.U x ≤ t} := by
  obtain ⟨_, hsmooth, ⟨a, ha, b, hb⟩, _⟩ := potential_assumptions U
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt (max 0 ((t + b) / a)))).of_isClosed_subset
      (isClosed_le hsmooth.continuous continuous_const)
  intro x hx
  change U.U x ≤ t at hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
  exact le_max_of_le_right ((le_div_iff₀' ha).2 (sub_le_iff_le_add.mp ((hb x).trans hx)))

/-- A closed sublevel of a smooth Morse potential contains only finitely many critical points. -/
theorem finite_critical_sublevel {d : ℕ} (U : MorsePotential d) (t : ℝ) :
    Set.Finite {x | fderiv ℝ U.U x = 0 ∧ U.U x ≤ t} := by
  obtain ⟨_, hsmooth, _, _, hmorse⟩ := potential_assumptions U
  let S := {x | fderiv ℝ U.U x = 0 ∧ U.U x ≤ t}
  have hclosed : IsClosed S :=
    (isClosed_eq (hsmooth.continuous_fderiv (by simp)) continuous_const).inter
      (isClosed_le hsmooth.continuous continuous_const)
  have hcompact : IsCompact S :=
    (isCompact_sublevel U t).of_isClosed_subset hclosed fun _ hx => hx.2
  apply hcompact.finite
  refine IsDiscrete.of_nhdsWithin fun x hx => Filter.le_pure_iff.mpr ?_
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let D := (fderiv ℝ (gradient U.U) x).toLinearMap
  -- `hessianMatrix` uses the first differentiation direction as the row index.
  have hmatrix : LinearMap.toMatrix b.toBasis b.toBasis D =
      (hessianMatrix U.U U.smooth x).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm]
    change inner ℝ (fderiv ℝ (gradient U.U) x (b j)) (b i) = _
    rw [TauCeti.inner_fderiv_gradient, iteratedFDeriv_two_apply]
    simp only [Matrix.transpose_apply, hessianMatrix, Matrix.of_apply, b,
      EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdet : IsUnit (LinearMap.toMatrix b.toBasis b.toBasis D).det := by
    rw [hmatrix, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (hmorse x hx.1)
  have hbij : Function.Bijective (fderiv ℝ (gradient U.U) x) :=
    (LinearEquiv.ofIsUnitDet hdet).bijective
  obtain ⟨W, hW, hisolated⟩ := nondegenerate_critical_isolated U.U
    (hsmooth.of_le (by simp)) x hx.1 hbij
  refine Filter.mem_of_superset (inter_mem_nhdsWithin S hW) ?_
  intro y hy
  exact mem_singleton_iff.mpr (hisolated y hy.2 hy.1.1)

/-- A strict sublevel component has compact closure, frontier at the threshold, and an interior
minimizer over the closure. Any two points in the component are polygonally joined there. -/
theorem sublevel_component_geometry {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hproper : ∀ t : ℝ, IsCompact {x | f x ≤ t})
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hx : f x < t) :
    let C := connectedComponentIn {y | f y < t} x;
    IsCompact (closure C) ∧ (∀ y ∈ frontier C, f y = t) ∧
      (∃ m ∈ C, IsLocalMin f m ∧ ∀ y ∈ closure C, f m ≤ f y) ∧
      ∀ y ∈ C, ∀ z ∈ C, EyringKramer.Poisson.PolygonallyJoinedIn C y z := by
  let S := {y | f y < t}
  let C := connectedComponentIn S x
  have hS : IsOpen S := isOpen_lt hf.continuous continuous_const
  have hC : IsOpen C := hS.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn (show x ∈ S from hx)
  have hclosure : closure C ⊆ {y | f y ≤ t} :=
    closure_minimal
      (fun y hy => (show f y < t from connectedComponentIn_subset S x hy).le)
      (isClosed_le hf.continuous continuous_const)
  have hcompact : IsCompact (closure C) :=
    (hproper t).of_isClosed_subset isClosed_closure hclosure
  have hfrontier : ∀ y ∈ frontier C, f y = t := by
    intro y hy
    have hnot : ¬ f y < t := TauCeti.frontier_connectedComponentIn_subset_compl hS x hy
    exact le_antisymm (hclosure (frontier_subset_closure hy)) (le_of_not_gt hnot)
  obtain ⟨m, hm, hmin⟩ :=
    hcompact.exists_isMinOn ⟨x, subset_closure hxC⟩ hf.continuous.continuousOn
  have hmt : f m < t := (hmin (subset_closure hxC)).trans_lt hx
  have hmC : m ∈ C := by
    rw [show C = closure C ∩ S from (closure_connectedComponentIn_inter_self S x).symm]
    exact ⟨hm, hmt⟩
  have hlocal : IsLocalMin f m :=
    hmin.isLocalMin (Filter.mem_of_superset (hC.mem_nhds hmC) subset_closure)
  refine ⟨hcompact, hfrontier, ⟨m, hmC, hlocal, isMinOn_iff.mp hmin⟩, ?_⟩
  intro y hy z hz
  exact Poisson.open_connected_polygonally_joined C hC
    (isConnected_connectedComponentIn_iff.mpr hx) y z hy hz

end EyringKramer.Multiwell.Geometry

end
