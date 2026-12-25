/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Lean
import all Lean.Meta.Match.Match
public import Mathlib
public import TauCeti.Analysis.ODE.ForwardSemiflow.Basic

/-!
The reset line clears Lean's per-file auxiliary-proof and matcher caches so each copied
declaration elaborates as it does in its library file. It changes no statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open Lean.Meta (auxLemmasExt)
open Lean.Meta.Match (matcherExt)

section
open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Hessian matrix `D²U(x)` of a smooth `U` in the standard basis of `ℝ^d`. -/
def hessianMatrix {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => fderiv ℝ U y) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end EyringKramer
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A smooth Morse potential with the quadratic lower bound and exterior confinement. -/
structure MorsePotential (d : ℕ) where
  U : EuclideanSpace ℝ (Fin d) → ℝ
  dim_pos : 0 < d
  smooth : ContDiff ℝ (⊤ : ℕ∞) U
  quadratic_lower : ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ x, a * ‖x‖ ^ 2 - b ≤ U x
  confinement : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
    ∀ x ∉ K, 1 ≤ ‖gradient U x‖ ^ 2 / 4 - Δ U x / 2
  morse : ∀ x, fderiv ℝ U x = 0 → (hessianMatrix U smooth x).det ≠ 0

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A level whose critical points all have Morse index one. -/
structure CommonHeight {d : ℕ} (U : MorsePotential d) where
  H : ℝ
  index_one : ∀ x, fderiv ℝ U.U x = 0 → U.U x = H →
    ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (fun r => r < 0)).card = 1

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A connected component of the strict sublevel of the common height. -/
def IsCluster {d : ℕ} {U : MorsePotential d} (L : CommonHeight U)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ x, U.U x < L.H ∧ Ω = connectedComponentIn {y | U.U y < L.H} x

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The saddles at the specified height, indexed by their actual locations. -/
def HeightSaddle {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) :=
  {z : EuclideanSpace ℝ (Fin d) // fderiv ℝ U.U z = 0 ∧ U.U z = L.H}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The spectral projection of the saddle Hessian onto its negative eigenspace,
using the functional calculus in `EyringKramer.saddleProj`. -/
def HeightSaddle.proj {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) (hessianMatrix U.U U.smooth z.val)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The canonical unstable axis. Choose the first coordinate maximizing the diagonal
of the negative spectral projection and normalize the corresponding column, as in
`EyringKramer.saddleAxis`. -/
def HeightSaddle.axis {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : EuclideanSpace ℝ (Fin d) :=
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let k := (Finset.univ.filter fun i => z.proj i i =
      Finset.univ.sup' hd fun j => z.proj j j).min' (by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => z.proj j j
    exact ⟨j, by simp [hjeq]⟩)
  (Real.sqrt (z.proj k k))⁻¹ • WithLp.toLp 2 (z.proj *ᵥ Pi.single k 1)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A retained component of the saddle multigraph, with orientations for all height saddles. -/
structure ClusterGraph {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) where
  V : Finset (Set (EuclideanSpace ℝ (Fin d)))
  vertices_nonempty : V.Nonempty
  E : Finset (HeightSaddle L)
  orientation : HeightSaddle L → {s : ℝ // s = 1 ∨ s = -1}
  tail : HeightSaddle L → Set (EuclideanSpace ℝ (Fin d))
  head : HeightSaddle L → Set (EuclideanSpace ℝ (Fin d))
  vertex_cluster : ∀ v ∈ V, IsCluster L v
  tail_cluster : ∀ z, IsCluster L (tail z)
  head_cluster : ∀ z, IsCluster L (head z)
  sides : ∀ z, ∃ a > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) a,
    let e := (orientation z).val • z.axis
    z.val - t • e ∈ tail z ∧ z.val + t • e ∈ head z
  endpoints_mem : ∀ z ∈ E, tail z ∈ V ∧ head z ∈ V
  complete : ∀ z, tail z ≠ head z → (tail z ∈ V ∨ head z ∈ V) → z ∈ E
  connected : ∀ v ∈ V, ∀ w ∈ V,
    Relation.ReflTransGen (fun a b =>
      ∃ z ∈ E, (tail z = a ∧ head z = b) ∨ (tail z = b ∧ head z = a)) v w

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Fixed small closed balls at all local minima, forward invariant under the gradient flow and
attracted to their centers. -/
structure MinimumBalls {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) where
  minima : Finset (EuclideanSpace ℝ (Fin d))
  mem_minima : ∀ x, x ∈ minima ↔ IsLocalMin U.U x
  radius : ↥minima → ℝ
  radius_pos : ∀ m, 0 < radius m
  disjoint : Pairwise fun m n : ↥minima =>
    Disjoint (Metric.closedBall m.val (radius m)) (Metric.closedBall n.val (radius n))
  below : ∀ m : ↥minima, U.U m.val < L.H →
    Metric.closedBall m.val (radius m) ⊆ connectedComponentIn {x | U.U x < L.H} m.val
  above : ∀ m : ↥minima, L.H < U.U m.val →
    Metric.closedBall m.val (radius m) ⊆ {x | L.H < U.U x}
  invariant : ∀ m : ↥minima, ∀ x ∈ Metric.closedBall m.val (radius m), ∀ t ≥ (0 : ℝ),
    TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ t x ∈
      Metric.closedBall m.val (radius m)
  attracts : ∀ m : ↥minima, ∀ x ∈ Metric.closedBall m.val (radius m),
    Tendsto (fun t => TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ t x)
      atTop (𝓝 m.val)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The levels, target clusters and starting minimum for one retained graph component. -/
structure ClusterStart {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) where
  h : ℝ
  h_lt_H : h < L.H
  D : Finset (Set (EuclideanSpace ℝ (Fin d)))
  targets_subset : D ⊆ G.V
  targets_nonempty : D.Nonempty
  u : {v : ↥G.V // v.val ∉ D}
  m : ↥A.minima
  m_mem : m.val ∈ u.val.val
  m_height : U.U m.val = h
  nontarget_depth : ∀ a : ↥A.minima, (∀ v ∈ D, a.val ∉ v) → h ≤ U.U a.val
  depth_in_component : ∀ a : ↥A.minima, (∀ v ∈ D, a.val ∉ v) →
    U.U a.val = h → ∃ v ∈ G.V, a.val ∈ v

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The union of the balls about every minimum of each target cluster. -/
def absorbingSet {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ m : ↥A.minima, ⋃ _ : ∃ v ∈ P.D, m.val ∈ v, Metric.closedBall m.val (A.radius m)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The exact unnormalized Gibbs mass of the union of minimum balls of a cluster. -/
def clusterMass {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) {v : Set (EuclideanSpace ℝ (Fin d))} (_hv : IsCluster L v)
    (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ x in ⋃ m : ↥A.minima, ⋃ _ : m.val ∈ v, Metric.closedBall m.val (A.radius m),
    Real.exp (-U.U x / ε)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The negative of the Hessian quadratic form on the canonical unit axis,
using the formula of `EyringKramer.saddleLam`. -/
def HeightSaddle.lam {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (z : HeightSaddle L) : ℝ :=
  -(WithLp.ofLp z.axis ⬝ᵥ hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Hessian with its unstable eigenvalue reflected, using the formula of
`EyringKramer.saddleAbsHessian`. -/
def HeightSaddle.precision {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix U.U U.smooth z.val +
    (2 * z.lam) • Matrix.vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The unstable and transverse quadratics on physical coordinates centered at the saddle. -/
def saddleQuadratics {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin d)) : ℝ × ℝ :=
  let s : ℝ := ⟪x - z.val, z.axis⟫
  let y := WithLp.ofLp (x - z.val - s • z.axis)
  (z.lam * s ^ 2 / 2, dotProduct y (z.precision *ᵥ y) / 2)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A fixed radius and boundary profile of the admissible local Dirichlet box,
with the profile increasing in the canonical saddle coordinate. -/
structure SaddleBox {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) where
  r : ℝ
  radius_pos : 0 < r
  p : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) p
  monotone : Monotone p
  bounds : ∀ s, p s ∈ Icc (0 : ℝ) 1
  step : ∀ s, r / 256 ≤ z.lam * s ^ 2 / 2 → p s = if 0 < s then 1 else 0
  taylor : ∀ x, (saddleQuadratics z x).1 ≤ 4 * r → (saddleQuadratics z x).2 ≤ r →
    |U.U x - (L.H - (saddleQuadratics z x).1 + (saddleQuadratics z x).2)| ≤
      ((saddleQuadratics z x).1 + (saddleQuadratics z x).2) / 8
  derivative : ∀ x, r / 256 ≤ (saddleQuadratics z x).1 →
    (saddleQuadratics z x).1 ≤ 4 * r → (saddleQuadratics z x).2 ≤ r →
    let s : ℝ := ⟪x - z.val, z.axis⟫
    SignType.sign s * fderiv ℝ U.U x z.axis ≤ -(7 / 8) * z.lam * |s|

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The open product box of the unstable interval and the transverse ellipsoid. -/
def SaddleBox.domain {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (saddleQuadratics z x).1 < 4 * N.r ∧ (saddleQuadratics z x).2 < N.r}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Compatible fixed local boxes at every height saddle and a common internal connecting level. -/
structure SaddleNeighborhoods {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) where
  s : ℝ
  above_h : h < s
  below_H : s < L.H
  above_critical : ∀ x, fderiv ℝ U.U x = 0 → U.U x < L.H → U.U x < s
  connected_below : ∀ v, IsCluster L v → IsPathConnected (v ∩ {x | U.U x < s})
  above_balls : ∀ m : ↥A.minima, U.U m.val < L.H →
    Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < s}
  box : ∀ z : HeightSaddle L, SaddleBox z
  above_level : ∀ z, closure (box z).domain ⊆ {x | s < U.U x}
  disjoint : Pairwise fun z w => Disjoint (closure (box z).domain) (closure (box w).domain)
  avoids_balls : ∀ z, ∀ m : ↥A.minima,
    Disjoint (closure (box z).domain) (Metric.closedBall m.val (A.radius m))

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `g` is a weak gradient of `u`: both are locally integrable and
`∫ u ∂_v φ = -∫ (g · v) φ` for every test function `φ ∈ C_c^∞(ℝ^d)` and direction `v`. -/
def IsWeakGradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  LocallyIntegrable u ∧ LocallyIntegrable g ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ v : EuclideanSpace ℝ (Fin d),
        ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

end EyringKramer
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The attained local energy minimum. The zero extensions of the variations represent
H¹₀ of the Lipschitz box. The lifting is the given profile on the whole boundary. -/
def IsSaddleConductance {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z)
    (ε : Ioc (0 : ℝ) 1) (κ : ℝ) : Prop :=
  let admissible := fun (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =>
    IsWeakGradient v g ∧ MemLp v 2 volume ∧ MemLp g 2 volume ∧
      ∀ᵐ x ∂volume, x ∉ N.domain → v x = 0
  let lifting := fun x => N.p (⟪x - z.val, z.axis⟫)
  let energy := fun (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =>
    (ε : ℝ) * ∫ x in N.domain, ‖gradient lifting x + g x‖ ^ 2 * Real.exp (-U.U x / ε)
  (∃ v g, admissible v g ∧ κ = energy g) ∧ ∀ v g, admissible v g → κ ≤ energy g

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Oriented head minus tail for a vector extended by zero at the grounded vertices.
The graph sign selects the endpoints through `ClusterGraph.sides`. -/
def edgeDifference {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (z : ↥G.E) (f : {v : ↥G.V // v.val ∉ D} → ℝ) : ℝ :=
  (∑ v, if v.val.val = G.head z.val then f v else 0) -
    ∑ v, if v.val.val = G.tail z.val then f v else 0

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The weighted grounded Laplacian, linear also in signed real edge coefficients. -/
def groundedLaplacian {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (g : ↥G.E → ℝ) :
    Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ :=
  Matrix.of fun v w =>
    ∑ z, g z * edgeDifference G D z (fun a => if a = v then 1 else 0) *
      edgeDifference G D z (fun a => if a = w then 1 else 0)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The grounded Green matrix, on the carrier where the grounded determinant is a unit. -/
def groundedGreen {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (g : ↥G.E → ℝ)
    (_h : IsUnit (groundedLaplacian G D g).det) :
    Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ :=
  (groundedLaplacian G D g)⁻¹

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The target is a finite nonempty union of pairwise disjoint positive-radius closed
balls centered at local minima. -/
def IsMinimumBallTarget {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ), M.Nonempty ∧
    (∀ m : ↥M, IsLocalMin U.U m.val ∧ 0 < r m) ∧
    (Pairwise fun m n : ↥M => Disjoint (Metric.closedBall m.val (r m))
      (Metric.closedBall n.val (r n))) ∧ B = ⋃ m : ↥M, Metric.closedBall m.val (r m)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The analytic time is the least nonnegative classical solution of the exterior Poisson
problem with zero data on the closed target. -/
def IsNetworkMeanHittingTime {d : ℕ} (U : MorsePotential d)
    {B : Set (EuclideanSpace ℝ (Fin d))} (_hB : IsMinimumBallTarget U B) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  let solution := fun (f : EuclideanSpace ℝ (Fin d) → ℝ) =>
    Continuous f ∧ (∀ x ∈ B, f x = 0) ∧ ContDiffOn ℝ 2 f Bᶜ ∧
      (∀ x ∈ Bᶜ, (ε : ℝ) * Δ f x - ⟪gradient U.U x, gradient f x⟫ = -1) ∧
      ∀ x, 0 ≤ f x
  solution T ∧ ∀ f, solution f → ∀ x, T x ≤ f x

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Exponential accuracy of the exact grounded network mean on compacts of the starting
cluster. -/
theorem meanTime_network {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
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
            ∀ x ∈ K, |T ε x / S ε - 1| ≤ C * Real.exp (-c / ε)) := by sorry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The leading Gibbs mass factor at a minimum, with its exponential and ε scale removed. -/
def minimumMassLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The sum of leading factors over precisely the minima of height h in the cluster. -/
def clusterMassLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) {v : Set (EuclideanSpace ℝ (Fin d))} (_hv : IsCluster L v) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v ∧ U.U m.val = h),
    minimumMassLeading A m

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The weight polynomial `w_m = [t^m] exp(-∑_{ℓ=1}^m t^ℓ P_{ℓ+2})`. -/
def weightPoly {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  PowerSeries.coeff m
    (PowerSeries.subst (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2)))
      (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The expectation of a polynomial under the centered Gaussian with positive-definite precision
matrix `S` (covariance `S⁻¹`): `E_{γ_z}` with `S = diag(λ, Q)`, `E_{γ_a}` with `S = H_a`. -/
def gaussMean {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (_hS : S.PosDef)
    (q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ ξ, eval (WithLp.ofLp ξ) q ∂ProbabilityTheory.multivariateGaussian 0 S⁻¹

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The mass coefficient `a_n = E_{γ_a} w_{a,2n}`, with `γ_a` of positive-definite precision
`S = H_a` and `P = P_{a,·}`. -/
def massCoeff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) : ℝ :=
  gaussMean S hS (weightPoly P (2 * n))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The homogeneous Taylor polynomial `P_j(ξ) = D^jU(x)[ξ, …, ξ] / j!` of a smooth `U` at `x`, as
a polynomial in the standard coordinates `ξ₀, …, ξ_{d-1}`. -/
def jet {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ f : Fin j → Fin d,
    C (iteratedFDeriv ℝ j U x (fun k => EuclideanSpace.single (f k) 1) / j.factorial) *
      ∏ k, X (f k)

end EyringKramer
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The coefficient of the cluster mass normalized at the common minimum height h. -/
def clusterMassCoeff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) {v : Set (EuclideanSpace ℝ (Fin d))} (_hv : IsCluster L v)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v ∧ U.U m.val = h),
    minimumMassLeading A m *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The first relative coefficient of a cluster mass, zero for clusters with no leading load. -/
def clusterMassFirst {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) : ℝ :=
  if 0 < clusterMassLeading A h hv then
    clusterMassCoeff A h hv Q 1 / clusterMassLeading A h hv
  else 0

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The leading saddle conductance with its exponential and ε scale removed. -/
def saddleLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * z.lam /
    (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The positivity and normalization facts needed to form the canonical corrector data. -/
structure SaddleFrame {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : Prop where
  lam_pos : 0 < z.lam
  norm_axis : ‖z.axis‖ = 1
  posDef : z.precision.PosDef

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Generic algebraic data for the polynomial corrector calculus: `λ > 0`, a unit vector `e`
(`σ = e · ξ`), a positive-definite precision matrix `S` and polynomials `P_j`. These data need
not come from a potential: no relation between `S`, `e` and `λ` and no homogeneity of `P_j` is
required. The saddle data `saddleCorrectorData V h` are built from the potential, with
`S = D²U(z) + 2λeeᵀ = diag(λ, Q)` and `P_j` the Taylor jets at `z`. -/
structure CorrectorData (d : ℕ) where
  lam : ℝ
  e : EuclideanSpace ℝ (Fin d)
  S : Matrix (Fin d) (Fin d) ℝ
  P : ℕ → MvPolynomial (Fin d) ℝ
  lam_pos : 0 < lam
  norm_e : ‖e‖ = 1
  posDef : S.PosDef

end EyringKramer
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Assemble the canonical saddle data and Taylor jets into the generic corrector carrier,
using the construction of `EyringKramer.saddleCorrectorData`. -/
def SaddleFrame.data {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) : CorrectorData d where
  lam := z.lam
  e := z.axis
  S := z.precision
  P := jet U.U U.smooth z.val
  lam_pos := F.lam_pos
  norm_e := F.norm_axis
  posDef := F.posDef

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The triangular recurrence for the vector of time coefficients. In the main theorems the Green
matrix is that of the leading conductances. -/
def networkTimeCoeff {ι : Type} [Fintype ι] (G : Matrix ι ι ℝ)
    (C : ℕ → Matrix ι ι ℝ) (M : ℕ → ι → ℝ) (n : ℕ) : ι → ℝ :=
  G *ᵥ (M n - ∑ j : Fin n, C (j.val + 1) *ᵥ networkTimeCoeff G C M (n - (j.val + 1)))
termination_by n
decreasing_by exact Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) (Nat.succ_pos _)

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `𝓐 p = λ p - 𝓛 p` with `𝓛 = Δ_ξ - (S ξ) · ∇_ξ`, on polynomials in the standard coordinates.
With `S = diag(λ, Q)` in the saddle coordinates this is
`𝓛 = ∂_σσ - λσ∂_σ + Δ_η - Qη · ∇_η`. -/
def ouOperator {d : ℕ} (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  C lam * p -
    (∑ i, pderiv i (pderiv i p) - ∑ i, ∑ j, C (S i j) * X j * pderiv i p)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The polynomial corrector recursion for data `D`: each `p k` with `k ≥ 1` satisfies an
equation for `ouOperator D.lam D.S`, with forcing determined by derivatives of `D.P (k + 2)` and
by `D.P (j + 2)` and `p (k - j)` for `1 ≤ j < k`. The value `p 0` is not constrained. -/
def IsCorrectorSeq {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ k, 1 ≤ k →
    ouOperator D.lam D.S (p k) =
      -(∑ i, C (D.e i) * pderiv i (D.P (k + 2))) -
        ∑ j ∈ Finset.Ico 1 k,
          (∑ i, pderiv i (D.P (j + 2)) * pderiv i (p (k - j)) -
            C D.lam * (∑ i, C (D.e i) * X i) * (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) *
              p (k - j))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The vector polynomials `r_0 = e` and `r_k = ∇p_k - λ σ p_k e` (`k ≥ 1`), `σ = e · ξ`. -/
def correctorField {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) :
    Fin d → MvPolynomial (Fin d) ℝ :=
  if k = 0 then fun i => C (D.e i)
  else fun i => pderiv i (p k) - C D.lam * (∑ j, C (D.e j) * X j) * p k * C (D.e i)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The capacity coefficient `b_n = E_{γ_z} ∑_{m+k+ℓ=2n, 0 ≤ k,ℓ ≤ n} w_m r_k · r_ℓ`, for the
corrector sequence `p` of the data `D`. -/
def capCoeff {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (_hp : IsCorrectorSeq D p) (n : ℕ) : ℝ :=
  gaussMean D.S D.posDef
    (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      weightPoly D.P (2 * n - k - l) *
        ∑ i, correctorField D p k i * correctorField D p l i)

end EyringKramer
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The all-orders mean time expansion on compacts of the starting cluster, the positive
leading time, and the normalized first correction with both weight sums. -/
theorem networkMeanTime_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let B := absorbingSet P
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    ∃ (hB : IsMinimumBallTarget U B)
        (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : ∀ z : ↥G.E, SaddleFrame z.val)
        (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
        (h₀ : IsUnit (groundedLaplacian G P.D g₀).det)
        (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
      let I := {v : ↥G.V // v.val ∉ P.D}
      let hv (v : I) : IsCluster L v.val.val := G.vertex_cluster v.val.val v.val.property
      let G₀ : Matrix I I ℝ := groundedGreen G P.D g₀ h₀
      let M₀ (v : I) : ℝ := clusterMassLeading A P.h (v := v.val.val) (hv v)
      let M (n : ℕ) (v : I) : ℝ := clusterMassCoeff A P.h (v := v.val.val) (hv v) Q n
      let b (z : ↥G.E) : ℕ → ℝ :=
        @capCoeff d (F z).data (p z)
          (show IsCorrectorSeq (F z).data (p z) from hp z)
      let C (n : ℕ) : Matrix I I ℝ := groundedLaplacian G P.D (fun z => g₀ z * b z n)
      let t : ℕ → I → ℝ := networkTimeCoeff G₀ C M
      let t₀ : I → ℝ := G₀ *ᵥ M₀
      let wM (v : I) : ℝ := M₀ v * G₀ P.u v / t₀ P.u
      let wE (z : ↥G.E) : ℝ := g₀ z * edgeDifference G P.D z (G₀ P.u) *
        edgeDifference G P.D z t₀ / t₀ P.u
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      t 0 = t₀ ∧ 0 < t₀ P.u ∧
      t 1 P.u / t₀ P.u =
        (∑ v, wM v * clusterMassFirst A P.h (v := v.val.val) (hv v) Q) -
          (∑ z, wE z * b z 1) ∧
      (∑ v, wM v) = 1 ∧ (∑ z, wE z) = 1 ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / Real.exp ((L.H - P.h) / ε) -
            ∑ n ∈ Finset.range (N + 1), t n P.u * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1)) := by sorry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The fixed-box local Dirichlet conductance has the saddle jet expansion to every order. -/
theorem saddleConductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∃ (F : SaddleFrame z) (κ : Ioc (0 : ℝ) 1 → ℝ),
      (∀ ε, IsSaddleConductance N ε (κ ε)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p) (K : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |κ ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) -
            saddleLeading z *
              ∑ n ∈ Finset.range (K + 1), capCoeff F.data p hp n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (K + 1) := by sorry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Local minimum mass series and their sum at the common minimum height on each free cluster. -/
theorem clusterMass_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    ∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      (∀ (v : {v : ↥G.V // v.val ∉ P.D}) (m : ↥A.minima), m.val ∈ v.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)) /
              ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) -
            minimumMassLeading A m * ∑ n ∈ Finset.range (N + 1),
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n *
                (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1)) ∧
      ∀ (v : {v : ↥G.V // v.val ∉ P.D}) (N : ℕ),
        let hv := G.vertex_cluster v.val.val v.val.property
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |clusterMass A hv ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) -
            ∑ n ∈ Finset.range (N + 1), clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n| ≤
              C * (ε : ℝ) ^ (N + 1) := by sorry

end EyringKramer.Multiwell
end

end
