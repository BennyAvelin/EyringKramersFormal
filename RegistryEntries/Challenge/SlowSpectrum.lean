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
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A weighted L² function and its weighted L² weak gradient, with zero data on B. -/
def DirichletGradient {d : ℕ} (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε)))) : Prop :=
  IsWeakGradient (fun x => f x) (fun x => g x) ∧
    ∀ᵐ x ∂volume, x ∈ B → f x = 0

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A level whose critical points all have Morse index one. -/
structure CommonHeight {d : ℕ} (U : MorsePotential d) where
  H : ℝ
  index_one : ∀ x, fderiv ℝ U.U x = 0 → U.U x = H →
    ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (fun r => r < 0)).card = 1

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

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The infimum over k-dimensional weighted H¹ subspaces, followed by the Rayleigh supremum. -/
def minmaxValue {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (ε : Ioc (0 : ℝ) 1)
    (k : ℕ+) : ℝ :=
  let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
  let B := ⋃ m : ↥A.minima, ⋃ _ : ∃ v ∈ D, m.val ∈ v,
    Metric.closedBall m.val (A.radius m)
  sInf {r : ℝ | ∃ W : Submodule ℝ (Lp ℝ 2 μ),
    Module.finrank ℝ W = (k : ℕ) ∧
    (∀ f ∈ W, ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
      DirichletGradient U ε B f g) ∧
    r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧
      ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
        DirichletGradient U ε B f g ∧
        q = (ε : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂μ) / (∫ x, (f x) ^ 2 ∂μ)}}

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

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

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
open Classical in
/-- The determinant polynomial `det(C - X diag m)` of the finite pencil. -/
def pencilPolynomial {I : Type*} [Fintype I] (C : Matrix I I ℝ) (m : I → ℝ) :
    Polynomial ℝ :=
  Matrix.det (C.map (Polynomial.C (R := ℝ)) - Polynomial.X (R := ℝ) •
    Matrix.diagonal (fun i => Polynomial.C (m i)))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The roots of the pencil determinant in nondecreasing order, counted with multiplicity. -/
def pencilEigenvalue {I : Type*} [Fintype I] (C : Matrix I I ℝ) (m : I → ℝ)
    (_hC : C.IsSymm) (_hm : ∀ i, 0 < m i)
    (hroots : (pencilPolynomial C m).roots.card = Fintype.card I)
    (k : Fin (Fintype.card I)) : ℝ :=
  let roots := (pencilPolynomial C m).roots
  (roots.sort (· ≤ ·)).get ⟨k.val, by
    simpa only [Multiset.length_sort, roots, hroots] using k.isLt⟩

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
open Classical in
/-- Free clusters containing a minimum at the specified height. -/
def slowVertices {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Finset {v : ↥G.V // v.val ∉ D} :=
  Finset.univ.filter fun v => ∃ m : ↥A.minima, m.val ∈ v.val.val ∧ U.U m.val = h

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Every minimum outside the target has height at least `h`, and every such minimum
of height `h` belongs to a free cluster. -/
def DepthCondition {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Prop :=
  ∀ m : ↥A.minima, (∀ v ∈ D, m.val ∉ v) →
    h ≤ U.U m.val ∧ (U.U m.val = h → ∃ v ∈ G.V, v ∉ D ∧ m.val ∈ v)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The infimum of maximum potential along paths from a minimum to the targets. -/
def targetBarrier {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (_hD : D ⊆ G.V) (_hne : D.Nonempty) (m : ↥A.minima) : ℝ :=
  sInf {r : ℝ | ∃ y ∈
      (⋃ a : ↥A.minima, ⋃ _ : ∃ v ∈ D, a.val ∈ v, Metric.closedBall a.val (A.radius a)),
    ∃ γ : Path m.val y, r = sSup (U.U '' Set.range γ)}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
open Classical in
/-- Local minima outside the target, excluding free height-h minima. -/
def fastMinima {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Finset ↥A.minima :=
  Finset.univ.filter fun m =>
    m.val ∉ (⋃ a : ↥A.minima, ⋃ _ : ∃ v ∈ D, a.val ∈ v, Metric.closedBall a.val (A.radius a)) ∧
    ¬ (U.U m.val = h ∧ ∃ v ∈ G.V, v ∉ D ∧ m.val ∈ v)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- For every fast minimum, the climb to the target is strictly less than `L.H - h`. -/
def PathCondition {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (h : ℝ) : Prop :=
  ∀ m ∈ fastMinima G A D h, targetBarrier G A D hD hne m - U.U m.val < L.H - h

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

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

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Saddle neighborhoods exist. For each family `N` and every `0 < ε ≤ 1`, each edge `e`
has a saddle conductance for its box `N.box e.val`. The cluster masses are positive on
the free vertex set `I`, the grounded Laplacian is symmetric, and the pencil on `I` has
`Fintype.card I` roots counted with multiplicity. For that family, some `c, C > 0` and
`ε₀ ∈ (0, 1]` work for every slow index and every `0 < ε ≤ ε₀`. The relative error
`|λ / ν - 1|` of the continuum min–max value `λ` against its grounded pencil value `ν`
is at most `C * exp (-c / ε)`, and `ν` is bounded below and above by
`C⁻¹ * exp (-(L.H - h) / ε)` and `C * exp (-(L.H - h) / ε)`, respectively. -/
theorem networkComparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  Nonempty (SaddleNeighborhoods A h) ∧ ∀ N : SaddleNeighborhoods A h,
    ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
        (hm : ∀ ε : Ioc (0 : ℝ) 1, ∀ v : I,
          0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
        (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
        (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε))
          (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)).roots.card =
            Fintype.card I),
      (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ k : Fin Vh.card,
          let netValue := pencilEigenvalue (groundedLaplacian G D (κ ε))
            (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
            (hsym ε) (hm ε) (hroots ε) ⟨k.val, lt_of_lt_of_le k.isLt
              (by simpa only [Finset.card_univ] using
                (Finset.card_le_card (Finset.subset_univ Vh)))⟩
          |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ / netValue - 1| ≤
            C * Real.exp (-c / ε) ∧
          C⁻¹ * Real.exp (-(L.H - h) / ε) ≤ netValue ∧
          netValue ≤ C * Real.exp (-(L.H - h) / ε) := by sorry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The larger of the maximal climbs to reference minima within slow clusters and the
maximal climb to the target from fast minima outside those clusters. Each of the two outer
maxima includes zero. -/
def fastBarrier {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hD : D ⊆ G.V) (hne : D.Nonempty) (h : ℝ)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (_href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) : ℝ :=
  max (sSup ({0} ∪ Set.range fun v : ↥(slowVertices G A D h) =>
    sSup (Set.range fun m : {m : ↥A.minima // m.val ∈ v.val.val.val} =>
      sInf ((fun γ : Path m.val.val (ref v.val.val).val.val =>
        sSup (U.U '' Set.range γ)) '' {γ | MapsTo γ univ v.val.val.val}) - U.U m.val.val)))
    (sSup ({0} ∪ {r : ℝ | ∃ m ∈ fastMinima G A D h,
      (∀ v : ↥(slowVertices G A D h), m.val ∉ v.val.val.val) ∧
        r = targetBarrier G A D hD hne m - U.U m.val}))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Let `nh` be the number of slow vertices, `J` the fast barrier, and `λₖ(ε)` the
min–max value at positive index `k`. For every `η > 0` there is a single `C > 0`
such that `C⁻¹ * exp (-(J + η) / ε) ≤ λₙₕ₊₁(ε) ≤ C * exp (-(J - η) / ε)`
for all `0 < ε ≤ 1`. The limit of `ε * log (λₙₕ₊₁(ε))` as `ε → 0⁺` is `-J`.
For each `0 < δ < L.H - h - J` there is an `ε₀ ∈ (0, 1]` such that for every
`0 < ε ≤ ε₀`, all values with `1 ≤ k ≤ nh` are at most `exp (-(L.H - h - δ) / ε)`
and the value at `nh + 1` is strictly above it. -/
theorem countAndGap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) :
  let nh := (slowVertices G A D h).card
  let J := fastBarrier G A D hD hne h ref href
  (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
    C⁻¹ * Real.exp (-(J + η) / ε) ≤ minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ∧
    minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ≤ C * Real.exp (-(J - η) / ε)) ∧
  Tendsto (fun ε : Ioc (0 : ℝ) 1 =>
    (ε : ℝ) * Real.log (minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩))
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-J)) ∧
  (∀ δ ∈ Ioo (0 : ℝ) (L.H - h - J), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∀ k : ℕ+, (k : ℕ) ≤ nh → minmaxValue A D ε k ≤
        Real.exp (-(L.H - h - δ) / ε)) ∧
      Real.exp (-(L.H - h - δ) / ε) <
        minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩) := by sorry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
open Classical in
/-- The remaining free clusters, including the empty relay set. -/
def relayVertices {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Finset {v : ↥G.V // v.val ∉ D} :=
  Finset.univ \ slowVertices G A D h

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Schur complement on the slow vertices for a matrix with an invertible relay block. -/
def kronReduction {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ)
    (X : Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ)
    (_hR : IsUnit (X.submatrix
      (fun v : ↥(relayVertices G A D h) => v.val)
      (fun v : ↥(relayVertices G A D h) => v.val)).det) :
    Matrix ↥(slowVertices G A D h) ↥(slowVertices G A D h) ℝ :=
  let hh := X.submatrix
    (fun v : ↥(slowVertices G A D h) => v.val)
    (fun v : ↥(slowVertices G A D h) => v.val)
  let hr := X.submatrix
    (fun v : ↥(slowVertices G A D h) => v.val)
    (fun v : ↥(relayVertices G A D h) => v.val)
  let rh := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(slowVertices G A D h) => v.val)
  let rr := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(relayVertices G A D h) => v.val)
  hh - hr * rr⁻¹ * rh

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
open Classical in
/-- Extend a slow vector `φ` to the free vertices using `-Xᵣᵣ⁻¹ Xᵣₕ φ` on the relay
vertices, where `Xᵣᵣ` is the invertible relay block and `Xᵣₕ` is the block with relay
rows and slow columns. -/
def kronExtension {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ)
    (X : Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ)
    (_hR : IsUnit (X.submatrix
      (fun v : ↥(relayVertices G A D h) => v.val)
      (fun v : ↥(relayVertices G A D h) => v.val)).det)
    (φ : ↥(slowVertices G A D h) → ℝ) : {v : ↥G.V // v.val ∉ D} → ℝ :=
  let rr := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(relayVertices G A D h) => v.val)
  let rh := X.submatrix
    (fun v : ↥(relayVertices G A D h) => v.val)
    (fun v : ↥(slowVertices G A D h) => v.val)
  fun v => if hv : v ∈ slowVertices G A D h then φ ⟨v, hv⟩
    else -(rr⁻¹ *ᵥ (rh *ᵥ φ)) ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The leading saddle conductance with its exponential and ε scale removed. -/
def saddleLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * z.lam /
    (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The share of leading energy carried by an edge. -/
def energyShare {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (ν : {r : ℝ // 0 < r})
    (ψ : {v : ↥G.V // v.val ∉ D} → ℝ) (e : ↥G.E) : ℝ :=
  saddleLeading e.val * edgeDifference G D e ψ ^ 2 / ν.val

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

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
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The share of normalized leading mass carried by a slow vertex. -/
def massShare {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (φ : ↥(slowVertices G A D h) → ℝ)
    (v : ↥(slowVertices G A D h)) : ℝ :=
  clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) * φ v ^ 2

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The coefficient recursion for a generalized eigenpair, with prescribed zeroth
coefficients and higher vector coefficients orthogonal to `ψ₀` under `M 0`. -/
def EigenvalueRecursion {I : Type*} [Fintype I]
    (C M : ℕ → Matrix I I ℝ) (ν₀ : ℝ) (ψ₀ : I → ℝ)
    (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ) : Prop :=
  ν 0 = ν₀ ∧ ψ 0 = ψ₀ ∧ ∀ n : ℕ, 0 < n →
    ν n = (∑ j ∈ Finset.Icc 1 n, ∑ v, ψ₀ v * (C j *ᵥ ψ (n - j)) v) -
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
          ν i * ∑ v, ψ₀ v * (M j *ᵥ ψ l) v ∧
    (C 0 - ν₀ • M 0) *ᵥ ψ n =
      -(∑ j ∈ Finset.Icc 1 n, C j *ᵥ ψ (n - j)) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
            ν i • (M j *ᵥ ψ l) ∧
    (∑ v, ψ₀ v * (M 0 *ᵥ ψ n) v) = 0

end EyringKramer.Multiwell.Spectral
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
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- There are leading reduced pencil certificates, positive definite minimum Hessians,
and saddle frames with corrector sequences defining the coefficient matrices. Dividing
each slow continuum min–max value by `exp (-(L.H - h) / ε)` brings it within `O(ε)` of
the corresponding leading reduced pencil eigenvalue, with a constant and small-noise
window for each index. At a simple leading pencil eigenvalue, there is a mass-normalized
leading eigenvector whose Kron extension fixes the initial vector of the recursion.
For that eigenvalue and initial vector, the scalar and vector coefficient sequences are
unique. The scalar coefficients give the expansion of the scaled continuum value, with
an `O(ε ^ (N + 1))` remainder on a small-noise window for each truncation order `N`.
The simple leading value is positive, and the relative first correction is an
energy-weighted edge sum minus a mass-weighted vertex sum. Both families of weights are
nonnegative and each sums to one. -/
theorem spectralExpansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  let Vr := relayVertices G A D h
  let g₀ := fun e : ↥G.E => saddleLeading e.val
  let C₀ := groundedLaplacian G D g₀
  let M₀ := fun v : I =>
    clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
  ∃ (hR : IsUnit (C₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det)
      (hM : ∀ v : ↥Vh, 0 < M₀ v.val)
      (hsym : (kronReduction G A D h C₀ hR).IsSymm)
      (hroots : (pencilPolynomial (kronReduction G A D h C₀ hR)
        (fun v : ↥Vh => M₀ v.val)).roots.card = Fintype.card ↥Vh)
      (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
      (F : ∀ e : ↥G.E, SaddleFrame e.val)
      (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
      (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)),
    let S₀ := kronReduction G A D h C₀ hR
    let ν₀ := fun k : Fin Vh.card =>
      pencilEigenvalue S₀ (fun v => M₀ v.val) hsym hM hroots
      ⟨k.val, by simpa only [Fintype.card_coe] using k.isLt⟩
    let b := fun (e : ↥G.E) (n : ℕ) => capCoeff (F e).data (p e) (hp e) n
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * b e n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    (∀ k : Fin Vh.card, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
          Real.exp (-(L.H - h) / ε) - ν₀ k| ≤ R * (ε : ℝ)) ∧
    ∀ k : Fin Vh.card,
      (∀ j : Fin Vh.card, ν₀ j = ν₀ k → j = k) →
      ∃ (φ : ↥Vh → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ),
        (∑ v : ↥Vh, M₀ v.val * φ v ^ 2) = 1 ∧
        S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => M₀ v.val * φ v) ∧
        EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h C₀ hR φ) ν ψ ∧
        (∀ ν' ψ', EigenvalueRecursion C M (ν₀ k)
          (kronExtension G A D h C₀ hR φ) ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
        (∀ N : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
              Real.exp (-(L.H - h) / ε) -
                ∑ n ∈ Finset.range (N + 1), ν n * (ε : ℝ) ^ n| ≤
                  R * (ε : ℝ) ^ (N + 1)) ∧
        ∃ hν : 0 < ν₀ k,
          let ω := energyShare G D ⟨ν₀ k, hν⟩ (ψ 0)
          let π := massShare G A D h φ
          ν 1 / ν₀ k = (∑ e, ω e * b e 1) -
            ∑ v : ↥Vh, π v *
              clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q ∧
          (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧
          (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1 := by sorry

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer.Multiwell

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

end EyringKramer.Multiwell
end

section
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The absorbing set is a minimum-ball target, and there is a family `T` giving, for
every `0 < ε ≤ 1`, the least nonnegative classical solution of the exterior Poisson
problem with zero data on that target. For each compact subset `K` of the unique slow
cluster, there are `C, c > 0` and `ε₀ ∈ (0, 1]` such that
`|λ₁(ε) * T ε x - 1| ≤ C * exp (-c / ε)` for every `x ∈ K` and `0 < ε ≤ ε₀`. -/
theorem oneSlowWell {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) :
  let B := absorbingSet P
  ∃ (hB : IsMinimumBallTarget U B)
      (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
          |minmaxValue A P.D ε 1 * T ε x - 1| ≤ C * Real.exp (-c / ε) := by sorry

end EyringKramer.Multiwell.Spectral
end

end
