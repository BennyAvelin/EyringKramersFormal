/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Lean
import all Lean.Meta.Match.Match
public import Mathlib
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Topology.ConnectedComponents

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
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- An original-potential critical point with one negative Hessian eigenvalue. -/
def IndexOnePoint {d : ℕ} (U : MorsePotential d) :=
  {z : EuclideanSpace ℝ (Fin d) // fderiv ℝ U.U z = 0 ∧
    ((hessianMatrix U.U U.smooth z).charpoly.roots.filter (fun r => r < 0)).card = 1}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The canonical unstable unit axis, negative eigenvalue magnitude, and reflected Hessian. -/
def saddleGeometry {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) :
    EuclideanSpace ℝ (Fin d) × ℝ × Matrix (Fin d) (Fin d) ℝ :=
  let H := hessianMatrix U.U U.smooth z.val
  let proj := cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) H
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let k := (Finset.univ.filter fun i => proj i i =
      Finset.univ.sup' hd fun j => proj j j).min' (by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => proj j j
    exact ⟨j, by simp [hjeq]⟩)
  let e : EuclideanSpace ℝ (Fin d) :=
    (Real.sqrt (proj k k))⁻¹ • WithLp.toLp 2 (proj *ᵥ Pi.single k 1)
  let lam := -(WithLp.ofLp e ⬝ᵥ H *ᵥ WithLp.ofLp e)
  (e, lam, H + (2 * lam) • Matrix.vecMulVec (WithLp.ofLp e) (WithLp.ofLp e))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The original unstable and transverse quadratics on physical coordinates at the saddle. -/
def localSaddleQuadratics {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ × ℝ :=
  let (e, lam, B) := saddleGeometry z
  let u : ℝ := ⟪x - z.val, e⟫
  let y := WithLp.ofLp (x - z.val - u • e)
  (lam * u ^ 2 / 2, dotProduct y (B *ᵥ y) / 2)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The radius and profile of the physical box, with the original-potential bounds. -/
structure LocalSaddleBox {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) where
  r : ℝ
  radius_pos : 0 < r
  p : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) p
  monotone : Monotone p
  bounds : ∀ s, p s ∈ Icc (0 : ℝ) 1
  step : ∀ s, r / 256 ≤ (saddleGeometry z).2.1 * s ^ 2 / 2 → p s = if 0 < s then 1 else 0
  taylor : ∀ x, (localSaddleQuadratics z x).1 ≤ 4 * r → (localSaddleQuadratics z x).2 ≤ r →
    |U.U x - (U.U z.val - (localSaddleQuadratics z x).1 +
      (localSaddleQuadratics z x).2)| ≤
        ((localSaddleQuadratics z x).1 + (localSaddleQuadratics z x).2) / 8
  derivative : ∀ x, r / 256 ≤ (localSaddleQuadratics z x).1 →
    (localSaddleQuadratics z x).1 ≤ 4 * r → (localSaddleQuadratics z x).2 ≤ r →
    let (e, lam, _) := saddleGeometry z
    let u : ℝ := ⟪x - z.val, e⟫
    SignType.sign u * fderiv ℝ U.U x e ≤ -(7 / 8) * lam * |u|

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The open physical product box N_z of the original potential. -/
def LocalSaddleBox.domain {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (localSaddleQuadratics z x).1 < 4 * N.r ∧ (localSaddleQuadratics z x).2 < N.r}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The negative and positive local descending components lie in distinct clusters. -/
def SeparatingEdge {d : ℕ} (U : MorsePotential d) (z : EuclideanSpace ℝ (Fin d))
    (tail head : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ a : IndexOnePoint U, a.val = z ∧
    let V := {x | U.U x < U.U z}
    let e := (saddleGeometry a).1
    tail ≠ head ∧
    (∃ x ∈ V, tail = connectedComponentIn V x) ∧
    (∃ x ∈ V, head = connectedComponentIn V x) ∧
    ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
      let W := Metric.ball z r ∩ V
      ∃ Lneg Lpos : Set (EuclideanSpace ℝ (Fin d)),
        Lneg ≠ Lpos ∧ (∃ x ∈ W, Lneg = connectedComponentIn W x) ∧
        (∃ x ∈ W, Lpos = connectedComponentIn W x) ∧ W = Lneg ∪ Lpos ∧
        z ∈ closure Lneg ∧ z ∈ closure Lpos ∧ Lneg ⊆ tail ∧ Lpos ⊆ head ∧
        ∃ ρ > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) ρ, z - t • e ∈ Lneg ∧ z + t • e ∈ Lpos

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The local descending sides at the saddle lie in different original sublevel clusters. -/
def IsSeparatingSaddle {d : ℕ} (U : MorsePotential d)
    (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ tail head, SeparatingEdge U z tail head

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The index-one point underlying an original separating saddle. -/
def separatingSaddlePoint {d : ℕ} {U : MorsePotential d}
    (z : {x : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U x}) : IndexOnePoint U :=
  ⟨z.val, by
    obtain ⟨_, _, a, ha, _⟩ := z.property
    exact ha ▸ a.property⟩

end EyringKramer.Multiwell.Hierarchy
end

section
open scoped Laplacian
open Set Filter
namespace EyringKramer.Multiwell.Spectral.Interfaces

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A Morse potential with exterior confinement has only finitely many local minima. -/
theorem finite_local_minima {d : ℕ} (U : MorsePotential d) : Set.Finite {x | IsLocalMin U.U x} := by
  sorry

end EyringKramer.Multiwell.Spectral.Interfaces
end

section
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The full finite set of local minima of the original potential. -/
def minima {d : ℕ} (U : MorsePotential d) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Set.Finite.toFinset (s := {x | IsLocalMin U.U x}) (by
    exact Spectral.Interfaces.finite_local_minima U)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Positive-radius, pairwise disjoint closed balls with a uniformly positive Hessian on each.
At each separating saddle height, balls centered strictly below or above lie on that
same strict side. A ball centered at the height meets the closed sublevel only at its center. -/
structure MinimumBallFamily {d : ℕ} (U : MorsePotential d) where
  radius : ↥(minima U) → ℝ
  radius_pos : ∀ m, 0 < radius m
  disjoint : Pairwise fun m n : ↥(minima U) =>
    Disjoint (Metric.closedBall m.val (radius m)) (Metric.closedBall n.val (radius n))
  convex : ∀ m : ↥(minima U), ∃ c > (0 : ℝ),
    ∀ x ∈ Metric.closedBall m.val (radius m), ∀ v : Fin d → ℝ,
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix U.U U.smooth x *ᵥ v)
  below : ∀ z, IsSeparatingSaddle U z → ∀ m : ↥(minima U), U.U m.val < U.U z →
    Metric.closedBall m.val (radius m) ⊆ {x | U.U x < U.U z}
  above : ∀ z, IsSeparatingSaddle U z → ∀ m : ↥(minima U), U.U z < U.U m.val →
    Metric.closedBall m.val (radius m) ⊆ {x | U.U z < U.U x}
  at_height : ∀ z, IsSeparatingSaddle U z → ∀ m : ↥(minima U), U.U m.val = U.U z →
    Metric.closedBall m.val (radius m) ∩ {x | U.U x ≤ U.U z} = {m.val}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Simultaneous fixed boxes and internal sublevels at the original separating heights. -/
structure SaddleBoxFamily {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) where
  boxes : ∀ z : {x : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U x},
    LocalSaddleBox (separatingSaddlePoint z)
  t : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H} → ℝ
  below_height : ∀ H, t H < H.val
  above_critical : ∀ H x, fderiv ℝ U.U x = 0 → U.U x < H.val → U.U x < t H
  above_balls : ∀ H, ∀ m : ↥(minima U), U.U m.val < H.val →
    Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < t H}
  above_level : ∀ H z, U.U z.val = H.val →
    closure (boxes z).domain ⊆ {x | t H < U.U x}
  disjoint : Pairwise fun z w => Disjoint (closure (boxes z).domain)
    (closure (boxes w).domain)
  avoids_balls : ∀ z, ∀ m : ↥(minima U),
    Disjoint (closure (boxes z).domain) (Metric.closedBall m.val (A.radius m))
  avoids_critical : ∀ z x, x ∈ closure (boxes z).domain →
    fderiv ℝ U.U x = 0 → x = z.val
  outward : ∀ z x, x ∈ closure (boxes z).domain →
    let a := separatingSaddlePoint z
    let (e, lam, _) := saddleGeometry a
    let u : ℝ := ⟪x - z.val, e⟫
    let gj := localSaddleQuadratics a x
    gj.2 ≤ 9 * gj.1 / 7 → u ≠ 0 →
    SignType.sign u * fderiv ℝ U.U x e ≤ -(7 / 8) * lam * |u|

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The minimizing function in the affine zero-trace space and its energy. -/
def IsLocalSaddleConductance {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ) : Prop :=
  ∃ hN : IsOpen N.domain,
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    let energy := fun (v : TauCeti.W1p0 volume Ω 2) =>
      (ε : ℝ) * ∫ x in N.domain,
        ‖gradient lifting x + TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          Real.exp (-U.U x / ε)
    ∃ v : TauCeti.W1p0 volume Ω 2,
      (∀ᵐ x ∂(volume.restrict N.domain),
        q x = lifting x + TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) ∧
      κ = energy v ∧ ∀ w : TauCeti.W1p0 volume Ω 2, κ ≤ energy w

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A height and a connected component of its separating-saddle multigraph with an edge. -/
def Merger {d : ℕ} (U : MorsePotential d) :=
  {p : ℝ × Set (Set (EuclideanSpace ℝ (Fin d))) //
    let adjacent := fun v w => ∃ z, U.U z = p.1 ∧
      (SeparatingEdge U z v w ∨ SeparatingEdge U z w v)
    ∃ v, (∃ w, adjacent v w) ∧ p.2 = {w | Relation.ReflTransGen adjacent v w}}

end EyringKramer.Multiwell.Hierarchy
end

section
open MeasureTheory Set
namespace EyringKramer.Multiwell.Spectral

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The ambient Euclidean space, with its L² norm. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

end EyringKramer.Multiwell.Spectral
end

section
open scoped Laplacian
open Set Filter
namespace EyringKramer.Multiwell.Spectral.Interfaces

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Every nonempty strict sublevel component contains a local minimum minimizing the component. -/
theorem sublevel_component_minimum {d : ℕ} (U : MorsePotential d) (t : ℝ) (x : Point d)
    (hx : U.U x < t) :
    ∃ m ∈ connectedComponentIn (Set.ofPred (fun y : Point d => U.U y < t)) x,
      IsLocalMin U.U m ∧
        ∀ y ∈ connectedComponentIn (Set.ofPred (fun z : Point d => U.U z < t)) x,
          U.U m ≤ U.U y := by sorry

end EyringKramer.Multiwell.Spectral.Interfaces
end

section
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The vertices of the merger component, enumerated as a finite set. -/
def Merger.children {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    Finset (Set (EuclideanSpace ℝ (Fin d))) :=
  let V := {x | U.U x < P.val.1}
  Set.Finite.toFinset (s := P.val.2) (by
    let cluster := fun v => ∃ x ∈ V, v = connectedComponentIn V x
    have adjacent_clusters {v w : Set (EuclideanSpace ℝ (Fin d))}
        (h : ∃ z, U.U z = P.val.1 ∧ (SeparatingEdge U z v w ∨ SeparatingEdge U z w v)) :
        cluster v ∧ cluster w := by
      obtain ⟨z, hz, h | h⟩ := h
      · obtain ⟨_, _, _, hv, hw, _⟩ := h
        simpa only [cluster, V, hz] using And.intro hv hw
      · obtain ⟨_, _, _, hw, hv, _⟩ := h
        simpa only [cluster, V, hz] using And.intro hv hw
    refine ((Spectral.Interfaces.finite_local_minima U).image (connectedComponentIn V)).subset ?_
    intro w hw
    obtain ⟨v, ⟨a, hva⟩, hcomponent⟩ := P.property
    have hpath := hcomponent ▸ hw
    have hwCluster : cluster w := by
      cases hpath with
      | refl => exact (adjacent_clusters hva).1
      | tail _ h => exact (adjacent_clusters h).2
    obtain ⟨x, hx, rfl⟩ := hwCluster
    obtain ⟨m, hm, hmin, _⟩ := Spectral.Interfaces.sublevel_component_minimum U P.val.1 x hx
    exact ⟨m, hmin, (connectedComponentIn_eq hm).symm⟩)

end EyringKramer.Multiwell.Hierarchy
end

section
open Set
namespace EyringKramer.Multiwell.Geometry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A closed sublevel of a smooth Morse potential contains only finitely many critical points. -/
theorem finite_critical_sublevel {d : ℕ} (U : MorsePotential d) (t : ℝ) :
    Set.Finite {x | fderiv ℝ U.U x = 0 ∧ U.U x ≤ t} := by sorry

end EyringKramer.Multiwell.Geometry
end

section
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The separating saddles incident to the component, one edge per critical point. -/
def Merger.edges {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    Finset {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z} :=
  let edges := {z : {x : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U x} |
    U.U z.val = P.val.1 ∧ ∃ v w, SeparatingEdge U z.val v w ∧ (v ∈ P.val.2 ∨ w ∈ P.val.2)}
  Set.Finite.toFinset (s := edges) (by
    refine ((Geometry.finite_critical_sublevel U P.val.1).preimage
      Subtype.val_injective.injOn).subset ?_
    intro z hz
    exact ⟨(separatingSaddlePoint z).property.1, hz.1.le⟩)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Laplacian on all children. Each edge contributes +1 on its endpoint diagonals
and −1 between its two endpoints, times its weight. -/
def mergerLaplacian {d : ℕ} {U : MorsePotential d} (P : Merger U)
    (g : ↥P.edges → ℝ) : Matrix ↥P.children ↥P.children ℝ :=
  Matrix.of fun v w => ∑ z : ↥P.edges,
    let endpoint := fun a => ∃ b,
      SeparatingEdge U z.val.val a b ∨ SeparatingEdge U z.val.val b a
    g z * (if endpoint v.val ∧ endpoint w.val then
      if v = w then 1 else -1 else 0)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The least potential among the local minima of this child. -/
def childBottom {d : ℕ} {U : MorsePotential d} (P : Merger U) (v : ↥P.children) : ℝ :=
  sInf (U.U '' (v.val ∩ {m | IsLocalMin U.U m}))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The distinct bottoms among children containing no pinned minimum. -/
def availableBottoms {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) : Finset ℝ :=
  ((Finset.univ : Finset ↥P.children).filter fun v => ∀ m ∈ D, m.val ∉ v.val).image
    (childBottom P)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The unpinned children with bottom b. -/
def activeChildren {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P)) :
    Finset ↥P.children :=
  Finset.univ.filter fun v => childBottom P v = b.val ∧ ∀ m ∈ D, m.val ∉ v.val

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The unpinned children of bottom strictly higher than b. -/
def relayChildren {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P)) :
    Finset ↥P.children :=
  Finset.univ.filter fun v => b.val < childBottom P v ∧ ∀ m ∈ D, m.val ∉ v.val

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Schur complement on the active children after deleting the ground rows and columns. -/
def reducedStiffness {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P))
    (C : Matrix ↥P.children ↥P.children ℝ)
    (_hR : IsUnit (C.submatrix (Subtype.val : ↥(relayChildren D P b) → ↥P.children)
      Subtype.val).det) : Matrix ↥(activeChildren D P b) ↥(activeChildren D P b) ℝ :=
  let a : ↥(activeChildren D P b) → ↥P.children := Subtype.val
  let r : ↥(relayChildren D P b) → ↥P.children := Subtype.val
  C.submatrix a a - C.submatrix a r * (C.submatrix r r)⁻¹ * C.submatrix r a

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The sum of the unnormalised Gibbs masses of the child's minimum balls. -/
def childMass {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (P : Merger U) (v : ↥P.children) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∑ m : ↥(minima U), if m.val ∈ v.val then
    ∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)
  else 0

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The normalization K_t at potential level t. -/
def thermalScale (d : ℕ) (t : ℝ) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-t / ε)

end EyringKramer.Multiwell.Hierarchy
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
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Infimum over admissible subspaces of dimension `k` of the supremum of the Gibbs-weighted
Rayleigh quotient on their nonzero vectors. The Dirichlet condition is imposed on the union
of the closed minimum balls indexed by `D`. -/
def minmaxValue {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (D : Finset ↥(minima U)) (ε : Ioc (0 : ℝ) 1) (k : ℕ+) : ℝ :=
  let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
  let B := ⋃ m ∈ D, Metric.closedBall m.val (A.radius m)
  sInf {r : ℝ | ∃ W : Submodule ℝ (Lp ℝ 2 μ),
    Module.finrank ℝ W = (k : ℕ) ∧
    (∀ f ∈ W, ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
      Spectral.DirichletGradient U ε B f g) ∧
    r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧
      ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
        Spectral.DirichletGradient U ε B f g ∧
        q = (ε : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂μ) / (∫ x, (f x) ^ 2 ∂μ)}}

end EyringKramer.Multiwell.Hierarchy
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

end EyringKramer.Multiwell.Spectral
end

section
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Data selected by the descent: the initial minimum, representatives and assigned heights. -/
structure LabellingChoices {d : ℕ} (U : MorsePotential d) where
  initial : ↥(minima U)
  inherited : Merger U → ↥(minima U)
  representative : (P : Merger U) → ↥P.children → ↥(minima U)
  label : ↥(minima U) → WithTop ℝ

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- All choices obtained by processing the mergers in descending order of height. -/
def MergerLabelling {d : ℕ} (U : MorsePotential d) :=
  {M : LabellingChoices U //
    let Min := ↥(minima U)
    let assigned := fun (ps : List (Merger U)) =>
      ps.foldl (fun (old : Finset (Min × WithTop ℝ)) P => old ∪
        ((P.children.attach.filter fun v => (M.inherited P).val ∉ v.val).image
          fun v => (M.representative P v, (P.val.1 : WithTop ℝ))))
        {(M.initial, ⊤)}
    (∀ m : Min, U.U M.initial.val ≤ U.U m.val) ∧
    ∃ ps : List (Merger U),
      ps.Nodup ∧ ps.Pairwise (fun P Q => Q.val.1 ≤ P.val.1) ∧ (∀ P, P ∈ ps) ∧
      (∀ i : Fin ps.length,
        let P := ps.get i
        (∃ v ∈ P.children, (M.inherited P).val ∈ v) ∧
        (∃ h, (M.inherited P, h) ∈ assigned (ps.take i.val)) ∧
        ∀ v : ↥P.children,
          if (M.inherited P).val ∈ v.val then M.representative P v = M.inherited P else
            (M.representative P v).val ∈ v.val ∧
            ∀ m : Min, m.val ∈ v.val → U.U (M.representative P v).val ≤ U.U m.val) ∧
      ∀ m h, (m, h) ∈ assigned ps ↔ M.label m = h}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The label height minus the potential at the labelled minimum. -/
def depth {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (m : ↥(minima U)) : WithTop ℝ :=
  M.val.label m + (↑(-U.U m.val) : WithTop ℝ)

end EyringKramer.Multiwell.Hierarchy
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
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The coefficient of the mass of a child normalized at its own bottom. -/
def childMassCoeff {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (v : ↥P.children)
    (Q : ∀ m : ↥(minima U), (hessianMatrix U.U U.smooth m.val).PosDef) (n : ℕ) : ℝ :=
  let b := childBottom P v
  ∑ m ∈ Finset.univ.filter (fun m : ↥(minima U) => m.val ∈ v.val ∧ U.U m.val = b),
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The active identity, harmonic relay values, and zero on the ground, as a matrix. -/
def harmonicExtension {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P))
    (C : Matrix ↥P.children ↥P.children ℝ)
    (_hR : IsUnit (C.submatrix (Subtype.val : ↥(relayChildren D P b) → ↥P.children)
      Subtype.val).det) : Matrix ↥P.children ↥(activeChildren D P b) ℝ :=
  let a : ↥(activeChildren D P b) → ↥P.children := Subtype.val
  let r : ↥(relayChildren D P b) → ↥P.children := Subtype.val
  let ext := -((C.submatrix r r)⁻¹ * C.submatrix r a)
  Matrix.of fun v w =>
    if v = w.val then 1
    else if hv : v ∈ relayChildren D P b then ext ⟨v, hv⟩ w else 0

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The splitting matrix on columns of an M₀-orthonormal leading eigenspace basis. -/
def firstSplitting {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (T : Matrix I J ℝ) (C₁ : Matrix I I ℝ) (M₁ : J → ℝ) (μ : ℝ)
    (V : Matrix J K ℝ) : Matrix K K ℝ :=
  (T * V)ᵀ * C₁ * (T * V) - μ • (Vᵀ * Matrix.diagonal M₁ * V)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The sorted physical Dirichlet pencil list Λ^D, with the single unabsorbed zero. -/
def pooledSpectrum {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (D : Finset ↥(minima U)) (ε : Ioc (0 : ℝ) 1)
    (Pset : Finset (Merger U)) (_complete : ∀ P, P ∈ Pset)
    (κ : {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z} → ℝ)
    (_conductance : ∀ z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ z)) ∧ 0 < κ z)
    (hR : ∀ (P : Merger U) (b : ↥(availableBottoms D P)),
      IsUnit ((mergerLaplacian P (fun z => κ z.val / thermalScale d P.val.1 ε)).submatrix
        (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det) : List ℝ :=
  let scaled := Pset.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
    let C := mergerLaplacian P (fun z => κ z.val / thermalScale d P.val.1 ε)
    let S := reducedStiffness D P b C (hR P b)
    let roots := (Spectral.pencilPolynomial S
      (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots
    (roots.filter (0 < ·)).map fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν
  (if D = ∅ then [0] else []) ++ scaled.sort

end EyringKramer.Multiwell.Hierarchy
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

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The `n`-th derivative tensor of `U` at `x` in the standard basis:
`derivTensor U hU x n i = D^nU(x)[e_{i 0}, …, e_{i (n-1)}]`. -/
noncomputable def derivTensor {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (_hU : ContDiff ℝ (⊤ : ℕ∞) U) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n → Fin d) : ℝ :=
  iteratedFDeriv ℝ n U x (fun k => EuclideanSpace.single (i k) 1)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Laplace correction `G(x; C)` of a smooth `U` at `x` for a covariance matrix `C`, a
contraction of `T = D³U(x)` and `F = D⁴U(x)`: with `t_k = ∑_{ij} T_{ijk} C_{ij}`,
`G = (1/8) tᵀ C t + (1/12) ∑ T_{ijk} T_{lmn} C_{il} C_{jm} C_{kn}
  - (1/8) ∑ F_{ijkl} C_{ij} C_{kl}`.
For positive definite `C` it is the Gaussian mean `E[P₃²/2 - P₄]` under `N(0, C)`. -/
noncomputable def laplaceTerm {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let T : Fin d → Fin d → Fin d → ℝ := fun i j k => derivTensor U hU x 3 ![i, j, k]
  let F : Fin d → Fin d → Fin d → Fin d → ℝ := fun i j k l =>
    derivTensor U hU x 4 ![i, j, k, l]
  let t : Fin d → ℝ := fun k => ∑ i, ∑ j, T i j k * C i j
  (1 / 8) * ∑ k, ∑ l, t k * C k l * t l +
    (1 / 12) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
      T i j k * T l m n * C i l * C j m * C k n -
    (1 / 8) * ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * C i j * C k l

end EyringKramer
end

section
open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace
namespace EyringKramer.Multiwell.Hierarchy

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The uniform count and pooled-pencil comparison, the unabsorbed zero and top merger,
and the all-order expansions with the leading coefficients and first splitting. -/
theorem globalComparison {d : ℕ} (U : MorsePotential d) :
  Nonempty (MinimumBallFamily U) ∧ ∀ A : MinimumBallFamily U,
  let Noise := Ioc (0 : ℝ) 1
  let Pins := Finset ↥(minima U)
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  let n := (minima U).card
  let value := fun (D : Pins) (ε : Noise) (k : ℕ+) =>
    minmaxValue A D ε k
  let zeroSlot := fun (D : Pins) => if D = ∅ then 1 else 0
  ∃ (Pset : Finset (Merger U)) (complete : ∀ P, P ∈ Pset),
    Nonempty (MergerLabelling U) ∧ Nonempty (SaddleBoxFamily A) ∧
    ∀ B : SaddleBoxFamily A,

    ∃ (κ : Noise → Saddle → ℝ),
      ∃ (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z),
      let C := fun (ε : Noise) (P : Merger U) =>
        mergerLaplacian P (fun z => κ ε z.val / thermalScale d P.val.1 ε)
      ∃ (hR : ∀ (ε : Noise) (D : Pins) (P : Merger U)
          (b : ↥(availableBottoms D P)),
          IsUnit ((C ε P).submatrix
            (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
        let roots := fun (ε : Noise) (D : Pins) (P : Merger U)
            (b : ↥(availableBottoms D P)) =>
          (Spectral.pencilPolynomial (reducedStiffness D P b (C ε P) (hR ε D P b))
            (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots

        let pool := fun (ps : Finset (Merger U)) (ε : Noise) (D : Pins) =>
          ps.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
            ((roots ε D P b).filter (0 < ·)).map fun ν => (P.val.1 - b.val, ν)
        let Λ := fun (ε : Noise) (D : Pins) =>
          pooledSpectrum B D ε Pset complete (κ ε) (hκ ε) (hR ε D)
        ∃ δ ε₀ Ccmp c : ℝ, 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
          (∀ D : Pins, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            (∀ k : ℕ+, value D ε k < δ ↔ (k : ℕ) ≤ n - D.card) ∧
            (Λ ε D).length = n - D.card ∧
            (∀ k : Fin (Λ ε D).length,
              let L := (Λ ε D).get k
              |value D ε ⟨k.val + 1, Nat.succ_pos _⟩ - L| ≤ Ccmp * Real.exp (-c / ε) * L ∧
              (0 < L → 0 < value D ε ⟨k.val + 1, Nat.succ_pos _⟩)) ∧
            (∀ x ∈ pool Pset ε D, ∀ y ∈ pool Pset ε D, y.1 < x.1 →
              Real.exp (-x.1 / ε) * x.2 < Real.exp (-y.1 / ε) * y.2)) ∧
          (2 ≤ n →
            ∃ P : Merger U, ∀ m : ↥(minima U), ∃ v ∈ P.children, m.val ∈ v) ∧
          (∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
            value ∅ ε 1 = 0 ∧ (∀ k : ℕ+, 1 < k → 0 < value ∅ ε k) ∧
            (∃ f : Lp ℝ 2 μ,
              Spectral.DirichletGradient U ε ∅ f 0 ∧ ∀ᵐ x ∂μ, f x = 1) ∧
            (∀ (f : Lp ℝ 2 μ) (g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ),
              Spectral.DirichletGradient U ε ∅ f g →
                (g = 0 ↔ ∃ a : ℝ, ∀ᵐ x ∂μ, f x = a)) ∧
            (n = 1 → Pset = ∅ ∧ Λ ε ∅ = [0]) ∧
            (∀ P : Merger U, 2 ≤ n →
              (∀ m : ↥(minima U), ∃ v ∈ P.children, m.val ∈ v) →
                let full := (Spectral.pencilPolynomial
                  (mergerLaplacian P (fun z => κ ε z.val)) (fun v => childMass A P v ε)).roots
                let fullList := full.sort
                let grouped := 0 :: ((pool {P} ε ∅).map
                  fun (s, ν) => Real.exp (-s / ε) * ν).sort
                (∃ h : grouped.length = fullList.length, ∀ k : Fin grouped.length,
                  |fullList.get ⟨k.val, h ▸ k.isLt⟩ - grouped.get k| ≤
                    Ccmp * Real.exp (-c / ε) * grouped.get k) ∧
                let other := (pool (Pset.erase P) ε ∅).map
                  fun (s, ν) => Real.exp (-s / ε) * ν
                let topList := (full + other).sort
                topList.length = n ∧
                ∀ k : Fin topList.length,
                  |value ∅ ε ⟨k.val + 1, Nat.succ_pos _⟩ - topList.get k| ≤
                    Ccmp * Real.exp (-c / ε) * topList.get k)) ∧
          (∀ M : MergerLabelling U, ∀ s : ℝ, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            ((pool Pset ε ∅).filter fun x => x.1 = s).card =
              (Finset.univ.filter fun m : ↥(minima U) =>
                depth M m = (s : WithTop ℝ)).card) ∧
          ∃ (Q : ∀ m : ↥(minima U), (hessianMatrix U.U U.smooth m.val).PosDef)
            (F : Saddle → CorrectorData d),
            let geom := fun z : Saddle => saddleGeometry (separatingSaddlePoint z)
            (∀ z, (F z).e = (geom z).1 ∧ (F z).lam = (geom z).2.1 ∧
              (F z).S = (geom z).2.2 ∧ (F z).P = jet U.U U.smooth z.val) ∧
            (∃ p : Saddle → ℕ → MvPolynomial (Fin d) ℝ, ∀ z, IsCorrectorSeq (F z) (p z)) ∧
            ∀ (p : Saddle → ℕ → MvPolynomial (Fin d) ℝ)
              (hp : ∀ z, IsCorrectorSeq (F z) (p z)),
            let a := fun (m : ↥(minima U)) j =>
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) j
            let β := fun z j => capCoeff (F z) (p z) (hp z) j
            let g₀ := fun z : Saddle => (2 * Real.pi) ^ ((d : ℝ) / 2) * (geom z).2.1 /
              (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)
            let Cj := fun (P : Merger U) j =>
              mergerLaplacian P (fun z => g₀ z.val * β z.val j)
            let Mj := fun (P : Merger U) (v : ↥P.children) j => childMassCoeff P v Q j
            (∀ m, a m 0 = 1 ∧ a m 1 =
              laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
            (∀ z, β z 0 = 1 ∧
              let Basis := OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))
              let isEigenbasis := fun (w : Basis) (γ : Fin d → ℝ) =>
                ∀ i, 0 < γ i ∧ (geom z).2.2 *ᵥ WithLp.ofLp (w i) = γ i • WithLp.ofLp (w i)
              (∃ w γ, isEigenbasis w γ) ∧
              ∀ w γ, isEigenbasis w γ →
                let lam := (geom z).2.1
                let Fij := fun i j =>
                  (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![(geom z).1, w i, w j]
                let f₀ := ∑ i, Fij i i / γ i
                let Rz := f₀ ^ 2 / lam +
                  (∑ i, 2 * Fij i i ^ 2 / (γ i ^ 2 * (lam + 2 * γ i))) +
                  ∑ i, ∑ j, if i < j then
                    4 * Fij i j ^ 2 / (γ i * γ j * (lam + γ i + γ j)) else 0
                β z 1 = laplaceTerm U.U U.smooth z.val (geom z).2.2⁻¹ - Rz) ∧
            (∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ 1 ∧
              ∀ ε : Noise, (ε : ℝ) ≤ εn →
                let rem := Cn * (ε : ℝ) ^ (N + 1)
                (∀ z : Saddle, |κ ε z / thermalScale d (U.U z.val) ε -
                  g₀ z * (∑ j ∈ Finset.range (N + 1), β z j * (ε : ℝ) ^ j)| ≤ rem) ∧
                (∀ m : ↥(minima U),
                  let mass := ∫ x in Metric.closedBall m.val (A.radius m),
                    Real.exp (-U.U x / ε)
                  |mass / thermalScale d (U.U m.val) ε -
                    ((2 * Real.pi) ^ ((d : ℝ) / 2) /
                      Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
                      (∑ j ∈ Finset.range (N + 1), a m j * (ε : ℝ) ^ j)| ≤ rem) ∧
                (∀ (P : Merger U) (v : ↥P.children),
                  |childMass A P v ε / thermalScale d (childBottom P v) ε -
                    ∑ j ∈ Finset.range (N + 1), Mj P v j * (ε : ℝ) ^ j| ≤ rem)) ∧
            ∃ (hR₀ : ∀ (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)),
                IsUnit ((Cj P 0).submatrix
                  (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
              let S₀ := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)) =>
                reducedStiffness D P b (Cj P 0) (hR₀ D P b)
              let mass := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  j (v : ↥(activeChildren D P b)) => Mj P v.val j
              let lead := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)) =>
                ((Spectral.pencilPolynomial (S₀ D P b) (mass D P b 0)).roots).filter (0 < ·)
              let Cols := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset) => Fin ((lead D P b).count μ.val)
              let isBasis := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset)
                  (W : Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ) =>
                let M₀ := Matrix.diagonal (mass D P b 0)
                let eig := fun φ => S₀ D P b *ᵥ φ = μ.val • (M₀ *ᵥ φ)
                Wᵀ * M₀ * W = 1 ∧
                (∀ j, eig (fun v => W v j)) ∧
                ∀ φ, eig φ → φ ∈ Submodule.span ℝ (Set.range fun j v => W v j)
              let splitRoots := fun (D : Pins) (P : Merger U)
                  (b : ↥(availableBottoms D P)) (μ : ↥(lead D P b).toFinset)
                  (W : Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ) =>
                let T₀ := harmonicExtension D P b (Cj P 0) (hR₀ D P b)
                let B₁ := firstSplitting T₀ (Cj P 1) (mass D P b 1) μ.val W
                (Spectral.pencilPolynomial B₁ (fun _ => 1)).roots
              ∃ (V : ∀ (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset),
                  Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ),
                (∀ D P b μ, isBasis D P b μ (V D P b μ)) ∧
                (∀ D P b μ W, isBasis D P b μ W →
                  splitRoots D P b μ W = splitRoots D P b μ (V D P b μ)) ∧
                let triples := fun (D : Pins) => Pset.val.bind fun P =>
                  (availableBottoms D P).attach.val.bind fun b =>
                    ((lead D P b).toFinset.attach.val.bind fun μ =>
                      (splitRoots D P b μ (V D P b μ)).map fun τ => (P.val.1 - b.val, μ.val, τ))
                let ordered := fun (D : Pins) =>
                  (((triples D).map fun (s, μ, τ) => toLex (-s, toLex (μ, τ))).sort).map
                    fun t => (-(ofLex t).1, (ofLex (ofLex t).2).1, (ofLex (ofLex t).2).2)
                (∀ D : Pins, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                  (pool Pset ε D).map Prod.fst = (triples D).map Prod.fst) ∧
                ∃ ν : (D : Pins) → Fin (ordered D).length → ℕ → ℝ,
                  (∀ D k, let t := (ordered D).get k
                    0 < ν D k 0 ∧ ν D k 0 = t.2.1 ∧ ν D k 1 = t.2.2) ∧
                  ∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ ε₀ ∧
                    ∀ (D : Pins) (k : Fin (ordered D).length) (ε : Noise), (ε : ℝ) ≤ εn →
                      let s := ((ordered D).get k).1
                      let i := k.val + zeroSlot D
                      |Real.exp (s / ε) * value D ε ⟨i + 1, Nat.succ_pos _⟩ -
                        ∑ j ∈ Finset.range (N + 1), ν D k j * (ε : ℝ) ^ j| ≤
                          Cn * (ε : ℝ) ^ (N + 1) := by sorry

end EyringKramer.Multiwell.Hierarchy
end

end
