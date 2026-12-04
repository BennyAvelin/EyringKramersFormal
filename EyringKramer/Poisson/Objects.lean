/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Variational
public import EyringKramer.Foundations.Shift
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.IsC1Hypersurface
public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.MinCut
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Geometric and analytic objects for the Poisson problem

Polygonal paths and cube chains provide the geometry for weighted coercivity.
Local Sobolev membership, boundary regularity, and Dirichlet data describe weak and
classical solutions. The outward normal and exterior derivative define the flux density,
and bounded exhaustion domains carry the Dirichlet problems with zero data.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

variable {d : ℕ}

/-- An open axis-parallel cube specified by its center and positive half-side length. -/
structure Cube (d : ℕ) where
  /-- The center of the cube. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- Half the side length of the cube. -/
  radius : ℝ
  /-- The half-side length is positive. -/
  radius_pos : 0 < radius

/-- The points whose coordinate differences from `Q.center` are all smaller in absolute
value than `Q.radius`. -/
def Cube.set (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i - Q.center i| < Q.radius}

/-- A nonempty finite chain of open cubes in which consecutive cubes overlap in positive
Lebesgue measure. -/
structure CubeChain (d : ℕ) where
  /-- The number of consecutive pairs of cubes in the chain. -/
  length : ℕ
  /-- The ordered cubes, indexed from zero through `length`. -/
  cube : Fin (length + 1) → Cube d
  /-- Consecutive cubes overlap in positive volume. -/
  overlap : ∀ i : Fin length,
    0 < volume ((cube i.castSucc).set ∩ (cube i.succ).set)

/-- The union of all cubes in the chain `Q`. -/
def CubeChain.set (Q : CubeChain d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i, (Q.cube i).set

/-- Two points are polygonally joined in `W` if a finite sequence of vertices starts at
`x ∈ W` and ends at `y), with every consecutive segment contained in `W`. -/
def PolygonallyJoinedIn (W : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ n : ℕ, ∃ p : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
    p 0 = x ∧ p (Fin.last n) = y ∧ x ∈ W ∧
      ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • p i.castSucc + t • p i.succ ∈ W

/-- Local `H¹` membership means that `g` is the weak gradient of `u` on the open set `W`
and both are square integrable on every compact subset of `W`. -/
def MemH1LocOn (W : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  TauCeti.HasWeakFDerivOn volume W u (fun x => innerSL ℝ (g x)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ W →
      MemLp u 2 (volume.restrict K) ∧ MemLp g 2 (volume.restrict K)

/-- Gibbs-weighted `H¹` membership gives local unweighted `H¹` membership on the whole
space with the same weak gradient. -/
theorem memH1LocOn_top_of_memWeightedH1 {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g) : MemH1LocOn ⊤ u g := by
  refine ⟨hu.1.hasWeakFDerivOn ⊤, fun K hK _ => ?_⟩
  obtain ⟨c, hc, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hK
    (continuous_gibbsDensity V ε).continuousOn (fun x _ => gibbsDensity_pos V ε x)
  rw [← gibbs_eq_withDensity] at hle
  exact ⟨hu.2.1.of_measure_le_smul hc hle, hu.2.2.of_measure_le_smul hc hle⟩

/-- At each point of `Γ`, a function smooth up to `Γ` from `W` agrees locally on
`W ∪ Γ` with a smooth function. -/
def SmoothUpTo (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (W Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ Γ, ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ p ∈ O ∧
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f O ∧
      EqOn f u (O ∩ (W ∪ Γ))

/-- At each point of `frontier K`, the outward unit normal is the normalized gradient
of a local `C¹` defining function whose nonpositive sublevel describes `K`. -/
def IsOutwardNormal (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ p ∈ frontier K, ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ p ∈ O ∧
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 f O ∧
      gradient f p ≠ 0 ∧ (∀ x ∈ O, (x ∈ K ↔ f x ≤ 0)) ∧
        ν p = ‖gradient f p‖⁻¹ • gradient f p

/-- A bounded open set has regular `C¹` boundary when it is locally a strict sublevel of a
`C¹` function with nonvanishing gradient throughout the chart at each boundary point. -/
def HasC1Boundary (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧
    ∀ p ∈ frontier D, ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ p ∈ O ∧
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 f O ∧
        (∀ x ∈ O, gradient f x ≠ 0) ∧ (∀ x ∈ O, (x ∈ D ↔ f x < 0))

/-- The locally `H¹` function `u` with weak gradient `g` solves the scalar divergence-form
equation if the integral of `a ⟪g, ∇φ⟫` equals the integral of `f φ` over `W` for every
smooth compactly supported test `φ` whose support closure is contained in `W`. -/
def IsWeakEllipticSolution (W : Opens (EuclideanSpace ℝ (Fin d)))
    (a f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemH1LocOn W u g ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
        (∫ x in W, a x * ⟪g x, gradient φ x⟫) = ∫ x in W, f x * φ x

/-- For each point of the boundary portion `Γ`, there is an open neighborhood `O` such that
`χ (u - b)` agrees almost everywhere on `W` with an `H¹₀(W)` function whenever `χ` is smooth,
compactly supported, and has support closure contained in `O`. -/
def HasLocalDirichletData (W : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u b : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ p ∈ Γ, ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ p ∈ O ∧
    ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ O →
        ∃ w : TauCeti.W1p0 volume W 2,
          (TauCeti.W1p.value (w : TauCeti.W1p volume W 2) :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (W : Set _)]
              (fun x => χ x * (u x - b x))

/-- The exterior normal derivative of `h` at `p` is the right derivative at zero of
`t ↦ h (p + t • ν p)`. -/
def exteriorNormalDeriv (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  derivWithin (fun t : ℝ => h (p + t • ν p)) (Ici 0) 0

/-- The flux density is `-ε ρ_ε ∂_ν h`, with `ρ_ε` the Gibbs density and `∂_ν h` the
exterior normal derivative. -/
def fluxDensity (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ε : ℝ) * gibbsDensity V ε p * exteriorNormalDeriv h ν p

/-- The bounded exhaustion domain is the open ball of radius `R) centered at zero with the
absorbing terminal `Tm.B` removed. -/
def exhaustionDomain {V : EKPotential d} (Tm : Terminals V) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 R \ Tm.B

/-- A bounded-domain Dirichlet solution is a continuous function that vanishes off
`exhaustionDomain Tm R`, is smooth inside it, and satisfies `ekGenerator V ε u = -1`
there. It is smooth up to the boundary from inside and agrees almost everywhere on the
open domain with an `H¹₀` function. -/
def IsExhaustionSolution {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (R : ℝ) (u : C(EuclideanSpace ℝ (Fin d), ℝ)) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) u (exhaustionDomain Tm R) ∧
    (∀ x ∈ exhaustionDomain Tm R, ekGenerator V ε u x = -1) ∧
    (∀ x ∉ exhaustionDomain Tm R, u x = 0) ∧
    SmoothUpTo u (exhaustionDomain Tm R) (frontier (exhaustionDomain Tm R)) ∧
    ∃ hO : IsOpen (exhaustionDomain Tm R),
      ∃ w : TauCeti.W1p0 volume ⟨exhaustionDomain Tm R, hO⟩ 2,
        (TauCeti.W1p.value (w : TauCeti.W1p volume ⟨exhaustionDomain Tm R, hO⟩ 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (exhaustionDomain Tm R)] u

end EyringKramer.Poisson

end
