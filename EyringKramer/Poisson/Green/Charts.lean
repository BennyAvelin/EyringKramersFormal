/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# One-sided graph charts for the divergence theorem

Define one-sided graph domains and their chart normals, and characterize the closure
in a graph chart.
-/

@[expose] public noncomputable section

open Set Topology

namespace EyringKramer.Poisson.Green

/-- Orthonormal chart coordinates with one normal coordinate and `m` tangential coordinates. -/
abbrev Chart (m : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))

/-- An open set that near each frontier point is the strict subgraph of a `C¹` height
in orthonormal coordinates, with the frontier given by the graph itself. -/
def IsGraphDomain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (O : Set E) (_hm : Module.finrank ℝ E = m + 1) : Prop :=
  IsOpen O ∧ ∀ z ∈ frontier O, ∃ Ψ : E ≃ᵃⁱ[ℝ] Chart m,
    ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z, ∀ y ∈ V,
        (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
        (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)

/-- In a chart where `D` is the strict subgraph and its frontier is the graph,
membership in `closure D` is equivalent to lying on or below the graph. -/
theorem mem_closure_iff_of_graph_chart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {D V : Set E}
    (Ψ : E ≃ᵃⁱ[ℝ] Chart m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hchart : ∀ x ∈ V,
      (x ∈ D ↔ (WithLp.ofLp (Ψ x)).1 < h (WithLp.ofLp (Ψ x)).2) ∧
      (x ∈ frontier D ↔ (WithLp.ofLp (Ψ x)).1 = h (WithLp.ofLp (Ψ x)).2))
    {x : E} (hx : x ∈ V) :
    x ∈ closure D ↔ (WithLp.ofLp (Ψ x)).1 ≤ h (WithLp.ofLp (Ψ x)).2 := by
  rw [closure_eq_self_union_frontier, mem_union, (hchart x hx).1, (hchart x hx).2]
  exact le_iff_lt_or_eq.symm

/-- Transport `(1, -∇h y)` by the inverse linear part of the affine chart `Ψ` and
normalize the resulting vector, where `y` is the tangential coordinate of `x`.
This gives the outward unit normal on the graph of a `C¹` height `h` bounding its subgraph. -/
def gaussGreenChartNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : E) : E :=
  ‖Ψ.linear.symm (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
    Ψ.linear.symm (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2))

end EyringKramer.Poisson.Green

end
