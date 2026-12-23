module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Pi

/-! # Weighted incidence on finite networks -/

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {I E : Type*}

/-- Adjacency in the undirected multigraph, retaining the edge type as a witness. -/
def edgeAdjacent (tail head : E → I) (v w : I) : Prop :=
  ∃ e, (tail e = v ∧ head e = w) ∨ (head e = v ∧ tail e = w)

/-- The signed difference from the tail to the head of an edge. -/
def edgeDifference (tail head : E → I) (x : I → ℝ) (e : E) : ℝ :=
  x (head e) - x (tail e)

open Classical in
/-- The incidence matrix with one row per edge, allowing parallel edges. -/
def edgeIncidence (tail head : E → I) : Matrix E I ℝ :=
  Matrix.of fun e v => (if head e = v then 1 else 0) - (if tail e = v then 1 else 0)

open Classical in
/-- The weighted stiffness on all vertices. Grounding is a principal restriction. -/
def weightedStiffness [Fintype E] (tail head : E → I) (w : E → ℝ) : Matrix I I ℝ :=
  (edgeIncidence tail head)ᵀ * Matrix.diagonal w * edgeIncidence tail head

/-- Extend values on any subset of vertices by zero on its complement. -/
def extendVertices (s : Finset I) : (↥s → ℝ) →ₗ[ℝ] (I → ℝ) :=
  Function.ExtendByZero.linearMap ℝ ℝ Subtype.val

end EyringKramer.Multiwell.Hierarchy

end
