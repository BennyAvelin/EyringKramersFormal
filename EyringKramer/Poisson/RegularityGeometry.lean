/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Setting.SmoothDomainDefiningFunction
import EyringKramer.Setting.SmoothDomainBoundary
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Hausdorff.Frontier
import TauCeti.Topology.Order.OrderClosed

/-!
# Smooth charts for the exterior of the terminals

Exterior charts describe the boundary of the terminal complement, and the terminal
frontiers have zero volume.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- Near each boundary point of a smooth bounded domain `D`, reversing a regular defining
function gives a smooth function with nonvanishing gradient whose negative set describes
`(closure D)ᶜ` locally. -/
theorem smooth_domain_exterior_chart {D : Set 𝓔} (hD : IsSmoothBoundedDomain D)
    {p : 𝓔} (hp : p ∈ frontier D) :
    ∃ O : Set 𝓔, IsOpen O ∧ p ∈ O ∧ ∃ ψ : 𝓔 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x ∈ O, gradient ψ x ≠ 0) ∧
      ∀ x ∈ O, (x ∈ (closure D)ᶜ ↔ ψ x < 0) := by
  obtain ⟨O, hO, hpO, φ, hφ, _, hder, hdef⟩ := hD.exists_open_definingFunction hp
  have hclosure (x : 𝓔) (hx : x ∈ O) : x ∈ closure D ↔ φ x ≤ 0 := by
    constructor
    · intro hxD
      exact TauCeti.inter_closure_subset_setOf_le (f := φ) (g := fun _ => (0 : ℝ))
        hO hφ.continuous.continuousOn continuousOn_const
        (Set.ext fun y => and_congr_right (hdef y)) ⟨hx, hxD⟩
    · intro hxφ
      by_contra hxD
      have hge : 0 ≤ φ x := le_of_not_gt fun h => hxD (subset_closure ((hdef x hx).mpr h))
      have heq : φ x = 0 := le_antisymm hxφ hge
      have hm : IsLocalMin φ x := by
        filter_upwards [hO.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds hxD]
          with y hy hyD
        rw [heq]
        exact le_of_not_gt fun h => hyD (subset_closure ((hdef y hy).mpr h))
      exact hder x hx hm.fderiv_eq_zero
  refine ⟨O, hO, hpO, -φ, hφ.neg, ?_, ?_⟩
  · intro x hx
    rw [TauCeti.gradient_neg, neg_ne_zero]
    exact fun hz => hder x hx (TauCeti.gradient_eq_zero_iff.mp hz)
  · intro x hx
    simp only [mem_compl_iff, hclosure x hx, Pi.neg_apply, neg_lt_zero, not_le]

/-- A smooth bounded domain has Lebesgue-null frontier, also in dimension zero. -/
theorem smooth_domain_frontier_volume_zero {D : Set 𝓔} (hD : IsSmoothBoundedDomain D) :
    volume (frontier D) = 0 := by
  apply TauCeti.addHaar_frontier_eq_zero_of_hausdorffMeasure_frontier_ne_top volume
  have hfinite := hD.euclideanHausdorffMeasure_frontier_lt_top.ne
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ne_eq, ENNReal.mul_eq_top, ENNReal.coe_ne_top,
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero,
    ENNReal.coe_eq_zero, not_false_eq_true, false_and, true_and, or_false] at hfinite
  simpa only [finrank_euclideanSpace_fin] using hfinite

/-- The exterior frontier is the union of the two terminal frontiers. -/
theorem terminals_exterior_frontier (V : EKPotential d) (Tm : Terminals V) :
    frontier (Tm.A ∪ Tm.B)ᶜ = frontier Tm.A ∪ frontier Tm.B := by
  obtain ⟨Da, _, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, _, hB⟩ := Tm.exists_domain_B
  have hclosedA : IsClosed Tm.A := hA ▸ isClosed_closure
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  have hi : interior (Tm.A ∪ Tm.B) = interior Tm.A ∪ interior Tm.B := by
    apply interior_union_of_disjoint_closure
    simpa only [hclosedA.closure_eq, hclosedB.closure_eq] using Tm.disjoint
  rw [frontier_compl, frontier, (hclosedA.union hclosedB).closure_eq, hi,
    hclosedA.frontier_eq, hclosedB.frontier_eq]
  ext x
  constructor
  · rintro ⟨hxA | hxB, hx⟩
    · exact Or.inl ⟨hxA, fun hiA => hx (Or.inl hiA)⟩
    · exact Or.inr ⟨hxB, fun hiB => hx (Or.inr hiB)⟩
  · rintro (⟨hxA, hx⟩ | ⟨hxB, hx⟩)
    · refine ⟨Or.inl hxA, ?_⟩
      rintro (hiA | hiB)
      · exact hx hiA
      · exact disjoint_left.mp Tm.disjoint hxA (interior_subset hiB)
    · refine ⟨Or.inr hxB, ?_⟩
      rintro (hiA | hiB)
      · exact disjoint_left.mp Tm.disjoint (interior_subset hiA) hxB
      · exact hx hiB

/-- Near every point of `frontier Tm.A ∪ frontier Tm.B`, the exterior `W` is locally the
negative set of a smooth function with nonvanishing gradient. Every frontier point of `W`
in the chart lies on one of the two terminal frontiers. -/
theorem terminals_exterior_boundary_charts (V : EKPotential d) (Tm : Terminals V)
    (W : Opens 𝓔) (hW : (W : Set 𝓔) = (Tm.A ∪ Tm.B)ᶜ) :
    ∀ p ∈ frontier Tm.A ∪ frontier Tm.B,
      ∃ O : Set 𝓔, IsOpen O ∧ p ∈ O ∧ ∃ ψ : 𝓔 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x ∈ O, gradient ψ x ≠ 0) ∧
        (∀ x ∈ O, (x ∈ W ↔ ψ x < 0)) ∧
        ∀ x ∈ O ∩ frontier (W : Set 𝓔), x ∈ frontier Tm.A ∪ frontier Tm.B := by
  obtain ⟨Da, hDa, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, hDb, hB⟩ := Tm.exists_domain_B
  have hclosedA : IsClosed Tm.A := hA ▸ isClosed_closure
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  have hfront : frontier (W : Set 𝓔) = frontier Tm.A ∪ frontier Tm.B := by
    rw [hW, terminals_exterior_frontier V Tm]
  have hside {D K L : Set 𝓔} (hD : IsSmoothBoundedDomain D) (hK : K = closure D)
      (hL : IsClosed L) (hKL : Disjoint K L) {p : 𝓔} (hp : p ∈ frontier K) :
      ∃ O : Set 𝓔, IsOpen O ∧ p ∈ O ∧ ∃ ψ : 𝓔 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x ∈ O, gradient ψ x ≠ 0) ∧
        ∀ x ∈ O, (x ∈ (K ∪ L)ᶜ ↔ ψ x < 0) := by
    have hpD : p ∈ frontier D := by
      simpa only [hK, frontier, closure_closure, hD.interior_closure,
        hD.1.interior_eq] using hp
    obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hdef⟩ := smooth_domain_exterior_chart hD hpD
    have hpK : p ∈ K := by
      simpa only [hK, closure_closure] using frontier_subset_closure hp
    have hpL : p ∉ L := disjoint_left.mp hKL hpK
    refine ⟨O ∩ Lᶜ, hO.inter hL.isOpen_compl, ⟨hpO, hpL⟩, ψ, hψ,
      fun x hx => hgrad x hx.1, ?_⟩
    intro x hx
    have hxL : x ∉ L := hx.2
    simpa only [mem_compl_iff, mem_union, not_or, hxL, not_false_eq_true, and_true, hK]
      using hdef x hx.1
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hdef⟩ := hside hDa hA hclosedB Tm.disjoint hp
    exact ⟨O, hO, hpO, ψ, hψ, hgrad, fun x hx => by
      change x ∈ (W : Set 𝓔) ↔ ψ x < 0
      rw [hW]
      exact hdef x hx,
      fun x hx => hfront ▸ hx.2⟩
  · obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hdef⟩ :=
      hside hDb hB hclosedA Tm.disjoint.symm hp
    exact ⟨O, hO, hpO, ψ, hψ, hgrad,
      fun x hx => by
        change x ∈ (W : Set 𝓔) ↔ ψ x < 0
        rw [hW, union_comm Tm.A Tm.B]
        exact hdef x hx,
      fun x hx => hfront ▸ hx.2⟩

end EyringKramer.Poisson

end
