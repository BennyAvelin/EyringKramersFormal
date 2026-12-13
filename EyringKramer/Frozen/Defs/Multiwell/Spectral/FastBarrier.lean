/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastMinima

/-!
# The largest fast climb
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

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

end EyringKramer.Multiwell.Spectral

end
