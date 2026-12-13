/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Indexing

/-! # Principal blocks of the free-vertex matrix -/

@[expose] public noncomputable section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The principal block indexed by the relay vertices. -/
def relayBlock (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (X : FreeMatrix G D) :=
  X.submatrix (fun v : RelayVertex G A D h => v.val)
    (fun v : RelayVertex G A D h => v.val)

/-- The principal block indexed by the slow vertices. -/
def slowBlock (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (X : FreeMatrix G D) :=
  X.submatrix (fun v : SlowVertex G A D h => v.val)
    (fun v : SlowVertex G A D h => v.val)

end EyringKramer.Multiwell.Spectral

end
