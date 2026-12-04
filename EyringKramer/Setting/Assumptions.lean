/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.EKPotential
public import EyringKramer.Frozen.Defs.Terminals

/-!
# Potential and terminal assumptions

The lemmas expose `IsEKPotential` for the data bundled in `EKPotential` and collect the
smooth-domain and placement conditions for the two sets in `Terminals`.
-/

public section

namespace EyringKramer

open Set

/-- The function `V.U`, minima `V.mA` and `V.mB`, and saddle `V.z` satisfy `IsEKPotential`. -/
theorem potential_assumptions {d : ℕ} (V : EKPotential d) : IsEKPotential V.U V.mA V.mB V.z :=
  V.isEKPotential

/-- The two terminal sets are disjoint closures of smooth bounded domains. Each lies in
its corresponding well and contains that well's minimum in its interior. The complement
of `Tm.B` is connected. -/
theorem terminals_assumptions {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    (∃ Da, IsSmoothBoundedDomain Da ∧ Tm.A = closure Da) ∧
    (∃ Db, IsSmoothBoundedDomain Db ∧ Tm.B = closure Db) ∧
    Disjoint Tm.A Tm.B ∧ V.mA ∈ interior Tm.A ∧ Tm.A ⊆ wellA V ∧
    V.mB ∈ interior Tm.B ∧ Tm.B ⊆ wellB V ∧ IsConnected Tm.Bᶜ :=
  ⟨Tm.exists_domain_A, Tm.exists_domain_B, Tm.disjoint, Tm.mA_mem_interior,
    Tm.subset_wellA, Tm.mB_mem_interior, Tm.subset_wellB, Tm.isConnected_compl_B⟩

end EyringKramer

end
