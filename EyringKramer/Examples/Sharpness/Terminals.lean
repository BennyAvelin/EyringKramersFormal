/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
import EyringKramer.Examples.Sharpness.Profiles
import EyringKramer.Examples.Sharpness.Potential
import EyringKramer.Passage.SmallTerminals

/-! # Small terminals for the coupled example

There is an admissible coupled model whose minima have disjoint closed ball
neighborhoods inside their respective wells. Smaller concentric closed balls form
terminals, as do the closures of smooth bounded domains around the minima lying
inside those balls when the target closure has connected complement.
-/

public noncomputable section

open Set Metric

namespace EyringKramer.Sharpness

/-- An admissible coupled model admits all sufficiently small smooth terminals
with connected target complement, as well as every smaller pair of closed balls. -/
theorem exists_model_small_terminals :
    ∃ M : Model, ∃ r₀ > 0,
      closedBall M.V.mA r₀ ⊆ wellA M.V ∧ closedBall M.V.mB r₀ ⊆ wellB M.V ∧
      Disjoint (closedBall M.V.mA r₀) (closedBall M.V.mB r₀) ∧
      (∀ DA DB : Set (EuclideanSpace ℝ (Fin 2)),
        IsSmoothBoundedDomain DA → IsSmoothBoundedDomain DB →
        M.V.mA ∈ DA → M.V.mB ∈ DB →
        closure DA ⊆ ball M.V.mA r₀ → closure DB ⊆ ball M.V.mB r₀ →
        IsConnected (closure DB)ᶜ →
        ∃ Tm : Terminals M.V, Tm.A = closure DA ∧ Tm.B = closure DB) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) r₀, ∃ Tm : Terminals M.V,
        Tm.A = closedBall M.V.mA ρ ∧ Tm.B = closedBall M.V.mB ρ) := by
  obtain ⟨W, hW⟩ := exists_profile 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  let P : Profile := ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, W, hW⟩
  obtain ⟨F⟩ := exists_coupling
  obtain ⟨c₀, hc₀, hc⟩ := exists_admissible_coupling P F 1 zero_lt_one
  obtain ⟨hU, _⟩ := hc (c₀ / 2) ⟨half_pos hc₀, half_lt_self hc₀⟩
  let V : EKPotential 2 :=
    ⟨potential P.W F.φ 1 (c₀ / 2), point (-1) 0, point 1 0, point 0 0, hU⟩
  let M : Model := {
    profile := P
    coupling := F
    b := 1
    c := c₀ / 2
    b_pos := zero_lt_one
    c_pos := half_pos hc₀
    V := V
    potential_eq := rfl
    mA_eq := rfl
    mB_eq := rfl
    z_eq := rfl
  }
  obtain ⟨r₀, hr₀, hA, hB, hd, hballs⟩ := exists_ball_terminals M.V
  refine ⟨M, r₀, hr₀, hA, hB, hd, ?_, hballs⟩
  intro DA DB hDA hDB hmA hmB hDA_ball hDB_ball hconn
  have hDA_closed : closure DA ⊆ closedBall M.V.mA r₀ :=
    hDA_ball.trans ball_subset_closedBall
  have hDB_closed : closure DB ⊆ closedBall M.V.mB r₀ :=
    hDB_ball.trans ball_subset_closedBall
  refine ⟨{
    A := closure DA
    B := closure DB
    exists_domain_A := ⟨DA, hDA, rfl⟩
    exists_domain_B := ⟨DB, hDB, rfl⟩
    disjoint := hd.mono hDA_closed hDB_closed
    mA_mem_interior := hDA.1.subset_interior_closure hmA
    subset_wellA := hDA_closed.trans hA
    mB_mem_interior := hDB.1.subset_interior_closure hmB
    subset_wellB := hDB_closed.trans hB
    isConnected_compl_B := hconn
  }, rfl, rfl⟩

end EyringKramer.Sharpness

end
