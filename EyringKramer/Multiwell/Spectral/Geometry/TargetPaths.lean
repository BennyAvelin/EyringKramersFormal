/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Forms
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Paths from retained clusters to the target

Short segments through each saddle connect its two incident clusters in the closed sublevel.
Graph connectivity then joins any retained-cluster point to a target minimum.
-/

public section

open Set

namespace EyringKramer.Multiwell.Spectral.Geometry

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

private theorem cluster_joined_below_height {v : Set (Point d)} (hv : IsCluster L v)
    {x y : Point d} (hx : x ∈ v) (hy : y ∈ v) :
    JoinedIn {p | U.U p ≤ L.H} x y := by
  refine (Interfaces.cluster_joinedIn hv hx hy).mono ?_
  obtain ⟨z, _, rfl⟩ := hv
  intro p hp
  exact (show U.U p < L.H from connectedComponentIn_subset _ _ hp).le

private theorem saddle_sides_joined_below_height (G : ClusterGraph L) (z : HeightSaddle L) :
    ∃ p ∈ G.tail z, ∃ q ∈ G.head z, JoinedIn {x | U.U x ≤ L.H} p q := by
  obtain ⟨a, ha, hsides⟩ := G.sides z
  let r := a / 2
  let e := (G.orientation z).val • z.axis
  have hr : 0 < r := half_pos ha
  have hra : r < a := half_lt_self ha
  have hends := hsides r ⟨hr, hra⟩
  have htail : G.tail z ⊆ {x | U.U x < L.H} := by
    obtain ⟨b, _, hb⟩ := G.tail_cluster z
    exact hb ▸ connectedComponentIn_subset _ _
  have hhead : G.head z ⊆ {x | U.U x < L.H} := by
    obtain ⟨b, _, hb⟩ := G.head_cluster z
    exact hb ▸ connectedComponentIn_subset _ _
  have joinAxis (u : Point d)
      (hbelow : ∀ s ∈ Ioo (0 : ℝ) a, U.U (z.val + s • u) < L.H) :
      JoinedIn {x | U.U x ≤ L.H} z.val (z.val + r • u) := by
    apply JoinedIn.ofLine (f := fun t : ℝ => z.val + (t * r) • u)
      (by fun_prop) (by simp only [zero_mul, zero_smul, add_zero])
      (by simp only [one_mul])
    rintro _ ⟨t, ht, rfl⟩
    change U.U _ ≤ L.H
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_mul, zero_smul, add_zero] using z.property.2.le
    · have htr : t * r ∈ Ioo (0 : ℝ) a :=
        ⟨mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hr,
          (mul_le_of_le_one_left hr.le ht.2).trans_lt hra⟩
      exact (hbelow (t * r) htr).le
  have hminus : JoinedIn {x | U.U x ≤ L.H} z.val (z.val - r • e) := by
    simpa only [smul_neg, ← sub_eq_add_neg] using joinAxis (-e) (fun s hs => by
      have h : U.U (z.val - s • e) < L.H := htail (hsides s hs).1
      simpa only [smul_neg, ← sub_eq_add_neg] using h)
  have hplus := joinAxis e (fun s hs => hhead (hsides s hs).2)
  exact ⟨_, hends.1, _, hends.2, hminus.symm.trans hplus⟩

/-- Every retained-cluster point reaches a target minimum without exceeding the saddle height. -/
theorem path_to_target {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (v : ↥G.V) (x : Point d) (hx : x ∈ v.val) :
    ∃ y ∈ targetSet A D, ∃ γ : Path x y, ∀ t, U.U (γ t) ≤ L.H := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ref, _⟩ := Interfaces.exists_lowest_references G A
  let m := ref ⟨w, hD hw⟩
  have hgraph := G.connected v.val v.property w (hD hw)
  generalize hv : v.val = start at hgraph
  have hreach : ∀ p ∈ start, JoinedIn {q | U.U q ≤ L.H} p m.val.val := by
    clear hv
    induction hgraph using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro p hp
      exact cluster_joined_below_height (G.vertex_cluster w (hD hw)) hp m.property
    | @head a b hab _ ih =>
      intro p hp
      obtain ⟨z, _, hdir⟩ := hab
      obtain ⟨q, hq, r, hr, hqr⟩ := saddle_sides_joined_below_height G z
      rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hp' : p ∈ G.tail z := ht.symm ▸ hp
        exact (cluster_joined_below_height (G.tail_cluster z) hp' hq).trans
          (hqr.trans (ih r (hh ▸ hr)))
      · have hp' : p ∈ G.head z := hh.symm ▸ hp
        exact (cluster_joined_below_height (G.head_cluster z) hp' hr).trans
          (hqr.symm.trans (ih q (ht ▸ hq)))
  refine ⟨m.val.val, (mem_targetSet A D m.val.val).mpr ?_, hreach x (hv ▸ hx)⟩
  exact ⟨m.val, ⟨w, hw, m.property⟩, Metric.mem_closedBall_self (A.radius_pos m.val).le⟩

end EyringKramer.Multiwell.Spectral.Geometry
