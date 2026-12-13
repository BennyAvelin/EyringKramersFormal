/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Analytic.LowCubeChains
import TauCeti.Topology.Connected.Basic

/-! # Cube chains along paths

Compactness gives one radius for a tube of cubes about the path. Tau Ceti's open-cover
chain theorem supplies finitely many overlaps, which `Poisson.cubeChain_snoc`
turns into a chain ending at the prescribed cube. The radius also controls the initial
potential oscillation.
-/

public section

open MeasureTheory Metric Set Topology
open EyringKramer.Poisson

namespace EyringKramer.Multiwell.Spectral

/-- The pointwise tube construction, retaining the exact initial center and final cube. -/
private theorem path_chain_at {d : ℕ} (U : MorsePotential d) (x y : Point d)
    (γ : Path x y) (O : Set (Point d)) (hO : IsOpen O) (hγ : range γ ⊆ O)
    (Q : Cube d) (hcenter : Q.center = y) (hQ : closure Q.set ⊆ O)
    (η : ℝ) (hη : 0 < η) :
    ∃ S : CubeChain d, (S.cube 0).center = x ∧ S.cube (Fin.last S.length) = Q ∧
      closure S.set ⊆ O ∧ U.U x - η / 4 < sInf (U.U '' (S.cube 0).set) := by
  obtain ⟨δ, hδ, htube⟩ :=
    (isCompact_range γ.continuous).exists_cthickening_subset_open hO hγ
  have hlow : {z | U.U x - η / 8 < U.U z} ∈ nhds x :=
    (isOpen_lt continuous_const U.smooth.continuous).mem_nhds (by
      change U.U x - η / 8 < U.U x
      linarith only [hη])
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlow
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  let r := ρ / ((d : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hrd : ((d : ℝ) + 1) * r = ρ := by
    dsimp only [r]
    field_simp
  have hsmall (c : Point d) :
      closure (⟨c, r, hr⟩ : Cube d).set ⊆ closedBall c ρ := by
    simpa only [hrd] using
      closure_minimal (cube_subset_closedBall (⟨c, r, hr⟩ : Cube d)) isClosed_closedBall
  -- The cover consists of uniform cubes at path points and the prescribed terminal cube.
  let C : Option (range γ) → Cube d := fun i =>
    i.elim Q (fun c => ⟨c.val, r, hr⟩)
  let start : Option (range γ) := some ⟨x, γ.source_mem_range⟩
  have hinside : ∀ i, closure (C i).set ⊆ O := by
    intro i
    cases i with
    | none => exact hQ
    | some c =>
      exact (hsmall c.val).trans ((closedBall_subset_closedBall (min_le_left δ ε)).trans
        ((closedBall_subset_cthickening c.property δ).trans htube))
  have hcover : range γ ⊆ ⋃ i ∈ (univ : Set (Option (range γ))), (C i).set := by
    intro z hz
    exact mem_iUnion.mpr ⟨some ⟨z, hz⟩, mem_iUnion.mpr ⟨mem_univ _,
      ball_subset_cube (⟨z, r, hr⟩ : Cube d) (mem_ball_self hr)⟩⟩
  have hxC : x ∈ (C start).set :=
    ball_subset_cube (⟨x, r, hr⟩ : Cube d) (mem_ball_self hr)
  have hyQ : y ∈ (C none).set := by
    change y ∈ Q.set
    rw [← hcenter]
    exact ball_subset_cube Q (mem_ball_self Q.radius_pos)
  let R := fun i j : Option (range γ) =>
    i ∈ (univ : Set (Option (range γ))) ∧ j ∈ univ ∧
      ((C i).set ∩ (C j).set ∩ range γ).Nonempty
  have hreach : Relation.ReflTransGen R start none :=
    (isConnected_range γ.continuous).isPreconnected.reflTransGen_of_subset_biUnion
      (fun i _ => cube_isOpen (C i)) hcover (mem_univ _) ⟨x, hxC, γ.source_mem_range⟩
      (mem_univ _) ⟨y, hyQ, γ.target_mem_range⟩
  -- Fold the finite overlap chain supplied by Tau Ceti using the existing append API.
  have hchain : ∀ i, Relation.ReflTransGen R start i →
      ∃ S : CubeChain d, S.cube 0 = C start ∧ S.cube (Fin.last S.length) = C i ∧
        ∀ k, closure (S.cube k).set ⊆ O := by
    intro i hi
    induction hi with
    | refl =>
      exact ⟨⟨0, fun _ => C start, fun k => k.elim0⟩, rfl, rfl,
        fun _ => hinside start⟩
    | @tail j k _ hjk ih =>
      obtain ⟨S, hfirst, hlast, hS⟩ := ih
      have hpos : 0 < volume ((S.cube (Fin.last S.length)).set ∩ (C k).set) := by
        rw [hlast]
        exact ((cube_isOpen _).inter (cube_isOpen _)).measure_pos volume
          (hjk.2.2.mono inter_subset_left)
      obtain ⟨S', hfirst', hlast', hS'⟩ := cubeChain_snoc S (C k) hpos
      refine ⟨S', hfirst'.trans hfirst, hlast', fun l => ?_⟩
      rcases hS' l with hl | ⟨m, hl⟩
      · exact hl ▸ hinside k
      · exact hl ▸ hS m
  obtain ⟨S, hfirst, hlast, hS⟩ := hchain none hreach
  refine ⟨S, hfirst ▸ rfl, hlast, ?_, ?_⟩
  · change closure (⋃ i, (S.cube i).set) ⊆ O
    rw [closure_iUnion_of_finite]
    exact iUnion_subset hS
  · rw [hfirst]
    have hinf : U.U x - η / 8 ≤ sInf (U.U '' (C start).set) := by
      refine le_csInf ⟨U.U x, x, hxC, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hball (closedBall_subset_closedBall (min_le_right δ ε)
        (hsmall x (subset_closure hz)))).le
    exact lt_of_lt_of_le (by linarith only [hη]) hinf

/-- A path in an open region admits a cube chain ending at the prescribed cube.
For a compact family of starting points, finitely many initial cubes cover the family. -/
theorem cube_chain_along_path {d : ℕ} (U : MorsePotential d) (x y : Point d)
    (γ : Path x y) (O : Set (Point d)) (_hO : IsOpen O) (_hγ : range γ ⊆ O)
    (Q : Poisson.Cube d) (_hcenter : Q.center = y) (_hQ : closure Q.set ⊆ O)
    (η : ℝ) (_hη : 0 < η) :
    (∃ chain : Poisson.CubeChain d, (chain.cube 0).center = x ∧
      chain.cube (Fin.last chain.length) = Q ∧ closure chain.set ⊆ O ∧
        U.U x - η / 4 < sInf (U.U '' (chain.cube 0).set)) ∧
    (∀ K : Set (Point d), IsCompact K →
      (∀ a ∈ K, ∃ γa : Path a y, range γa ⊆ O) →
        ∃ m : ℕ, ∃ centers : Fin m → Point d, ∃ chains : Fin m → Poisson.CubeChain d,
          (∀ i, centers i ∈ K ∧ ((chains i).cube 0).center = centers i ∧
            (chains i).cube (Fin.last (chains i).length) = Q ∧
              closure (chains i).set ⊆ O ∧
                U.U (centers i) - η / 4 < sInf (U.U '' ((chains i).cube 0).set)) ∧
          K ⊆ ⋃ i, ((chains i).cube 0).set) := by
  classical
  refine ⟨path_chain_at U x y γ O _hO _hγ Q _hcenter _hQ η _hη, ?_⟩
  intro K hK hpaths
  have hchains : ∀ a : K, ∃ S : CubeChain d,
      (S.cube 0).center = a.val ∧ S.cube (Fin.last S.length) = Q ∧
        closure S.set ⊆ O ∧ U.U a.val - η / 4 < sInf (U.U '' (S.cube 0).set) := by
    intro a
    obtain ⟨γa, hγa⟩ := hpaths a.val a.property
    exact path_chain_at U a.val y γa O _hO hγa Q _hcenter _hQ η _hη
  choose S hfirst hlast hinside hlow using hchains
  have hcover : K ⊆ ⋃ a : K, ((S a).cube 0).set := by
    intro a ha
    refine mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
    simpa only [hfirst] using ball_subset_cube ((S ⟨a, ha⟩).cube 0)
      (mem_ball_self ((S ⟨a, ha⟩).cube 0).radius_pos)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun a : K => ((S a).cube 0).set)
    (fun a => cube_isOpen _) hcover
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨Fintype.card t, fun i => (e.symm i).val.val,
    fun i => S (e.symm i).val, ?_, ?_⟩
  · intro i
    exact ⟨(e.symm i).val.property, hfirst _, hlast _, hinside _, hlow _⟩
  · intro a ha
    obtain ⟨j, hj, haj⟩ := mem_iUnion₂.mp (ht ha)
    refine mem_iUnion.mpr ⟨e ⟨j, hj⟩, ?_⟩
    exact (congrArg (fun k : t => a ∈ ((S k.val).cube 0).set)
      (e.symm_apply_apply ⟨j, hj⟩)).mpr haj

end EyringKramer.Multiwell.Spectral

end
