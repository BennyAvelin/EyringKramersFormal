/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
public import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import EyringKramer.Multiwell.Hierarchy.Mass.BallMass
import EyringKramer.Multiwell.Hierarchy.Network.WeightedStiffnessKernel
import EyringKramer.Multiwell.Spectral.Network.PencilRoots
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-! # Exact masses and min–max for the leaf pencil -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Matrix

open Classical in
/-- Every original minimum ball has positive volume and positive exact Gibbs mass. -/
theorem minimum_ball_volume_mass_pos {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (m : Minimum U) (ε : Spectral.Noise) :
    0 < MeasureTheory.volume (Metric.closedBall m.val (A.radius m)) ∧
      0 < minimumBallMass A m ε := by
  obtain ⟨_, _, hvol, _, _, _, hpos, hfinite, hmass, _⟩ :=
    minimum_ball_weighted_mass A m ε
  refine ⟨hvol, ?_⟩
  rw [hmass]
  exact ENNReal.toReal_pos hpos.ne' hfinite.ne

-- The existential length equality counts the free minima.
set_option linter.unusedVariables false in
open Classical in
/-- The exact grounded leaf pencil has an ordered mass-orthonormal eigenbasis whose
initial spans attain the finite min–max values. -/
theorem leaf_pencil_minmax {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (κ : SeparatingSaddle U → ℝ)
    (D : Pins U) (ε : Spectral.Noise) :
    let S := (leafStiffness ps ρ ends κ).submatrix
      (Subtype.val : FreeMinimum D → Minimum U) Subtype.val
    let m := fun v : FreeMinimum D => minimumBallMass A v.val ε
    let L := leafSpectrum A ps ρ ends κ D ε
    (∃ e : (FreeMinimum D → ℝ) ≃ₗ[ℝ] pinnedLeafSpace D,
      ∀ x, (e x).val = extendFreeMinimum D x) ∧ S.IsSymm ∧ (∀ v, 0 < m v) ∧
      ∃ (h : L.length = (minima U).card - D.card)
        (e : Module.Basis (Fin L.length) ℝ (FreeMinimum D → ℝ)),
        (∀ i j, (∑ v, m v * e i v * e j v) = if i = j then 1 else 0) ∧
        ∀ k : Fin L.length, S *ᵥ e k = (L.get k) • (fun v => m v * e k v) ∧
          let W := Submodule.span ℝ (e '' {j : Fin L.length | j.val ≤ k.val})
          Module.finrank ℝ W = k.val + 1 ∧ Spectral.pencilSup S m W = L.get k ∧
            Spectral.pencilMinmax S m (k.val + 1) = L.get k := by
  classical
  intro S m L
  have hcoords : ∃ e : (FreeMinimum D → ℝ) ≃ₗ[ℝ] pinnedLeafSpace D,
      ∀ x, (e x).val = extendFreeMinimum D x := by
    let J : Set (Minimum U) := ↑D
    have hJ : (⨅ v ∈ J, LinearMap.ker
        (LinearMap.proj v : (Minimum U → ℝ) →ₗ[ℝ] ℝ)) = pinnedLeafSpace D := by
      rw [pinnedLeafSpace, LinearMap.ker_pi, ← iInf_subtype'']
      rfl
    let e := (LinearMap.iInfKerProjEquiv ℝ (fun _ : Minimum U => ℝ)
      (I := Jᶜ) (J := J) disjoint_compl_left
      (by rw [Set.compl_union_self])).symm.trans (LinearEquiv.ofEq _ _ hJ)
    refine ⟨e, fun x => ?_⟩
    funext v
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      LinearMap.iInfKerProjEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
      LinearMap.codRestrict_apply, LinearMap.pi_apply]
    by_cases hv : v ∈ D
    · rw [dite_eq_right (show v ∉ Jᶜ from not_not_intro hv), LinearMap.zero_apply,
        extendFreeMinimum_apply_of_mem x hv]
    · rw [dite_eq_left (show v ∈ Jᶜ from hv), LinearMap.proj_apply,
        extendFreeMinimum_apply_of_not_mem x hv]
  have hS : S.IsSymm := by
    apply Matrix.IsSymm.submatrix
    let : DecidableEq (LeafEdge ps) := Classical.decEq _
    unfold leafStiffness weightedStiffness
    apply Matrix.isHermitian_iff_isSymm.mp
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul (edgeIncidence _ _)
        (Matrix.isHermitian_diagonal _)
  have hm (v : FreeMinimum D) : 0 < m v := (minimum_ball_volume_mass_pos A v.val ε).2
  refine ⟨hcoords, hS, hm, ?_⟩
  obtain ⟨ν, x, hν, heig, horth, _⟩ := Spectral.generalized_spectral_basis S m hS hm
  obtain ⟨hr, hread⟩ := Spectral.pencil_eigenvalue_eq_of_basis S m hS hm ν x hν heig
  have hlen : L.length = Fintype.card (FreeMinimum D) := by
    change (leafSpectrum A ps ρ ends κ D ε).length = _
    rw [(leaf_forms_eq A ps ρ ends κ D ε 0 0).2.2.2, Multiset.length_sort, hr]
  have hcard : Fintype.card (FreeMinimum D) = (minima U).card - D.card := by
    simp only [FreeMinimum, Fintype.card_subtype_compl, Fintype.card_coe, Minimum]
  let e := x.reindex (finCongr hlen).symm
  have he (j : Fin L.length) : e j = x (Fin.cast hlen j) :=
    x.reindex_apply (finCongr hlen).symm j
  have hreadL (k : Fin L.length) : L.get k = ν (Fin.cast hlen k) := by
    change Spectral.pencilEigenvalue S m hS hm hr (Fin.cast hlen k) = _
    exact hread _
  have heigL (k : Fin L.length) : S *ᵥ e k = L.get k • (fun v => m v * e k v) := by
    rw [he, hreadL]
    exact heig _
  have horthL (i j : Fin L.length) :
      (∑ v, m v * e i v * e j v) = if i = j then 1 else 0 := by
    simp only [he, horth, Fin.cast_inj]
  refine ⟨hlen.trans hcard, e, horthL, fun k => ⟨heigL k, ?_⟩⟩
  let W := Submodule.span ℝ (e '' {j | j.val ≤ k.val})
  have hdim : Module.finrank ℝ W = k.val + 1 := by
    rw [e.linearIndependent.finrank_span_image]
    change (Set.Iic k).ncard = k.val + 1
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Fin.card_Iic]
  have hW : W ≤ Submodule.span ℝ (x '' {j | j ≤ Fin.cast hlen k}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    rw [he]
    exact x.self_mem_span_image.mpr hj
  have hmem : e k ∈ W := e.self_mem_span_image.mpr (show k.val ≤ k.val from le_rfl)
  have hmass (c : FreeMinimum D → ℝ) (hc : c ≠ 0) : 0 < ∑ v, m v * c v ^ 2 := by
    simpa only [star_trivial, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_left_comm] using
      (Matrix.posDef_diagonal_iff.mpr hm).dotProduct_mulVec_pos hc
  have hbound (c : FreeMinimum D → ℝ) (hc : c ∈ W) (hc0 : c ≠ 0) :
      Spectral.pencilRayleigh S m c ≤ L.get k := by
    rw [hreadL]
    apply (div_le_iff₀ (hmass c hc0)).mpr
    exact Spectral.spectral_span_bound S m hS hm ν x hν heig horth
      (Fin.cast hlen k) c (hW hc)
  have hvalue : Spectral.pencilRayleigh S m (e k) = L.get k := by
    have hunit : (∑ v, m v * e k v ^ 2) = 1 := by
      simpa only [pow_two, ← mul_assoc, ite_true] using horthL k k
    unfold Spectral.pencilRayleigh
    rw [heigL, dotProduct_smul]
    have hp : dotProduct (e k) (fun v => m v * e k v) = 1 := by
      rw [dotProduct]
      simpa only [pow_two, mul_left_comm] using hunit
    rw [hp, hunit, smul_eq_mul, mul_one, div_one]
  have hsup : Spectral.pencilSup S m W = L.get k := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨e k, ⟨hmem, e.ne_zero k⟩, hvalue⟩, ?_⟩
    rintro _ ⟨c, ⟨hc, hc0⟩, rfl⟩
    exact hbound c hc hc0
  obtain ⟨hr', hmin⟩ := Spectral.courant_fischer_minmax S m hS hm
  refine ⟨hdim, hsup, ?_⟩
  rw [hreadL]
  exact (hmin (Fin.cast hlen k)).symm.trans (hread (Fin.cast hlen k))

-- The existential length equality counts all minima in the unpinned pencil.
set_option linter.unusedVariables false in
open Classical in
/-- The ungrounded leaf energy vanishes exactly on constants, and the ordered pencil has one
zero eigenvalue followed by positive eigenvalues. -/
theorem leaf_pencil_kernel {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hκ : ∀ z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ z)) ∧ 0 < κ z) :
    let L := leafSpectrum A ps ρ ends κ ∅ ε
    (leafStiffness ps ρ ends κ).PosSemidef ∧
      (∀ a, leafEnergy ps ρ ends κ a = 0 ↔ ∃ t : ℝ, ∀ m, a m = t) ∧
      ∃ h : L.length = (minima U).card, L.count 0 = 1 ∧ (∀ y ∈ L, 0 ≤ y) ∧
        ∀ k : Fin L.length, 0 < k.val → 0 < L.get k := by
  intro L
  let C := leafStiffness ps ρ ends κ
  let I := FreeMinimum (∅ : Pins U)
  let E : I ≃ Minimum U := Equiv.subtypeUnivEquiv (Finset.notMem_empty)
  let S := C.submatrix E E
  let m (v : I) := minimumBallMass A v.val ε
  obtain ⟨hC, hker, _⟩ := weighted_stiffness_connected_kernel
    (leafTail (ps := ps) ρ ends) (leafHead (ps := ps) ρ ends) (fun z => κ z.2.val)
    (fun z => (hκ z.2.val).2) (leaf_graph_connected ps complete ρ ends).2
  have hExtend (x : I → ℝ) : extendFreeMinimum ∅ x = x ∘ E.symm := by
    funext v
    exact extendFreeMinimum_apply_of_not_mem x (Finset.notMem_empty v)
  have hpair (x : I → ℝ) :
      leafEnergy ps ρ ends κ (extendFreeMinimum ∅ x) = dotProduct x (S *ᵥ x) :=
    (leaf_forms_eq A ps ρ ends κ ∅ ε 0 x).2.2.1
  have henergy (a : Minimum U → ℝ) :
      leafEnergy ps ρ ends κ a = dotProduct a (C *ᵥ a) := by
    simpa only [hExtend, S, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, comp_equiv_dotProduct_comp_equiv] using hpair (a ∘ E)
  have hleaf (a : Minimum U → ℝ) :
      leafEnergy ps ρ ends κ a = 0 ↔ ∃ t : ℝ, ∀ v, a v = t := by
    rw [henergy]
    exact hker a
  have hS : S.PosSemidef := hC.submatrix E
  have hconstant (x : I → ℝ) : dotProduct x (S *ᵥ x) = 0 ↔ ∃ t : ℝ, ∀ v, x v = t := by
    rw [← hpair, hleaf, hExtend]
    simp only [Function.comp_apply, E.symm.surjective.forall]
  obtain ⟨_, _, _, hlen, e, horth, heig⟩ := leaf_pencil_minmax A ps ρ ends κ ∅ ε
  have hcard : L.length = (minima U).card := by
    simpa only [Finset.card_empty, Nat.sub_zero] using hlen
  have hquad (k : Fin L.length) : dotProduct (e k) (S *ᵥ e k) = L.get k := by
    have hunit : dotProduct (e k) (fun v => m v * e k v) = 1 := by
      simpa only [dotProduct, m, mul_left_comm, mul_assoc, ite_true] using horth k k
    have hk : S *ᵥ e k = L.get k • (fun v => m v * e k v) := (heig k).1
    rw [hk, dotProduct_smul, hunit, smul_eq_mul, mul_one]
  have hnonneg (k : Fin L.length) : 0 ≤ L.get k := by
    rw [← hquad]
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (e k)
  let : DecidableEq I := Classical.decEq I
  let p := Spectral.pencilPolynomial S m
  have hsort : L = p.roots.sort := (leaf_forms_eq A ps ρ ends κ ∅ ε 0 0).2.2.2
  have hdet : S.det = 0 := by
    have hw : S *ᵥ (fun _ : I => (1 : ℝ)) = 0 := by
      apply hS.dotProduct_mulVec_zero_iff.mp
      rw [star_trivial]
      exact (hconstant _).mpr ⟨1, fun _ => rfl⟩
    exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hw
      (i := E.symm ρ.root) (mem_nonZeroDivisors_of_ne_zero one_ne_zero)
  have hp : p ≠ 0 := by
    intro hp0
    rw [hsort, hp0, Polynomial.roots_zero, Multiset.sort_zero, List.length_nil] at hcard
    exact (Finset.card_pos.mpr ⟨ρ.root.val, ρ.root.property⟩).ne' hcard.symm
  have hroot : 0 ∈ L := by
    rw [hsort, Multiset.mem_sort, Polynomial.mem_roots hp]
    change (Spectral.pencilPolynomial S m).eval 0 = 0
    rw [Spectral.pencilPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    convert hdet using 2
    ext i j
    simp [RingHom.mapMatrix_apply]
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hroot
  have hzero (i : Fin L.length) : L.get i = 0 ↔ i = j := by
    refine ⟨fun hi => ?_, fun h => h ▸ hj⟩
    obtain ⟨a, ha⟩ := (hconstant (e i)).mp ((hquad i).trans hi)
    obtain ⟨b, hb⟩ := (hconstant (e j)).mp ((hquad j).trans hj)
    have hb0 : b ≠ 0 := fun h => e.ne_zero j (funext fun v => (hb v).trans h)
    apply e.linearIndependent.eq_of_smul_apply_eq_smul_apply b a i j hb0
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, ha, hb, mul_comm b a]
  refine ⟨hC, hleaf, hcard, ?_, List.forall_mem_iff_get.mpr hnonneg, ?_⟩
  · have hc := List.count_ofFn L.get (0 : ℝ)
    rw [List.ofFn_get] at hc
    rw [hc]
    have hf : (Finset.univ.filter fun i => L.get i = 0) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hzero]
    rw [hf, Finset.card_singleton]
  · have hmono : Monotone L.get := by
      rw [hsort]
      exact (Multiset.pairwise_sort _ (· ≤ ·)).sortedLE.monotone_get
    let first : Fin L.length := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    have hfirst : L.get first = 0 :=
      le_antisymm ((hmono (show first ≤ j from Nat.zero_le _)).trans_eq hj) (hnonneg first)
    have hjfirst : j = first := ((hzero first).mp hfirst).symm
    intro k hk
    exact lt_of_le_of_ne (hnonneg k) fun hz =>
      hk.ne' (congrArg Fin.val (((hzero k).mp hz.symm).trans hjfirst))

end EyringKramer.Multiwell.Hierarchy

end
