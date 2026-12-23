/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum

/-! # Zero multiplicity of a reduced merger pencil -/

public section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
private theorem count_zero_of_finrank_le_one {I : Type*} [Fintype I]
    (S : Matrix I I ℝ) (m : I → ℝ) (hS : S.IsSymm) (hm : ∀ i, 0 < m i)
    (hsmall : Module.finrank ℝ (LinearMap.ker S.mulVecLin) ≤ 1) :
    (Spectral.pencilPolynomial S m).roots.count 0 =
      Module.finrank ℝ (LinearMap.ker S.mulVecLin) := by
  let : DecidableEq I := Classical.decEq I
  let p := Spectral.pencilPolynomial S m
  obtain ⟨_, hcard, _, _, _, _⟩ := symmetric_pencil_roots S m hS hm
  have heval : p.eval 0 = S.det := by
    change (Polynomial.evalRingHom 0) (Spectral.pencilPolynomial S m) = _
    rw [Spectral.pencilPolynomial, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hdet : S.det ≠ 0 ↔ Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
    change S.det ≠ 0 ↔ Function.Injective S.mulVec
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_cases hzero : Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 0
  · rw [hzero, Multiset.count_eq_zero]
    intro hmem
    exact hdet.mpr hzero (heval ▸ Polynomial.isRoot_of_mem_roots hmem)
  · have hone : Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 1 := by omega
    have hne : p ≠ 0 := by
      intro hp
      have hempty : Fintype.card I = 0 := by simpa [p, hp] using hcard.symm
      have : IsEmpty I := Fintype.card_eq_zero_iff.mp hempty
      exact hzero (Module.finrank_eq_zero_of_subsingleton ℝ _)
    have hmem : (0 : ℝ) ∈ p.roots := (Polynomial.mem_roots hne).mpr (by
      change p.eval 0 = 0
      exact heval.trans (not_ne_iff.mp (mt hdet.mp hzero)))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Multiset.mem_sort (· ≤ ·)).mpr hmem)
    let k : Fin (Fintype.card I) := ⟨j.val, by
      simpa only [Multiset.length_sort, p, hcard] using j.isLt⟩
    have hk : Spectral.pencilEigenvalue S m hS hm hcard k = 0 := hj
    have hs := (Spectral.pencil_simple_index S m hS hm hcard k).2
    rw [hk, zero_smul, sub_zero, ← Polynomial.count_roots] at hs
    exact (hs.mpr hone).trans hone.symm

open Classical in
/-- A reduced group has a simple zero precisely when its constant mode is free. -/
theorem reduced_pencil_count_zero {d : ℕ} {U : MorsePotential d}
    (D : Pins U) (P : Merger U) (b : Bottom D P)
    (S : Matrix (ActiveChild D P b) (ActiveChild D P b) ℝ) (m : ActiveChild D P b → ℝ)
    (hS : S.IsSymm) (hm : ∀ i, 0 < m i)
    (hker : ∀ x, S *ᵥ x = 0 ↔
      if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0) :
    (Spectral.pencilPolynomial S m).roots.count 0 =
      (if groundChildren D P b = ∅ then 1 else 0) := by
  have hdim : Module.finrank ℝ (LinearMap.ker S.mulVecLin) =
      (if groundChildren D P b = ∅ then 1 else 0) := by
    split_ifs with hG
    · let c : ℝ →ₗ[ℝ] (ActiveChild D P b → ℝ) := LinearMap.const
      have hrange : LinearMap.ker S.mulVecLin = LinearMap.range c := by
        ext x
        rw [LinearMap.mem_ker, mulVecLin_apply, hker, ite_eq_left hG, LinearMap.mem_range]
        exact exists_congr fun t => ⟨fun h => funext fun i => (h i).symm,
          fun h i => (congrFun h i).symm⟩
      obtain ⟨v, hv⟩ := (available_children_partition D P b).1
      have hinj : Function.Injective c := fun _ _ h => congrFun h ⟨v, hv⟩
      rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    · have hinj : Function.Injective S.mulVecLin := by
        apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        simpa only [ite_eq_right hG] using (hker x).mp hx
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hsmall : Module.finrank ℝ (LinearMap.ker S.mulVecLin) ≤ 1 := by
    rw [hdim]
    split_ifs <;> decide
  exact (count_zero_of_finrank_le_one S m hS hm hsmall).trans hdim

end EyringKramer.Multiwell.Hierarchy

end
