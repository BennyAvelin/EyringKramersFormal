/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.GroundedEnergy

import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
import EyringKramer.Multiwell.Network.GroundedForm
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.UnitInterval

/-! # The network committor -/

public section

open Set Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Network

/-- The grounded network energy has a unique minimizer with starting value one. It takes
values in the unit interval, is stationary under variations vanishing at the start, and
has positive energy. -/
theorem exists_unique_network_committor {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (_hDV : D ⊆ G.V) (_hD : D.Nonempty) (u : {v : ↥G.V // v.val ∉ D})
    (g : ↥G.E → ℝ) (_hg : ∀ z, 0 < g z) :
    ∃ cStar : {v : ↥G.V // v.val ∉ D} → ℝ,
      cStar u = 1 ∧
        (∀ c, c u = 1 → networkEnergy G D g cStar ≤ networkEnergy G D g c) ∧
        (∀ c, c u = 1 → networkEnergy G D g c = networkEnergy G D g cStar → c = cStar) ∧
        (∀ v, cStar v ∈ Icc (0 : ℝ) 1) ∧
        (∀ a, a u = 0 → groundedEdgeForm G D g cStar a = 0) ∧
        0 < networkEnergy G D g cStar := by
  classical
  let I := {v : ↥G.V // v.val ∉ D}
  let C := groundedLaplacian G D g
  obtain ⟨hzero, hC, hdet⟩ := grounded_laplacian_posDef G D _hDV _hD g _hg
  let K := groundedGreen G D g hdet
  let δ := K u u
  have hK : K.PosDef := hC.inv
  have hδ : 0 < δ := hK.diag_pos
  let e : I → ℝ := Pi.single u 1
  let cStar : I → ℝ := δ⁻¹ • (K *ᵥ e)
  have hstart : cStar u = 1 := by
    change δ⁻¹ * (K *ᵥ Pi.single u 1) u = 1
    rw [mulVec_single_one, col_apply]
    exact inv_mul_cancel₀ hδ.ne'
  have hCK : C * K = 1 := mul_nonsing_inv _ hdet
  have hmul : C *ᵥ cStar = δ⁻¹ • e := by
    change C *ᵥ (δ⁻¹ • (K *ᵥ e)) = _
    rw [mulVec_smul, mulVec_mulVec, hCK, one_mulVec]
  have hpair (c : I → ℝ) : dotProduct c (C *ᵥ cStar) = δ⁻¹ * c u := by
    rw [hmul, dotProduct_smul]
    change δ⁻¹ * dotProduct c (Pi.single u 1) = _
    rw [dotProduct_single_one]
  have hsymm : C.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian
  have henergy (c : I → ℝ) : networkEnergy G D g c = dotProduct c (C *ᵥ c) :=
    groundedEdgeForm_eq_dotProduct_mulVec G D g c c
  have hsplit (c : I → ℝ) (hc : c u = 1) :
      networkEnergy G D g c =
        networkEnergy G D g cStar + networkEnergy G D g (c - cStar) := by
    simp only [henergy, mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hsymm.dotProduct_mulVec_comm (x := cStar) (y := c), hpair c, hpair cStar, hc, hstart]
    ring
  have hmin (c : I → ℝ) (hc : c u = 1) :
      networkEnergy G D g cStar ≤ networkEnergy G D g c := by
    rw [hsplit c hc, henergy (c - cStar)]
    exact le_add_of_nonneg_right (by
      simpa only [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg (c - cStar))
  have hunique (c : I → ℝ) (hc : c u = 1)
      (heq : networkEnergy G D g c = networkEnergy G D g cStar) : c = cStar := by
    apply sub_eq_zero.mp
    apply hzero
    rw [hsplit c hc] at heq
    exact add_left_cancel (heq.trans (add_zero _).symm)
  refine ⟨cStar, hstart, hmin, hunique, ?_, ?_, ?_⟩
  · -- Clipping commutes with the zero extension used in the edge differences.
    let clip := projIcc (0 : ℝ) 1 zero_le_one
    let clipped (v : I) : ℝ := clip (cStar v)
    have hclipped : clipped u = 1 := by
      change (clip (cStar u) : ℝ) = 1
      rw [hstart]
      exact congrArg Subtype.val (projIcc_right zero_le_one)
    let extend (c : I → ℝ) (x : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
      ∑ v : I, if v.val.val = x then c v else 0
    have hextend (x : Set (EuclideanSpace ℝ (Fin d))) :
        extend clipped x = (clip (extend cStar x) : ℝ) := by
      dsimp only [extend]
      by_cases hx : ∃ v : I, v.val.val = x
      · obtain ⟨v, hv⟩ := hx
        have hsum (f : I → ℝ) : (∑ w : I, if w.val.val = x then f w else 0) = f v := by
          rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
          · exact ite_eq_left hv
          · intro w _ hw
            exact ite_eq_right (fun h => hw (Subtype.ext (Subtype.ext (h.trans hv.symm))))
        rw [hsum clipped, hsum cStar]
      · have hnot (v : I) : v.val.val ≠ x := fun h => hx ⟨v, h⟩
        simp only [hnot, ite_false, Finset.sum_const_zero]
        exact (congrArg Subtype.val (projIcc_left zero_le_one)).symm
    have hclip_le : networkEnergy G D g clipped ≤ networkEnergy G D g cStar := by
      simp only [networkEnergy_eq_sum]
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (_hg z).le
      change |extend clipped (G.head z.val) - extend clipped (G.tail z.val)| ≤
        |extend cStar (G.head z.val) - extend cStar (G.tail z.val)|
      rw [hextend, hextend]
      exact abs_projIcc_sub_projIcc zero_le_one
    have hclip_eq := hunique clipped hclipped (le_antisymm hclip_le (hmin clipped hclipped))
    intro v
    rw [← hclip_eq]
    exact (clip (cStar v)).property
  · intro a ha
    rw [groundedEdgeForm_eq_dotProduct_mulVec, hsymm.dotProduct_mulVec_comm, hpair, ha, mul_zero]
  · rw [henergy, hpair, hstart, mul_one]
    exact inv_pos.mpr hδ

/-- The energy splits at any constrained network minimizer along the difference variation. -/
theorem network_energy_eq_min_add {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (u : {v : ↥G.V // v.val ∉ D}) (g : ↥G.E → ℝ)
    (cStar : {v : ↥G.V // v.val ∉ D} → ℝ) (_huStar : cStar u = 1)
    (_hmin : ∀ f : {v : ↥G.V // v.val ∉ D} → ℝ, f u = 1 →
      networkEnergy G D g cStar ≤ networkEnergy G D g f)
    (c : {v : ↥G.V // v.val ∉ D} → ℝ) (_hu : c u = 1) :
    networkEnergy G D g c = networkEnergy G D g cStar +
      networkEnergy G D g (c - cStar) := by
  classical
  let a := c - cStar
  let C := groundedLaplacian G D g
  let b := dotProduct cStar (C *ᵥ a) + dotProduct a (C *ᵥ cStar)
  have ha : a u = 0 := by
    change c u - cStar u = 0
    rw [_hu, _huStar, sub_self]
  have henergy (f : {v : ↥G.V // v.val ∉ D} → ℝ) :
      networkEnergy G D g f = dotProduct f (C *ᵥ f) :=
    groundedEdgeForm_eq_dotProduct_mulVec G D g f f
  have hexpand (t : ℝ) : networkEnergy G D g (cStar + t • a) =
      networkEnergy G D g cStar + b * t + networkEnergy G D g a * (t * t) := by
    dsimp only [b]
    simp only [henergy, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hquad : ∀ t : ℝ, 0 ≤ networkEnergy G D g a * (t * t) + b * t + 0 := by
    intro t
    have ht : (cStar + t • a) u = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, mul_zero, add_zero,
        _huStar]
    have h := _hmin _ ht
    rw [hexpand] at h
    linarith only [h]
  have hb := discrim_le_zero hquad
  simp only [discrim, mul_zero, sub_zero, sq_nonpos_iff] at hb
  have hc : cStar + (1 : ℝ) • a = c := by
    rw [one_smul]
    dsimp only [a]
    abel
  simpa only [hc, hb, zero_mul, add_zero, one_mul, mul_one] using hexpand 1

end EyringKramer.Multiwell.Network

end
