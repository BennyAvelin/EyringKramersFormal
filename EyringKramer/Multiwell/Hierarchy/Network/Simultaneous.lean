/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
import EyringKramer.Multiwell.Hierarchy.Network.RelativeEnergy
import EyringKramer.Multiwell.Hierarchy.Network.RelativeMass
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Simultaneous comparison of leaf and group forms -/

public section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The summed leaf lift preserves both forms up to a common exponential relative error. -/
theorem group_sum_simultaneous_comparison {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ → ∀ x : GroupSum A D ps ε,
        let a := extendFreeMinimum D (sumLeafLift A D ps ε (κ ε) (hR ε D) x)
        let p := sumGroupMass A D ps ε x
        let e := sumGroupEnergy A D ps ε (κ ε) (hR ε D) x
        |leafMassPair A ε a a - p| ≤ C * Real.exp (-c / ε) * p ∧
          |leafEnergy ps ρ ends (κ ε) a - e| ≤ C * Real.exp (-c / ε) * e := by
  obtain ⟨Cm, cm, δm, hCm, hcm, hδm, hδm_one, hmass⟩ :=
    group_sum_leaf_mass_comparison A B κ hκ hR ps complete
  obtain ⟨Ce, ce, δe, hCe, hce, hδe, _, hancestor⟩ :=
    ancestor_edge_field_bounds A B κ hκ hR ps complete ρ ends
  let C := max Cm (3 * Ce)
  let c := min cm ce
  -- The third bound makes the relative error in the field norm at most one.
  let δ := min δm (min δe (ce / Ce))
  have hC : 0 < C := hCm.trans_le (le_max_left _ _)
  refine ⟨C, c, δ, hC, lt_min hcm hce,
    lt_min hδm (lt_min hδe (div_pos hce hCe)), (min_le_left _ _).trans hδm_one, ?_⟩
  intro D ε hε x a p e
  have hεm : (ε : ℝ) ≤ δm := hε.trans (min_le_left _ _)
  have hεe : (ε : ℝ) ≤ δe := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall : (ε : ℝ) ≤ ce / Ce :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hExp {b : ℝ} (hb : c ≤ b) : Real.exp (-b / ε) ≤ Real.exp (-c / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hb) ε.property.1.le)
  constructor
  · have hm : |leafMassPair A ε a a - p| ≤ Cm * Real.exp (-cm / ε) * p :=
      (hmass D ε hεm).2 x
    have hp : 0 ≤ p := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hm)
      (mul_pos hCm (Real.exp_pos _))
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (hExp (min_le_left _ _)) (Real.exp_pos _).le hC.le) hp)
  · let η := Ce * Real.exp (-ce / ε)
    have hη : η ≤ 1 := by
      have hratio : Ce ≤ ce / (ε : ℝ) :=
        (le_div_iff₀ ε.property.1).mpr
          (by simpa only [mul_comm] using (le_div_iff₀ hCe).mp hεsmall)
      have hexp : Ce ≤ Real.exp (ce / (ε : ℝ)) := by
        linarith only [hratio, Real.add_one_le_exp (ce / (ε : ℝ))]
      dsimp only [η]
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hexp
    let field (z : LeafEdge ps) :=
      mergerLeafField ρ z.1.val (ends z.1.val) (κ ε) a z.2
    let ownField (z : LeafEdge ps) :=
      ownMergerField A D ps ε (κ ε) (hR ε D) ends x z.1 z.2
    let u : EuclideanSpace ℝ (LeafEdge ps) := WithLp.toLp 2 field
    let v : EuclideanSpace ℝ (LeafEdge ps) := WithLp.toLp 2 ownField
    have norm_sq (w : EuclideanSpace ℝ (LeafEdge ps)) :
        ‖w‖ ^ 2 = ∑ P : ↥ps, ∑ z : MergerEdge P.val, w ⟨P, z⟩ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, LeafEdge, Fintype.sum_sigma]
    have hu : ‖u‖ ^ 2 = leafEnergy ps ρ ends (κ ε) a := by
      rw [norm_sq, leafEnergy,
        ← Finset.sum_coe_sort ps (fun P => mergerLeafEnergy ρ P (ends P) (κ ε) a)]
      simp only [mergerLeafEnergy]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun z _ => ?_
      change (mergerLeafField ρ P.val (ends P.val) (κ ε) a z) ^ 2 = _
      rw [mergerLeafField, mul_pow, Real.sq_sqrt (hκ ε z.val).2.le]
    have hv : ‖v‖ ^ 2 = e := by
      rw [norm_sq]
      exact (own_merger_field_norm_sq A B κ hκ hR ps ρ ends D ε).2.2 x
    have herr : ‖u - v‖ ≤ η * ‖v‖ := by
      have h := (hancestor D ε hεe).2 x
      change Real.sqrt (∑ P : ↥ps, ∑ z : MergerEdge P.val,
        (field ⟨P, z⟩ - ownField ⟨P, z⟩) ^ 2) ≤ η * Real.sqrt e at h
      rw [← hv, Real.sqrt_sq (norm_nonneg v)] at h
      rw [← Real.sqrt_sq (norm_nonneg (u - v)), norm_sq]
      exact h
    have hdiff : |‖u‖ - ‖v‖| ≤ η * ‖v‖ :=
      (abs_norm_sub_norm_le u v).trans herr
    have hsum : ‖u‖ + ‖v‖ ≤ 3 * ‖v‖ := by
      have hupper := (le_abs_self (‖u‖ - ‖v‖)).trans hdiff
      have hsmall := mul_le_mul_of_nonneg_right hη (norm_nonneg v)
      linarith only [hupper, hsmall]
    have hcoeff : (3 * Ce) * Real.exp (-ce / ε) ≤ C * Real.exp (-c / ε) :=
      mul_le_mul (le_max_right _ _) (hExp (min_le_right _ _)) (Real.exp_pos _).le hC.le
    calc
      |leafEnergy ps ρ ends (κ ε) a - e| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
        rw [← hu, ← hv, sq_sub_sq, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      _ ≤ (η * ‖v‖) * (3 * ‖v‖) :=
        mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (mul_pos hCe (Real.exp_pos _)).le (norm_nonneg _))
      _ = ((3 * Ce) * Real.exp (-ce / ε)) * e := by
        rw [← hv]
        dsimp only [η]
        ring
      _ ≤ C * Real.exp (-c / ε) * e :=
        mul_le_mul_of_nonneg_right hcoeff (hv ▸ sq_nonneg ‖v‖)

end EyringKramer.Multiwell.Hierarchy
