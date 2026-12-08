/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.NetworkTimeCoeff
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.Network.Normalization

import EyringKramer.Multiwell.Mass.LeadingMass
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Network.LeadingWeights
import Mathlib.Topology.UnitInterval

/-! # The leading Green row and the network committor -/

public section

open Set Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Network

/-- The starting row of the leading Green matrix is the network committor divided by its
positive energy. In particular, its entries are nonnegative and its diagonal is positive. -/
theorem leading_green_row_eq_committor {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    ∃ (h₀ : IsUnit (groundedLaplacian G P.D g₀).det) (c₀ : I → ℝ),
      let G₀ := groundedGreen G P.D g₀ h₀
      let k₀ := networkEnergy G P.D g₀ c₀
      c₀ P.u = 1 ∧ (∀ c : I → ℝ, c P.u = 1 → k₀ ≤ networkEnergy G P.D g₀ c) ∧
        (∀ v, c₀ v ∈ Icc (0 : ℝ) 1) ∧ 0 < k₀ ∧
        (∀ v, G₀ P.u v = c₀ v / k₀ ∧ 0 ≤ G₀ P.u v) ∧
        G₀ P.u P.u = 1 / k₀ ∧ 0 < G₀ P.u P.u := by
  classical
  intro I g₀
  let C := groundedLaplacian G P.D g₀
  have hg (z : ↥G.E) : 0 < g₀ z := saddle_leading_pos G z
  obtain ⟨hzero, hC, h₀⟩ := grounded_laplacian_posDef G P.D
    P.targets_subset P.targets_nonempty g₀ hg
  let G₀ := groundedGreen G P.D g₀ h₀
  let δ := G₀ P.u P.u
  have hG₀ : G₀.PosDef := hC.inv
  have hδ : 0 < δ := hG₀.diag_pos
  have hGsymm := isHermitian_iff_isSymm.mp hG₀.isHermitian
  let e : I → ℝ := Pi.single P.u 1
  let c₀ : I → ℝ := δ⁻¹ • (G₀ *ᵥ e)
  have hentry (v : I) : c₀ v = δ⁻¹ * G₀ P.u v := by
    change δ⁻¹ * (G₀ *ᵥ Pi.single P.u 1) v = _
    rw [mulVec_single_one, col_apply, hGsymm.apply]
  have hc₀ : c₀ P.u = 1 := (hentry P.u).trans (inv_mul_cancel₀ hδ.ne')
  have hCG : C * G₀ = 1 := mul_nonsing_inv _ h₀
  have hstat : C *ᵥ c₀ = δ⁻¹ • e := by
    change C *ᵥ (δ⁻¹ • (G₀ *ᵥ e)) = _
    rw [mulVec_smul, mulVec_mulVec, hCG, one_mulVec]
  have hpair (c : I → ℝ) : dotProduct c (C *ᵥ c₀) = δ⁻¹ * c P.u := by
    rw [hstat, dotProduct_smul]
    change δ⁻¹ * dotProduct c (Pi.single P.u 1) = _
    rw [dotProduct_single_one]
  have henergy (c : I → ℝ) : networkEnergy G P.D g₀ c = dotProduct c (C *ᵥ c) :=
    groundedEdgeForm_eq_dotProduct_mulVec G P.D g₀ c c
  have hk : networkEnergy G P.D g₀ c₀ = δ⁻¹ := by
    rw [henergy, hpair, hc₀, mul_one]
  have hsplit (c : I → ℝ) (hc : c P.u = 1) :
      networkEnergy G P.D g₀ c =
        networkEnergy G P.D g₀ c₀ + networkEnergy G P.D g₀ (c - c₀) := by
    have hCsymm : C.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian
    simp only [henergy, mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hCsymm.dotProduct_mulVec_comm (x := c₀) (y := c), hpair c, hpair c₀, hc, hc₀]
    ring
  have hnonneg (c : I → ℝ) : 0 ≤ networkEnergy G P.D g₀ c := by
    rw [networkEnergy_eq_sum]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hg z).le (sq_nonneg _)
  have hmin (c : I → ℝ) (hc : c P.u = 1) :
      networkEnergy G P.D g₀ c₀ ≤ networkEnergy G P.D g₀ c := by
    rw [hsplit c hc]
    exact le_add_of_nonneg_right (hnonneg _)
  -- The interval projection preserves zero extension and contracts each edge difference.
  let clip := projIcc (0 : ℝ) 1 zero_le_one
  let clipped (v : I) : ℝ := clip (c₀ v)
  have hclipped : clipped P.u = 1 := by
    change (clip (c₀ P.u) : ℝ) = 1
    rw [hc₀]
    exact congrArg Subtype.val (projIcc_right zero_le_one)
  let extend (c : I → ℝ) (a : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
    ∑ v : I, if v.val.val = a then c v else 0
  have hext (a : Set (EuclideanSpace ℝ (Fin d))) :
      extend clipped a = (clip (extend c₀ a) : ℝ) := by
    dsimp only [extend]
    by_cases ha : ∃ v : I, v.val.val = a
    · obtain ⟨v, hv⟩ := ha
      have hsum (f : I → ℝ) : (∑ w : I, if w.val.val = a then f w else 0) = f v := by
        rw [Finset.sum_eq_single v]
        · simp only [hv, ite_true]
        · intro w _ hw
          exact ite_eq_right (fun h => hw (Subtype.ext (Subtype.ext (h.trans hv.symm))))
        · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
      rw [hsum clipped, hsum c₀]
    · have hnot (v : I) : v.val.val ≠ a := fun h => ha ⟨v, h⟩
      simp only [hnot, ite_false, Finset.sum_const_zero]
      exact (congrArg Subtype.val (projIcc_left zero_le_one)).symm
  have hclip_le : networkEnergy G P.D g₀ clipped ≤ networkEnergy G P.D g₀ c₀ := by
    simp only [networkEnergy_eq_sum]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hg z).le
    apply sq_le_sq.mpr
    change |extend clipped (G.head z.val) - extend clipped (G.tail z.val)| ≤
      |extend c₀ (G.head z.val) - extend c₀ (G.tail z.val)|
    rw [hext, hext]
    exact abs_projIcc_sub_projIcc zero_le_one
  have hclip_eq : clipped = c₀ := by
    apply sub_eq_zero.mp
    apply hzero
    rw [hsplit clipped hclipped] at hclip_le
    exact le_antisymm (nonpos_of_add_le_right hclip_le) (hnonneg _)
  have hrange (v : I) : c₀ v ∈ Icc (0 : ℝ) 1 := by
    rw [← hclip_eq]
    exact (clip (c₀ v)).property
  have hkpos : 0 < networkEnergy G P.D g₀ c₀ := hk.symm ▸ inv_pos.mpr hδ
  have hrow (v : I) : G₀ P.u v = c₀ v / networkEnergy G P.D g₀ c₀ := by
    rw [hk, hentry, mul_div_cancel_left₀ _ (inv_ne_zero hδ.ne')]
  refine ⟨h₀, c₀, hc₀, hmin, hrange, hkpos, ?_, ?_, hδ⟩
  · intro v
    refine ⟨hrow v, ?_⟩
    change 0 ≤ G₀ P.u v
    rw [hrow]
    exact div_nonneg (hrange v).1 hkpos.le
  · exact (hrow P.u).trans (congrArg (· / _) hc₀)

/-- The zeroth network time coefficient is the Green matrix applied to the leading mass.
Its starting entry is positive because the starting summand is positive. -/
theorem network_time_coeff_zero_eq_and_pos {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (h₀ : IsUnit (groundedLaplacian G P.D (fun z => saddleLeading z.val)).det) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let hv (v : I) := G.vertex_cluster v.val.val v.val.property
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let G₀ := groundedGreen G P.D g₀ h₀
    let M₀ (v : I) := clusterMassLeading A P.h (hv v)
    let t₀ := G₀ *ᵥ M₀
    0 < t₀ P.u ∧
      ∀ (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : ∀ z : ↥G.E, SaddleFrame z.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z)),
        let b (z : ↥G.E) (n : ℕ) := capCoeff (F z).data (p z) (hp z) n
        let C := networkMatrixCoeff G P.D g₀ b
        let M (n : ℕ) (v : I) := clusterMassCoeff A P.h (hv v) Q n
        networkTimeCoeff G₀ C M 0 = t₀ := by
  classical
  intro I hv g₀ G₀ M₀ t₀
  constructor
  · obtain ⟨_, _, _, _, _, _, hrow, _, hdiag⟩ := leading_green_row_eq_committor P
    have hmass (v : I) : 0 ≤ M₀ v := by
      dsimp only [M₀, clusterMassLeading]
      refine Finset.sum_nonneg fun m _ => ?_
      unfold minimumMassLeading
      exact div_nonneg (Real.rpow_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) _)
        (Real.sqrt_nonneg _)
    change 0 < (G₀ *ᵥ M₀) P.u
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (hrow v).2 (hmass v))
      ⟨P.u, Finset.mem_univ _, mul_pos hdiag (Mass.starting_cluster_massLeading_pos P)⟩
  · intro Q F p hp b C M
    have hM : M 0 = M₀ := funext (Mass.clusterMassCoeff_zero P Q)
    change networkTimeCoeff G₀ C M 0 = G₀ *ᵥ M₀
    rw [networkTimeCoeff]
    simp only [Finset.sum_of_isEmpty, sub_zero, hM]

end EyringKramer.Multiwell.Network

end
