/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.GroundedEnergy

import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.ConductanceExpansion
import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.LocalSaddle.FrameTransport
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Network.LeadingWeights

/-!
# Uniform bounds for the exact network energy

The order-zero local expansion compares the normalized conductance to its leading weight.
The finite network inherits this comparison, including the coercivity and capacity bounds.
-/

public section

open Set Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Network

private theorem normalized_edge_comparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (z : ↥G.E) (κ : Ioc (0 : ℝ) 1 → ℝ)
    (hκ : ∀ ε, IsSaddleConductance (N.box z.val) ε (κ ε)) :
    let K := fun (ε : Ioc (0 : ℝ) 1) => (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
    ∃ δ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ →
      (1 / 2 : ℝ) * saddleLeading z.val ≤ κ ε / K ε ∧
        κ ε / K ε ≤ (3 / 2 : ℝ) * saddleLeading z.val := by
  intro K
  obtain ⟨F, k, hk, hexp⟩ :=
    LocalSaddle.conductance_expansion (N.box z.val) A (N.avoids_balls z.val)
  obtain ⟨p, hp⟩ := (LocalSaddle.canonical_corrector_transport F).1
  obtain ⟨C, δ, hδ, herror⟩ := hexp p hp 0
  have hC : 0 < |C| + 1 := by positivity
  have hg := saddle_leading_pos G z
  refine ⟨min δ ((saddleLeading z.val / 2) / (|C| + 1)),
    lt_min hδ (div_pos (half_pos hg) hC), fun ε hε => ?_⟩
  have heq : k ε = κ ε :=
    (LocalSaddle.conductance_exists_unique (N.box z.val) ε).1.unique (hk ε) (hκ ε)
  have hbound : |κ ε / K ε - saddleLeading z.val| ≤ C * (ε : ℝ) := by
    simpa only [heq, Nat.zero_add, Finset.sum_range_one,
      (LocalSaddle.saddle_series_coefficient_formula F p hp).1, pow_zero, pow_one, mul_one]
      using herror ε (hε.trans (min_le_left _ _))
  have hsmall : (ε : ℝ) * (|C| + 1) ≤ saddleLeading z.val / 2 :=
    (le_div_iff₀ hC).mp (hε.trans (min_le_right _ _))
  have habs : |κ ε / K ε - saddleLeading z.val| ≤ saddleLeading z.val / 2 :=
    hbound.trans ((mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
      ε.property.1.le).trans (by simpa only [mul_comm] using hsmall))
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  constructor
  · linarith only [hl]
  · linarith only [hu]

/-- At small noise, the exact grounded form is uniformly comparable to the leading form
after normalization. Its affine minimum has the same scale as the conductances. -/
theorem exact_network_energy_uniform_comparison {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (_hκ : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let K := fun (ε : Ioc (0 : ℝ) 1) => (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
    ∃ a b m a' b' ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < a' ∧ 0 < b' ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        (∀ c : I → ℝ,
          a * networkEnergy G P.D g₀ c ≤ networkEnergy G P.D (κ ε) c / K ε ∧
          networkEnergy G P.D (κ ε) c / K ε ≤ b * networkEnergy G P.D g₀ c ∧
          m * ‖c‖ ^ 2 ≤ networkEnergy G P.D (κ ε) c / K ε) ∧
        (∀ cStar : I → ℝ, cStar P.u = 1 →
          (∀ c : I → ℝ, c P.u = 1 →
            networkEnergy G P.D (κ ε) cStar ≤ networkEnergy G P.D (κ ε) c) →
          a' * K ε ≤ networkEnergy G P.D (κ ε) cStar ∧
            networkEnergy G P.D (κ ε) cStar ≤ b' * K ε) := by
  classical
  intro I g₀ K
  have hg : ∀ z, 0 < g₀ z := saddle_leading_pos G
  choose δ hδ hweight using fun z =>
    normalized_edge_comparison N z (fun ε => κ ε z) (fun ε => _hκ ε z)
  let thresholds : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hthresholds : thresholds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε₀ := thresholds.inf' hthresholds id
  have hε₀ : 0 < ε₀ := by
    apply (Finset.lt_inf'_iff (s := thresholds) (f := id) hthresholds).mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr
      exact hδ z
  have hthreshold (z : ↥G.E) : ε₀ ≤ δ z :=
    Finset.inf'_le id <|
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ z))
  have hpos := (grounded_laplacian_posDef G P.D P.targets_subset P.targets_nonempty g₀ hg).2.1
  let M := groundedLaplacian G P.D g₀
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  obtain ⟨m, hm, hphase⟩ :=
    exists_pos_mul_norm_sq_le_quadraticPhase (M.submatrix e e) (hpos.submatrix e.injective)
  have hcoercive (c : I → ℝ) :
      m * ‖c‖ ^ 2 ≤ (1 / 2 : ℝ) * networkEnergy G P.D g₀ c := by
    let x : EuclideanSpace ℝ (Fin (Fintype.card I)) := WithLp.toLp 2 (c ∘ e)
    have hnorm : ‖c‖ ≤ ‖x‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      intro i
      simpa only [x, Function.comp_apply, Equiv.apply_symm_apply] using
        PiLp.norm_apply_le x (e.symm i)
    have hx : quadraticPhase (M.submatrix e e) x = (1 / 2 : ℝ) * networkEnergy G P.D g₀ c := by
      rw [quadraticPhase_eq_dotProduct]
      change ((c ∘ e) ⬝ᵥ M.submatrix e e *ᵥ (c ∘ e)) / 2 = _
      rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id,
        comp_equiv_dotProduct_comp_equiv, ← groundedEdgeForm_eq_dotProduct_mulVec]
      change networkEnergy G P.D g₀ c / 2 = _
      ring
    rw [← hx]
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg c) (norm_nonneg x)).2 hnorm)
      hm.le).trans (hphase x)
  obtain ⟨c₀, hc₀, hmin₀, _, _, _, hE₀⟩ :=
    exists_unique_network_committor G P.D P.targets_subset P.targets_nonempty P.u g₀ hg
  refine ⟨1 / 2, 3 / 2, m, (1 / 2) * networkEnergy G P.D g₀ c₀,
    (3 / 2) * networkEnergy G P.D g₀ c₀, ε₀,
    by norm_num, by norm_num, hm, mul_pos (by norm_num) hE₀,
    mul_pos (by norm_num) hE₀, hε₀, fun ε hε => ?_⟩
  have hK : 0 < K ε :=
    mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hcompare (c : I → ℝ) :
      (1 / 2 : ℝ) * networkEnergy G P.D g₀ c ≤ networkEnergy G P.D (κ ε) c / K ε ∧
      networkEnergy G P.D (κ ε) c / K ε ≤ (3 / 2 : ℝ) * networkEnergy G P.D g₀ c := by
    simp only [networkEnergy_eq_sum, Finset.mul_sum, Finset.sum_div]
    constructor
    · apply Finset.sum_le_sum
      intro z _
      rw [← mul_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (hweight z ε (hε.trans (hthreshold z))).1 (sq_nonneg _)
    · apply Finset.sum_le_sum
      intro z _
      rw [← mul_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (hweight z ε (hε.trans (hthreshold z))).2 (sq_nonneg _)
  refine ⟨fun c => ⟨(hcompare c).1, (hcompare c).2, (hcoercive c).trans (hcompare c).1⟩, ?_⟩
  intro cStar hcStar hmin
  constructor
  · apply (le_div_iff₀ hK).mp
    exact (mul_le_mul_of_nonneg_left (hmin₀ cStar hcStar) (by norm_num)).trans (hcompare cStar).1
  · exact (hmin c₀ hc₀).trans ((div_le_iff₀ hK).mp (hcompare c₀).2)

end EyringKramer.Multiwell.Network

end
