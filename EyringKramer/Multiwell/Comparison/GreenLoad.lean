/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.GroundedEnergy

import EyringKramer.Multiwell.Comparison.GreenRow
import EyringKramer.Multiwell.Comparison.StartingMass
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Mass.ClusterExpansion
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.Network.ExactEnergy

/-! # Positivity and size of the exact network load -/

public section

open Matrix MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

/-- The starting Green load is the committor-weighted mass divided by the network
capacity. It is positive and has exponential scale `exp ((H - h) / ε)`. -/
theorem green_load_pos_and_comparable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hdet : ∀ ε, IsUnit (groundedLaplacian G P.D (κ ε)).det)
    (cstar : Ioc (0 : ℝ) 1 → {v : ↥G.V // v.val ∉ P.D} → ℝ)
    (hu : ∀ ε, cstar ε P.u = 1)
    (hmin : ∀ ε (w : {v : ↥G.V // v.val ∉ P.D} → ℝ), w P.u = 1 →
      networkEnergy G P.D (κ ε) (cstar ε) ≤ networkEnergy G P.D (κ ε) w) :
    (∀ ε : Ioc (0 : ℝ) 1,
      let S := (groundedGreen G P.D (κ ε) (hdet ε) *ᵥ
        (fun v => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)) P.u
      S = (∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * cstar ε v) /
        networkEnergy G P.D (κ ε) (cstar ε) ∧ 0 < S) ∧
    ∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      let S := (groundedGreen G P.D (κ ε) (hdet ε) *ᵥ
        (fun v => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)) P.u
      a * Real.exp ((L.H - P.h) / ε) ≤ S ∧ S ≤ b * Real.exp ((L.H - P.h) / ε) := by
  classical
  let I := {v : ↥G.V // v.val ∉ P.D}
  let m (ε : Ioc (0 : ℝ) 1) (v : I) :=
    clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
  let k (ε : Ioc (0 : ℝ) 1) := networkEnergy G P.D (κ ε) (cstar ε)
  let S (ε : Ioc (0 : ℝ) 1) := (groundedGreen G P.D (κ ε) (hdet ε) *ᵥ m ε) P.u
  let load (ε : Ioc (0 : ℝ) 1) := ∑ v, m ε v * cstar ε v
  have hweight (ε : Ioc (0 : ℝ) 1) (e : ↥G.E) : 0 < κ ε e :=
    LocalSaddle.saddle_conductance_pos (N.box e.val) ε (κ ε e) (hκ ε e)
  have hcommittor (ε : Ioc (0 : ℝ) 1) :
      (∀ v, cstar ε v ∈ Icc (0 : ℝ) 1) ∧ 0 < k ε := by
    obtain ⟨c, hc, hcmin, hunique, hrange, _, hpos⟩ :=
      Network.exists_unique_network_committor G P.D P.targets_subset P.targets_nonempty
        P.u (κ ε) (hweight ε)
    have heq : cstar ε = c := hunique _ (hu ε)
      (le_antisymm (hmin ε c hc) (hcmin _ (hu ε)))
    simpa only [k, heq] using And.intro hrange hpos
  have hm (ε : Ioc (0 : ℝ) 1) (v : I) : 0 ≤ m ε v := by
    unfold m clusterMass
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  have hstart_le (ε : Ioc (0 : ℝ) 1) : m ε P.u ≤ load ε := by
    have h := Finset.single_le_sum (f := fun v : I => m ε v * cstar ε v)
      (fun v _ => mul_nonneg (hm ε v) ((hcommittor ε).1 v).1) (Finset.mem_univ P.u)
    simpa only [load, hu ε, mul_one] using h
  have hformula (ε : Ioc (0 : ℝ) 1) : S ε = load ε / k ε := by
    obtain ⟨_, hd, _, hrow⟩ :=
      green_row_eq_network_committor_div_capacity P (κ ε) (hweight ε)
        (cstar ε) (hu ε) (hmin ε)
    calc
      S ε = ∑ v, groundedGreen G P.D (κ ε) hd P.u v * m ε v := rfl
      _ = ∑ v, (m ε v * cstar ε v) / k ε := by
        exact Finset.sum_congr rfl fun v _ => by
          rw [hrow v, div_mul_eq_mul_div, mul_comm (cstar ε v)]
      _ = load ε / k ε := (Finset.sum_div _ _ _).symm
  obtain ⟨hstart, a, _, η, ha, _, hη, hbounds⟩ := starting_cluster_mass_pos_and_comparable P
  refine ⟨fun ε => ⟨hformula ε, ?_⟩, ?_⟩
  · change 0 < S ε
    rw [hformula ε]
    exact div_pos ((hstart ε).trans_le (hstart_le ε)) (hcommittor ε).2
  let M (ε : Ioc (0 : ℝ) 1) := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)
  let K (ε : Ioc (0 : ℝ) 1) := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)
  obtain ⟨Q, _, hseries⟩ := Mass.cluster_mass_expansion P
  choose C δ hδ hmass using fun v : I => hseries v 0
  let coeff (v : I) := clusterMassCoeff A P.h (G.vertex_cluster v.val.val v.val.property) Q 0
  let B (v : I) := |coeff v| + |C v| + 1
  have hB (v : I) : 0 < B v := add_pos_of_nonneg_of_pos
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one
  have hV : (Finset.univ : Finset I).Nonempty := ⟨P.u, Finset.mem_univ _⟩
  obtain ⟨_, _, _, aK, bK, ηK, _, _, _, haK, hbK, hηK, henergy⟩ :=
    Network.exact_network_energy_uniform_comparison P N κ hκ
  refine ⟨a / bK, (∑ v, B v) / aK, min η (min ηK (Finset.univ.inf' hV δ)),
    div_pos ha hbK, div_pos (Finset.sum_pos (fun v _ => hB v) hV) haK,
    lt_min hη (lt_min hηK ((Finset.lt_inf'_iff hV).mpr (fun v _ => hδ v))), fun ε hε => ?_⟩
  have hM : 0 < M ε := mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hK : 0 < K ε := mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hsmall := hε.trans (min_le_right _ _)
  have hupper : load ε ≤ (∑ v, B v) * M ε := by
    rw [show load ε = ∑ v, m ε v * cstar ε v from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ =>
      (mul_le_of_le_one_right (hm ε v) ((hcommittor ε).1 v).2).trans ?_
    have herr : |m ε v / M ε - coeff v| ≤ C v * (ε : ℝ) := by
      simpa only [m, M, coeff, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
        using hmass v ε ((hsmall.trans (min_le_right _ _)).trans
          (Finset.inf'_le δ (Finset.mem_univ v)))
    have hC : C v * (ε : ℝ) ≤ |C v| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) ε.property.1.le).trans
        (mul_le_of_le_one_right (abs_nonneg _) ε.property.2)
    have hnormalized := (le_abs_self (m ε v / M ε - coeff v)).trans (herr.trans hC)
    apply (div_le_iff₀ hM).mp
    dsimp only [B]
    linarith only [hnormalized, le_abs_self (coeff v)]
  have hlower : a * M ε ≤ load ε :=
    ((hbounds ε (hε.trans (min_le_left _ _))).1).trans (hstart_le ε)
  have ⟨hkl, hku⟩ : aK * K ε ≤ k ε ∧ k ε ≤ bK * K ε :=
    (henergy ε (hsmall.trans (min_le_left _ _))).2 (cstar ε) (hu ε) (hmin ε)
  have hratio (p q : ℝ) : p * M ε / (q * K ε) = p / q * Real.exp ((L.H - P.h) / ε) := by
    rw [mul_div_mul_comm]
    dsimp only [M, K]
    rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne', ← Real.exp_sub,
      ← sub_div, show -P.h - -L.H = L.H - P.h by ring]
  change a / bK * Real.exp ((L.H - P.h) / ε) ≤ S ε ∧
    S ε ≤ (∑ v, B v) / aK * Real.exp ((L.H - P.h) / ε)
  rw [hformula ε, ← hratio, ← hratio]
  exact ⟨div_le_div₀ ((hstart ε).trans_le (hstart_le ε)).le hlower (hcommittor ε).2 hku,
    div_le_div₀ (mul_nonneg (Finset.sum_nonneg fun v _ => (hB v).le) hM.le)
      hupper (mul_pos haK hK) hkl⟩

end EyringKramer.Multiwell.Comparison

end
