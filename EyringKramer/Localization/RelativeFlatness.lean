/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.LogLimit
import EyringKramer.Localization.Sublevels
import EyringKramer.Poisson.Poisson

/-! # Relative flatness of the mean hitting time in the starting well
-/

public section

open Set

namespace EyringKramer.Localization

/-- On each compact subset of the starting well, the mean hitting time divided by its value at the
starting minimum differs from one by an exponentially small error. -/
theorem mean_hitting_time_relative_flatness {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKW : K ⊆ wellA V) :
    ∃ C > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ (ε : Ioc (0 : ℝ) 1),
      ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T → (ε : ℝ) ≤ ε₀ →
        ∀ x ∈ K, |T x / T V.mA - 1| ≤ C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨K', hK', _, hsub, h₀, b₁, b₂, b₃, h₀b₁, hb₁b₂, hb₂b₃, hb₃z, hreg, hKQ, _, _⟩ :=
    exists_flatness_domain V Tm K hK hKW
  have hKA : Tm.A ∪ {V.mA} ⊆ K' := union_subset
    (fun _ hx => hsub (Or.inl (Or.inr hx))) (fun _ hx => hsub (Or.inr hx))
  have hmA : V.mA ∈ K' := hKA (Or.inr (mem_singleton _))
  let c := (b₁ - h₀) / 8
  have hc : 0 < c := div_pos (sub_pos.mpr h₀b₁) (by norm_num)
  have hc' : c < (b₁ - h₀) / 4 := by
    dsimp [c]
    linarith only [h₀b₁]
  obtain ⟨A, hA, ε₁, hε₁, hlimit⟩ := poisson_log_scale_limit V Tm K' hK' hKA h₀ b₁ b₂ b₃
    ⟨h₀b₁, hb₁b₂, hb₂b₃, hb₃z⟩ hreg hKQ c hc'
  have htwoA : 0 < 2 * A := mul_pos (by norm_num) hA
  refine ⟨4 * A, mul_pos (by norm_num) hA, c, hc, min ε₁ (c / (2 * A)),
    lt_min hε₁ (div_pos hc htwoA), ?_⟩
  intro ε T hT hε x hx
  obtain ⟨_, S, _, g, _, _, _, hSweak, _, hSmin, _⟩ :=
    (Poisson.poisson_variational_and_averaging V Tm).1 ε
  have hTS : T = ⇑S := le_antisymm (hT.2 S hSmin.1) (hSmin.2 T hT.1)
  obtain ⟨_, _, k₀, hk₀, _, _, hflat⟩ := hlimit ε S g hSweak (hε.trans (min_le_left _ _))
  have hεpos := ε.property.1
  have hexp : 2 * A ≤ Real.exp (c / (ε : ℝ)) := calc
    _ ≤ c / (ε : ℝ) := by
      apply (le_div_iff₀ hεpos).mpr
      rw [mul_comm]
      exact (le_div_iff₀ htwoA).mp (hε.trans (min_le_right _ _))
    _ ≤ c / (ε : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ _ := Real.add_one_le_exp _
  have hsmall : A * Real.exp (-c / (ε : ℝ)) ≤ 1 / 2 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hexp]
  -- The error bound at the minimum gives a lower bound for the new denominator.
  have hcenter : (1 / 2 : ℝ) ≤ S V.mA / k₀ := by
    linarith only [(abs_le.mp (hflat V.mA hmA)).1, hsmall]
  have hcenter_pos : 0 < S V.mA / k₀ := lt_of_lt_of_le (by norm_num) hcenter
  have hx' : x ∈ K' := hsub (Or.inl (Or.inl hx))
  rw [hTS]
  calc
    |S x / S V.mA - 1| = |S x / k₀ - S V.mA / k₀| / (S V.mA / k₀) := by
      rw [← div_div_div_cancel_right₀ hk₀.ne' (S x) (S V.mA), div_sub_one hcenter_pos.ne',
        abs_div, abs_of_pos hcenter_pos]
    _ ≤ |S x / k₀ - S V.mA / k₀| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hcenter
    _ ≤ (|S x / k₀ - 1| + |S V.mA / k₀ - 1|) / (1 / 2) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [abs_sub_comm (S V.mA / k₀) 1]
      exact abs_sub_le _ _ _
    _ ≤ (A * Real.exp (-c / (ε : ℝ)) + A * Real.exp (-c / (ε : ℝ))) / (1 / 2) :=
      div_le_div_of_nonneg_right (add_le_add (hflat x hx') (hflat V.mA hmA)) (by norm_num)
    _ = _ := by ring

end EyringKramer.Localization

end
