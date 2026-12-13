/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Spectral.Local.CollarRates
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Spectral.Geometry.FastBarrier
import EyringKramer.Multiwell.Spectral.Interfaces.References
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Finite saddle-rate minima

The box-radius, collar-rate, and box-slack minima range over saddles at height `L.H`
and default to one for an empty family. The reference cubes and the decay rates can be
chosen with a positive margin between the outward climb and the collar gap.
-/

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
  {A : MinimumBalls L} {h : ℝ}

open Classical in
/-- The least box radius, with a positive default for an empty saddle family. -/
def saddleRadiusMin (N : SaddleNeighborhoods A h) : ℝ :=
  if Nonempty (HeightSaddle L) then sInf (range fun z => (N.box z).r) else 1

open Classical in
/-- The least explicit collar rate, with the same empty-family convention. -/
def collarRateMin (N : SaddleNeighborhoods A h) : ℝ :=
  if Nonempty (HeightSaddle L) then
    sInf (range fun z => (439 / 2048 : ℝ) * (N.box z).r) else 1

/-- The two collar minima agree, including the default for an empty saddle family. -/
theorem collarRateMin_eq_minCollarRate (N : SaddleNeighborhoods A h) :
    collarRateMin N = minCollarRate N := by
  have hrate : (fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r) =
      fun z => collarRate (N.box z) := by
    funext z
    unfold collarRate
    ring
  simp only [collarRateMin, minCollarRate, hrate]

open Classical in
/-- The least collar rate minus the box climb and anchor loss. -/
def boxSlackMin (N : SaddleNeighborhoods A h) (η : ℝ) : ℝ :=
  if Nonempty (HeightSaddle L) then
    sInf (range fun z => (439 / 2048 : ℝ) * (N.box z).r -
      (193 / 1024 : ℝ) * (N.box z).r - η) else 1

-- The rate inequalities depend on the anchor loss and hold for any cubes at that loss.
set_option linter.unusedVariables false in
/-- Choose a positive anchor loss `η` below both `(53 / 2048) * saddleRadiusMin N` and
`L.H - fastBarrier`, and reference cubes at a positive loss at most `η`. The positive
rates `c₁` and `c₂` are strictly below `σ₀ / 2` and respectively below the minimum
collar rate and `boxSlackMin N η / 2`. The positive rate `c₃` is at most both rates.
The climb bound plus `η` is strictly below the collar rate at each saddle box. -/
theorem exists_ordered_comparison_constants
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (h₂ : PathCondition G A D hD hne 0)
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ η : ℝ, 0 < η ∧
      η < min ((53 / 2048 : ℝ) * saddleRadiusMin N)
        (L.H - fastBarrier G A D hD hne 0 ref href) ∧
      ∃ ηa : ℝ, 0 < ηa ∧ ηa ≤ η ∧
        ∃ Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa,
          ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ c₁ < min (collarRateMin N) (σ₀ / 2) ∧
            0 < c₂ ∧ c₂ < min (boxSlackMin N η / 2) (σ₀ / 2) ∧
            0 < c₃ ∧ c₃ ≤ min c₁ c₂ ∧
            (∀ z : HeightSaddle L, (193 / 1024 : ℝ) * (N.box z).r + η <
              (439 / 2048 : ℝ) * (N.box z).r) := by
  classical
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Finite (HeightSaddle L) := hfinite
  have hrpos : 0 < saddleRadiusMin N := by
    by_cases hs : Nonempty (HeightSaddle L)
    · let := hs
      rw [saddleRadiusMin, ite_eq_left hs]
      apply ((finite_range _).lt_csInf_iff (range_nonempty _)).mpr
      rintro _ ⟨z, rfl⟩
      exact (N.box z).radius_pos
    · rw [saddleRadiusMin, ite_eq_right hs]
      exact zero_lt_one
  have hrle (z : HeightSaddle L) : saddleRadiusMin N ≤ (N.box z).r := by
    rw [saddleRadiusMin, ite_eq_left (show Nonempty (HeightSaddle L) from ⟨z⟩)]
    exact csInf_le (finite_range _).bddBelow (mem_range_self z)
  have hcpos : 0 < collarRateMin N := by
    rw [collarRateMin_eq_minCollarRate]
    exact (collar_rates_spec N).2.1
  have hbar := (fastBarrier_nonneg_lt G A D hD hne 0 N ref href h₁ h₂).2
  have hwindow : 0 < min ((53 / 2048 : ℝ) * saddleRadiusMin N)
      (L.H - fastBarrier G A D hD hne 0 ref href) :=
    lt_min (mul_pos (by norm_num) hrpos)
      (sub_pos.mpr (by simpa only [sub_zero] using hbar))
  obtain ⟨η, hη, hηlt⟩ := exists_between hwindow
  have hgap (z : HeightSaddle L) :
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r := by
    have hηr := (lt_min_iff.mp hηlt).1
    have hbound := mul_le_mul_of_nonneg_left (hrle z) (by norm_num : (0 : ℝ) ≤ 53 / 2048)
    linarith only [hηr, hbound]
  refine ⟨η, hη, hηlt, η, hη, le_rfl,
    (Interfaces.reference_cubes_for_given_family G A ref href η hη).some, ?_⟩
  have hspos : 0 < boxSlackMin N η := by
    by_cases hs : Nonempty (HeightSaddle L)
    · let := hs
      rw [boxSlackMin, ite_eq_left hs]
      apply ((finite_range _).lt_csInf_iff (range_nonempty _)).mpr
      rintro _ ⟨z, rfl⟩
      linarith only [hgap z]
    · rw [boxSlackMin, ite_eq_right hs]
      exact zero_lt_one
  obtain ⟨c₁, hc₁, hc₁lt⟩ := exists_between (lt_min hcpos (half_pos hσ₀))
  obtain ⟨c₂, hc₂, hc₂lt⟩ := exists_between (lt_min (half_pos hspos) (half_pos hσ₀))
  exact ⟨c₁, c₂, min c₁ c₂, hc₁, hc₁lt, hc₂, hc₂lt,
    lt_min hc₁ hc₂, le_rfl, hgap⟩

end EyringKramer.Multiwell.Spectral

end
