/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.EkTime
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.TimeCoeff
public import EyringKramer.Localization.Objects
import EyringKramer.Correctors.Algebra.SaddleJetDependence
import EyringKramer.Correctors.Analysis.CapacitySeries
import EyringKramer.Frozen.Thm.CorrectorSeqExistsUnique
import EyringKramer.Time.CapacityQuotient
import EyringKramer.Time.LaplaceMass
import EyringKramer.Time.Prefactors
import EyringKramer.Time.SeriesQuotient
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The classical mean hitting time expansion

Divide the normalized well mass and capacity expansions to expand the mean hitting
time relative to `ekTime V ε`, uniformly on compact subsets of the starting well.
-/

public section

open Asymptotics Filter Set Topology

namespace EyringKramer.Time

/-- Transport a remainder estimate on the noise subtype to the right-hand filter at zero. -/
private theorem isBigO_extend_sub_of_bound (f : Ioc (0 : ℝ) 1 → ℝ) (g : ℝ → ℝ)
    (k : ℕ) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ → |f ε - g ε| ≤ C * (ε : ℝ) ^ k) :
    (fun e => Function.extend Subtype.val f (fun _ => 0) e - g e)
      =O[𝓝[>] (0 : ℝ)] (fun e => e ^ k) := by
  refine IsBigO.of_bound C ((nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mpr
    ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩)
  intro e he
  let ε : Ioc (0 : ℝ) 1 := ⟨e, he.1, he.2.trans (min_le_right _ _)⟩
  have hε : Function.extend Subtype.val f (fun _ => 0) e = f ε :=
    Subtype.val_injective.extend_apply f (fun _ => 0) ε
  rw [hε, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg he.1.le k)]
  exact h ε (he.2.trans (min_le_left _ _))

/-- The mean hitting time, divided by its classical prefactor, has the expansion obtained
by dividing the normalized well mass and capacity series. -/
theorem mean_time_classical_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ →
      ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
        (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
        ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
          ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
            ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
              ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T → ∀ x ∈ K,
                |T x / ekTime V ε - ∑ n ∈ Finset.range (M + 1),
                  timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                    (jet V.U V.isEKPotential.smooth V.mA))
                    (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
                  C * (ε : ℝ) ^ (M + 1) := by
  obtain ⟨r₀, hr₀, htime⟩ := mean_time_capacity_quotient V Tm hK hKA
  obtain ⟨hS, hcapacity⟩ := CorrectorAnalysis.capacity_all_orders V Tm
  obtain ⟨_, ⟨p₀, hp₀, _⟩, _⟩ := correctorSeq_existsUnique V
  obtain ⟨hHa, ha, hprefactor⟩ := well_mass_leading_div_saddleK V
  refine ⟨r₀, hr₀, fun Ba hBa => ⟨hS, hHa, ?_⟩⟩
  obtain ⟨Ctime, c, δtime, hCtime, hc, hδtime, htime⟩ := htime Ba hBa
  obtain ⟨_, hmass⟩ := well_mass_expansion V Ba
  obtain ⟨hb, hcapacity⟩ := hcapacity p₀ hp₀
  let a := massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
    (jet V.U V.isEKPotential.smooth V.mA)
  let b := capCoeff (saddleCorrectorData V hS) p₀ hp₀
  change a 0 = 1 at ha
  change b 0 = 1 at hb
  have hb_eq (p) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) :
      capCoeff (saddleCorrectorData V hS) p hp = b := by
    funext n
    obtain ⟨_, _, hagree⟩ := saddleCapCoeff_eq_of_jet_eq n V V (fun _ _ => rfl)
    exact hagree p hp p₀ hp₀
  let massRatio := fun ε : Ioc (0 : ℝ) 1 => wellMass Ba ε / wellMassLeading V ε
  let capRatio := fun ε : Ioc (0 : ℝ) 1 => (capacity Tm ε).toReal / saddleK V ε
  let A := Function.extend Subtype.val massRatio (fun _ => 0)
  let B := Function.extend Subtype.val capRatio (fun _ => 0)
  have hA (M : ℕ) : (fun e => A e - ∑ n ∈ Finset.range (M + 1), a n * e ^ n)
      =O[𝓝[>] (0 : ℝ)] (fun e => e ^ (M + 1)) := by
    obtain ⟨_, _, hδ, h⟩ := hmass M
    exact isBigO_extend_sub_of_bound massRatio _ _ hδ h
  have hB (M : ℕ) : (fun e => B e - ∑ n ∈ Finset.range (M + 1), b n * e ^ n)
      =O[𝓝[>] (0 : ℝ)] (fun e => e ^ (M + 1)) := by
    obtain ⟨_, _, hδ, h⟩ := hcapacity M
    exact isBigO_extend_sub_of_bound capRatio _ _ hδ h
  -- The order-zero expansions give the nonzero factors and a bounded quotient.
  have hlimit (f : ℝ → ℝ) (hf : (fun e => f e - 1) =O[𝓝[>] (0 : ℝ)] (fun e => e)) :
      Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply tendsto_sub_nhds_zero_iff.mp
    exact hf.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hAlim : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 1) := hlimit A (by
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one, ha] using hA 0)
  have hBlim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 1) := hlimit B (by
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one, hb] using hB 0)
  have hQlim : Tendsto (fun e => A e / B e) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    change Tendsto (A / B) (𝓝[>] (0 : ℝ)) (𝓝 1)
    simpa only [div_one] using hAlim.div hBlim one_ne_zero
  have hQbound : ∀ᶠ e in 𝓝[>] (0 : ℝ), |A e / B e| < 2 := by
    have h := hQlim.abs
    rw [abs_one] at h
    exact h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  intro M
  let P := fun e : ℝ => ∑ n ∈ Finset.range (M + 1), timeCoeff a b n * e ^ n
  have hseries : (fun e => A e / B e - P e) =O[𝓝[>] (0 : ℝ)] (fun e => e ^ (M + 1)) :=
    (normalized_series_quotient A B a b M ha hb (hA M) (hB M)).2.2.2
  obtain ⟨Cseries, hCseries, hseries⟩ := hseries.exists_pos
  have hlocal := (hAlim.eventually_ne one_ne_zero).and
    ((hBlim.eventually_ne one_ne_zero).and (hQbound.and hseries.bound))
  obtain ⟨δ, hδ, hlocal⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hlocal
  let F : ℝ := ((M + 1).factorial : ℝ) / c ^ (M + 1)
  have hF : 0 < F := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hc _)
  refine ⟨2 * Ctime * F + Cseries, min δtime δ, by positivity, lt_min hδtime hδ, ?_⟩
  intro p hp ε hε T hT x hx
  rw [hb_eq p hp]
  change |T x / ekTime V ε - P ε| ≤ (2 * Ctime * F + Cseries) * (ε : ℝ) ^ (M + 1)
  have hεpos : 0 < (ε : ℝ) := ε.property.1
  have hpow : 0 ≤ (ε : ℝ) ^ (M + 1) := pow_nonneg hεpos.le _
  obtain ⟨hAne, hBne, hQ, hseriesε⟩ := hlocal
    (show (ε : ℝ) ∈ Ioc 0 δ from ⟨hεpos, hε.trans (min_le_right _ _)⟩)
  have hAε : A ε = massRatio ε := Subtype.val_injective.extend_apply _ _ ε
  have hBε : B ε = capRatio ε := Subtype.val_injective.extend_apply _ _ ε
  rw [hAε] at hAne
  rw [hBε] at hBne
  obtain ⟨hmassNe, hleadingNe⟩ := div_ne_zero_iff.mp hAne
  obtain ⟨hcapacityNe, hsaddleNe⟩ := div_ne_zero_iff.mp hBne
  -- Cancel the original mass and capacity against the normalized factors.
  have hfactor : T x / ekTime V ε =
      (T x * (capacity Tm ε).toReal / wellMass Ba ε) * (A ε / B ε) := by
    rw [← hprefactor ε, hAε, hBε]
    dsimp only [massRatio, capRatio]
    field_simp [hmassNe, hleadingNe, hcapacityNe, hsaddleNe]
  have hexp : Real.exp (-c / (ε : ℝ)) ≤ F * (ε : ℝ) ^ (M + 1) := by
    have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos hc hεpos) (M + 1)
    rw [← neg_div, div_pow] at h
    exact h.trans_eq (by dsimp only [F]; field_simp [hc.ne', hεpos.ne'])
  let D := T x * (capacity Tm ε).toReal / wellMass Ba ε
  have hD : |D - 1| ≤ (Ctime * F) * (ε : ℝ) ^ (M + 1) := by
    rw [mul_assoc]
    exact (htime ε (hε.trans (min_le_left _ _)) T hT x hx).trans
      (mul_le_mul_of_nonneg_left hexp hCtime.le)
  have hseriesBound : |A ε / B ε - P ε| ≤ Cseries * (ε : ℝ) ^ (M + 1) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpow] using hseriesε
  calc
    |T x / ekTime V ε - P ε| = |(D - 1) * (A ε / B ε) + (A ε / B ε - P ε)| := by
      rw [hfactor]
      change |D * (A ε / B ε) - P ε| = _
      rw [sub_mul, one_mul, sub_add_sub_cancel]
    _ ≤ |D - 1| * |A ε / B ε| + |A ε / B ε - P ε| := by
      simpa only [abs_mul] using abs_add_le ((D - 1) * (A ε / B ε)) (A ε / B ε - P ε)
    _ ≤ (Ctime * F * (ε : ℝ) ^ (M + 1)) * 2 + Cseries * (ε : ℝ) ^ (M + 1) :=
      add_le_add (mul_le_mul hD hQ.le (abs_nonneg _) (by positivity)) hseriesBound
    _ = _ := by ring

end EyringKramer.Time

end
