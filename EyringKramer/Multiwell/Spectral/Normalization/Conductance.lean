/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Normalization.Geometry
public import EyringKramer.Multiwell.Spectral.Normalization.Analysis
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Analytic.Normalization
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure

/-! # Local saddle profiles and conductance under a constant potential shift -/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- A constant potential shift preserves the box, its lifting and both variation classes. -/
theorem shifted_profile_class {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c) (z : HeightSaddle L)
    (zhat : HeightSaddle Lhat) (hz : zhat.val = z.val) (N : SaddleBox z)
    (Nhat : SaddleBox zhat) (hr : Nhat.r = N.r) (hp : Nhat.p = N.p) (ε : Noise) :
    Nhat.domain = N.domain ∧ LocalSaddle.lifting Nhat = LocalSaddle.lifting N ∧
      ∀ (v : Point d → ℝ) (g : Point d → Point d),
        (LocalSaddle.MemVariation Nhat v g ↔ LocalSaddle.MemVariation N v g) ∧
          (MemWeightedH1 Uhat.U ε v g ↔ MemWeightedH1 U.U ε v g) := by
  obtain ⟨N', hr', hp', hDomain', _, hLifting', _⟩ :=
    exists_shifted_box c Uhat hU Lhat hL z zhat hz N
  have hDomain : Nhat.domain = N.domain := by
    calc
      Nhat.domain = N'.domain := by simp only [SaddleBox.domain, hr, hr']
      _ = N.domain := hDomain'
  have hLifting : LocalSaddle.lifting Nhat = LocalSaddle.lifting N := by
    calc
      LocalSaddle.lifting Nhat = LocalSaddle.lifting N' := by
        funext x
        simp only [LocalSaddle.lifting, hp, hp']
      _ = LocalSaddle.lifting N := hLifting'
  have hMeasure := (Analytic.gibbs_add_const U.U U.smooth (-c) ε).1
  simp only [neg_neg, ← sub_eq_add_neg, ← hU] at hMeasure
  have hLp {E : Type} [NormedAddCommGroup E] (f : Point d → E) :
      MemLp f 2 (gibbs Uhat.U ε) ↔ MemLp f 2 (gibbs U.U ε) := by
    rw [hMeasure]
    simpa only [ENNReal.ofReal, ENNReal.smul_def] using
      (memLp_smul_measure_nnreal_iff
        (c := Real.toNNReal (Real.exp (c / ε)))
        (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne' (f := f) (p := 2)
        (μ := gibbs U.U ε))
  refine ⟨hDomain, hLifting, fun v g => ⟨?_, ?_⟩⟩
  · simp only [LocalSaddle.MemVariation, hDomain]
  · simp only [MemWeightedH1, hLp]

/-- Constant shifts scale conductance, preserve its normalized value and preserve minimizers. -/
theorem shifted_conductance {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c) (z : HeightSaddle L)
    (zhat : HeightSaddle Lhat) (hz : zhat.val = z.val) (N : SaddleBox z)
    (Nhat : SaddleBox zhat) (hr : Nhat.r = N.r) (hp : Nhat.p = N.p) (ε : Noise) :
    (∀ κ : ℝ, IsSaddleConductance Nhat ε (Real.exp (c / ε) * κ) ↔
      IsSaddleConductance N ε κ) ∧
    (∀ (κ κhat : ℝ), IsSaddleConductance N ε κ → IsSaddleConductance Nhat ε κhat →
      κhat = Real.exp (c / ε) * κ ∧
      EyringKramer.Multiwell.Network.normalizedConductance Lhat ε κhat =
        EyringKramer.Multiwell.Network.normalizedConductance L ε κ) ∧
    ∀ (v : Point d → ℝ) (g : Point d → Point d),
      (LocalSaddle.MemVariation N v g ∧
        (∀ w k, LocalSaddle.MemVariation N w k →
          gibbsEnergyOn U.U ε N.domain
              (fun x => gradient (LocalSaddle.lifting N) x + g x)
              (fun x => gradient (LocalSaddle.lifting N) x + g x) ≤
            gibbsEnergyOn U.U ε N.domain
              (fun x => gradient (LocalSaddle.lifting N) x + k x)
              (fun x => gradient (LocalSaddle.lifting N) x + k x))) ↔
      (LocalSaddle.MemVariation Nhat v g ∧
        (∀ w k, LocalSaddle.MemVariation Nhat w k →
          gibbsEnergyOn Uhat.U ε Nhat.domain
              (fun x => gradient (LocalSaddle.lifting Nhat) x + g x)
              (fun x => gradient (LocalSaddle.lifting Nhat) x + g x) ≤
            gibbsEnergyOn Uhat.U ε Nhat.domain
              (fun x => gradient (LocalSaddle.lifting Nhat) x + k x)
              (fun x => gradient (LocalSaddle.lifting Nhat) x + k x))) := by
  obtain ⟨hDomain, hLifting, hclass⟩ :=
    shifted_profile_class c Uhat hU Lhat hL z zhat hz N Nhat hr hp ε
  have henergy (g : Point d → Point d) :
      gibbsEnergyOn Uhat.U ε Nhat.domain
          (fun x => gradient (LocalSaddle.lifting Nhat) x + g x)
          (fun x => gradient (LocalSaddle.lifting Nhat) x + g x) =
        Real.exp (c / ε) * gibbsEnergyOn U.U ε N.domain
          (fun x => gradient (LocalSaddle.lifting N) x + g x)
          (fun x => gradient (LocalSaddle.lifting N) x + g x) := by
    rw [hDomain, hLifting]
    exact (shifted_measure_energy c Uhat hU ε).2.2.2 _ _ _
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class N
  obtain ⟨_, _, _, hconductanceHat⟩ := LocalSaddle.affine_trace_class Nhat
  have hiff (κ : ℝ) :
      IsSaddleConductance Nhat ε (Real.exp (c / ε) * κ) ↔
        IsSaddleConductance N ε κ := by
    rw [hconductanceHat, hconductance]
    simp only [henergy, (hclass _ _).1, mul_le_mul_iff_right₀ (Real.exp_pos _),
      mul_right_inj' (Real.exp_ne_zero _)]
  refine ⟨hiff, ?_, ?_⟩
  · intro κ κhat hκ hκhat
    have heq : κhat = Real.exp (c / ε) * κ :=
      (saddleConductance_existsUnique Nhat ε).1.unique hκhat ((hiff κ).mpr hκ)
    refine ⟨heq, ?_⟩
    have hexp : Real.exp (-Lhat.H / ε) =
        Real.exp (c / ε) * Real.exp (-L.H / ε) := by
      rw [hL, ← Real.exp_add]
      congr 1
      ring
    rw [Network.normalizedConductance, Network.normalizedConductance, heq, hexp,
      ← mul_assoc, mul_comm ((ε : ℝ) ^ ((d : ℝ) / 2)) (Real.exp (c / ε)),
      mul_assoc, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  · intro v g
    simp only [henergy, (hclass _ _).1,
      mul_le_mul_iff_right₀ (Real.exp_pos _)]

end EyringKramer.Multiwell.Spectral.Normalization
