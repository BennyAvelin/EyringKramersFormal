/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.QuarticPotential
public import EyringKramer.Frozen.Defs.Terminals
import EyringKramer.Examples.Quartic.Potential
import EyringKramer.Passage.SmallTerminals

/-!
# Small terminals for the quartic double well

Small closed balls around the two minima define `Terminals`. The critical-point data
identify the minima, saddle, Hessians, and potential values.
-/

public noncomputable section

open Set

namespace EyringKramer.Quartic

/-- The quartic double well admits small ball terminals, with the indicated labels,
critical Hessians, and critical values for every realization with the left well labeled A. -/
theorem small_terminals :
    (∃ V : EKPotential 2, V.U = quarticPotential ∧ V.mA = !₂[-1, 0]) ∧
      ∀ V : EKPotential 2, V.U = quarticPotential → V.mA = !₂[-1, 0] →
        V.mB = !₂[1, 0] ∧ V.z = 0 ∧
          hessianMatrix V.U V.isEKPotential.smooth V.mA = Matrix.diagonal ![2, 1] ∧
          hessianMatrix V.U V.isEKPotential.smooth V.mB = Matrix.diagonal ![2, 1] ∧
          hessianMatrix V.U V.isEKPotential.smooth V.z = Matrix.diagonal ![-1, 1] ∧
          V.U V.mA = 0 ∧ V.U V.mB = 0 ∧ V.U V.z = 1 / 4 ∧
          ∃ r₀ > 0, Metric.closedBall V.mA r₀ ⊆ wellA V ∧
            Metric.closedBall V.mB r₀ ⊆ wellB V ∧
            Disjoint (Metric.closedBall V.mA r₀) (Metric.closedBall V.mB r₀) ∧
            ∀ ρ ∈ Ioo (0 : ℝ) r₀, ∃ Tm : Terminals V,
              Tm.A = Metric.closedBall V.mA ρ ∧ Tm.B = Metric.closedBall V.mB ρ := by
  obtain ⟨W, hWU, hWA, hWB, hWz, hHA, hHB, hHz, hvalA, hvalB, hvalz, _⟩ :=
    potential_verification
  refine ⟨⟨W, hWU, hWA⟩, ?_⟩
  intro V hU hA
  have hUV : V.U = W.U := hU.trans hWU.symm
  have hAV : V.mA = W.mA := hA.trans hWA.symm
  have hcritical (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ V.U x = 0 ↔ x = W.mA ∨ x = W.mB ∨ x = W.z := by
    rw [hUV]
    exact W.isEKPotential.fderiv_eq_zero_iff x
  have hz_height : 0 < W.U V.z := by
    simpa only [hUV, hAV, hvalA] using
      (le_max_left (V.U V.mA) (V.U V.mB)).trans_lt V.isEKPotential.height
  have hzV : V.z = W.z := by
    have h := (V.isEKPotential.fderiv_eq_zero_iff V.z).mpr (Or.inr (Or.inr rfl))
    rcases (hcritical V.z).mp h with hz | hz | hz
    · exact (hz_height.ne' ((congrArg W.U hz).trans hvalA)).elim
    · exact (hz_height.ne' ((congrArg W.U hz).trans hvalB)).elim
    · exact hz
  have hBV : V.mB = W.mB := by
    have h := (V.isEKPotential.fderiv_eq_zero_iff V.mB).mpr (Or.inr (Or.inl rfl))
    rcases (hcritical V.mB).mp h with hb | hb | hb
    · exact (V.isEKPotential.mA_ne_mB (hAV.trans hb.symm)).elim
    · exact hb
    · exact (V.isEKPotential.mB_ne_z (hb.trans hzV.symm)).elim
  have hVW : V = W := by
    cases V
    cases W
    rw [EKPotential.mk.injEq]
    exact ⟨hUV, hAV, hBV, hzV⟩
  subst V
  exact ⟨hWB, hWz, hHA, hHB, hHz, hvalA, hvalB, hvalz, exists_ball_terminals W⟩

end EyringKramer.Quartic

end
