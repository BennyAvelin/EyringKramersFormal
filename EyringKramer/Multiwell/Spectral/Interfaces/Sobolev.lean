/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsWeakGradient
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Foundations.WeakGradient
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev

/-! # Local Sobolev regularity for the spectral problem -/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Interfaces

/-- A real linear combination has the corresponding linear combination of weak gradients. -/
theorem isWeakGradient_linear_combination {d : ℕ} (f h : Point d → ℝ)
    (g k : Point d → Point d) (hf : IsWeakGradient f g) (hh : IsWeakGradient h k)
    (a b : ℝ) : IsWeakGradient (fun x => a * f x + b * h x)
      (fun x => a • g x + b • k x) := by
  exact (hf.const_smul a).add (hh.const_smul b)

/-- Two weak gradients of the same function agree almost everywhere. -/
theorem isWeakGradient_unique {d : ℕ} (f : Point d → ℝ) (g k : Point d → Point d)
    (hg : IsWeakGradient f g) (hk : IsWeakGradient f k) : g =ᵐ[volume] k := by
  have heq := (hg.hasWeakFDerivOn ⊤).ae_eq (hk.hasWeakFDerivOn ⊤)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at heq
  exact heq.mono fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx

/-- A Gibbs-weighted `L²` function and its `L²` weak gradient are square integrable on
every compact set. -/
theorem weighted_H1_local {d : ℕ} (V : Point d → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (ε : ℝ) (hε : 0 < ε) (f : Point d → ℝ) (g : Point d → Point d) (hw : IsWeakGradient f g)
    (hf : MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x / ε))))
    (hg : MemLp g 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x / ε)))) :
    IsWeakGradient f g ∧ ∀ K : Set (Point d), IsCompact K →
      MemLp f 2 (volume.restrict K) ∧ MemLp g 2 (volume.restrict K) := by
  refine ⟨hw, fun K hK => ?_⟩
  have hρ : ContinuousOn (fun x => Real.exp (-V x / ε)) K :=
    (Real.continuous_exp.comp (hV.continuous.neg.div continuous_const fun _ => hε.ne')).continuousOn
  have hpos : ∀ x ∈ K, 0 < Real.exp (-V x / ε) := fun x _ => Real.exp_pos _
  exact ⟨memLp_restrict_of_memLp_withDensity hK hρ hpos hf,
    memLp_restrict_of_memLp_withDensity hK hρ hpos hg⟩

end EyringKramer.Multiwell.Spectral.Interfaces

end
