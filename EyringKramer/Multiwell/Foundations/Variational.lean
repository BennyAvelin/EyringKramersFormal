/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.WeightedSobolev

/-!
# Continuum ball committors

The affine class has value one on the start ball and zero on the target union.
-/

@[expose] public section

open MeasureTheory Set

namespace EyringKramer.Multiwell

/-- A weighted Sobolev pair with the prescribed values on the start ball and target union. -/
def IsBallCommittorAdmissible {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : Ioc (0 : ℝ) 1) (Au B : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemWeightedH1 U ε q g ∧ (∀ᵐ x ∂volume, x ∈ Au → q x = 1) ∧
    ∀ᵐ x ∂volume, x ∈ B → q x = 0

/-- The continuum committor minimizes Gibbs energy in the prescribed affine class. -/
def IsBallCommittor {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : Ioc (0 : ℝ) 1) (Au B : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsBallCommittorAdmissible U ε Au B q g ∧
    ∀ q' g', IsBallCommittorAdmissible U ε Au B q' g' →
      gibbsEnergy U ε g g ≤ gibbsEnergy U ε g' g'

theorem IsBallCommittor.isBallCommittorAdmissible {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {ε : Ioc (0 : ℝ) 1}
    {Au B : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq : IsBallCommittor U ε Au B q g) : IsBallCommittorAdmissible U ε Au B q g :=
  hq.1

theorem IsBallCommittor.energy_le {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : Ioc (0 : ℝ) 1} {Au B : Set (EuclideanSpace ℝ (Fin d))}
    {q q' : EuclideanSpace ℝ (Fin d) → ℝ}
    {g g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq : IsBallCommittor U ε Au B q g) (hq' : IsBallCommittorAdmissible U ε Au B q' g') :
    gibbsEnergy U ε g g ≤ gibbsEnergy U ε g' g' :=
  hq.2 q' g' hq'

end EyringKramer.Multiwell

end
