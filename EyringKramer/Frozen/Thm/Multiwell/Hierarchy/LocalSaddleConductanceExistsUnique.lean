/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.IsWeakGradient
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance

import EyringKramer.Provider.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
/-! # `EyringKramer.Multiwell.Hierarchy.localSaddleConductance_existsUnique` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- On every original box the saddle problem has one minimizer modulo a.e. equality. -/
theorem localSaddleConductance_existsUnique {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Ioc (0 : ℝ) 1) :
  (∃ hN : IsOpen N.domain,
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
    ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (IsWeakGradient v g ∧ MemLp v 2 volume ∧ MemLp g 2 volume ∧
        ∀ᵐ x ∂volume, x ∉ N.domain → v x = 0) ↔
        ∃! w : TauCeti.W1p0 volume Ω 2,
          v =ᵐ[volume] N.domain.indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) ∧
          g =ᵐ[volume] N.domain.indicator (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))) ∧
  ∃ q κ, IsLocalSaddleConductance N ε q κ ∧ 0 < κ ∧
    (∀ᵐ x ∂(volume.restrict N.domain), q x ∈ Icc (0 : ℝ) 1) ∧
    (∃ hN : IsOpen N.domain,
      let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
      let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
      ∃ v : TauCeti.W1p0 volume Ω 2,
        (∀ᵐ x ∂(volume.restrict N.domain),
          q x = lifting x + TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) ∧
        ∀ w : TauCeti.W1p0 volume Ω 2,
          (∫ x in N.domain,
            ⟪gradient lifting x + TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x,
              TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫ *
              Real.exp (-U.U x / ε)) = 0) ∧
    ∀ q' κ', IsLocalSaddleConductance N ε q' κ' →
      κ' = κ ∧ q' =ᵐ[volume.restrict N.domain] q :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.localSaddleConductance_existsUnique N ε
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
