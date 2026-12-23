/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsWeakGradient
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Minimization
import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Multiwell.Foundations.Gibbs

/-! # Existence and uniqueness of the conductance on an original local saddle box -/

set_option autoImplicit false

public noncomputable section

open MeasureTheory Set
open EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Provider.Multiwell.Hierarchy

/-- A whole-space `L²` value and weak gradient with the value vanishing almost everywhere
outside the open saddle box are exactly the pairs agreeing almost everywhere with the zero
extensions of the value and gradient of a unique element of the box's zero-trace space.
At each noise `0 < ε ≤ 1` the local profile plus a zero-trace variation gives a stationary
minimizer valued almost everywhere in `[0, 1]` on the box. Its conductance is the strictly
positive minimum of the Gibbs energy `ε * ∫ ‖∇q‖² exp(-U / ε)` on the box. Every other
attaining pair has the same conductance and agrees with the minimizer almost everywhere
on the box. -/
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
      κ' = κ ∧ q' =ᵐ[volume.restrict N.domain] q := by
  constructor
  · obtain ⟨hN, hclass, _⟩ := local_box_supported_h1_iff_zero_extension N
    exact ⟨hN, hclass⟩
  · obtain ⟨hN, v, hstation, _, hmin⟩ := exists_local_box_stationary_minimizer N ε
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    let E (w : TauCeti.W1p0 volume Ω 2) := (ε : ℝ) * ∫ x in N.domain,
      ‖gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-U.U x / ε)
    simp only [gibbsEnergyOn, gibbs_eq_withDensity,
      fun f => setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (f : EuclideanSpace ℝ (Fin d) → ℝ)
        hN.measurableSet] at hmin
    simp only [real_inner_self_eq_norm_sq, gibbsDensity, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      smul_eq_mul, mul_comm (Real.exp _)] at hmin
    change ∀ w, E v ≤ E w ∧ (E w = E v → w = v) at hmin
    let q := fun x => lifting x + TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x
    have hκ : IsLocalSaddleConductance N ε q (E v) :=
      ⟨hN, v, Filter.EventuallyEq.rfl, rfl, fun w => (hmin w).1⟩
    refine ⟨q, E v, hκ, local_box_conductance_pos N ε q (E v) hκ,
      (local_box_minimizer_mem_Icc N ε q (E v) hκ).1,
      ⟨hN, v, Filter.EventuallyEq.rfl, hstation⟩, ?_⟩
    intro q' κ' hκ'
    obtain ⟨hN', w, hq', hκ'w, hmin'⟩ := hκ'
    change κ' = E w at hκ'w
    change ∀ u, κ' ≤ E u at hmin'
    have hκeq : κ' = E v :=
      le_antisymm (hmin' v) ((hmin w).1.trans_eq hκ'w.symm)
    have hwv : w = v := (hmin w).2 (hκ'w.symm.trans hκeq)
    subst w
    exact ⟨hκeq, hq'⟩

end EyringKramer.Provider.Multiwell.Hierarchy

end
