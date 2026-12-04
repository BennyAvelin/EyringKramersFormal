/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.DirichletGap
import EyringKramer.Localization.KilledOperator
import EyringKramer.Localization.SpectralSemigroup
import EyringKramer.Poisson.Coercivity
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-! # The committor error as a resolvent integral

Two-terminal coercivity gives a positive lower bound for the killed operator.
Its zero resolvent therefore integrates the heat orbit in L². The continuous
finite-measure inclusion into L¹ preserves the orbit and commutes with its integral.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Localization

/-- The heat orbit of the cutoff forcing integrates to the committor error in both L² and L¹. -/
theorem committor_error_resolvent_integral {d : ℕ} (V : EKPotential d)
    (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧
      b < c ∧ c < V.U V.z)
    (θ : ℝ → ℝ) (hθ : IsScalarCutoff b c θ) (ε : Ioc (0 : ℝ) 1)
    (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
    (hA : IsDirichletOperator Tm ε A)
    (P : ℝ≥0 → Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
    (hP : IsHeatSemigroup A P)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hh : IsCommittor Tm ε h g) (q : Lp ℝ 2 (killedGibbs Tm ε))
    (hq : (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[killedGibbs Tm ε]
      ekGenerator V ε (wellCutoff V c θ)) :
    Integrable (fun t : ℝ => P (Real.toNNReal t) q) (volume.restrict (Ici 0)) ∧
      ∃ e : Lp ℝ 2 (killedGibbs Tm ε),
        e = (∫ t in Ici (0 : ℝ), P (Real.toNNReal t) q) ∧
        (e : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[killedGibbs Tm ε]
          (fun x => h x - wellCutoff V c θ x) ∧
        ∃ v : ℝ → Lp ℝ 1 (killedGibbs Tm ε),
          (∀ t : ℝ, 0 ≤ t →
            (v t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[killedGibbs Tm ε]
              P (Real.toNNReal t) q) ∧
          Integrable v (volume.restrict (Ici 0)) ∧
          ∃ e₁ : Lp ℝ 1 (killedGibbs Tm ε),
            e₁ = (∫ t in Ici (0 : ℝ), v t) ∧
            (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[killedGibbs Tm ε]
              (fun x => h x - wellCutoff V c θ x) := by
  obtain ⟨C, hC, hoperators⟩ := dirichletOperator_selfAdjoint_gap V Tm 1 one_pos
  obtain ⟨hself, hgap⟩ := hoperators ε A hA
  let M := C * (ε : ℝ)⁻¹ * Real.exp (1 / (ε : ℝ))
  have hM : 0 < M :=
    mul_pos (mul_pos hC (inv_pos.mpr (noise_pos ε))) (Real.exp_pos _)
  have hnonneg : ∀ x : A.domain,
      0 ≤ ⟪(x : Lp ℝ 2 (killedGibbs Tm ε)), A x⟫ := fun x =>
    (mul_nonneg (inv_nonneg.mpr hM.le) (sq_nonneg _)).trans (hgap x)
  obtain ⟨hi, hI, hAI⟩ :=
    (((nonnegative_selfAdjoint_heat_semigroup A hself hnonneg).2 P hP).2
      M⁻¹ (inv_nonneg.mpr hM.le) hgap).2 (inv_pos.mpr hM) q
  have hinj : Function.Injective A := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hz : A (x - y) = 0 := by rw [LinearPMap.map_sub, hxy, sub_self]
    have hb := hgap (x - y)
    rw [hz, inner_zero_right] at hb
    exact (sq_nonpos_iff _).mp (nonpos_of_mul_nonpos_right hb (inv_pos.mpr hM))
  obtain ⟨_, e, he, heA, hAe⟩ :=
    (committor_cutoff_operator_equation V Tm b c hlevels θ hθ ε).2 A hA h g hh
  have hAeq : A ⟨e, heA⟩ = q := Lp.ext (hAe.trans hq.symm)
  have hIe : (∫ t in Ici (0 : ℝ), P (Real.toNNReal t) q) = e :=
    congrArg Subtype.val (hinj (hAI.trans hAeq.symm))
  refine ⟨hi, e, hIe.symm, he, ?_⟩
  let instFiniteGibbs : IsFiniteMeasure (gibbs V ε) := ⟨Poisson.gibbs_mass_finite V ε⟩
  let instFiniteKilledGibbs : IsFiniteMeasure (killedGibbs Tm ε) := isFiniteMeasureRestrict _ _
  let J : Lp ℝ 2 (killedGibbs Tm ε) →L[ℝ] Lp ℝ 1 (killedGibbs Tm ε) :=
    Lp.ofExponentLEL ℝ ℝ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨fun t => J (P (Real.toNNReal t) q), ?_, J.integrable_comp hi, J e, ?_, ?_⟩
  · intro t _
    exact .of_eq (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (by norm_num) _)
  · rw [J.integral_comp_comm hi, hIe]
  · exact (Filter.EventuallyEq.of_eq
      (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (by norm_num) e)).trans he

end EyringKramer.Localization

end
