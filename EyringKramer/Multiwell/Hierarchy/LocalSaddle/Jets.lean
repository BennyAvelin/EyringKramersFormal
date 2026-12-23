/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.WeightPoly
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Multiwell.LocalSaddle.JetIdentities

/-! # Taylor jets and weight polynomials in the ambient coordinates -/

public section

namespace EyringKramer.Multiwell.Hierarchy

/-- Taylor jets evaluate to the factorial-normalized derivatives, and their weights
are the coefficients of the finite formal exponential. -/
theorem jet_and_weight_polynomial_formulas {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : Spectral.Point d) :
    (∀ (i : ℕ) (Y : Spectral.Point d),
      MvPolynomial.eval (WithLp.ofLp Y) (jet F hF x i) =
        iteratedFDeriv ℝ i F x (fun _ => Y) / (i.factorial : ℝ)) ∧
    ∀ j : ℕ, weightPoly (jet F hF x) j = PowerSeries.coeff j
      (PowerSeries.subst
        (-∑ k ∈ Finset.Icc 1 j, PowerSeries.monomial k (jet F hF x (k + 2)))
        (PowerSeries.exp (MvPolynomial (Fin d) ℝ))) :=
  ⟨fun i Y => EyringKramer.eval_jet F hF x Y i,
    (EyringKramer.Multiwell.LocalSaddle.weight_polynomial_formula (jet F hF x)).2⟩

/-- The diagonal derivative evaluation uniquely determines each ambient-coordinate jet. -/
theorem eq_jet_of_diagonal_derivative_evaluation {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : Spectral.Point d) (i : ℕ) :
    (∀ Y : Spectral.Point d, MvPolynomial.eval (WithLp.ofLp Y) (jet F hF x i) =
      iteratedFDeriv ℝ i F x (fun _ => Y) / (i.factorial : ℝ)) ∧
    ∀ p : MvPolynomial (Fin d) ℝ,
      (∀ Y : Spectral.Point d, MvPolynomial.eval (WithLp.ofLp Y) p =
        iteratedFDeriv ℝ i F x (fun _ => Y) / (i.factorial : ℝ)) →
      p = jet F hF x i := by
  have hjet := (jet_and_weight_polynomial_formulas F hF x).1 i
  refine ⟨hjet, ?_⟩
  intro p hp
  apply MvPolynomial.funext
  intro Y
  exact (hp (WithLp.toLp 2 Y)).trans (hjet (WithLp.toLp 2 Y)).symm

end EyringKramer.Multiwell.Hierarchy
