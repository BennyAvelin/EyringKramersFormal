/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Correctors.Algebra.CorrectorSeq
import EyringKramer.Setting.JetHessian

/-!
# Finite jet dependence of the capacity coefficients

Only finitely many Taylor jets enter the corrector recursion and the weight polynomials.
Injectivity of the shifted Ornstein–Uhlenbeck operator identifies the positive-index
correctors by induction. The zeroth field depends only on the quadratic jet, and the
capacity coefficient of order `n` depends only on jets through order `2 * n + 2`.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

/-- For two saddle potentials and any solutions of their canonical recursions, equality of
the jets through order `k + 2` gives equality of the correctors at `1 ≤ k ≤ n`. Equality
through order `m + 2` gives equality of the weights at `m ≤ 2 * n`. The quadratic jet
determines the zeroth field and the Gaussian mean, and equality of jets through order
`2 * n + 2` gives equality of the capacity coefficients at order `n`. -/
theorem capCoeff_eq_of_jet_eq {d : ℕ} (n : ℕ) (V V' : EKPotential d) :
    ∃ (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
      (hS' : 0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef),
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        (p' : ℕ → MvPolynomial (Fin d) ℝ)
        (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        (∀ k, 1 ≤ k → k ≤ n →
          (∀ j ≤ k + 2, jet V.U V.isEKPotential.smooth V.z j =
            jet V'.U V'.isEKPotential.smooth V'.z j) → p k = p' k) ∧
        (∀ m ≤ 2 * n,
          (∀ j ≤ m + 2, jet V.U V.isEKPotential.smooth V.z j =
            jet V'.U V'.isEKPotential.smooth V'.z j) →
          weightPoly (saddleCorrectorData V hS).P m =
            weightPoly (saddleCorrectorData V' hS').P m) ∧
        ((jet V.U V.isEKPotential.smooth V.z 2 =
            jet V'.U V'.isEKPotential.smooth V'.z 2) →
          correctorField (saddleCorrectorData V hS) p 0 =
            correctorField (saddleCorrectorData V' hS') p' 0 ∧
          gaussMean (saddleCorrectorData V hS).S (saddleCorrectorData V hS).posDef =
            gaussMean (saddleCorrectorData V' hS').S (saddleCorrectorData V' hS').posDef) ∧
        ((∀ j ≤ 2 * n + 2, jet V.U V.isEKPotential.smooth V.z j =
            jet V'.U V'.isEKPotential.smooth V'.z j) →
          capCoeff (saddleCorrectorData V hS) p hp n =
            capCoeff (saddleCorrectorData V' hS') p' hp' n) := by
  classical
  obtain ⟨hS, _, hN⟩ := ouOperator_triangular_bijOn V
  obtain ⟨hS', _⟩ := existsUnique_correctorSeq V'
  refine ⟨hS, hS', ?_⟩
  intro p hp p' hp'
  let D := saddleCorrectorData V hS
  let D' := saddleCorrectorData V' hS'
  have hdata (hjet : jet V.U V.isEKPotential.smooth V.z 2 =
      jet V'.U V'.isEKPotential.smooth V'.z 2) :
      D.lam = D'.lam ∧ D.e = D'.e ∧ D.S = D'.S ∧
        ∀ j, jet V.U V.isEKPotential.smooth V.z j =
          jet V'.U V'.isEKPotential.smooth V'.z j → D.P j = D'.P j :=
    ((jet_two_determines_hessian V V').2 hjet).2.2.2.2 hS hS'
  have hinj := ouLinear_injective_of_bijOn D.lam D.S hN
  have hseq : ∀ k, 1 ≤ k →
      (∀ j ≤ k + 2, jet V.U V.isEKPotential.smooth V.z j =
        jet V'.U V'.isEKPotential.smooth V'.z j) → p k = p' k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hjet
      obtain ⟨hlam, he, hmat, hP⟩ := hdata (hjet 2 (by omega))
      apply hinj
      simp only [ouLinear_apply]
      have hrec : ouOperator D.lam D.S (p k) = _ := hp k hk
      have hrec' : ouOperator D'.lam D'.S (p' k) = _ := hp' k hk
      rw [← hlam, ← hmat] at hrec'
      change ouOperator D.lam D.S (p k) = ouOperator D.lam D.S (p' k)
      rw [hrec, hrec', hlam, he, hP (k + 2) (hjet _ le_rfl)]
      apply congrArg (fun q =>
        -(∑ i, C (D'.e i) * pderiv i (D'.P (k + 2))) - q)
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [hP (j + 2) (hjet _ (by omega)),
        ih (k - j) (by omega) (by omega) (fun a ha => hjet a (by omega))]
  have hweight (m : ℕ)
      (hjet : ∀ j ≤ m + 2, jet V.U V.isEKPotential.smooth V.z j =
        jet V'.U V'.isEKPotential.smooth V'.z j) :
      weightPoly D.P m = weightPoly D'.P m := by
    have hsum : (∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (D.P (l + 2))) =
        ∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (D'.P (l + 2)) := by
      apply Finset.sum_congr rfl
      intro l hl
      exact congrArg (PowerSeries.monomial l)
        (hjet (l + 2) (by have := (Finset.mem_Icc.mp hl).2; omega))
    unfold weightPoly
    rw [hsum]
  have hleading (hjet : jet V.U V.isEKPotential.smooth V.z 2 =
      jet V'.U V'.isEKPotential.smooth V'.z 2) :
      correctorField D p 0 = correctorField D' p' 0 ∧
        gaussMean D.S D.posDef = gaussMean D'.S D'.posDef := by
    obtain ⟨_, he, hmat, _⟩ := hdata hjet
    constructor
    · simp only [correctorField, ite_true, he]
    · funext q
      simp only [gaussMean, hmat]
  refine ⟨fun k hk _ => hseq k hk, fun m _ => hweight m, hleading, ?_⟩
  intro hjet
  obtain ⟨hlam, he, _, _⟩ := hdata (hjet 2 (by omega))
  have hfield (k : ℕ) (hk : k ≤ n) : correctorField D p k = correctorField D' p' k := by
    by_cases hk0 : k = 0
    · exact hk0 ▸ (hleading (hjet 2 (by omega))).1
    · simp only [correctorField, hk0, ite_false, hlam, he,
        hseq k (by omega) (fun j hj => hjet j (by omega))]
  unfold capCoeff
  change gaussMean D.S D.posDef _ = gaussMean D'.S D'.posDef _
  rw [(hleading (hjet 2 (by omega))).2]
  apply congrArg (gaussMean D'.S D'.posDef)
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hk' : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hl' : l ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl
  rw [hweight (2 * n - k - l) (fun j hj => hjet j (by omega)),
    hfield k hk', hfield l hl']

end EyringKramer

end
