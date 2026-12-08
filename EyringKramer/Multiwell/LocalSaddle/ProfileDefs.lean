/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Lib.Calculus.Taylor

/-! # Increasing saddle profiles and the local trial calculation

The polynomial fields and weights are the shared corrector objects. Only the increasing scalar
profile, the bare energy scale, and the local patch formulas are new.
-/

@[expose] public noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

variable {d : ℕ}

/-- The quadratic with precision `S`, on centered coordinates. -/
def precisionQuadratic (S : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct (WithLp.ofLp ξ) (S *ᵥ WithLp.ofLp ξ) / 2

/-- A centered axial interval times a transverse ellipsoid, in ambient coordinates. -/
def productBox (a e : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | lam * ⟪x - a, e⟫ ^ 2 / 2 < 4 * r ∧
    precisionQuadratic S (x - a - ⟪x - a, e⟫ • e) < r}

/-- The quadratic Taylor term at an arbitrary point. -/
def quadraticTerm (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (a ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ 2 u a (fun _ => ξ) / 2

/-- The smoothly continued logarithm of the normalized Taylor weight. -/
def weightExponent (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -secondOrderRemainder u a t ξ

/-- The normalized Taylor weight, including at scale zero. -/
def normalizedWeight (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (weightExponent u a t ξ)

/-- The positive derivative of the increasing Gaussian primitive. -/
def profileDerivative (lam s : ℝ) : ℝ :=
  Real.sqrt (lam / (2 * Real.pi)) * Real.exp (-lam * s ^ 2 / 2)

/-- The increasing Gaussian primitive. -/
def increasingProfile (lam s : ℝ) : ℝ :=
  Real.sqrt (lam / (2 * Real.pi)) * ∫ t in Iio s, Real.exp (-lam * t ^ 2 / 2)

/-- The increasing scalar corrector profiles, with the separate order-zero primitive. -/
def profile (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if k = 0 then increasingProfile D.lam ⟪ξ, D.e⟫
  else profileDerivative D.lam ⟪ξ, D.e⟫ * eval (WithLp.ofLp ξ) (p k)

/-- The finite rescaled scalar profile. -/
def profileSum (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (n : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), δ ^ k * profile D p k ξ

/-- The bare saddle energy scale, without the leading prefactor. -/
def energyScale (d : ℕ) (H : ℝ) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-H / ε)

/-- The polynomial energy coefficient with profile indices cut at `n`. -/
def energyPolynomial (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (n m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    if k + l ≤ m then
      weightPoly D.P (m - k - l) * ∑ i, correctorField D p k i * correctorField D p l i
    else 0

/-- The Taylor current of the increasing profiles. -/
def current (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range (m + 1),
    eval (WithLp.ofLp ξ) (weightPoly D.P (m - k)) • gradient (profile D p k) ξ

variable {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

theorem productBox_saddle_eq_domain (N : SaddleBox z) :
    productBox z.val z.axis z.lam z.precision N.r = N.domain := rfl

/-- The local patched trial, with the prescribed lifting on the entire boundary. -/
def trial (N : SaddleBox z) (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lifting N x + χ x *
    (profileSum F.data p n (Real.sqrt ε) ((Real.sqrt ε)⁻¹ • (x - z.val)) - lifting N x)

/-- The leading gradient field in physical coordinates. -/
def mainField (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (χ x / Real.sqrt ε) •
    ∑ k ∈ Finset.range (n + 1), (Real.sqrt ε) ^ k •
      gradient (profile F.data p k) ((Real.sqrt ε)⁻¹ • (x - z.val))

/-- The patch defect field `b`. -/
def patchField (N : SaddleBox z) (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (trial N F p χ n ε) x - mainField F p χ n ε x

/-- The exact weighted profile field minus its Taylor current sum. -/
def fieldError (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (n : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  normalizedWeight U.U z.val δ ξ •
      (∑ k ∈ Finset.range (n + 1), δ ^ k • gradient (profile F.data p k) ξ) -
    ∑ m ∈ Finset.range (n + 1), δ ^ m • current F.data p m ξ

/-- The physical field error entering the residual pairing. -/
def residualField (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let δ := Real.sqrt ε
  let ξ := δ⁻¹ • (x - z.val)
  (χ x / δ / normalizedWeight U.U z.val δ ξ) • fieldError F p n δ ξ

/-- The scalar source left by integration by parts of the cutoff Taylor currents. -/
def cutoffSource (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (ε : Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let δ := Real.sqrt ε
  let ξ := δ⁻¹ • (x - z.val)
  (-δ / normalizedWeight U.U z.val δ ξ) *
    inner ℝ (∑ m ∈ Finset.range (n + 1), δ ^ m • current F.data p m ξ) (gradient χ x)

theorem profile_zero (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    profile D p 0 ξ = increasingProfile D.lam ⟪ξ, D.e⟫ := by
  simp only [profile, ite_true]

theorem normalizedWeight_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    normalizedWeight u a t ξ = Real.exp (-secondOrderRemainder u a t ξ) := rfl

end EyringKramer.Multiwell.LocalSaddle

end
