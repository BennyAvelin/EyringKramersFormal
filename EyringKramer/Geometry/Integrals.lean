/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Passage
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.WeightedDist
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Path lengths, surface areas and the two cubic envelopes

Path regularity and integral formulas for weighted lengths and separating areas.
Nonnegative integrals retain infinite surface areas. The cubic is the Taylor jet in
canonical ambient coordinates; reversing the longitudinal coordinate replaces its
argument by `ς * s`.
-/

@[expose] public noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

namespace EyringKramer

variable {d : ℕ}

/-- A path that is `C¹` on `[0,1]` is piecewise `C¹` on that interval. -/
theorem IsPiecewiseC1.of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) : IsPiecewiseC1 γ := by
  refine ⟨1, fun i => (i.val : ℝ), Nat.cast_zero, ?_,
    Nat.strictMono_cast.comp Fin.val_strictMono, ?_⟩
  · exact Nat.cast_one
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Nat.zero_add,
      Nat.cast_zero, Nat.cast_one] using hγ

/-- Piecewise `C¹` paths are absolutely continuous on `[0,1]`. -/
theorem IsPiecewiseC1.absolutelyContinuousOnInterval
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsPiecewiseC1 γ) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  obtain ⟨n, t, hzero, hone, hmono, hpiece⟩ := hγ
  rw [← hzero, ← hone]
  apply AbsolutelyContinuousOnInterval.of_subdivision
  intro i
  apply ContDiffOn.absolutelyContinuousOnInterval
  simpa only [uIcc_of_le (hmono i.castSucc_lt_succ).le] using hpiece i

/-- Weighted length on `[a,b]`, with density `exp(V.U (γ t) / ε)` against the path speed. -/
def pathWeightedLength (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (Real.exp (V.U (γ t) / ε)) * ‖deriv γ t‖ₑ

/-- Ordinary length on a parameter subinterval. -/
def pathLength (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ

/-- Weighted Hausdorff area of a set, with density `exp(-V.U x / ε)` against
`(d - 1)`-dimensional Hausdorff measure. -/
def surfaceWeightedArea (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal (Real.exp (-V.U x / ε)) ∂μHE[d - 1]

/-- The cubic Taylor jet of `V.U` at `V.z`, evaluated on `s • saddleAxis V`. -/
def saddleLongCubic (V : EKPotential d) (s : ℝ) : ℝ :=
  eval (WithLp.ofLp (s • saddleAxis V)) (jet V.U V.isEKPotential.smooth V.z 3)

/-- The cubic Taylor jet of `V.U` at `V.z`, evaluated on an ambient displacement `y`.
Its restriction to `(ℝ ∙ saddleAxis V)ᗮ` gives the transverse cubic. -/
def saddleTransCubic (V : EKPotential d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eval (WithLp.ofLp y) (jet V.U V.isEKPotential.smooth V.z 3)

/-- The longitudinal envelope `-saddleLongQuad V s + saddleLongCubic V s - C * s⁴`. -/
def longitudinalEnvelope (V : EKPotential d) (C s : ℝ) : ℝ :=
  -saddleLongQuad V s + saddleLongCubic V s - C * s ^ 4

/-- The transverse envelope `saddleTransQuad V y + saddleTransCubic V y + C * ‖y‖⁴`. -/
def transverseEnvelope (V : EKPotential d) (C : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  saddleTransQuad V y + saddleTransCubic V y + C * ‖y‖ ^ 4

/-- The tube axis, affinely reparametrized to `[0,1]`. -/
def tubeAxis {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ}
    (T : AccessTube V Tm r ς) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  T.Ψ (T.tMinus + (T.tPlus - T.tMinus) * t, 0)

/-- Weighted length of the two access portions of the unreparametrized tube axis. -/
def tubeAxisAccessLength {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ}
    (T : AccessTube V Tm r ς) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  pathWeightedLength V ε (fun t => T.Ψ (t, 0)) T.tMinus (-neckL V r) +
    pathWeightedLength V ε (fun t => T.Ψ (t, 0)) (neckL V r) T.tPlus

/-- The level set `{x | Z.ζ x = 1 / 2}` used for the upper area bound. -/
def separatorHalfLevel {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ} {p : ℝ → ℝ}
    (Z : Separator V Tm r ς p) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Z.ζ x = 1 / 2}

/-- Weighted distance is the infimum of the weighted lengths of joining paths. -/
theorem weightedDist_eq_iInf_pathWeightedLength {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    weightedDist Tm ε =
      ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin d))
        (_ : IsPiecewiseC1 γ ∧ γ 0 ∈ Tm.A ∧ γ 1 ∈ Tm.B),
        pathWeightedLength V ε γ 0 1 :=
  rfl

/-- The minimum cut is the infimum of the weighted areas of separating surfaces. -/
theorem minCut_eq_iInf_surfaceWeightedArea {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    minCut Tm ε = ⨅ S ∈ separatingSurfaces Tm.A Tm.B, surfaceWeightedArea V ε S :=
  rfl

end EyringKramer

end
