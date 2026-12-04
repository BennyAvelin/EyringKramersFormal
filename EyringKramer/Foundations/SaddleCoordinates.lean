/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleI
public import EyringKramer.Frozen.Defs.SaddleZ
public import EyringKramer.Frozen.Defs.WellA

/-!
# Saddle coordinates and the neck

For the canonical saddle axis `e`, the longitudinal and transverse coordinates are
`s = e · (x - z)` and `y = (x - z) - s e`. They split the quadratic part of the potential
at the saddle and define its Taylor remainder. A choice of sign `ς` gives the oriented
chart `z + sςe + y` on `ℝ × e^⊥`. In the starting-well orientation the negative axis
enters `wellA V` locally.

Quadratic sublevels define the longitudinal intervals, the transverse disk, the neck
and its enclosing box. The neck profile is a smooth nonincreasing longitudinal cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-! ### Coordinates and the quadratic parts -/

/-- The canonical longitudinal coordinate `s(x) = e · (x - z)`. -/
def saddleS (V : EKPotential d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪saddleAxis V, x - V.z⟫

/-- The transverse coordinate `y(x) = (x - z) - s(x) e`, a vector of `e^⊥` when `|e| = 1`. -/
def saddleY (V : EKPotential d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (x - V.z) - saddleS V x • saddleAxis V

/-- The longitudinal quadratic term `g(s) = λs²/2`, which is subtracted in the saddle expansion. -/
def saddleLongQuad (V : EKPotential d) (s : ℝ) : ℝ :=
  saddleLam V / 2 * s ^ 2

/-- The saddle Hessian quadratic form `G(y) = yᵀ H_z y / 2`, used for transverse displacements. -/
def saddleTransQuad (V : EKPotential d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 * (WithLp.ofLp y ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp y)

/-- The longitudinal coordinate `saddleS V` is continuous. -/
theorem continuous_saddleS (V : EKPotential d) : Continuous (saddleS V) := by
  unfold saddleS
  fun_prop

/-- The transverse coordinate `saddleY V` is continuous. -/
theorem continuous_saddleY (V : EKPotential d) : Continuous (saddleY V) := by
  unfold saddleY
  exact (continuous_id.sub continuous_const).sub
    ((continuous_saddleS V).smul continuous_const)

/-- The longitudinal quadratic term `saddleLongQuad V` is continuous. -/
theorem continuous_saddleLongQuad (V : EKPotential d) : Continuous (saddleLongQuad V) := by
  unfold saddleLongQuad
  fun_prop

/-- The transverse quadratic term `saddleTransQuad V` is continuous. -/
theorem continuous_saddleTransQuad {d : ℕ} (V : EKPotential d) :
    Continuous (saddleTransQuad V) := by
  unfold saddleTransQuad dotProduct Matrix.mulVec
  fun_prop

/-- The transverse quadratic term is homogeneous of degree two. -/
theorem saddleTransQuad_smul (V : EKPotential d) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    saddleTransQuad V (t • y) = t ^ 2 * saddleTransQuad V y := by
  simp only [saddleTransQuad, WithLp.ofLp_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The saddle Taylor remainder `R = U - H + g(s) - G(y)` with `H = U(z)`. -/
def saddleRemainder (V : EKPotential d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  V.U x - V.U V.z + saddleLongQuad V (saddleS V x) - saddleTransQuad V (saddleY V x)

/-- The longitudinal normalizing integral is the integral of the Gaussian with quadratic exponent
`saddleLongQuad`. -/
theorem saddleI_eq (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    saddleI V ε = ∫ s : ℝ, Real.exp (-saddleLongQuad V s / ε) :=
  rfl

/-- The transverse normalizing integral is the Gaussian integral on the orthogonal complement of the
saddle axis. -/
theorem saddleZ_eq (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    saddleZ V ε = ∫ y in ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))),
      Real.exp (-saddleTransQuad V y / ε) ∂μHE[d - 1] :=
  rfl

/-- For a unit saddle axis, the transverse coordinate lies in its orthogonal complement. -/
theorem saddleY_mem_orthogonal (V : EKPotential d) (he : ‖saddleAxis V‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) : saddleY V x ∈ (ℝ ∙ saddleAxis V)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h1 : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [saddleY, inner_sub_right, inner_smul_right, h1, mul_one, saddleS, sub_self]

/-- A point is the saddle plus its longitudinal and transverse displacements. -/
theorem eq_add_saddleS_smul_add_saddleY (V : EKPotential d) (x : EuclideanSpace ℝ (Fin d)) :
    x = V.z + saddleS V x • saddleAxis V + saddleY V x := by
  simp only [saddleY]
  abel

/-! ### Frames, orientation and the saddle chart -/

/-- The first standard coordinate index of `ℝ^d`, used for the longitudinal coordinate. -/
def saddleIdx (V : EKPotential d) : Fin d :=
  ⟨0, by have := V.isEKPotential.two_le_dim; omega⟩

/-- An orthogonal saddle frame `O` with orientation `ς = ±1` maps the first coordinate vector
to `ς • saddleAxis V`. -/
def IsSaddleFrame (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ) : Prop :=
  (ς = 1 ∨ ς = -1) ∧ O (EuclideanSpace.single (saddleIdx V) 1) = ς • saddleAxis V

/-- The sign `ς = ±1` is oriented toward the starting well on the negative axis if
`z - tςe` lies in `wellA V` for all sufficiently small `t > 0`. -/
def IsWellAOrientation (V : EKPotential d) (ς : ℝ) : Prop :=
  (ς = 1 ∨ ς = -1) ∧
    ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, V.z - (t * ς) • saddleAxis V ∈ wellA V

/-- The oriented saddle chart sends `(s, y)` to `z + sςe + y` for `y ∈ e^⊥`. -/
def saddleChart (V : EKPotential d) (ς : ℝ) (q : ℝ × (ℝ ∙ saddleAxis V)ᗮ) :
    EuclideanSpace ℝ (Fin d) :=
  V.z + (q.1 * ς) • saddleAxis V + (q.2 : EuclideanSpace ℝ (Fin d))

/-! ### Quadratic sublevels defining the neck -/

/-- `I = {g < 4r}`. -/
def neckI (V : EKPotential d) (r : ℝ) : Set ℝ :=
  {s | saddleLongQuad V s < 4 * r}

/-- `J = {g < r/16}`. -/
def neckJ (V : EKPotential d) (r : ℝ) : Set ℝ :=
  {s | saddleLongQuad V s < r / 16}

/-- The half-length `L = √(8r/λ)` of `I = (-L, L)`. -/
def neckL (V : EKPotential d) (r : ℝ) : ℝ :=
  Real.sqrt (8 * r / saddleLam V)

/-- The half-length `j = √(r/(8λ))` of `J = (-j, j)`. -/
def neckj (V : EKPotential d) (r : ℝ) : ℝ :=
  Real.sqrt (r / (8 * saddleLam V))

/-- The transverse disk `Y = {G < r}` in the hyperplane `e^⊥`. -/
def neckY (V : EKPotential d) (r : ℝ) : Set (ℝ ∙ saddleAxis V)ᗮ :=
  {y | saddleTransQuad V y < r}

/-- The neck `N = I × Y`, as a subset of `ℝ^d`. -/
def neck (V : EKPotential d) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | saddleLongQuad V (saddleS V x) < 4 * r ∧ saddleTransQuad V (saddleY V x) < r}

/-- The neck is open as the intersection of two strict sublevels of continuous functions. -/
theorem isOpen_neck (V : EKPotential d) (r : ℝ) : IsOpen (neck V r) := by
  have hs : Continuous (fun x => saddleLongQuad V (saddleS V x)) := by
    unfold saddleLongQuad saddleS
    fun_prop
  have hy : Continuous (fun x => saddleTransQuad V (saddleY V x)) := by
    unfold saddleTransQuad saddleY saddleS
    fun_prop
  exact (isOpen_lt hs continuous_const).inter (isOpen_lt hy continuous_const)

/-- The box `E = {g < 5r, G < 2r}`, as a subset of `ℝ^d`. -/
def neckBox (V : EKPotential d) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | saddleLongQuad V (saddleS V x) < 5 * r ∧ saddleTransQuad V (saddleY V x) < 2 * r}

private theorem setOf_saddleLongQuad_lt (V : EKPotential d) (hlam : 0 < saddleLam V) (c : ℝ) :
    {s | saddleLongQuad V s < c} = Ioo (-Real.sqrt (2 * c / saddleLam V))
      (Real.sqrt (2 * c / saddleLam V)) := by
  ext s
  simp only [mem_ofPred_eq, mem_Ioo, saddleLongQuad, ← abs_lt]
  rw [Real.lt_sqrt (abs_nonneg s), sq_abs, lt_div_iff₀ hlam]
  constructor <;> intro h <;> linarith

/-- If `λ > 0`, the outer longitudinal sublevel is `(-neckL V r, neckL V r)`. -/
theorem neckI_eq_Ioo (V : EKPotential d) (hlam : 0 < saddleLam V) (r : ℝ) :
    neckI V r = Ioo (-neckL V r) (neckL V r) := by
  rw [neckI, setOf_saddleLongQuad_lt V hlam, neckL]
  ring_nf

/-- If `λ > 0`, the inner longitudinal sublevel is `(-neckj V r, neckj V r)`. -/
theorem neckJ_eq_Ioo (V : EKPotential d) (hlam : 0 < saddleLam V) (r : ℝ) :
    neckJ V r = Ioo (-neckj V r) (neckj V r) := by
  rw [neckJ, setOf_saddleLongQuad_lt V hlam, neckj]
  congr 2 <;> field_simp <;> ring_nf

/-! ### The neck profile -/

/-- The neck profile `p` is smooth and nonincreasing with values in `[0, 1]`.
It is one for `s ≤ -j` and zero for `s ≥ j`, strictly decreasing on `[-j, j]`, with
`p(0) = 1/2` and `p'(0) < 0`. -/
def IsNeckProfile (j : ℝ) (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) p ∧ Antitone p ∧ (∀ s, p s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ -j, p s = 1) ∧
    (∀ s, j ≤ s → p s = 0) ∧ StrictAntiOn p (Icc (-j) j) ∧ p 0 = 1 / 2 ∧ deriv p 0 < 0

end EyringKramer

end
