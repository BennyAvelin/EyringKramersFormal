/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Lean
import all Lean.Meta.Match.Match
public import Mathlib

/-!
The reset line clears Lean's per-file auxiliary-proof and matcher caches so each copied
declaration elaborates as it does in its library file. It changes no statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open Lean.Meta (auxLemmasExt)
open Lean.Meta.Match (matcherExt)

section
open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace
namespace EyringKramer

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The Hessian matrix `D²U(x)` of a smooth `U` in the standard basis of `ℝ^d`. -/
def hessianMatrix {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => fderiv ℝ U y) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Potential conditions: `d ≥ 2`, `U ∈ C^∞(ℝ^d)`, `U(x) ≥ c|x|² - C` with `c > 0`, the
confinement condition `|∇U|²/4 - ΔU/2 ≥ 1` outside a compact set, and the only critical points
of `U` are two nondegenerate local minima `mA`, `mB` and a nondegenerate saddle `z` of index one
(exactly one negative eigenvalue of `D²U(z)`, counted with multiplicity), with
`H = U z > max (U mA) (U mB)`. -/
structure IsEKPotential {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (mA mB z : EuclideanSpace ℝ (Fin d)) : Prop where
  two_le_dim : 2 ≤ d
  smooth : ContDiff ℝ (⊤ : ℕ∞) U
  quadratic_lower : ∃ c > 0, ∃ C : ℝ, ∀ x, c * ‖x‖ ^ 2 - C ≤ U x
  confinement : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
    ∀ x ∉ K, 1 ≤ ‖gradient U x‖ ^ 2 / 4 - Δ U x / 2
  fderiv_eq_zero_iff : ∀ x, fderiv ℝ U x = 0 ↔ x = mA ∨ x = mB ∨ x = z
  mA_ne_mB : mA ≠ mB
  mA_ne_z : mA ≠ z
  mB_ne_z : mB ≠ z
  isLocalMin_mA : IsLocalMin U mA
  isLocalMin_mB : IsLocalMin U mB
  det_mA_ne_zero : (hessianMatrix U smooth mA).det ≠ 0
  det_mB_ne_zero : (hessianMatrix U smooth mB).det ≠ 0
  det_z_ne_zero : (hessianMatrix U smooth z).det ≠ 0
  index_one : ((hessianMatrix U smooth z).charpoly.roots.filter (fun r => r < 0)).card = 1
  height : max (U mA) (U mB) < U z

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A smooth confining potential `U` with two nondegenerate minima `mA`, `mB` and one saddle `z`
of index one, satisfying `IsEKPotential U mA mB z`. -/
structure EKPotential (d : ℕ) where
  U : EuclideanSpace ℝ (Fin d) → ℝ
  mA : EuclideanSpace ℝ (Fin d)
  mB : EuclideanSpace ℝ (Fin d)
  z : EuclideanSpace ℝ (Fin d)
  isEKPotential : IsEKPotential U mA mB z

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `Ω_a`: the connected component of `{U < H}`, `H = U z`, containing `mA`. -/
def wellA {d : ℕ} (V : EKPotential d) : Set (EuclideanSpace ℝ (Fin d)) :=
  connectedComponentIn {x | V.U x < V.U V.z} V.mA

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `Ω_b`: the connected component of `{U < H}`, `H = U z`, containing `mB`. -/
def wellB {d : ℕ} (V : EKPotential d) : Set (EuclideanSpace ℝ (Fin d)) :=
  connectedComponentIn {x | V.U x < V.U V.z} V.mB

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `D` is a bounded smooth domain: open, connected and bounded, and near each boundary point
`D` is the negative set of a smooth defining function with nonvanishing derivative. -/
def IsSmoothBoundedDomain {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    ∀ x ∈ frontier D, ∃ W ∈ 𝓝 x, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ y ∈ W, fderiv ℝ φ y ≠ 0) ∧ ∀ y ∈ W, (y ∈ D ↔ φ y < 0)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Terminals `A`, `B`: disjoint closures of bounded smooth domains with `mA ∈ int A`,
`A ⋐ Ω_a`, `mB ∈ int B`, `B ⋐ Ω_b` (the sets are compact, so `⋐` is `⊆`), and `ℝ^d \ B`
connected. -/
structure Terminals {d : ℕ} (V : EKPotential d) where
  A : Set (EuclideanSpace ℝ (Fin d))
  B : Set (EuclideanSpace ℝ (Fin d))
  exists_domain_A : ∃ D, IsSmoothBoundedDomain D ∧ A = closure D
  exists_domain_B : ∃ D, IsSmoothBoundedDomain D ∧ B = closure D
  disjoint : Disjoint A B
  mA_mem_interior : V.mA ∈ interior A
  subset_wellA : A ⊆ wellA V
  mB_mem_interior : V.mB ∈ interior B
  subset_wellB : B ⊆ wellB V
  isConnected_compl_B : IsConnected Bᶜ

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The unnormalized Gibbs measure `dμ_ε = e^{-U/ε} dx`, `0 < ε ≤ 1`. -/
def gibbs {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V.U x / ε))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `g` is a weak gradient of `u`: both are locally integrable and
`∫ u ∂_v φ = -∫ (g · v) φ` for every test function `φ ∈ C_c^∞(ℝ^d)` and direction `v`. -/
def IsWeakGradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  LocallyIntegrable u ∧ LocallyIntegrable g ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ v : EuclideanSpace ℝ (Fin d),
        ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The capacity `cap_ε(A,B) = inf {ε ∫ |∇u|² dμ_ε : u ∈ H¹(μ_ε), u = 1 on A, u = 0 on B}`.
`H¹(μ_ε)`: locally Sobolev `u` with `u, ∇u ∈ L²(μ_ε)`; the terminal values are almost-everywhere
equalities on the interiors of `A` and `B`. -/
def capacity {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ (u : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_ : IsWeakGradient u g ∧ MemLp u 2 (gibbs V ε) ∧ MemLp g 2 (gibbs V ε) ∧
      (∀ᵐ x, x ∈ interior Tm.A → u x = 1) ∧ (∀ᵐ x, x ∈ interior Tm.B → u x = 0)),
    ENNReal.ofReal ε * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The spectral projection of `H_z = D²U(z)` onto its negative eigenspace, `1_{(-∞,0)}(H_z)`,
by the continuous functional calculus. For an `EKPotential` it is `e eᵀ` for a unit eigenvector
`e` of the negative eigenvalue (`saddleAxis_spec`). -/
def saddleProj {d : ℕ} (V : EKPotential d) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) (hessianMatrix V.U V.isEKPotential.smooth V.z)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The canonical unit vector `e` spanning the unstable direction at the saddle. With
`Π = saddleProj V = e eᵀ`, let `k` be the first coordinate at which the diagonal entry
`Π_kk = e_k²` is largest; then `e = Π e_k / √Π_kk`. Sign convention: the coordinate of `e` of
largest absolute value (the first such) is positive. -/
def saddleAxis {d : ℕ} (V : EKPotential d) : EuclideanSpace ℝ (Fin d) :=
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) V.isEKPotential.two_le_dim⟩, Finset.mem_univ _⟩
  let k := (Finset.univ.filter fun i => saddleProj V i i =
      Finset.univ.sup' hd fun j => saddleProj V j j).min' (by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => saddleProj V j j
    exact ⟨j, by simp [hjeq]⟩)
  (Real.sqrt (saddleProj V k k))⁻¹ • WithLp.toLp 2 (saddleProj V *ᵥ Pi.single k 1)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `λ = -eᵀ H_z e` for the canonical unstable unit vector `e`, so that `-λ` is the negative
eigenvalue of `H_z` (`saddleAxis_spec`). -/
def saddleLam {d : ℕ} (V : EKPotential d) : ℝ :=
  -(WithLp.ofLp (saddleAxis V) ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `I_ε = ∫_ℝ e^{-g(s)/ε} ds` with `g(s) = λ s² / 2`. -/
def saddleI {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ s : ℝ, Real.exp (-(saddleLam V / 2 * s ^ 2) / ε)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `Z_ε = ∫_{ℝ^{d-1}} e^{-G(y)/ε} dy`, `G(y) = yᵀ Q y / 2`: the transverse coordinates `y`
range over the hyperplane `e^⊥`, `Q` is `D²U(z)` restricted to it, and `dy` is its Lebesgue
measure `μHE[d-1]`. -/
def saddleZ {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ y in ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))),
    Real.exp (-(1 / 2 * (WithLp.ofLp y ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp y)) / ε) ∂μHE[d - 1]

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The capacity prefactor `K_ε = ε e^{-H/ε} Z_ε / I_ε`, `H = U z`. -/
def saddleK {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ε * Real.exp (-V.U V.z / ε) * saddleZ V ε / saddleI V ε

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `|D²U(z)| = D²U(z) + 2λ e eᵀ`, which is `diag(λ, Q)` in the saddle coordinates: the
positive-definite precision matrix of the centered saddle Gaussian. -/
def saddleAbsHessian {d : ℕ} (V : EKPotential d) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix V.U V.isEKPotential.smooth V.z +
    (2 * saddleLam V) • vecMulVec (WithLp.ofLp (saddleAxis V)) (WithLp.ofLp (saddleAxis V))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The homogeneous Taylor polynomial `P_j(ξ) = D^jU(x)[ξ, …, ξ] / j!` of a smooth `U` at `x`, as
a polynomial in the standard coordinates `ξ₀, …, ξ_{d-1}`. -/
def jet {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ f : Fin j → Fin d,
    C (iteratedFDeriv ℝ j U x (fun k => EuclideanSpace.single (f k) 1) / j.factorial) *
      ∏ k, X (f k)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- Generic algebraic data for the polynomial corrector calculus: `λ > 0`, a unit vector `e`
(`σ = e · ξ`), a positive-definite precision matrix `S` and polynomials `P_j`. These data need
not come from a potential: no relation between `S`, `e` and `λ` and no homogeneity of `P_j` is
required. The saddle data `saddleCorrectorData V h` are built from the potential, with
`S = D²U(z) + 2λeeᵀ = diag(λ, Q)` and `P_j` the Taylor jets at `z`. -/
structure CorrectorData (d : ℕ) where
  lam : ℝ
  e : EuclideanSpace ℝ (Fin d)
  S : Matrix (Fin d) (Fin d) ℝ
  P : ℕ → MvPolynomial (Fin d) ℝ
  lam_pos : 0 < lam
  norm_e : ‖e‖ = 1
  posDef : S.PosDef

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The corrector data of the saddle: `λ`, `e`, the precision `D²U(z) + 2λ e eᵀ` and the jets
`P_j` of `U` at `z`. The proof argument supplies `λ > 0`, `‖e‖ = 1` and positive definiteness of
the precision matrix. -/
def saddleCorrectorData {d : ℕ} (V : EKPotential d)
    (h : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef) : CorrectorData d where
  lam := saddleLam V
  e := saddleAxis V
  S := saddleAbsHessian V
  P := jet V.U V.isEKPotential.smooth V.z
  lam_pos := h.1
  norm_e := h.2.1
  posDef := h.2.2

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `𝓐 p = λ p - 𝓛 p` with `𝓛 = Δ_ξ - (S ξ) · ∇_ξ`, on polynomials in the standard coordinates.
With `S = diag(λ, Q)` in the saddle coordinates this is
`𝓛 = ∂_σσ - λσ∂_σ + Δ_η - Qη · ∇_η`. -/
def ouOperator {d : ℕ} (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  C lam * p -
    (∑ i, pderiv i (pderiv i p) - ∑ i, ∑ j, C (S i j) * X j * pderiv i p)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The polynomial corrector recursion for data `D`: each `p k` with `k ≥ 1` satisfies an
equation for `ouOperator D.lam D.S`, with forcing determined by derivatives of `D.P (k + 2)` and
by `D.P (j + 2)` and `p (k - j)` for `1 ≤ j < k`. The value `p 0` is not constrained. -/
def IsCorrectorSeq {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ k, 1 ≤ k →
    ouOperator D.lam D.S (p k) =
      -(∑ i, C (D.e i) * pderiv i (D.P (k + 2))) -
        ∑ j ∈ Finset.Ico 1 k,
          (∑ i, pderiv i (D.P (j + 2)) * pderiv i (p (k - j)) -
            C D.lam * (∑ i, C (D.e i) * X i) * (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) *
              p (k - j))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The weight polynomial `w_m = [t^m] exp(-∑_{ℓ=1}^m t^ℓ P_{ℓ+2})`. -/
def weightPoly {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  PowerSeries.coeff m
    (PowerSeries.subst (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2)))
      (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The vector polynomials `r_0 = e` and `r_k = ∇p_k - λ σ p_k e` (`k ≥ 1`), `σ = e · ξ`. -/
def correctorField {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) :
    Fin d → MvPolynomial (Fin d) ℝ :=
  if k = 0 then fun i => C (D.e i)
  else fun i => pderiv i (p k) - C D.lam * (∑ j, C (D.e j) * X j) * p k * C (D.e i)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The expectation of a polynomial under the centered Gaussian with positive-definite precision
matrix `S` (covariance `S⁻¹`): `E_{γ_z}` with `S = diag(λ, Q)`, `E_{γ_a}` with `S = H_a`. -/
def gaussMean {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (_hS : S.PosDef)
    (q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ ξ, eval (WithLp.ofLp ξ) q ∂ProbabilityTheory.multivariateGaussian 0 S⁻¹

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The capacity coefficient `b_n = E_{γ_z} ∑_{m+k+ℓ=2n, 0 ≤ k,ℓ ≤ n} w_m r_k · r_ℓ`, for the
corrector sequence `p` of the data `D`. -/
def capCoeff {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (_hp : IsCorrectorSeq D p) (n : ℕ) : ℝ :=
  gaussMean D.S D.posDef
    (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      weightPoly D.P (2 * n - k - l) *
        ∑ i, correctorField D p k i * correctorField D p l i)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The normalized capacity `(capacity Tm ε).toReal / saddleK V ε` is `1 + O(ε)` as `ε → 0⁺`.
For any saddle corrector sequence, its expansion through order `M` has coefficients `capCoeff`,
constant coefficient `1`, and remainder `O(ε^(M+1))`. The canonical saddle eigenvalue is
positive, its direction has unit norm, and its reflected Hessian is positive definite. -/
theorem capacity_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal / saddleK V ε - 1| ≤ C * ε) ∧
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 0 = 1 ∧
        ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal / saddleK V ε -
              ∑ n ∈ Finset.range (M + 1),
                capCoeff (saddleCorrectorData V hS) p hp n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) := by sorry

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `γ` is piecewise `C¹` on `[0,1]`: there is a partition `0 = t₀ < ⋯ < tₙ = 1` such that `γ`
is `C¹` on every closed piece `[tᵢ, tᵢ₊₁]`. -/
def IsPiecewiseC1 {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ n : ℕ, ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ t (Fin.last n) = 1 ∧ StrictMono t ∧
    ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (t i.castSucc) (t i.succ))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The weighted distance `d_ε(A,B) = inf_γ ∫₀¹ e^{U(γ(t))/ε} |γ'(t)| dt` over piecewise `C¹`
paths `γ` with `γ 0 ∈ A` and `γ 1 ∈ B`. -/
def weightedDist {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin d)) (_ : IsPiecewiseC1 γ ∧ γ 0 ∈ Tm.A ∧ γ 1 ∈ Tm.B),
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (V.U (γ t) / ε)) * ‖deriv γ t‖ₑ

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `S` is a closed embedded `C¹` hypersurface (closed as a subset, not necessarily compact): near
each of its points it is the zero set of a `C¹` function with nonvanishing derivative. -/
def IsC1Hypersurface {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ ∧
    (∀ y ∈ W, fderiv ℝ φ y ≠ 0) ∧ ∀ y ∈ W, (y ∈ S ↔ φ y = 0)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `𝒮(A,B)`: closed embedded `C¹` hypersurfaces disjoint from `A ∪ B` that meet every piecewise
`C¹` path joining `A` to `B`. -/
def separatingSurfaces {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {S | IsC1Hypersurface S ∧ Disjoint S (A ∪ B) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ → γ 0 ∈ A → γ 1 ∈ B →
      ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S}

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The separating area `V_ε(A,B) = inf_{Σ ∈ 𝒮(A,B)} ∫_Σ e^{-U/ε} d𝓗^{d-1}`, with the Euclidean
(Lebesgue-normalized) Hausdorff measure `μHE[d-1]`. -/
def minCut {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ S ∈ separatingSurfaces Tm.A Tm.B,
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-V.U x / ε)) ∂μHE[d - 1]

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- A mass ball `B_a = B(mA, r)`: a ball centered at `mA` with closure in `Ω_a`. -/
structure MassBall {d : ℕ} (V : EKPotential d) where
  r : ℝ
  r_pos : 0 < r
  closedBall_subset : Metric.closedBall V.mA r ⊆ wellA V

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The local Gibbs mass `M_{a,ε} = ∫_{B_a} e^{-U/ε} dx`. -/
def wellMass {d : ℕ} {V : EKPotential d} (Ba : MassBall V) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ x in Metric.ball V.mA Ba.r, Real.exp (-V.U x / ε)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The leading Eyring–Kramers time
`T_EK(ε) = (2π/λ) √(|det H_z| / det H_a) e^{(H - U(m_a))/ε}`. -/
def ekTime {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  2 * Real.pi / saddleLam V *
    Real.sqrt (|(hessianMatrix V.U V.isEKPotential.smooth V.z).det| /
      (hessianMatrix V.U V.isEKPotential.smooth V.mA).det) *
    Real.exp ((V.U V.z - V.U V.mA) / ε)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `T` is a nonnegative classical solution of `-L_ε T = 1` outside `B` with zero data on `B`:
`T` is continuous on `ℝ^d`, vanishes on `B`, is `C²` on the open set `ℝ^d \ B`, satisfies
`ε ΔT - ∇U · ∇T = -1` there, and `T ≥ 0`. -/
def IsNonnegPoissonSolution {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous T ∧ (∀ x ∈ Tm.B, T x = 0) ∧ ContDiffOn ℝ 2 T Tm.Bᶜ ∧
    (∀ x ∈ Tm.Bᶜ, (ε : ℝ) * Δ T x - ⟪gradient V.U x, gradient T x⟫ = -1) ∧ ∀ x, 0 ≤ T x

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- `T` is the analytic mean hitting time: the least nonnegative classical solution of
`-L_ε T = 1` outside `B` with zero data on `B`. Existence and uniqueness are given by
`meanHittingTime_existsUnique`. -/
def IsMeanHittingTime {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsNonnegPoissonSolution Tm ε T ∧ ∀ S, IsNonnegPoissonSolution Tm ε S → ∀ x, T x ≤ S x

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The mass coefficient `a_n = E_{γ_a} w_{a,2n}`, with `γ_a` of positive-definite precision
`S = H_a` and `P = P_{a,·}`. -/
def massCoeff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) : ℝ :=
  gaussMean S hS (weightPoly P (2 * n))

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- The mean-time coefficients `c_0 = 1`, `c_n = a_n - ∑_{j=1}^n b_j c_{n-j}`. -/
def timeCoeff (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => a (n + 1) - ∑ j : Fin (n + 1), b (j + 1) * timeCoeff a b (n - j)

run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}
/-- For analytic mean hitting times `T ε`, a compact `K ⊆ wellA V`, and any mass ball `Ba`,
uniformly for `x ∈ K` as `ε → 0⁺`:
`T ε x * (capacity Tm ε).toReal / wellMass Ba ε = 1 + O(exp (-c / ε))` for some `c > 0`.
Replacing capacity by `ε exp (U(z)/ε) minCut / weightedDist` gives relative error `O(ε)`. The
ratio `T ε x / ekTime V ε` has an expansion to every finite order with coefficients `timeCoeff`
formed from the mass and capacity coefficients, and remainder `O(ε^(M+1))` through order `M`.
The saddle precision and minimum Hessian are positive definite. -/
theorem meanTime_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V)
    (Ba : MassBall V) {T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : ∀ ε, IsMeanHittingTime Tm ε (T ε)) :
    (∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤ C * Real.exp (-c / ε)) ∧
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x / (wellMass Ba ε /
            (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal)) -
          1| ≤ C * ε) ∧
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) (M : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / ekTime V ε -
              ∑ n ∈ Finset.range (M + 1),
                timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                    (jet V.U V.isEKPotential.smooth V.mA))
                  (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) := by sorry

end EyringKramer
end

end
