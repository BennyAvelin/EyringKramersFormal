/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Regularity.Classical

/-!
# Identifying the classical Gibbs generator

The scalar divergence identity converts the weak Gibbs equation into a pointwise
generator equation with continuous forcing.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Laplacian

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- At a point where `a` and the derivative of `q` are differentiable, `div (a • ∇q)` is
`a Δq` plus the inner product of the gradients of `a` and `q`. -/
theorem scalar_divMatrixGradient_eq {a q : 𝓔 → ℝ} {x : 𝓔}
    (ha : DifferentiableAt ℝ a x) (hq : DifferentiableAt ℝ (fderiv ℝ q) x) :
    TauCeti.PDE.divMatrixGradient (fun y => a y • (1 : Matrix (Fin d) (Fin d) ℝ)) q x =
      a x * Δ q x + ⟪gradient a x, gradient q x⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hentry (i j : Fin d) :
      (fun y => (a y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) = if i = j then a else 0 := by
    ext y
    by_cases hij : i = j <;> simp [hij]
  have hdiff (i j : Fin d) :
      DifferentiableAt ℝ (fun y => (a y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x := by
    rw [hentry]
    split_ifs
    · exact ha
    · exact differentiableAt_const _
  rw [TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul hdiff hq,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hq,
    ← b.sum_fderiv_mul_inner a x (gradient q x), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (∑ j, (fun y => (a y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x *
      fderiv ℝ (fderiv ℝ q) x (b i) (b j)) = _
    rw [Finset.sum_eq_single i]
    · simp [fderiv_clm_apply hq (differentiableAt_const (b i))]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  · apply Finset.sum_congr rfl
    intro i _
    simp only [hentry]
    rw [Finset.sum_eq_single i]
    · simp [b]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp

/-- Where the derivative of `q` is differentiable, the divergence-form operator with scalar
coefficient `ε * gibbsDensity V ε` equals `gibbsDensity V ε` times `ekGenerator V ε` on `q`. -/
theorem gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1)
    {q : 𝓔 → ℝ} {x : 𝓔} (hq : DifferentiableAt ℝ (fderiv ℝ q) x) :
    TauCeti.PDE.divMatrixGradient
      (fun y => ((ε : ℝ) * gibbsDensity V ε y) • (1 : Matrix (Fin d) (Fin d) ℝ)) q x =
      gibbsDensity V ε x * ekGenerator V ε q x := by
  let a := fun y => (ε : ℝ) * gibbsDensity V ε y
  have hU := (V.isEKPotential.smooth.differentiable (by simp) x).hasFDerivAt
  have ha : HasFDerivAt a ((ε : ℝ) • (Real.exp (-V.U x / (ε : ℝ)) •
      ((ε : ℝ)⁻¹ • -fderiv ℝ V.U x))) x := by
    simpa only [a, gibbsDensity, div_eq_mul_inv, Pi.neg_apply] using
      ((hU.neg.mul_const (ε : ℝ)⁻¹).exp).const_mul (ε : ℝ)
  have hDa : fderiv ℝ a x = -(gibbsDensity V ε x) • fderiv ℝ V.U x := by
    rw [ha.fderiv]
    ext v
    simp only [smul_apply, neg_apply, smul_eq_mul]
    dsimp only [gibbsDensity]
    field_simp [noise_ne_zero ε]
  have hga : gradient a x = -(gibbsDensity V ε x) • gradient V.U x := by
    rw [gradient, hDa, map_smul]
    rfl
  rw [scalar_divMatrixGradient_eq ha.differentiableAt hq, hga, real_inner_smul_left,
    ekGenerator]
  dsimp only [a]
  ring

/-- A smooth weak solution `q` on `W` with coefficient `ε * gibbsDensity V ε` and continuous
forcing `f` satisfies `gibbsDensity V ε x * ekGenerator V ε q x = -f x` at every `x ∈ W`. -/
theorem gibbsDensity_mul_ekGenerator_eq_neg_of_isWeakEllipticSolution (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) (W : Opens 𝓔) {q f : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q W) (hf : ContinuousOn f W)
    (hweak : IsWeakEllipticSolution W (fun x => (ε : ℝ) * gibbsDensity V ε x) f q g) :
    ∀ x ∈ W, gibbsDensity V ε x * ekGenerator V ε q x = -f x := by
  let a := fun x => (ε : ℝ) * gibbsDensity V ε x
  let M := fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hgrad : ContDiffOn ℝ (⊤ : ℕ∞) (gradient q) W :=
    (InnerProductSpace.toDual ℝ 𝓔).symm.contDiff.comp_contDiffOn
      (hq.fderiv_of_isOpen W.isOpen (by simp))
  have hflux (i : Fin d) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TauCeti.PDE.matrixBilinearForm (M x) (b i) (gradient q x)) W := by
    simpa only [M, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      ha.contDiffOn.mul (hgrad.inner ℝ (contDiffOn_const (c := b i)))
  let D := TauCeti.PDE.divMatrixGradient M q
  have hD : ContinuousOn D W := by
    have hcont : ContinuousOn
        (fun x => ∑ i, fderiv ℝ
          (fun y => TauCeti.PDE.matrixBilinearForm (M y) (b i) (gradient q y)) x (b i)) W := by
      apply continuousOn_finsetSum
      intro i _
      exact ((hflux i).continuousOn_fderiv_of_isOpen W.isOpen (by simp)).clm_apply
        continuousOn_const
    apply hcont.congr
    intro x hx
    dsimp only [D]
    rw [TauCeti.PDE.divMatrixGradient_def]
    apply Finset.sum_congr rfl
    intro i _
    exact ((hflux i).differentiableOn (by simp) |>.differentiableAt
      (W.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv
  have hg : g =ᵐ[volume.restrict (W : Set 𝓔)] gradient q :=
    (hweak.1.1.ae_eq
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hq.of_le (by simp)))).mono
        fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx
  have henergy (φ : TestFunction W ℝ ⊤) :
      (∫ x, TauCeti.PDE.matrixBilinearForm (M x)
        (gradient (φ : 𝓔 → ℝ) x) (gradient q x)) =
        ∫ x, f x * φ x := by
    have he := hweak.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    have hfull : (∫ x in W, TauCeti.PDE.matrixBilinearForm (M x)
        (gradient (φ : 𝓔 → ℝ) x) (gradient q x)) =
        ∫ x, TauCeti.PDE.matrixBilinearForm (M x)
          (gradient (φ : 𝓔 → ℝ) x) (gradient q x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [TauCeti.gradient_of_notMem_tsupport (fun hs => hx (φ.tsupport_subset hs)),
        map_zero, zero_apply]
    rw [← hfull]
    calc
      _ = ∫ x in W, a x * ⟪g x, gradient (φ : 𝓔 → ℝ) x⟫ := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx, TauCeti.PDE.matrixBilinearForm_smul_one_apply]
        congr 1
      _ = ∫ x, f x * φ x := he.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [φ.zero_on_compl hx, Pi.zero_apply, mul_zero])
  have htest (φ : TestFunction W ℝ ⊤) :
      (∫ x, φ x * (D x + f x)) = 0 := by
    have hi := TauCeti.PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
      (mu := volume) (fun i => (hflux i).of_le (by simp)) φ
    rw [henergy φ] at hi
    have hDi := φ.integrable_smul (hD.locallyIntegrableOn (μ := volume) W.isOpen.measurableSet)
    have hfi := φ.integrable_smul (hf.locallyIntegrableOn (μ := volume) W.isOpen.measurableSet)
    simp only [smul_eq_mul] at hDi hfi
    simp_rw [mul_add]
    rw [integral_add hDi hfi]
    have hcomm : (∫ x, φ x * f x) =
        ∫ x, f x * φ x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hcomm]
    change (∫ x, φ x * D x) + (∫ x, f x * φ x) = 0
    rw [add_comm]
    exact eq_neg_iff_add_eq_zero.mp hi
  have hazero : ∀ᵐ x, x ∈ W → D x + f x = 0 :=
    W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hD.add hf).locallyIntegrableOn W.isOpen.measurableSet) fun φ hφ hc hs => by
        simpa only [smul_eq_mul, TestFunction.coe_mk] using htest ⟨φ, hφ, hc, hs⟩
  have hpoint : EqOn (fun x => D x + f x) 0 W :=
    Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' W.isOpen.measurableSet).2 hazero) W.isOpen
      (hD.add hf) continuousOn_const
  intro x hx
  have hqfd : DifferentiableAt ℝ (fderiv ℝ q) x :=
    ((hq.fderiv_of_isOpen W.isOpen
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).differentiableOn
      one_ne_zero).differentiableAt (W.isOpen.mem_nhds hx)
  have hzero := hpoint hx
  dsimp only [D, M, a, Pi.zero_apply] at hzero
  rw [gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator V ε hqfd] at hzero
  exact eq_neg_iff_add_eq_zero.mpr hzero

/-- A smooth weak solution with coefficient `ε * gibbsDensity V ε` and zero forcing on `W`
satisfies `ekGenerator V ε q x = 0` at every `x ∈ W`. -/
theorem ekGenerator_eq_zero_of_isWeakEllipticSolution (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) (W : Opens 𝓔) {q : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q W)
    (hweak : IsWeakEllipticSolution W (fun x => (ε : ℝ) * gibbsDensity V ε x) 0 q g) :
    ∀ x ∈ W, ekGenerator V ε q x = 0 := by
  intro x hx
  have heq : gibbsDensity V ε x * ekGenerator V ε q x = 0 := calc
    _ = -(0 : ℝ) :=
      gibbsDensity_mul_ekGenerator_eq_neg_of_isWeakEllipticSolution V ε W
        (f := 0) hq continuousOn_const hweak x hx
    _ = 0 := neg_zero
  exact (mul_eq_zero.mp heq).resolve_left (gibbsDensity_pos V ε x).ne'

end EyringKramer.Poisson

end
