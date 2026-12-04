/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
import EyringKramer.Examples.Sharpness.Potential
import EyringKramer.Examples.Sharpness.Profiles
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap

/-! # Exact quadratic minima of the coupled potential

The coupled potential is exactly quadratic on a neighborhood of each minimum, with
value zero and Hessian `diag(α, b)` at both minima. All jets of order at least three
vanish there.
-/

public noncomputable section

open Filter Topology Set Matrix

namespace EyringKramer.Sharpness

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def quadratic (α b : ℝ) (m x : E) : ℝ :=
  (α * (x 0 - m 0) ^ 2 + b * (x 1 - m 1) ^ 2) / 2

private theorem eventuallyEq_quadratic (P : Profile) (F : Coupling) (b c s : ℝ)
    (hs : s = -1 ∨ s = 1) :
    potential P.W F.φ b c =ᶠ[𝓝 (point s 0)] quadratic P.α b (point s 0) := by
  have hsupp : s ∉ Ioo (-(1 / 2)) (1 / 2) := by
    rcases hs with rfl | rfl <;> norm_num
  have hW : ∀ᶠ t in 𝓝 s, P.W t = P.α * (t - s) ^ 2 / 2 := by
    rcases hs with rfl | rfl
    · simpa only [sub_neg_eq_add] using P.spec.near_neg_one
    · exact P.spec.near_one
  have hproj : Tendsto (fun x : E => x 0) (𝓝 (point s 0)) (𝓝 s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.continuousAt
  have hφ : F.φ =ᶠ[𝓝 s] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hsupp (F.support h))
  filter_upwards [hproj.eventually hW, hφ.comp_tendsto hproj] with x hxW hxφ
  change F.φ (x 0) = 0 at hxφ
  have h0 : point s 0 0 = s := rfl
  have h1 : point s 0 1 = 0 := rfl
  rw [potential, quadratic, h0, h1, hxW, hxφ, sub_zero, mul_zero, zero_mul, add_zero, add_div]

private theorem quadratic_derivatives (α b : ℝ) (m : E) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ v w, B v w = α * v 0 * w 0 + b * v 1 * w 1) ∧
      fderiv ℝ (fderiv ℝ (quadratic α b m)) = fun _ => B := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let B := (α • p₀).smulRight p₀ + (b • p₁).smulRight p₁
  have hB (v w : E) : B v w = α * v 0 * w 0 + b * v 1 * w 1 := by
    simp only [B, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      p₀, p₁, EuclideanSpace.coe_proj]
  have hsym (v w : E) : B v w = B w v := by
    rw [hB, hB]
    ring
  have hQ : quadratic α b m =
      fun z => (0 : ℝ) + (0 : E →L[ℝ] ℝ) (z - m) +
        (1 / 2 : ℝ) • B (z - m) (z - m) := by
    funext z
    simp only [quadratic, hB, PiLp.sub_apply, zero_apply, zero_add, smul_eq_mul]
    ring
  refine ⟨B, hB, ?_⟩
  rw [hQ]
  exact funext (TauCeti.quadratic_polynomial_derivatives m 0 0 B hsym).2.2.2

private theorem minima_data (U : E → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (α b : ℝ) (m : E) (h : U =ᶠ[𝓝 m] quadratic α b m) :
    U m = 0 ∧ hessianMatrix U hU m = diagonal ![α, b] ∧
      ∀ j : ℕ, 3 ≤ j → jet U hU m j = 0 := by
  obtain ⟨B, hB, hD⟩ := quadratic_derivatives α b m
  have hD' : fderiv ℝ (fderiv ℝ U) =ᶠ[𝓝 m] fun _ => B := by
    rw [← hD]
    exact (h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [h.eq_of_nhds]
    simp only [quadratic, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_div]
  · ext i j
    rw [hessianMatrix, of_apply, hD'.eq_of_nhds, hB]
    fin_cases i <;> fin_cases j <;> norm_num [PiLp.single_apply]
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 + 1 + 1 := ⟨j - 3, by omega⟩
    have hz := (hD'.iteratedFDeriv ℝ (k + 1)).eq_of_nhds
    rw [iteratedFDeriv_succ_const] at hz
    simp only [jet, iteratedFDeriv_succ_apply_right (n := k + 1 + 1),
      iteratedFDeriv_succ_apply_right (n := k + 1), hz, Pi.zero_apply,
      zero_apply, zero_div, MvPolynomial.C_0, zero_mul, Finset.sum_const_zero]

private theorem minima_data_congr {U G : E → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {m : E} (h : U =ᶠ[𝓝 m] G) :
    U m = G m ∧ hessianMatrix U hU m = hessianMatrix G hG m ∧
      ∀ j : ℕ, jet U hU m j = jet G hG m j := by
  refine ⟨h.eq_of_nhds, ?_, ?_⟩
  · have hD := ((h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds
    simp only [hessianMatrix, hD]
  · intro j
    simp only [jet, (h.iteratedFDeriv ℝ j).eq_of_nhds]

/-- Both minima have the same quadratic coefficients and all jets above order two vanish. -/
theorem exact_quadratic_minima (M : Model) :
    (∃ ρ > 0,
      (∀ x ∈ Metric.ball M.V.mA ρ,
        M.V.U x = (M.profile.α * (x 0 - M.V.mA 0) ^ 2 + M.b * (x 1 - M.V.mA 1) ^ 2) / 2) ∧
      (∀ x ∈ Metric.ball M.V.mB ρ,
        M.V.U x = (M.profile.α * (x 0 - M.V.mB 0) ^ 2 + M.b * (x 1 - M.V.mB 1) ^ 2) / 2)) ∧
    M.V.U M.V.mA = 0 ∧ M.V.U M.V.mB = 0 ∧
    hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA = diagonal ![M.profile.α, M.b] ∧
    hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mB = diagonal ![M.profile.α, M.b] ∧
    ∀ j : ℕ, 3 ≤ j →
      jet M.V.U M.V.isEKPotential.smooth M.V.mA j = 0 ∧
      jet M.V.U M.V.isEKPotential.smooth M.V.mB j = 0 := by
  have hA : M.V.U =ᶠ[𝓝 M.V.mA] quadratic M.profile.α M.b M.V.mA := by
    rw [M.potential_eq, M.mA_eq]
    exact eventuallyEq_quadratic M.profile M.coupling M.b M.c (-1) (Or.inl rfl)
  have hB : M.V.U =ᶠ[𝓝 M.V.mB] quadratic M.profile.α M.b M.V.mB := by
    rw [M.potential_eq, M.mB_eq]
    exact eventuallyEq_quadratic M.profile M.coupling M.b M.c 1 (Or.inr rfl)
  obtain ⟨rA, hrA, hballA⟩ := Metric.eventually_nhds_iff_ball.mp hA
  obtain ⟨rB, hrB, hballB⟩ := Metric.eventually_nhds_iff_ball.mp hB
  -- The constructed potential has the same germ as the supplied model at each minimum.
  obtain ⟨W, hW⟩ := exists_profile M.profile.a M.profile.α M.profile.κ
    M.profile.a_pos M.profile.α_pos M.profile.κ_pos
  obtain ⟨F⟩ := exists_coupling
  let P : Profile :=
    ⟨M.profile.a, M.profile.α, M.profile.κ,
      M.profile.a_pos, M.profile.α_pos, M.profile.κ_pos, W, hW⟩
  let G := potential P.W F.φ M.b M.c
  have hG := contDiff_potential P F M.b M.c M.b_pos M.c_pos
  have hGA : G =ᶠ[𝓝 M.V.mA] quadratic M.profile.α M.b M.V.mA := by
    rw [M.mA_eq]
    exact eventuallyEq_quadratic P F M.b M.c (-1) (Or.inl rfl)
  have hGB : G =ᶠ[𝓝 M.V.mB] quadratic M.profile.α M.b M.V.mB := by
    rw [M.mB_eq]
    exact eventuallyEq_quadratic P F M.b M.c 1 (Or.inr rfl)
  obtain ⟨h0A, hHA, hjA⟩ := minima_data G hG _ _ _ hGA
  obtain ⟨h0B, hHB, hjB⟩ := minima_data G hG _ _ _ hGB
  obtain ⟨hvalA, hHessA, hjetA⟩ :=
    minima_data_congr M.V.isEKPotential.smooth hG (hA.trans hGA.symm)
  obtain ⟨hvalB, hHessB, hjetB⟩ :=
    minima_data_congr M.V.isEKPotential.smooth hG (hB.trans hGB.symm)
  refine ⟨⟨min rA rB, lt_min hrA hrB, ?_, ?_⟩, hvalA.trans h0A, hvalB.trans h0B,
    hHessA.trans hHA, hHessB.trans hHB, fun j hj =>
      ⟨(hjetA j).trans (hjA j hj), (hjetB j).trans (hjB j hj)⟩⟩
  · exact fun x hx => hballA x (Metric.ball_subset_ball (min_le_left rA rB) hx)
  · exact fun x hx => hballB x (Metric.ball_subset_ball (min_le_right rA rB) hx)

end EyringKramer.Sharpness
