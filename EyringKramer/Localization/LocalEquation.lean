/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Passage.DescendingFieldConstruction
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.Wells
import EyringKramer.Poisson.Poisson
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # The rescaled Poisson equation on interior well balls
-/

public noncomputable section

open MeasureTheory Set Topology
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Localization

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- Affine rescaling of a normalized classical Poisson solution gives forcing
`ε / poissonLogScale Q T δ`. -/
theorem normalizedPoisson_rescaled_eq (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (Q : Set 𝓔) (T : 𝓔 → ℝ) (δ : ℝ) (x₀ y : 𝓔)
    (hT : ContDiffAt ℝ 2 T (x₀ + (ε : ℝ) • y))
    (hEq : ekGenerator V ε T (x₀ + (ε : ℝ) • y) = -1) :
    let F : 𝓔 → ℝ := fun z => normalizedPoisson Q T δ (x₀ + (ε : ℝ) • z);
    -(Δ F y) + ⟪gradient V.U (x₀ + (ε : ℝ) • y), gradient F y⟫ =
      (ε : ℝ) / poissonLogScale Q T δ := by
  let x := x₀ + (ε : ℝ) • y
  let scale := poissonLogScale Q T δ
  let G : 𝓔 → ℝ := T + fun _ => δ
  let N : 𝓔 → ℝ := scale⁻¹ • G
  let F : 𝓔 → ℝ := fun z => normalizedPoisson Q T δ (x₀ + (ε : ℝ) • z)
  change -(Δ F y) + ⟪gradient V.U x, gradient F y⟫ = (ε : ℝ) / scale
  have hF : F = fun z => N (x₀ + (ε : ℝ) • z) := by
    funext z
    exact div_eq_inv_mul _ _
  have hG : ContDiffAt ℝ 2 G x := hT.add contDiffAt_const
  have hLapN : Δ N x = scale⁻¹ * Δ T x := by
    change Δ (scale⁻¹ • G) x = _
    rw [InnerProductSpace.laplacian_smul _ hG]
    change scale⁻¹ * Δ G x = _
    rw [show G = T + fun _ => δ from rfl,
      hT.laplacian_add contDiffAt_const, InnerProductSpace.laplacian_const,
      Pi.zero_apply, add_zero]
  have hLapF : Δ F y = (ε : ℝ) ^ 2 * (scale⁻¹ * Δ T x) := by
    let translated : 𝓔 → ℝ := fun w => N (w + x₀)
    have hFn : F = fun z => translated ((ε : ℝ) • z) := by
      rw [hF]
      simp only [translated, add_comm x₀]
    rw [hFn, TauCeti.laplacian_comp_smul_right _ translated]
    change (ε : ℝ) ^ 2 * Δ (fun w => N (w + x₀)) ((ε : ℝ) • y) = _
    rw [TauCeti.laplacian_comp_add_right]
    change (ε : ℝ) ^ 2 * Δ N ((ε : ℝ) • y + x₀) = _
    rw [add_comm ((ε : ℝ) • y) x₀, hLapN]
  have hGradN : gradient N x = scale⁻¹ • gradient T x := by
    change gradient (scale⁻¹ • G) x = _
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real]
    exact congrArg (scale⁻¹ • ·) (TauCeti.gradient_add_const δ)
  have hGradF : gradient F y = (ε : ℝ) • (scale⁻¹ • gradient T x) := by
    rw [hF, ← hGradN]
    simp only [gradient, TauCeti.fderiv_comp_add_smul, map_smulₛₗ, RCLike.conj_to_real, x]
  rw [hLapF, hGradF, real_inner_smul_right, real_inner_smul_right]
  calc
    _ = -((ε : ℝ) * scale⁻¹) * ekGenerator V ε T x := by
      rw [ekGenerator]
      ring
    _ = (ε : ℝ) / scale := by rw [hEq, div_eq_mul_inv, mul_neg_one, neg_neg]

/-- On interior balls of radius four times the noise level, the normalized Poisson solution has
uniformly bounded drift and forcing equal to the noise level divided by its normalization. -/
theorem normalized_poisson_rescaled_equation (V : EKPotential d) (Tm : Terminals V)
    (K : Set 𝓔) (_hK : IsCompact K) (_hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (_hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : 𝓔, V.U x = t → fderiv ℝ V.U x ≠ 0)
    (_hKQ : K ⊆ wellSublevel V h₀) :
    ∃ M > 0, ∀ (W : Set 𝓔) (_hW : IsOpen W) (_hKW : K ⊆ W)
      (_hWQ : closure W ⊆ wellSublevel V h₀),
      ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(𝓔, ℝ)) (g : 𝓔 → 𝓔)
        (_hT : IsWeakPoissonSolution Tm ε T g), (ε : ℝ) ≤ ε₀ → ∀ δ > 0, ∀ x₀ ∈ W,
          Metric.ball x₀ (4 * (ε : ℝ)) ⊆ wellSublevel V h₀ ∧
          ∀ y : 𝓔, ‖y‖ < 4 → ‖gradient V.U (x₀ + (ε : ℝ) • y)‖ ≤ M ∧
            (let F : 𝓔 → ℝ :=
              fun z => normalizedPoisson (wellSublevel V h₀) T δ (x₀ + (ε : ℝ) • z);
             -(Δ F y) + ⟪gradient V.U (x₀ + (ε : ℝ) • y), gradient F y⟫ =
                (ε : ℝ) / poissonLogScale (wellSublevel V h₀) T δ) := by
  let Q := wellSublevel V h₀
  let L : Set 𝓔 := {x | V.U x ≤ V.U V.z}
  have hU := V.isEKPotential.smooth
  have h₀z := hlevels.1.trans (hlevels.2.1.trans (hlevels.2.2.1.trans hlevels.2.2.2))
  have hQopen : IsOpen Q :=
    isOpen_wellSublevel V h₀
  have hQL : Q ⊆ L := fun x hx => ((connectedComponentIn_subset _ _ hx).trans h₀z).le
  have hQwell : Q ⊆ wellA V := connectedComponentIn_mono _ (fun x hx => hx.trans h₀z)
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  have hL : IsCompact L := (hX.forwardSemiflow_global V.z).1
  obtain ⟨_, _, _, _, _, hsep⟩ := hX.wells_eq_flowBasins
  have hQoffB : Q ⊆ Tm.Bᶜ :=
    fun x hx hxB => Set.disjoint_left.mp hsep (hQwell hx) (Tm.subset_wellB hxB)
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn
    (hU.continuous_gradient (by simp)).continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro W _ _ hWQ
  have hWcompact := hL.of_isClosed_subset isClosed_closure (hWQ.trans hQL)
  obtain ⟨ρ, hρ, hthick⟩ := hWcompact.exists_thickening_subset_open hQopen hWQ
  refine ⟨ρ / 4, by positivity, ?_⟩
  intro ε T g hT hε δ _ x₀ hx₀
  have hball : Metric.ball x₀ (4 * (ε : ℝ)) ⊆ Q := by
    intro x hx
    have hεdist : 4 * (ε : ℝ) ≤ ρ := by linarith only [hε]
    exact hthick (Metric.mem_thickening_iff.mpr
      ⟨x₀, subset_closure hx₀, (Metric.mem_ball.mp hx).trans_le hεdist⟩)
  refine ⟨hball, ?_⟩
  intro y hy
  let x := x₀ + (ε : ℝ) • y
  have hx : x ∈ Q := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show x - x₀ = (ε : ℝ) • y from add_sub_cancel_left ..,
      norm_smul, Real.norm_eq_abs, abs_of_pos (noise_pos ε), mul_comm 4]
    exact mul_lt_mul_of_pos_left hy (noise_pos ε))
  refine ⟨(hM x (hQL hx)).trans (le_max_left _ _), ?_⟩
  -- The variational uniqueness identifies the given continuous solution pointwise.
  obtain ⟨_, S, _, k, _, _, _, _, huniq, hSol, _⟩ :=
    (Poisson.poisson_variational_and_averaging V Tm).1 ε
  have hTS : T = S := DFunLike.coe_injective
    ((T.continuous.ae_eq_iff_eq volume S.continuous).1 (huniq T g hT).1)
  subst T
  obtain ⟨_, _, hSmooth, hEq, _⟩ := (isNonnegPoissonSolution_iff Tm ε S).1 hSol.1
  obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
  have hBclosed : IsClosed Tm.B := hB ▸ isClosed_closure
  have hxB : x ∈ Tm.Bᶜ := hQoffB hx
  have hSx : ContDiffAt ℝ 2 (S : 𝓔 → ℝ) x :=
    hSmooth.contDiffAt (hBclosed.isOpen_compl.mem_nhds hxB)
  exact normalizedPoisson_rescaled_eq V ε Q S δ x₀ y hSx (hEq x hxB)

end EyringKramer.Localization

end
