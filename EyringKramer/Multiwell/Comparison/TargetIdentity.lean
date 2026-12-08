/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TargetDomain
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Analytic.Pointwise
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Poisson.Boundary
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.Frontier

/-! # The Poisson cutoff identity for the load on a target cut -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Comparison

-- Green's formula uses one-sided derivatives on the frontier. On the open integration
-- region its energy is precisely the energy of the ordinary gradients in the target.
private theorem target_green_identity {d : ℕ} (U : MorsePotential d)
    (ε : Ioc (0 : ℝ) 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Analytic.IsSmoothBoundedOpen D)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν : Poisson.IsOutwardNormal (closure D) ν)
    (w φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w D) (hwbd : Poisson.SmoothUpTo w D (frontier D))
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ D) (hφbd : Poisson.SmoothUpTo φ D (frontier D)) :
    gibbsEnergyOn U.U ε D (gradient w) (gradient φ) =
      -(∫ x in D, φ x * gibbsGenerator U.U ε w x ∂gibbs U.U ε) +
        (∫ x in frontier D, φ x * ((ε : ℝ) * gibbsDensity U.U ε x) *
          ⟪gradientWithin w (closure D) x, ν x⟫ ∂μHE[d - 1]) := by
  have he := (Analytic.gibbs_green_identity U.U U.smooth U.dim_pos ε D hD ν hν
    w φ hw hwbd hφ hφbd).1
  refine Eq.trans ?_ he
  unfold gibbsEnergyOn
  congr 1
  apply setIntegral_congr_fun hD.1.measurableSet
  intro x hx
  simp only [gradientWithin, gradient, fderivWithin_of_mem_nhds
    (mem_of_superset (hD.1.mem_nhds hx) subset_closure)]

/-- Testing on the whole perforated target cut expresses its harmonic load first through
Poisson energy and then through the generator of the cutoff. -/
theorem target_harmonic_integral_eq_poisson_cutoff {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (t : ℝ) (hst : N.s < t) (htH : t < L.H)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : v ∈ P.D)
    (b : ℝ) (hsb : N.s < b) (_hbt : b < t) (τ : ℝ → ℝ)
    (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hτ₀ : EqOn τ 0 (Iic b))
    (hτ₁ : ∀ᶠ y in 𝓝 t, τ y = 1) (ε : Ioc (0 : ℝ) 1)
    (p W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : ContinuousOn p (closure (perforatedTarget A v t)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) p (perforatedTarget A v t) ∧
      Poisson.SmoothUpTo p (perforatedTarget A v t) (frontier (perforatedTarget A v t)) ∧
      EqOn p 0 (frontier (A.clusterBalls v)) ∧ EqOn p 1 (frontier (targetCut U v t)) ∧
      (∀ x ∈ perforatedTarget A v t, gibbsGenerator U.U ε p x = 0))
    (hW : Analytic.IsZeroDirichletPoisson U.U (perforatedTarget A v t) ε W ∧
      Poisson.SmoothUpTo W (perforatedTarget A v t) (frontier (perforatedTarget A v t))) :
    let θ := τ ∘ U.U
    (∫ x in perforatedTarget A v t, p x ∂gibbs U.U ε) =
      (∫ x in perforatedTarget A v t, θ x ∂gibbs U.U ε) -
        gibbsEnergyOn U.U ε (perforatedTarget A v t) (gradient W) (gradient θ) ∧
    (∫ x in perforatedTarget A v t, p x ∂gibbs U.U ε) =
      ∫ x in perforatedTarget A v t, θ x + W x * gibbsGenerator U.U ε θ x ∂gibbs U.U ε := by
  let D := perforatedTarget A v t
  let θ := τ ∘ U.U
  change (∫ x in D, p x ∂gibbs U.U ε) =
      (∫ x in D, θ x ∂gibbs U.U ε) -
        gibbsEnergyOn U.U ε D (gradient W) (gradient θ) ∧
    (∫ x in D, p x ∂gibbs U.U ε) =
      ∫ x in D, θ x + W x * gibbsGenerator U.U ε θ x ∂gibbs U.U ε
  obtain ⟨hQ, hlevel, hballs, hD, -⟩ := smooth_perforated_target_cut P N t hst htH v hv
  have hD : Analytic.IsSmoothBoundedOpen D := hD
  have hfront : frontier D =
      frontier (targetCut U v t) ∪ frontier (A.clusterBalls v) :=
    hQ.1.frontier_sdiff_of_isClosed (A.isClosed_clusterBalls v) hballs
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := hτ.comp U.smooth
  have hθup : Poisson.SmoothUpTo θ D (frontier D) :=
    fun x _ => ⟨univ, isOpen_univ, mem_univ x, θ, hθ.contDiffOn, fun _ _ => rfl⟩
  have hpθ : EqOn p θ (frontier D) := by
    intro x hx
    rcases hfront ▸ hx with hxQ | hxB
    · exact (hp.2.2.2.2.1 hxQ).trans (by
        change 1 = τ (U.U x)
        rw [hlevel hxQ]
        exact (hτ₁.self_of_nhds).symm)
    · rw [hp.2.2.2.1 hxB]
      symm
      apply hτ₀
      have hxBalls := (A.isClosed_clusterBalls v).closure_eq ▸ hxB.1
      obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hxBalls
      obtain ⟨y, _, hvC⟩ := G.vertex_cluster v (P.targets_subset hv)
      have hmH : U.U m.val < L.H := connectedComponentIn_subset _ _ (hvC ▸ hm)
      exact ((N.above_balls m hmH hxm).trans hsb).le
  have hWbd : EqOn W 0 (frontier D) := fun x hx =>
    hW.1.2.1 (show x ∉ D by simpa only [hD.1.interior_eq] using hx.2)
  have hWs := Analytic.IsZeroDirichletPoisson.contDiffOn_top U hD ε hW.1
  have hC1 : Poisson.HasC1Boundary D := by
    refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
    obtain ⟨O, hO, hxO, f, hf, hg, hs⟩ := hD.2.2 x hx
    exact ⟨O, hO, hxO, f, (hf.of_le (by simp)).contDiffOn, hg, hs⟩
  obtain ⟨ν, hν⟩ := hC1.exists_outwardNormal
  have hgreen := target_green_identity U ε hD ν hν
  have hpW := hgreen p W hp.2.1 hp.2.2.1 hWs hW.2
  have hWp := hgreen W p hWs hW.2 hp.2.1 hp.2.2.1
  have hWθ := hgreen W θ hWs hW.2 hθ.contDiffOn hθup
  have hθW := hgreen θ W hθ.contDiffOn hθup hWs hW.2
  have hfluxzero (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ x in frontier D, W x * ((ε : ℝ) * gibbsDensity U.U ε x) *
        ⟪gradientWithin f (closure D) x, ν x⟫ ∂μHE[d - 1]) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hWbd hx, Pi.zero_apply, zero_mul, zero_mul]
  have hsymm (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
      gibbsEnergyOn U.U ε D (gradient f) (gradient g) =
        gibbsEnergyOn U.U ε D (gradient g) (gradient f) := by
    simp only [gibbsEnergyOn, real_inner_comm]
  have hpzero : (∫ x in D, W x * gibbsGenerator U.U ε p x ∂gibbs U.U ε) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hp.2.2.2.2.2 x hx, mul_zero]
  rw [hpzero, hfluxzero, neg_zero, zero_add] at hpW
  rw [hfluxzero, add_zero, ← hsymm W θ] at hθW
  have hload (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      -(∫ x in D, f x * gibbsGenerator U.U ε W x ∂gibbs U.U ε) =
        ∫ x in D, f x ∂gibbs U.U ε := by
    rw [← integral_neg]
    apply setIntegral_congr_fun hD.1.measurableSet
    intro x hx
    dsimp only
    rw [← mul_neg, hW.1.2.2.2 x hx, mul_one]
  rw [hload, hsymm W p, hpW] at hWp
  rw [hload] at hWθ
  have hflux : (∫ x in frontier D, p x * ((ε : ℝ) * gibbsDensity U.U ε x) *
        ⟪gradientWithin W (closure D) x, ν x⟫ ∂μHE[d - 1]) =
      ∫ x in frontier D, θ x * ((ε : ℝ) * gibbsDensity U.U ε x) *
        ⟪gradientWithin W (closure D) x, ν x⟫ ∂μHE[d - 1] := by
    apply setIntegral_congr_fun isClosed_frontier.measurableSet
    intro x hx
    dsimp only
    rw [hpθ hx]
  rw [hflux] at hWp
  have hfirst : (∫ x in D, p x ∂gibbs U.U ε) =
      (∫ x in D, θ x ∂gibbs U.U ε) -
        gibbsEnergyOn U.U ε D (gradient W) (gradient θ) := by
    linarith only [hWp, hWθ]
  refine ⟨hfirst, ?_⟩
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hθ2 : ContDiff ℝ 2 θ := hθ.of_le (by simp)
  have hgen : Continuous (gibbsGenerator U.U ε θ) := by
    rw [(Analytic.gibbs_form_eq U.U U.smooth ε θ θ (gradient θ) (gradient θ)).1]
    exact (continuous_const.mul hθ2.continuous_laplacian).sub
      ((U.smooth.continuous_gradient (by simp)).inner (hθ.continuous_gradient (by simp)))
  have hiθ := (hθ.continuous.continuousOn.integrableOn_compact
    (μ := gibbs U.U ε) hD.2.1.isCompact_closure).mono_set subset_closure
  have hiW := ((hW.1.1.mul hgen).continuousOn.integrableOn_compact
    (μ := gibbs U.U ε) hD.2.1.isCompact_closure).mono_set subset_closure
  rw [integral_add (f := θ) (g := fun x => W x * gibbsGenerator U.U ε θ x) hiθ hiW,
    hfirst, hθW, sub_neg_eq_add]

end EyringKramer.Multiwell.Comparison

end
