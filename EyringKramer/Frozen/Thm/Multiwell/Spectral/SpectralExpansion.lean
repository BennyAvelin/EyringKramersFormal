/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronExtension
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EnergyShare
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MassShare
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EigenvalueRecursion
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.Multiwell.Spectral.SpectralExpansion
/-!
# Slow spectral expansion and first correction

The leading reduced pencil approximates the scaled continuum min–max values at the slow
indices with an `O(ε)` error. At a simple leading pencil eigenvalue the corresponding
scaled continuum value has an asymptotic expansion to every order, with a first relative
correction given by energy and mass shares.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- There are leading reduced pencil certificates, positive definite minimum Hessians,
and saddle frames with corrector sequences defining the coefficient matrices. Dividing
each slow continuum min–max value by `exp (-(L.H - h) / ε)` brings it within `O(ε)` of
the corresponding leading reduced pencil eigenvalue, with a constant and small-noise
window for each index. At a simple leading pencil eigenvalue, there is a mass-normalized
leading eigenvector whose Kron extension fixes the initial vector of the recursion.
For that eigenvalue and initial vector, the scalar and vector coefficient sequences are
unique. The scalar coefficients give the expansion of the scaled continuum value, with
an `O(ε ^ (N + 1))` remainder on a small-noise window for each truncation order `N`.
The simple leading value is positive, and the relative first correction is an
energy-weighted edge sum minus a mass-weighted vertex sum. Both families of weights are
nonnegative and each sums to one. -/
theorem spectralExpansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  let Vr := relayVertices G A D h
  let g₀ := fun e : ↥G.E => saddleLeading e.val
  let C₀ := groundedLaplacian G D g₀
  let M₀ := fun v : I =>
    clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
  ∃ (hR : IsUnit (C₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det)
      (hM : ∀ v : ↥Vh, 0 < M₀ v.val)
      (hsym : (kronReduction G A D h C₀ hR).IsSymm)
      (hroots : (pencilPolynomial (kronReduction G A D h C₀ hR)
        (fun v : ↥Vh => M₀ v.val)).roots.card = Fintype.card ↥Vh)
      (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
      (F : ∀ e : ↥G.E, SaddleFrame e.val)
      (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
      (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)),
    let S₀ := kronReduction G A D h C₀ hR
    let ν₀ := fun k : Fin Vh.card =>
      pencilEigenvalue S₀ (fun v => M₀ v.val) hsym hM hroots
      ⟨k.val, by simpa only [Fintype.card_coe] using k.isLt⟩
    let b := fun (e : ↥G.E) (n : ℕ) => capCoeff (F e).data (p e) (hp e) n
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * b e n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    (∀ k : Fin Vh.card, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
          Real.exp (-(L.H - h) / ε) - ν₀ k| ≤ R * (ε : ℝ)) ∧
    ∀ k : Fin Vh.card,
      (∀ j : Fin Vh.card, ν₀ j = ν₀ k → j = k) →
      ∃ (φ : ↥Vh → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ),
        (∑ v : ↥Vh, M₀ v.val * φ v ^ 2) = 1 ∧
        S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => M₀ v.val * φ v) ∧
        EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h C₀ hR φ) ν ψ ∧
        (∀ ν' ψ', EigenvalueRecursion C M (ν₀ k)
          (kronExtension G A D h C₀ hR φ) ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
        (∀ N : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
              Real.exp (-(L.H - h) / ε) -
                ∑ n ∈ Finset.range (N + 1), ν n * (ε : ℝ) ^ n| ≤
                  R * (ε : ℝ) ^ (N + 1)) ∧
        ∃ hν : 0 < ν₀ k,
          let ω := energyShare G D ⟨ν₀ k, hν⟩ (ψ 0)
          let π := massShare G A D h φ
          ν 1 / ν₀ k = (∑ e, ω e * b e 1) -
            ∑ v : ↥Vh, π v *
              clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q ∧
          (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧
          (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Spectral.spectralExpansion G A D h hh hD hne hdepth hpath
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell.Spectral

end
-- FROZEN_ANCHOR_SUFFIX_END
