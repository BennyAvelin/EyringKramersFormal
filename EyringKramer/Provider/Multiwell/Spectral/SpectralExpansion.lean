/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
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

import EyringKramer.Multiwell.Spectral.Network.ExponentialTransfer
import EyringKramer.Multiwell.Spectral.Network.DefinitePencil
import EyringKramer.Multiwell.Spectral.Network.NormalizedData
import EyringKramer.Multiwell.Spectral.Coefficients.Identifications
import EyringKramer.Multiwell.Spectral.Perturbation.ReducedExpansion
import EyringKramer.Multiwell.Spectral.FirstCoefficient
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Geometry.Neighborhoods
/-!
# Slow spectral expansion and first correction

The leading reduced pencil approximates the scaled continuum min–max values at the slow
indices with an `O(ε)` error. At a simple leading pencil eigenvalue the corresponding
scaled continuum value has an asymptotic expansion to every order, with a first relative
correction given by energy and mass shares.
-/

public noncomputable section

open Set Matrix
open EyringKramer.Multiwell EyringKramer.Multiwell.Spectral

namespace EyringKramer.Provider.Multiwell.Spectral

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
by
  classical
  intro I Vh Vr g₀ C₀ M₀
  obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A h hh
  obtain ⟨Q, F, p, hp, _⟩ := coefficient_interface G A D h hh hD hne hdepth hpath N
  obtain ⟨hR, hM, hsym, hroots, _⟩ :=
    leading_pencil_interface G A D h hh hD hne hdepth hpath
  refine ⟨hR, hM, hsym, hroots, Q, F, p, hp, ?_⟩
  intro S₀ ν₀ b C M
  by_cases hslow : Vh.Nonempty
  swap
  · have hempty (k : Fin Vh.card) : False :=
      hslow (Finset.card_pos.mp (Nat.zero_lt_of_lt k.isLt))
    exact ⟨fun k => (hempty k).elim, fun k => (hempty k).elim⟩
  choose κ hκ using fun (ε : Noise) (e : ↥G.E) =>
    (saddleConductance_existsUnique (N.box e.val) ε).1.exists
  let γ := pencilGamma G D (conductanceBound G κ)
  let Γ := pencilBigGamma G D (conductanceBound G κ)
  let ml := pencilMassLower G A D h hslow
  let mu := pencilMassUpper G A D h hslow
  obtain ⟨_, hγ, _, _, _, _, hactual, _⟩ :=
    matrix_bounds G A D h hh hD hne N κ hκ (hslow.coe_sort.map Subtype.val)
  obtain ⟨hml, _⟩ := pencil_constants G A D h hh hD hne N κ hκ hslow
  obtain ⟨εnet, hmass, hpoly⟩ :=
    network_windows G A D h hh hD hne hdepth N κ hκ hslow Q F p hp
  choose η hη hηnet htrunc using hpoly
  let εN (n : ℕ) : Noise := ⟨η n, hη n, (hηnet n).trans εnet.property.2⟩
  let CX (ε : Noise) := groundedLaplacian G D (fun e =>
    EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε e))
  let mX (ε : Noise) (v : I) := EyringKramer.Multiwell.Network.normalizedClusterMass A h
    (G.vertex_cluster v.val.val v.val.property) ε
  let CT (n : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (n + 1), t ^ j • C j
  let MT (n : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (n + 1), t ^ j • M j
  have hinterval (n : ℕ) (ε : Noise) (he : (ε : ℝ) ≤ (εN n : ℝ)) :
      (∀ x : EuclideanSpace ℝ I,
        γ * ‖x‖ ^ 2 ≤ ∑ v, x v * (CX ε *ᵥ (fun v => x v)) v ∧
        (∑ v, x v * (CX ε *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ I,
        γ * ‖x‖ ^ 2 ≤ ∑ v, x v * (CT n ε *ᵥ (fun v => x v)) v ∧
        (∑ v, x v * (CT n ε *ᵥ (fun v => x v)) v) ≤ Γ * ‖x‖ ^ 2) ∧
      (∀ v : ↥Vh, ml ≤ mX ε v.val ∧ mX ε v.val ≤ mu) ∧
      (∀ v : ↥Vh, ml ≤ MT n ε v.val v.val ∧ MT n ε v.val v.val ≤ mu) := by
    have ht := htrunc n ε (by simpa only [abs_of_pos ε.property.1] using he)
    have hma := (hmass ε (he.trans (hηnet n))).1
    have hCX (x : EuclideanSpace ℝ I) := (hactual ε).2 (fun v => x v)
    have hCT (x : EuclideanSpace ℝ I) := ht.1.2 (fun v => x v)
    refine ⟨?_, ?_, hma, ht.2⟩
    · intro x
      simpa only [EuclideanSpace.real_norm_sq_eq, dotProduct] using hCX x
    · intro x
      simpa only [EuclideanSpace.real_norm_sq_eq, dotProduct, CT, C, b,
        matrixTruncation, Network.networkMatrixCoeff] using hCT x
  obtain ⟨δr, hRXr, hSXr, hmXr, hrXr, hfirst, hexp⟩ :=
    (Perturbation.reduced_eigenvalue_expansion G A D h hh hD hne hdepth Q F p hp N κ hκ
      hslow γ Γ ml mu hγ hml εN hinterval).2 hR hsym hM hroots
  obtain ⟨δt, hRXt, hSXt, hmXt, hrXt, Rt, c, hRt, hc, htransfer⟩ :=
    Network.exponential_transfer G A D h hh hD hne hdepth hpath N κ hκ
  let idx (k : Fin Vh.card) : Fin (Fintype.card ↥Vh) :=
    ⟨k.val, by simpa only [Fintype.card_coe] using k.isLt⟩
  constructor
  · intro k
    obtain ⟨Rr, hRr, hlead⟩ := hfirst (idx k)
    obtain ⟨B, hB, hdecay⟩ := Analytic.inv_rpow_mul_exp_le (1 : ℝ) zero_le_one c hc
    refine ⟨Rt * B + Rr, min (δt : ℝ) (δr : ℝ),
      add_pos (mul_pos hRt hB) hRr, lt_min δt.property.1 δr.property.1,
      (min_le_left _ _).trans δt.property.2, ?_⟩
    intro ε he
    have het := he.trans (min_le_left _ _)
    have her := he.trans (min_le_right _ _)
    have hd := (hdecay ε).1
    simp only [Real.rpow_neg ε.property.1.le, Real.rpow_one] at hd
    have hdec : Real.exp (-c / (ε : ℝ)) ≤ B * (ε : ℝ) := by
      calc
        _ = (ε : ℝ) * ((ε : ℝ)⁻¹ * Real.exp (-c / (ε : ℝ))) := by
          rw [← mul_assoc, mul_inv_cancel₀ ε.property.1.ne', one_mul]
        _ ≤ (ε : ℝ) * B := mul_le_mul_of_nonneg_left hd ε.property.1.le
        _ = _ := mul_comm _ _
    have htrans := htransfer ε het (idx k)
    have hlead' := hlead ε her
    have hscale : minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
        Real.exp (-(L.H - h) / (ε : ℝ)) = Real.exp ((L.H - h) / (ε : ℝ)) *
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ := by
      rw [neg_div, Real.exp_neg, div_inv_eq_mul, mul_comm]
    rw [hscale]
    exact (abs_sub_le _ _ _).trans ((add_le_add
      (htrans.trans (mul_le_mul_of_nonneg_left hdec hRt.le)) hlead').trans_eq (by ring))
  · intro k hsimple
    have hs (j : Fin (Fintype.card ↥Vh))
        (hj : pencilEigenvalue S₀ (fun v => M₀ v.val) hsym hM hroots j = ν₀ k) :
        j = idx k := by
      have hh := hsimple ⟨j.val, by simpa only [Fintype.card_coe] using j.isLt⟩ hj
      apply Fin.ext
      exact congrArg (fun i : Fin Vh.card => i.val) hh
    obtain ⟨φ, hnorm, heig, _, _⟩ :=
      leading_eigenpair G A D h hh hD hne hdepth hpath hR hM hsym hroots (idx k)
    have hnorm' : (∑ v : ↥Vh, M₀ v.val * (φ v * φ v)) = 1 := by
      simpa only [pow_two] using hnorm
    obtain ⟨z, hz, huniq, hrem⟩ := hexp (idx k) hs φ hnorm' heig
    obtain ⟨ze, hze, _, hν, _, _, hweights⟩ :=
      (FirstCoefficient.envelope_identity G A D h hh hD hne hdepth Q F p hp).2
        hR hsym hM hroots (idx k) hs φ hnorm' heig
    have hzeq : ze = z := huniq ze hze
    subst ze
    refine ⟨φ, z.1, z.2, hnorm, heig, hz, ?_, ?_, hν, ?_⟩
    · intro ν' ψ' hz'
      have heq := huniq (ν', ψ') hz'
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · intro n
      obtain ⟨Rr, ηr, hRr, hηr, hηrδ, hrest⟩ := hrem n
      obtain ⟨B, hB, hdecay⟩ :=
        Analytic.inv_rpow_mul_exp_le (n + 1 : ℕ) (Nat.cast_nonneg _) c hc
      refine ⟨Rt * B + Rr, min (δt : ℝ) ηr,
        add_pos (mul_pos hRt hB) hRr, lt_min δt.property.1 hηr,
        (min_le_left _ _).trans δt.property.2, ?_⟩
      intro ε he
      have het := he.trans (min_le_left _ _)
      have heη := he.trans (min_le_right _ _)
      have her := heη.trans hηrδ
      have hd := (hdecay ε).1
      rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast] at hd
      have hdec : Real.exp (-c / (ε : ℝ)) ≤ B * (ε : ℝ) ^ (n + 1) := by
        calc
          _ = (ε : ℝ) ^ (n + 1) *
              (((ε : ℝ) ^ (n + 1))⁻¹ * Real.exp (-c / (ε : ℝ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ (pow_pos ε.property.1 _).ne', one_mul]
          _ ≤ (ε : ℝ) ^ (n + 1) * B :=
            mul_le_mul_of_nonneg_left hd (pow_nonneg ε.property.1.le _)
          _ = _ := mul_comm _ _
      have htrans := htransfer ε het (idx k)
      have hrest' := hrest ε her heη
      have hscale : minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
          Real.exp (-(L.H - h) / (ε : ℝ)) = Real.exp ((L.H - h) / (ε : ℝ)) *
            minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ := by
        rw [neg_div, Real.exp_neg, div_inv_eq_mul, mul_comm]
      rw [hscale]
      exact (abs_sub_le _ _ _).trans ((add_le_add
        (htrans.trans (mul_le_mul_of_nonneg_left hdec hRt.le)) hrest').trans_eq (by ring))
    · simpa only [hz.2.1] using hweights

end EyringKramer.Provider.Multiwell.Spectral

end
