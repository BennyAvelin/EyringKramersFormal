/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Normalization.Coefficients
public import EyringKramer.Multiwell.Spectral.Normalization.Analysis
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EigenvalueRecursion
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Geometry.Neighborhoods
import Mathlib.LinearAlgebra.Matrix.Symmetric
import EyringKramer.Multiwell.Spectral.Normalization.GroundedTransport

/-! # The expansion under a constant potential shift -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- Simultaneous coordinate reindexing preserves each recursion equation. -/
private theorem recursion_submatrix_iff {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (C M : ℕ → Matrix I I ℝ) (a : ℝ) (u : I → ℝ)
    (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ) :
    EigenvalueRecursion (fun n => (C n).submatrix e e) (fun n => (M n).submatrix e e)
      a (u ∘ e) ν (fun n => ψ n ∘ e) ↔ EigenvalueRecursion C M a u ν ψ := by
  have hvec (X : Matrix I I ℝ) (v : I → ℝ) :
      X.submatrix e e *ᵥ (v ∘ e) = (X *ᵥ v) ∘ e := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  have hEq (x y : I → ℝ) : x ∘ e = y ∘ e ↔ x = y :=
    ⟨fun h => funext fun i => by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm i),
      congrArg (· ∘ e)⟩
  have hsum (X : Matrix I I ℝ) (v : I → ℝ) :
      (∑ j : J, (u ∘ e) j * ((X *ᵥ v) ∘ e) j) = ∑ i, u i * (X *ᵥ v) i :=
    e.sum_comp (fun i => u i * (X *ᵥ v) i)
  have hvecSum (n : ℕ) :
      (-(∑ j ∈ Finset.Icc 1 n, (C j *ᵥ ψ (n - j)) ∘ e) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
            ν i • ((M j *ᵥ ψ l) ∘ e)) =
      (-(∑ j ∈ Finset.Icc 1 n, C j *ᵥ ψ (n - j)) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range n).filter (fun l => i + j + l = n),
            ν i • (M j *ᵥ ψ l)) ∘ e := by
    funext j
    simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]
  have hsub : (C 0).submatrix e e - a • (M 0).submatrix e e =
      (C 0 - a • M 0).submatrix e e := rfl
  simp only [EigenvalueRecursion, hsub, hvec, hsum, hvecSum, hEq]

/-- Transport the expansion clauses through one direction of the coordinate equivalences. -/
private theorem expansion_clauses_reindex
    {I Ih S Sh E Eh K Kh : Type*}
    [Fintype I] [Fintype Ih] [Fintype S] [Fintype Sh] [Fintype E] [Fintype Eh]
    (eI : I ≃ Ih) (eS : S ≃ Sh) (eE : E ≃ Eh) (eK : K ≃ Kh)
    {C M : ℕ → Matrix I I ℝ} {Ch Mh : ℕ → Matrix Ih Ih ℝ}
    {X : Matrix S S ℝ} {Xh : Matrix Sh Sh ℝ} {m : S → ℝ} {mh : Sh → ℝ}
    {ext : (S → ℝ) → I → ℝ} {exth : (Sh → ℝ) → Ih → ℝ}
    {a : K → ℝ} {ah : Kh → ℝ}
    {value : Noise → K → ℝ} {valueHat : Noise → Kh → ℝ}
    {ω : {r : ℝ // 0 < r} → (I → ℝ) → E → ℝ}
    {ωh : {r : ℝ // 0 < r} → (Ih → ℝ) → Eh → ℝ}
    {π : (S → ℝ) → S → ℝ} {πh : (Sh → ℝ) → Sh → ℝ}
    {c : E → ℝ} {ch : Eh → ℝ} {b : S → ℝ} {bh : Sh → ℝ}
    (hC : ∀ n, Ch n = (C n).submatrix eI.symm eI.symm)
    (hM : ∀ n, Mh n = (M n).submatrix eI.symm eI.symm)
    (hX : Xh = X.submatrix eS.symm eS.symm) (hm : mh = m ∘ eS.symm)
    (hext : ∀ φ, exth (φ ∘ eS.symm) = ext φ ∘ eI.symm)
    (ha : ∀ k, ah (eK k) = a k) (hvalue : ∀ ε k, valueHat ε (eK k) = value ε k)
    (hω : ∀ r ψ e, ωh r (ψ ∘ eI.symm) (eE e) = ω r ψ e)
    (hπ : ∀ φ v, πh (φ ∘ eS.symm) (eS v) = π φ v)
    (hc : ∀ e, ch (eE e) = c e) (hb : ∀ v, bh (eS v) = b v)
    (hlead : ∀ k, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise,
      (ε : ℝ) ≤ ε₀ → |value ε k - a k| ≤ R * (ε : ℝ))
    (hsimple : ∀ k, (∀ j, a j = a k → j = k) →
      ∃ (φ : S → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ),
        (∑ v, m v * (φ v * φ v)) = 1 ∧ X *ᵥ φ = a k • (fun v => m v * φ v) ∧
        EigenvalueRecursion C M (a k) (ext φ) ν ψ ∧
        (∀ ν' ψ', EigenvalueRecursion C M (a k) (ext φ) ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
        (∀ n : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise,
          (ε : ℝ) ≤ ε₀ →
            |value ε k - ∑ j ∈ Finset.range (n + 1), ν j * (ε : ℝ) ^ j| ≤ R * (ε : ℝ) ^ (n + 1)) ∧
        ∃ hr : 0 < a k,
          let w := ω ⟨a k, hr⟩ (ψ 0)
          let p := π φ
          ν 1 / a k = (∑ e, w e * c e) - ∑ v, p v * b v ∧
            (∀ e, 0 ≤ w e) ∧ (∀ v, 0 ≤ p v) ∧ (∑ e, w e) = 1 ∧ (∑ v, p v) = 1) :
    (∀ k, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise,
      (ε : ℝ) ≤ ε₀ → |valueHat ε k - ah k| ≤ R * (ε : ℝ)) ∧
    ∀ k, (∀ j, ah j = ah k → j = k) →
      ∃ (φ : Sh → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → Ih → ℝ),
        (∑ v, mh v * (φ v * φ v)) = 1 ∧ Xh *ᵥ φ = ah k • (fun v => mh v * φ v) ∧
        EigenvalueRecursion Ch Mh (ah k) (exth φ) ν ψ ∧
        (∀ ν' ψ', EigenvalueRecursion Ch Mh (ah k) (exth φ) ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
        (∀ n : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise,
          (ε : ℝ) ≤ ε₀ →
            |valueHat ε k - ∑ j ∈ Finset.range (n + 1), ν j * (ε : ℝ) ^ j| ≤
              R * (ε : ℝ) ^ (n + 1)) ∧
        ∃ hr : 0 < ah k,
          let w := ωh ⟨ah k, hr⟩ (ψ 0)
          let p := πh φ
          ν 1 / ah k = (∑ e, w e * ch e) - ∑ v, p v * bh v ∧
            (∀ e, 0 ≤ w e) ∧ (∀ v, 0 ≤ p v) ∧ (∑ e, w e) = 1 ∧ (∑ v, p v) = 1 := by
  constructor
  · intro l
    obtain ⟨k, rfl⟩ := eK.surjective l
    simpa only [ha, hvalue] using hlead k
  · intro l hs
    obtain ⟨k, rfl⟩ := eK.surjective l
    have hs' (j : K) (hj : a j = a k) : j = k :=
      eK.injective (hs (eK j) (by rwa [ha, ha]))
    obtain ⟨φ, ν, ψ, hnorm, heig, hrec, huniq, hest, hshares⟩ := hsimple k hs'
    have hrec' (ν' : ℕ → ℝ) (ψ' : ℕ → I → ℝ) :
        EigenvalueRecursion Ch Mh (ah (eK k)) (exth (φ ∘ eS.symm)) ν'
          (fun n => ψ' n ∘ eI.symm) ↔ EigenvalueRecursion C M (a k) (ext φ) ν' ψ' := by
      simp only [funext hC, funext hM, ha, hext, recursion_submatrix_iff]
    refine ⟨φ ∘ eS.symm, ν, fun n => ψ n ∘ eI.symm, ?_, ?_, (hrec' ν ψ).2 hrec,
      ?_, ?_, ?_⟩
    · rw [hm]
      exact (eS.symm.sum_comp (fun v => m v * (φ v * φ v))).trans hnorm
    · rw [hX, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm,
        eS.symm_comp_self, Function.comp_id, heig, ha, hm]
      rfl
    · intro ν' ξ hξ
      let ψ' := fun n => ξ n ∘ eI
      have hξeq : (fun n => ψ' n ∘ eI.symm) = ξ := by
        funext n i
        simp only [ψ', Function.comp_apply, Equiv.apply_symm_apply]
      rw [← hξeq] at hξ ⊢
      obtain ⟨hν, hψ⟩ := huniq ν' ψ' ((hrec' ν' ψ').1 hξ)
      exact ⟨hν, congrArg (fun η : ℕ → I → ℝ => fun n => η n ∘ eI.symm) hψ⟩
    · simpa only [hvalue] using hest
    · rw [ha]
      obtain ⟨hr, hfirst, hnω, hnπ, hsω, hsπ⟩ := hshares
      refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← eE.sum_comp (fun e => ωh ⟨a k, hr⟩ (ψ 0 ∘ eI.symm) e * ch e),
            ← eS.sum_comp (fun v => πh (φ ∘ eS.symm) v * bh v)]
        simpa only [hω, hπ, hc, hb] using hfirst
      · intro e
        obtain ⟨e, rfl⟩ := eE.surjective e
        simpa only [hω] using hnω e
      · intro v
        obtain ⟨v, rfl⟩ := eS.surjective v
        simpa only [hπ] using hnπ v
      · rw [← eE.sum_comp]
        simpa only [hω] using hsω
      · rw [← eS.sum_comp]
        simpa only [hπ] using hsπ

set_option linter.unusedVariables false in
/-- The full expansion, with its fixed coefficient family, is invariant under the shift. -/
theorem expansion_shift_iff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
    ∃ (Û : MorsePotential d) (Ĺ : CommonHeight Û) (Ĝ : ClusterGraph Ĺ) (Â : MinimumBalls Ĺ),
      (∀ x, Û.U x = U.U x - h) ∧ Ĺ.H = L.H - h ∧ Ĝ.V = G.V ∧ Â.minima = A.minima ∧
      ∃ (eI : FreeVertex G D ≃ FreeVertex Ĝ D)
        (eS : SlowVertex G A D h ≃ SlowVertex Ĝ Â D 0)
        (eR : RelayVertex G A D h ≃ RelayVertex Ĝ Â D 0)
        (eE : ↥G.E ≃ ↥Ĝ.E) (eM : ↥A.minima ≃ ↥Â.minima),
        (∀ v, (eI v).val.val = v.val.val) ∧
        (∀ v, (eS v).val = eI v.val) ∧ (∀ v, (eR v).val = eI v.val) ∧
        (∀ e, (eE e).val.val = e.val.val ∧ Ĝ.tail (eE e).val = G.tail e.val ∧
          Ĝ.head (eE e).val = G.head e.val ∧ Ĝ.orientation (eE e).val = G.orientation e.val) ∧
        (∀ m, (eM m).val = m.val ∧ Â.radius (eM m) = A.radius m) ∧
        ∃ (Qhat : ∀ m : ↥Â.minima, (hessianMatrix Û.U Û.smooth m.val).PosDef)
          (Fhat : ∀ e : ↥Ĝ.E, SaddleFrame e.val) (phat : ↥Ĝ.E → ℕ → MvPolynomial (Fin d) ℝ)
          (hphat : ∀ e : ↥Ĝ.E, IsCorrectorSeq (Fhat e).data (phat e)),
          (∀ e, phat (eE e) = p e) ∧
          (∀ x, hessianMatrix Û.U Û.smooth x = hessianMatrix U.U U.smooth x) ∧
          (∀ x n, 2 ≤ n → jet Û.U Û.smooth x n = jet U.U U.smooth x n) ∧
          (∀ e n, capCoeff (Fhat (eE e)).data (phat (eE e)) (hphat (eE e)) n =
            capCoeff (F e).data (p e) (hp e) n) ∧
          (∀ e, saddleLeading (eE e).val = saddleLeading e.val) ∧
          (∀ v : FreeVertex G D,
            clusterMassLeading Â 0 (Ĝ.vertex_cluster (eI v).val.val (eI v).val.property) =
              clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)) ∧
          (∀ v : FreeVertex G D, ∀ n,
            clusterMassCoeff Â 0 (Ĝ.vertex_cluster (eI v).val.val (eI v).val.property) Qhat n =
              clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n) ∧
          (∀ v : SlowVertex G A D h,
            clusterMassFirst Â 0
              (Ĝ.vertex_cluster (eS v).val.val.val (eS v).val.val.property) Qhat =
              clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q) ∧
          ((∀ (X : FreeMatrix G D)
              (hR : IsUnit (X.submatrix (fun v : RelayVertex G A D h => v.val)
                (fun v : RelayVertex G A D h => v.val)).det),
              let Xhat := X.submatrix eI.symm eI.symm;
              ∃ hRhat : IsUnit (Xhat.submatrix (fun v : RelayVertex Ĝ Â D 0 => v.val)
                (fun v : RelayVertex Ĝ Â D 0 => v.val)).det,
                (kronReduction Ĝ Â D 0 Xhat hRhat).submatrix eS eS =
                  kronReduction G A D h X hR ∧
                ∀ φ : SlowVertex G A D h → ℝ,
                  (fun v => kronExtension Ĝ Â D 0 Xhat hRhat
                    (fun j => φ (eS.symm j)) (eI v)) = kronExtension G A D h X hR φ) ∧
            (∀ (ν : {a : ℝ // 0 < a}) (ψ : FreeVertex G D → ℝ) (e : ↥G.E),
              energyShare Ĝ D ν (fun v => ψ (eI.symm v)) (eE e) = energyShare G D ν ψ e) ∧
            (∀ (φ : SlowVertex G A D h → ℝ) (v : SlowVertex G A D h),
              massShare Ĝ Â D 0 (fun j => φ (eS.symm j)) (eS v) = massShare G A D h φ v)) ∧
          ((let I := FreeVertex G D
            let Vh := slowVertices G A D h
            let Vr := relayVertices G A D h
            let g₀ := fun e : ↥G.E => saddleLeading e.val
            let X₀ := groundedLaplacian G D g₀
            let m₀ := fun v : I =>
              clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
            let C := fun n => groundedLaplacian G D
              (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n)
            let M := fun n => Matrix.diagonal
              fun v : I => clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
            ∃ (hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det)
              (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
              (hsym : (kronReduction G A D h X₀ hR).IsSymm)
              (hroots : (pencilPolynomial (kronReduction G A D h X₀ hR)
                (fun v : ↥Vh => m₀ v.val)).roots.card = Fintype.card ↥Vh),
              let S₀ := kronReduction G A D h X₀ hR
              let ν₀ : Fin (Fintype.card ↥Vh) → ℝ := fun j =>
                pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
              (∀ k : Fin (Fintype.card ↥Vh), ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
                ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                  |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
                    Real.exp (-((L.H) - h) / ε) - ν₀ k| ≤ R * (ε : ℝ)) ∧
              ∀ k : Fin (Fintype.card ↥Vh), (∀ j, ν₀ j = ν₀ k → j = k) →
                ∃ (φ : ↥Vh → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ),
                  (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 ∧
                  S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) ∧
                  EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h X₀ hR φ) ν ψ ∧
                  (∀ ν' ψ', EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h X₀ hR φ)
                    ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
                  (∀ n : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
                    ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                      |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
                        Real.exp (-((L.H) - h) / ε) -
                        ∑ j ∈ Finset.range (n + 1), ν j * (ε : ℝ) ^ j| ≤ R * (ε : ℝ) ^ (n + 1)) ∧
                  ∃ hν : 0 < ν₀ k,
                    let ω := energyShare G D ⟨ν₀ k, hν⟩ (ψ 0)
                    let π := massShare G A D h φ
                    ν 1 / ν₀ k = (∑ e, ω e * capCoeff (F e).data (p e) (hp e) 1) -
                      ∑ v : ↥Vh, π v * clusterMassFirst A h
                        (G.vertex_cluster v.val.val.val v.val.val.property) Q ∧
                    (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧ (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1)
          ↔
          (let I := FreeVertex Ĝ D
            let Vh := slowVertices Ĝ Â D 0
            let Vr := relayVertices Ĝ Â D 0
            let g₀ := fun e : ↥Ĝ.E => saddleLeading e.val
            let X₀ := groundedLaplacian Ĝ D g₀
            let m₀ := fun v : I =>
              clusterMassLeading Â 0 (Ĝ.vertex_cluster v.val.val v.val.property)
            let C := fun n => groundedLaplacian Ĝ D
              (fun e => g₀ e * capCoeff (Fhat e).data (phat e) (hphat e) n)
            let M := fun n => Matrix.diagonal
              fun v : I => clusterMassCoeff Â 0 (Ĝ.vertex_cluster v.val.val v.val.property) Qhat n
            ∃ (hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det)
              (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
              (hsym : (kronReduction Ĝ Â D 0 X₀ hR).IsSymm)
              (hroots : (pencilPolynomial (kronReduction Ĝ Â D 0 X₀ hR)
                (fun v : ↥Vh => m₀ v.val)).roots.card = Fintype.card ↥Vh),
              let S₀ := kronReduction Ĝ Â D 0 X₀ hR
              let ν₀ : Fin (Fintype.card ↥Vh) → ℝ := fun j =>
                pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
              (∀ k : Fin (Fintype.card ↥Vh), ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
                ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                  |minmaxValue Â D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
                    Real.exp (-((Ĺ.H) - 0) / ε) - ν₀ k| ≤ R * (ε : ℝ)) ∧
              ∀ k : Fin (Fintype.card ↥Vh), (∀ j, ν₀ j = ν₀ k → j = k) →
                ∃ (φ : ↥Vh → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ),
                  (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 ∧
                  S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) ∧
                  EigenvalueRecursion C M (ν₀ k) (kronExtension Ĝ Â D 0 X₀ hR φ) ν ψ ∧
                  (∀ ν' ψ', EigenvalueRecursion C M (ν₀ k) (kronExtension Ĝ Â D 0 X₀ hR φ)
                    ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
                  (∀ n : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
                    ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                      |minmaxValue Â D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
                        Real.exp (-((Ĺ.H) - 0) / ε) -
                        ∑ j ∈ Finset.range (n + 1), ν j * (ε : ℝ) ^ j| ≤ R * (ε : ℝ) ^ (n + 1)) ∧
                  ∃ hν : 0 < ν₀ k,
                    let ω := energyShare Ĝ D ⟨ν₀ k, hν⟩ (ψ 0)
                    let π := massShare Ĝ Â D 0 φ
                    ν 1 / ν₀ k = (∑ e, ω e * capCoeff (Fhat e).data (phat e) (hphat e) 1) -
                      ∑ v : ↥Vh, π v * clusterMassFirst Â 0
                        (Ĝ.vertex_cluster v.val.val.val v.val.val.property) Qhat ∧
                    (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧ (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1)) := by
  classical
  obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A h hh
  have hex (ε : Noise) (e : ↥G.E) :
      ∃ κ, IsSaddleConductance (N.box e.val) ε κ :=
    (saddleConductance_existsUnique (N.box e.val) ε).1.exists
  choose κ hκ using hex
  obtain ⟨Uh, Lh, Gh, Ah, hU, hL, hV, hmin, eI, eS, eR, eE, eM, hI, hS, hRI, hE, hrad,
    Qh, Fh, ph, hph, hpEq, hH, hjet, hcap, hlead, hm, hcoeff, hfirst, ⟨hK, hω, hπ⟩, _⟩ :=
    coefficient_data_shift G A D h hh hD hne hdepth Q F p hp N κ hκ
  refine ⟨Uh, Lh, Gh, Ah, hU, hL, hV, hmin, eI, eS, eR, eE, eM, hI, hS, hRI, hE, hrad,
    Qh, Fh, ph, hph, hpEq, hH, hjet, hcap, hlead, hm, hcoeff, hfirst, ⟨hK, hω, hπ⟩, ?_⟩
  let I := FreeVertex G D
  let Ih := FreeVertex Gh D
  let S := SlowVertex G A D h
  let Sh := SlowVertex Gh Ah D 0
  let R := RelayVertex G A D h
  let Rh := RelayVertex Gh Ah D 0
  let X := groundedLaplacian G D (fun e => saddleLeading e.val)
  let Xh := groundedLaplacian Gh D (fun e => saddleLeading e.val)
  let c (e : ↥G.E) (n : ℕ) := capCoeff (F e).data (p e) (hp e) n
  let ch (e : ↥Gh.E) (n : ℕ) := capCoeff (Fh e).data (ph e) (hph e) n
  let m (v : S) := clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property)
  let mh (v : Sh) := clusterMassLeading Ah 0 (Gh.vertex_cluster v.val.val.val v.val.val.property)
  let b (v : S) := clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q
  let bh (v : Sh) := clusterMassFirst Ah 0 (Gh.vertex_cluster v.val.val.val v.val.val.property) Qh
  let C (n : ℕ) := groundedLaplacian G D (fun e => saddleLeading e.val * c e n)
  let Ch (n : ℕ) := groundedLaplacian Gh D (fun e => saddleLeading e.val * ch e n)
  let M (n : ℕ) := diagonal fun v : I =>
    clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
  let Mh (n : ℕ) := diagonal fun v : Ih =>
    clusterMassCoeff Ah 0 (Gh.vertex_cluster v.val.val v.val.property) Qh n
  let value (ε : Noise) (k : Fin (Fintype.card S)) :=
    minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ / Real.exp (-(L.H - h) / ε)
  let valueHat (ε : Noise) (k : Fin (Fintype.card Sh)) :=
    minmaxValue Ah D ε ⟨k.val + 1, Nat.succ_pos _⟩ / Real.exp (-(Lh.H - 0) / ε)
  have hmS (v : S) : mh (eS v) = m v := by
    simpa only [mh, m, hS] using hm v.val
  have hLap (w : ↥G.E → ℝ) (wh : ↥Gh.E → ℝ) (hw : ∀ e, wh (eE e) = w e) :=
    groundedLaplacian_transport G Gh D eI eE hI (fun e => (hE e).2.1)
      (fun e => (hE e).2.2.1) w wh hw
  have hX : Xh.submatrix eI eI = X := hLap _ _ hlead
  have hC (n : ℕ) : (Ch n).submatrix eI eI = C n :=
    hLap _ _ (fun e => congrArg₂ (· * ·) (hlead e) (hcap e n))
  have hM (n : ℕ) : (Mh n).submatrix eI eI = M n := by
    dsimp only [Mh]
    rw [Matrix.submatrix_diagonal_equiv]
    exact congrArg diagonal (funext fun v => hcoeff v n)
  have pushMatrix {J Jh : Type} (e : J ≃ Jh) (Y : Matrix J J ℝ) (Yh : Matrix Jh Jh ℝ)
      (hY : Yh.submatrix e e = Y) : Yh = Y.submatrix e.symm e.symm := by
    exact (Matrix.reindex e.symm e.symm).eq_symm_apply.mpr hY
  have hrr :
      (Xh.submatrix (fun v : Rh => v.val) (fun v : Rh => v.val)).det =
        (X.submatrix (fun v : R => v.val) (fun v : R => v.val)).det := by
    rw [← Matrix.det_submatrix_equiv_self eR]
    congr 1
    ext i j
    simpa only [Matrix.submatrix_apply, hRI] using congrFun (congrFun hX i.val) j.val
  have hK' (hr : IsUnit (X.submatrix (fun v : R => v.val) (fun v : R => v.val)).det)
      (hrh : IsUnit (Xh.submatrix (fun v : Rh => v.val) (fun v : Rh => v.val)).det) :
      (kronReduction Gh Ah D 0 Xh hrh).submatrix eS eS = kronReduction G A D h X hr ∧
      ∀ φ : S → ℝ,
        kronExtension Gh Ah D 0 Xh hrh (φ ∘ eS.symm) ∘ eI =
          kronExtension G A D h X hr φ := by
    have hhX := pushMatrix eI X Xh hX
    generalize hY : Xh = Y at hrh ⊢
    have hY' := hY.symm.trans hhX
    clear hY
    subst Y
    obtain ⟨hrh', hs, hext⟩ := hK X hr
    exact ⟨hs, hext⟩
  -- The ordered root reader and continuum min–max use the same numerical index.
  let eK : Fin (Fintype.card S) ≃ Fin (Fintype.card Sh) := finCongr (Fintype.card_congr eS)
  have hvalue (ε : Noise) (k : Fin (Fintype.card S)) : valueHat ε (eK k) = value ε k := by
    obtain ⟨_, _, _, _, _, _, _, hval⟩ :=
      shifted_minmax h Uh (funext hU) Lh hL A Ah eM (fun m => (hrad m).1)
        (fun m => (hrad m).2) D ε
    simp only [valueHat, value, eK, finCongr_apply, Fin.val_cast, hL, sub_zero]
    exact congrArg (fun t : ℝ => t / Real.exp (-(L.H - h) / ε))
      (hval ⟨k.val + 1, Nat.succ_pos _⟩)
  have hpoly
      (hr : IsUnit (X.submatrix (fun v : R => v.val) (fun v : R => v.val)).det)
      (hrh : IsUnit (Xh.submatrix (fun v : Rh => v.val) (fun v : Rh => v.val)).det) :
      pencilPolynomial (kronReduction Gh Ah D 0 Xh hrh) mh =
        pencilPolynomial (kronReduction G A D h X hr) m := by
    let : DecidableEq S := Classical.typeDecidableEq S
    let : DecidableEq Sh := Classical.typeDecidableEq Sh
    rw [← (hK' hr hrh).1, ← show mh ∘ eS = m from funext hmS]
    let Y : Matrix Sh Sh (Polynomial ℝ) :=
      (kronReduction Gh Ah D 0 Xh hrh).map Polynomial.C -
        (Polynomial.X : Polynomial ℝ) • diagonal (fun v => Polynomial.C (mh v))
    unfold pencilPolynomial
    change Y.det = _
    refine (Matrix.det_submatrix_equiv_self eS Y).symm.trans ?_
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Y, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq,
      Function.comp_apply]
    split_ifs <;> rfl
  have heigen
      (hr : IsUnit (X.submatrix (fun v : R => v.val) (fun v : R => v.val)).det)
      (hrh : IsUnit (Xh.submatrix (fun v : Rh => v.val) (fun v : Rh => v.val)).det)
      (hm₀ : ∀ v, 0 < m v) (hmh : ∀ v, 0 < mh v)
      (hs : (kronReduction G A D h X hr).IsSymm)
      (hsh : (kronReduction Gh Ah D 0 Xh hrh).IsSymm)
      (hc : (pencilPolynomial (kronReduction G A D h X hr) m).roots.card = Fintype.card S)
      (hch : (pencilPolynomial (kronReduction Gh Ah D 0 Xh hrh) mh).roots.card = Fintype.card Sh)
      (k : Fin (Fintype.card S)) :
      pencilEigenvalue (kronReduction Gh Ah D 0 Xh hrh) mh hsh hmh hch (eK k) =
        pencilEigenvalue (kronReduction G A D h X hr) m hs hm₀ hc k := by
    simp only [pencilEigenvalue, hpoly hr hrh, List.get_eq_getElem, eK,
      finCongr_apply, Fin.val_cast]
  dsimp only
  constructor
  · rintro ⟨hr, hm₀, hs, hc, hlead', hsimple⟩
    have hrh : IsUnit (Xh.submatrix (fun v : Rh => v.val) (fun v : Rh => v.val)).det :=
      hrr.symm ▸ hr
    obtain ⟨hsK, hext⟩ := hK' hr hrh
    have hmh (v : Sh) : 0 < mh v := by
      obtain ⟨v, rfl⟩ := eS.surjective v
      rw [hmS]
      exact hm₀ v
    have hsh : (kronReduction Gh Ah D 0 Xh hrh).IsSymm := by
      rw [pushMatrix eS _ _ hsK]
      exact hs.submatrix eS.symm
    have hch : (pencilPolynomial (kronReduction Gh Ah D 0 Xh hrh) mh).roots.card =
        Fintype.card Sh := by
      rw [hpoly hr hrh, ← Fintype.card_congr eS]
      exact hc
    refine ⟨hrh, hmh, hsh, hch, ?_⟩
    apply expansion_clauses_reindex eI eS eE eK
      (value := value) (valueHat := valueHat) (c := fun e => c e 1) (ch := fun e => ch e 1)
      (b := b) (bh := bh)
      (fun n => pushMatrix eI _ _ (hC n)) (fun n => pushMatrix eI _ _ (hM n))
      (pushMatrix eS _ _ hsK) ?_ ?_ (heigen hr hrh hm₀ hmh hs hsh hc hch) hvalue hω hπ
      (fun e => hcap e 1) hfirst hlead' hsimple
    · funext v
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmS (eS.symm v)
    · intro φ
      funext v
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun (hext φ) (eI.symm v)
  · rintro ⟨hrh, hmh, hsh, hch, hlead', hsimple⟩
    have hr : IsUnit (X.submatrix (fun v : R => v.val) (fun v : R => v.val)).det :=
      hrr ▸ hrh
    obtain ⟨hsK, hext⟩ := hK' hr hrh
    have hm₀ (v : S) : 0 < m v := hmS v ▸ hmh (eS v)
    have hs : (kronReduction G A D h X hr).IsSymm := hsK ▸ hsh.submatrix eS
    have hc : (pencilPolynomial (kronReduction G A D h X hr) m).roots.card = Fintype.card S := by
      rw [← hpoly hr hrh, Fintype.card_congr eS]
      exact hch
    refine ⟨hr, hm₀, hs, hc, ?_⟩
    apply expansion_clauses_reindex eI.symm eS.symm eE.symm eK.symm
      (value := valueHat) (valueHat := value) (c := fun e => ch e 1) (ch := fun e => c e 1)
      (b := bh) (bh := b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlead' hsimple
    · simpa only [Equiv.symm_symm] using fun n => (hC n).symm
    · simpa only [Equiv.symm_symm] using fun n => (hM n).symm
    · simpa only [Equiv.symm_symm] using hsK.symm
    · exact (funext hmS).symm
    · intro φ
      simpa only [Equiv.symm_symm, Function.comp_assoc, eS.self_comp_symm, Function.comp_id] using
        (hext (φ ∘ eS)).symm
    · intro k
      simpa only [Equiv.apply_symm_apply] using
        (heigen hr hrh hm₀ hmh hs hsh hc hch (eK.symm k)).symm
    · intro ε k
      simpa only [Equiv.apply_symm_apply] using (hvalue ε (eK.symm k)).symm
    · intro r ψ e
      simpa only [Equiv.symm_symm, Function.comp_assoc, eI.self_comp_symm, Function.comp_id,
        Equiv.apply_symm_apply, Function.comp_def] using
        (hω r (ψ ∘ eI) (eE.symm e)).symm
    · intro φ v
      simpa only [Equiv.symm_symm, Function.comp_assoc, eS.self_comp_symm, Function.comp_id,
        Equiv.apply_symm_apply, Function.comp_def] using
        (hπ (φ ∘ eS) (eS.symm v)).symm
    · intro e
      simpa only [Equiv.apply_symm_apply] using (hcap (eE.symm e) 1).symm
    · intro v
      simpa only [Equiv.apply_symm_apply] using (hfirst (eS.symm v)).symm

end EyringKramer.Multiwell.Spectral.Normalization

end
