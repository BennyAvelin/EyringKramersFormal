/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronExtension
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EnergyShare
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MassShare
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EigenvalueRecursion
import EyringKramer.Multiwell.Spectral.Network.NormalizedData
import EyringKramer.Multiwell.Spectral.Perturbation.EigenvalueRecursion
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Network.LeadingWeights
import EyringKramer.Multiwell.Spectral.Foundations.Indexing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Normed

/-! # The first coefficient of the Kron reduction -/

public section

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace EyringKramer.Multiwell.Spectral

private theorem hasDerivAt_kronBlock {i j m n : Type*} [Finite j] [Finite n]
    {X : ℝ → Matrix i j ℝ} {X' : Matrix i j ℝ} {t₀ : ℝ}
    (hX : HasDerivAt X X' t₀) (rows : m → i) (cols : n → j) :
    HasDerivAt (fun t => (X t).submatrix rows cols) (X'.submatrix rows cols) t₀ := by
  let := Fintype.ofFinite j
  let := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hX (rows a)) (cols b)

private theorem hasDerivAt_kronMul {i j k : Type*} [Fintype j] [Finite k]
    {A : ℝ → Matrix i j ℝ} {B : ℝ → Matrix j k ℝ}
    {A' : Matrix i j ℝ} {B' : Matrix j k ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t => A t * B t) (A t₀ * B' + A' * B t₀) t₀ := by
  let := Fintype.ofFinite k
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro c _
  simpa only [add_comm] using!
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA a) c).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB c) b)

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The derivative of the local Kron reduction is the pullback by the Kron extension. -/
theorem FirstCoefficient.kron_derivative {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (X : ℝ → FreeMatrix G D) (X' : FreeMatrix G D) (t₀ : ℝ)
    (hderiv : HasDerivAt X X' t₀) (hsym : ∀ᶠ t in 𝓝 t₀, (X t).IsSymm)
    (hR : IsUnit ((X t₀).submatrix (fun v : RelayVertex G A D h => v.val)
      (fun v : RelayVertex G A D h => v.val)).det) :
    let E : Matrix (FreeVertex G D) (SlowVertex G A D h) ℝ :=
      fun i j => kronExtension G A D h (X t₀) hR (Pi.single j 1) i;
    ∃ δ : ℝ, 0 < δ ∧
      ∃ S : ℝ → Matrix (SlowVertex G A D h) (SlowVertex G A D h) ℝ,
        (∀ t : ℝ, |t - t₀| < δ →
          ∃ hRt : IsUnit ((X t).submatrix (fun v : RelayVertex G A D h => v.val)
            (fun v : RelayVertex G A D h => v.val)).det, S t = kronReduction G A D h (X t) hRt) ∧
        HasDerivAt S (E.transpose * X' * E) t₀ := by
  classical
  intro E
  let s : SlowVertex G A D h → FreeVertex G D := Subtype.val
  let r : RelayVertex G A D h → FreeVertex G D := Subtype.val
  let hh (Y : FreeMatrix G D) := Y.submatrix s s
  let hr (Y : FreeMatrix G D) := Y.submatrix s r
  let rh (Y : FreeMatrix G D) := Y.submatrix r s
  let rr (Y : FreeMatrix G D) := Y.submatrix r r
  have dhh := hasDerivAt_kronBlock hderiv s s
  have dhr := hasDerivAt_kronBlock hderiv s r
  have drh := hasDerivAt_kronBlock hderiv r s
  have drr := hasDerivAt_kronBlock hderiv r r
  -- The relay determinant stays nonzero on a two-sided neighborhood.
  have hrr : ContinuousAt (fun t => rr (X t)) t₀ := drr.continuousAt
  have hdet : ContinuousAt (fun t => (rr (X t)).det) t₀ :=
    (continuous_id.matrix_det.continuousAt).comp hrr
  have hn := hdet.eventually_ne (isUnit_iff_ne_zero.mp hR)
  obtain ⟨δ, hδ, hδunit⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨δ, hδ, fun t => hh (X t) - hr (X t) * (rr (X t))⁻¹ * rh (X t), ?_, ?_⟩
  · intro t ht
    exact ⟨isUnit_iff_ne_zero.mpr (hδunit (by rwa [Real.dist_eq])), rfl⟩
  have dinv : HasDerivAt (fun t => (rr (X t))⁻¹)
      (-((rr (X t₀))⁻¹ * rr X' * (rr (X t₀))⁻¹)) t₀ := by
    obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (rr (X t₀))).mpr hR
    have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at hinv
    have hcomp := hinv.comp_hasDerivAt t₀ drr
    have huinv : (↑u⁻¹ : Matrix (RelayVertex G A D h) (RelayVertex G A D h) ℝ) =
        (rr (X t₀))⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
    simpa only [← Matrix.nonsing_inv_eq_ringInverse, neg_apply, Function.comp_def,
      ContinuousLinearMap.mulLeftRight_apply, huinv] using! hcomp
  apply (dhh.sub (hasDerivAt_kronMul (hasDerivAt_kronMul dhr dinv) drh)).congr_deriv
  let P := -((rr (X t₀))⁻¹ * rh (X t₀))
  have hXsym := hsym.self_of_nhds
  have hPt : Pᵀ = -(hr (X t₀) * (rr (X t₀))⁻¹) := by
    change (-((rr (X t₀))⁻¹ * rh (X t₀)))ᵀ = _
    rw [transpose_neg, transpose_mul, transpose_nonsing_inv, (hXsym.submatrix r).eq]
    rw [show (rh (X t₀))ᵀ = hr (X t₀) by
      exact (transpose_submatrix (X t₀) r s).trans (congrArg (fun M => M.submatrix s r) hXsym.eq)]
  -- In slow/relay coordinates the extension has rows given by the identity and P.
  let e := (freeSplit G A D h).symm
  have hE : E.submatrix e id = fromRows (1 : Matrix (SlowVertex G A D h) _ ℝ) P := by
    ext (i | i) j
    · change kronExtension G A D h (X t₀) hR (Pi.single j 1) i.val = (1 : Matrix _ _ ℝ) i j
      refine (kronExtension_apply_slow G A D h (X t₀) hR (Pi.single j 1) i).trans ?_
      rw [Matrix.one_apply, Pi.single_apply]
    · change kronExtension G A D h (X t₀) hR (Pi.single j 1) i.val = P i j
      have hi := (mem_relayVertices_iff G A D h i.val).mp i.property
      simp only [kronExtension, dite_eq_right hi, mulVec_single_one]
      rfl
  have hblocks : fromBlocks (hh X') (hr X') (rh X') (rr X') = X'.submatrix e e :=
    fromBlocks_toBlocks (X'.submatrix e e)
  have hpull : Eᵀ * X' * E = hh X' + hr X' * P + Pᵀ * (rh X' + rr X' * P) := by
    calc
      _ = (E.submatrix e id)ᵀ * (X'.submatrix e e) * E.submatrix e id := by
        rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
      _ = _ := by
        rw [hE, ← hblocks, transpose_fromRows, Matrix.mul_assoc,
          fromBlocks_mul_fromRows, fromCols_mul_fromRows]
        simp only [transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hpull, hPt]
  change hh X' - (hr (X t₀) * (rr (X t₀))⁻¹ * rh X' +
    (hr (X t₀) * (-((rr (X t₀))⁻¹ * rr X' * (rr (X t₀))⁻¹)) +
      hr X' * (rr (X t₀))⁻¹) * rh (X t₀)) =
      hh X' + hr X' * P + -(hr (X t₀) * (rr (X t₀))⁻¹) * (rh X' + rr X' * P)
  simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, neg_neg, sub_eq_add_neg, neg_add_rev]
  abel

set_option linter.unusedVariables false in
/-- The first scalar correction and its normalized energy and mass shares. -/
theorem FirstCoefficient.first_coefficient_weights {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
    let I := FreeVertex G D
    let Vh := slowVertices G A D h
    let Vr := relayVertices G A D h
    let g₀ := fun e : ↥G.E => saddleLeading e.val
    let X₀ := groundedLaplacian G D g₀
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    ∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
    let S₀ := kronReduction G A D h X₀ hR
    ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
      (hroots : (pencilPolynomial S₀ (fun v : ↥Vh => m₀ v.val)).roots.card =
        Fintype.card ↥Vh) (k : Fin (Fintype.card ↥Vh)),
    let ν₀ : Fin (Fintype.card ↥Vh) → ℝ :=
      fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
    ∀ (hsimple : ∀ j : Fin (Fintype.card ↥Vh), ν₀ j = ν₀ k → j = k) (φ : ↥Vh → ℝ),
    (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 →
    S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
    let ψ₀ := kronExtension G A D h X₀ hR φ
    ∃ z : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M (ν₀ k) ψ₀ z.1 z.2 ∧
      (∀ z' : (ℕ → ℝ) × (ℕ → I → ℝ),
        EigenvalueRecursion C M (ν₀ k) ψ₀ z'.1 z'.2 → z' = z) ∧
      ∃ hν : 0 < ν₀ k,
      let ω := energyShare G D ⟨ν₀ k, hν⟩ ψ₀
      let π := massShare G A D h φ
      z.1 1 = (∑ v, ψ₀ v * (C 1 *ᵥ ψ₀) v) -
        ν₀ k * ∑ v : ↥Vh, φ v * (M 1 *ᵥ ψ₀) v.val ∧
      z.1 1 = (∑ e, saddleLeading e.val * capCoeff (F e).data (p e) (hp e) 1 *
        (edgeDifference G D e ψ₀ * edgeDifference G D e ψ₀)) -
        ν₀ k * ∑ v : ↥Vh, m₀ v.val *
          clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q *
            (φ v * φ v) ∧
      z.1 1 / ν₀ k = (∑ e, ω e * capCoeff (F e).data (p e) (hp e) 1) -
        ∑ v : ↥Vh, π v *
          clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q ∧
      (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧ (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1 := by
  classical
  intro I Vh Vr g₀ X₀ m₀ C M hR S₀ hsym hM hroots k ν₀ hsimple φ hnorm heig ψ₀
  obtain ⟨hkernel, z, hz, huniq, hrest⟩ :=
    Perturbation.eigenvalue_recursion G A D h hh hD hne hdepth Q F p hp
      hR hsym hM hroots k hsimple φ hnorm heig
  clear hrest
  change EigenvalueRecursion C M (ν₀ k) ψ₀ z.1 z.2 at hz
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  have hslow : Vh.Nonempty := ⟨v.val, v.property⟩
  have hm := (mass_expansion G A D h hh hD hne hdepth hslow Q).1
  have hψ (w : ↥Vh) : ψ₀ w.val = φ w := kronExtension_apply_slow G A D h X₀ hR φ w
  have hmass (n : ℕ) :
      (∑ w, ψ₀ w * (M n *ᵥ ψ₀) w) =
        ∑ w : ↥Vh, φ w * (M n *ᵥ ψ₀) w.val := by
    calc
      _ = ∑ w ∈ Vh, ψ₀ w * (M n *ᵥ ψ₀) w := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro w _ hw
        have hr := (mem_relayVertices_iff G A D h w).mpr hw
        rw [show (M n *ᵥ ψ₀) w = _ from mulVec_diagonal _ _ _, hm.2.1 ⟨w, hr⟩ n,
          zero_mul, mul_zero]
      _ = _ := by
        rw [Finset.sum_subtype Vh (fun _ => Iff.rfl)]
        exact Finset.sum_congr rfl fun w _ => by rw [hψ]
  have hmass0 : (∑ w, ψ₀ w * (M 0 *ᵥ ψ₀) w) = 1 := by
    rw [hmass]
    convert hnorm using 1
    apply Finset.sum_congr rfl
    intro w _
    rw [show (M 0 *ᵥ ψ₀) w.val = _ from mulVec_diagonal _ _ _, hm.1, hψ]
    ring
  have hC : C 0 = X₀ := by
    have hc := coefficient_matrices_eq G A D h Q F p hp
    exact (hc.1 0).symm.trans hc.2.1
  have hlead : X₀ *ᵥ ψ₀ = ν₀ k • (M 0 *ᵥ ψ₀) := by
    have hb := (hkernel.1 ψ₀).mpr ⟨1, (one_smul ℝ ψ₀).symm⟩
    change (C 0 - ν₀ k • M 0) *ᵥ ψ₀ = 0 at hb
    rwa [sub_mulVec, smul_mulVec, sub_eq_zero, hC] at hb
  have henergy : (∑ w, ψ₀ w * (X₀ *ᵥ ψ₀) w) = ν₀ k := by
    rw [hlead]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_left_comm (ν₀ k),
      ← Finset.mul_sum, hmass0, mul_one]
  have hψne : ψ₀ ≠ 0 := by
    intro he
    simp only [he, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hmass0
    norm_num at hmass0
  have hpos : X₀.PosDef :=
    (Network.grounded_laplacian_posDef G D hD hne g₀
      (fun e => Network.saddle_leading_pos G e)).2.1
  have hν : 0 < ν₀ k := by
    rw [← henergy]
    exact hpos.dotProduct_mulVec_pos hψne
  have hone : z.1 1 = (∑ w, ψ₀ w * (C 1 *ᵥ ψ₀) w) -
      ν₀ k * ∑ w : ↥Vh, φ w * (M 1 *ᵥ ψ₀) w.val := by
    have hr := (hz.2.2 1 (by omega)).1
    norm_num [Finset.sum_filter, Finset.sum_range_succ, hz.1, hz.2.1] at hr
    exact hr.trans (by rw [hmass])
  have hedge (g : ↥G.E → ℝ) :
      (∑ w, ψ₀ w * (groundedLaplacian G D g *ᵥ ψ₀) w) =
        ∑ e, g e * (edgeDifference G D e ψ₀ * edgeDifference G D e ψ₀) := by
    simpa only [dotProduct, pow_two] using (Interfaces.groundedLaplacian_quadratic G D g).2 ψ₀
  have hmass1 : (∑ w : ↥Vh, φ w * (M 1 *ᵥ ψ₀) w.val) =
      ∑ w : ↥Vh, m₀ w.val *
        clusterMassFirst A h (G.vertex_cluster w.val.val.val w.val.val.property) Q *
          (φ w * φ w) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [show (M 1 *ᵥ ψ₀) w.val = _ from mulVec_diagonal _ _ _, (hm.2.2.1 w).2, hψ]
    ring
  have hexp := hone
  rw [show C 1 = groundedLaplacian G D
    (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) 1) from rfl, hedge, hmass1] at hexp
  refine ⟨z, hz, huniq, hν, hone, hexp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp, sub_div, mul_div_cancel_left₀ _ hν.ne', Finset.sum_div]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      dsimp only [energyShare]
      rw [pow_two]
      ring
    · apply Finset.sum_congr rfl
      intro w _
      dsimp only [massShare, m₀]
      rw [pow_two]
      ring
  · intro e
    exact div_nonneg (mul_nonneg (Network.saddle_leading_pos G e).le (sq_nonneg _)) hν.le
  · intro w
    exact mul_nonneg (hM w).le (sq_nonneg _)
  · dsimp only [energyShare]
    rw [← Finset.sum_div]
    have he := hedge g₀
    simp only [← pow_two] at he
    rw [← he, henergy, div_self hν.ne']
  · simpa only [massShare, pow_two] using hnorm

set_option linter.unusedVariables false in
/-- The envelope identity and first correction for a normalized simple eigenpair. -/
theorem FirstCoefficient.envelope_identity {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) :
    let I := FreeVertex G D
    let Vh := slowVertices G A D h
    let Vr := relayVertices G A D h
    let g₀ := fun e : ↥G.E => saddleLeading e.val
    let X₀ := groundedLaplacian G D g₀
    let m₀ := fun v : I => clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    (∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
      let E : Matrix I ↥Vh ℝ :=
        fun i j => kronExtension G A D h X₀ hR (Pi.single j 1) i
      ∃ δ : ℝ, 0 < δ ∧ ∃ S : ℝ → Matrix ↥Vh ↥Vh ℝ,
        (∀ t : ℝ, |t| < δ →
          ∃ hRt : IsUnit ((X₀ + t • C 1).submatrix
            (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
            S t = kronReduction G A D h (X₀ + t • C 1) hRt) ∧
        HasDerivAt S (E.transpose * C 1 * E) 0 ∧
        ∀ φ : ↥Vh → ℝ, let ψ₀ := kronExtension G A D h X₀ hR φ
          (∑ v, φ v * ((E.transpose * C 1 * E) *ᵥ φ) v) =
            ∑ v, ψ₀ v * (C 1 *ᵥ ψ₀) v) ∧
    (∀ hR : IsUnit (X₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det,
      let S₀ := kronReduction G A D h X₀ hR
      ∀ (hsym : S₀.IsSymm) (hM : ∀ v : ↥Vh, 0 < m₀ v.val)
        (hroots : (pencilPolynomial S₀ (fun v : ↥Vh => m₀ v.val)).roots.card =
          Fintype.card ↥Vh) (k : Fin (Fintype.card ↥Vh)),
      let ν₀ : Fin (Fintype.card ↥Vh) → ℝ :=
        fun j => pencilEigenvalue S₀ (fun v : ↥Vh => m₀ v.val) hsym hM hroots j
      ∀ (hsimple : ∀ j : Fin (Fintype.card ↥Vh), ν₀ j = ν₀ k → j = k) (φ : ↥Vh → ℝ),
      (∑ v : ↥Vh, m₀ v.val * (φ v * φ v)) = 1 →
      S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => m₀ v.val * φ v) →
      let ψ₀ := kronExtension G A D h X₀ hR φ
      ∃ z : (ℕ → ℝ) × (ℕ → I → ℝ), EigenvalueRecursion C M (ν₀ k) ψ₀ z.1 z.2 ∧
        (∀ z' : (ℕ → ℝ) × (ℕ → I → ℝ),
          EigenvalueRecursion C M (ν₀ k) ψ₀ z'.1 z'.2 → z' = z) ∧
        ∃ hν : 0 < ν₀ k,
        let ω := energyShare G D ⟨ν₀ k, hν⟩ ψ₀
        let π := massShare G A D h φ
        z.1 1 = (∑ v, ψ₀ v * (C 1 *ᵥ ψ₀) v) -
          ν₀ k * ∑ v : ↥Vh, φ v * (M 1 *ᵥ ψ₀) v.val ∧
        z.1 1 = (∑ e, saddleLeading e.val * capCoeff (F e).data (p e) (hp e) 1 *
          (edgeDifference G D e ψ₀ * edgeDifference G D e ψ₀)) -
          ν₀ k * ∑ v : ↥Vh, m₀ v.val *
            clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q *
              (φ v * φ v) ∧
        z.1 1 / ν₀ k = (∑ e, ω e * capCoeff (F e).data (p e) (hp e) 1) -
          ∑ v : ↥Vh, π v *
            clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q ∧
        (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧ (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1) := by
  classical
  intro I Vh Vr g₀ X₀ m₀ C M
  constructor
  · intro hR E
    have hderiv : HasDerivAt (fun t : ℝ => X₀ + t • C 1) (C 1) 0 := by
      simpa only [one_smul] using!
        ((hasDerivAt_id (0 : ℝ)).smul_const (C 1)).const_add X₀
    have hsym : ∀ t : ℝ, (X₀ + t • C 1).IsSymm := fun t =>
      (Interfaces.groundedLaplacian_quadratic G D g₀).1.add
        ((Interfaces.groundedLaplacian_quadratic G D
          (fun e => g₀ e * capCoeff (F e).data (p e) (hp e) 1)).1.smul t)
    have hR0 : IsUnit ((X₀ + (0 : ℝ) • C 1).submatrix
        (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det := by
      simpa only [zero_smul, add_zero] using hR
    obtain ⟨δ, hδ, S, hS, hdS⟩ :=
      FirstCoefficient.kron_derivative G A D h (fun t => X₀ + t • C 1) (C 1) 0
        hderiv (Filter.Eventually.of_forall hsym) hR0
    refine ⟨δ, hδ, S, ?_, ?_, ?_⟩
    · simpa only [sub_zero] using hS
    · simpa only [zero_smul, add_zero] using hdS
    · intro φ ψ₀
      have hE : E *ᵥ φ = ψ₀ := by
        ext i
        change (∑ j, kronExtension G A D h X₀ hR (Pi.single j 1) i * φ j) =
          kronExtension G A D h X₀ hR φ i
        by_cases hi : i ∈ slowVertices G A D h
        · simp only [kronExtension, dite_eq_left hi, Pi.single_apply]
          simp
        · simp only [kronExtension, dite_eq_right hi, mulVec_single_one]
          simp only [mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib,
            Finset.sum_mul, Finset.mul_sum, mul_assoc]
          congr 1
          exact Finset.sum_comm
      change dotProduct φ ((E.transpose * C 1 * E) *ᵥ φ) =
        dotProduct ψ₀ (C 1 *ᵥ ψ₀)
      rw [← mulVec_mulVec, ← mulVec_mulVec, hE, dotProduct_mulVec,
        vecMul_transpose, hE, dotProduct_comm]
  · exact FirstCoefficient.first_coefficient_weights G A D h hh hD hne hdepth Q F p hp

end EyringKramer.Multiwell.Spectral
