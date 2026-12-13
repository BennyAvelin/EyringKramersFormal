/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Multiwell.Spectral.Network.Blocks
public import EyringKramer.Multiwell.Spectral.Network.DataObjects
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition

import EyringKramer.Frozen.Thm.Multiwell.FirstLocalCoefficients
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.Mass.MinimumExpansion
import EyringKramer.Multiwell.Mass.ClusterExpansion
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Spectral.Coefficients.Identifications
import EyringKramer.Multiwell.Spectral.Coefficients.Objects
import EyringKramer.Multiwell.Spectral.Coefficients.ClusterStart
import EyringKramer.Multiwell.Spectral.Coefficients.Witnesses
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Local.ConductanceBounds
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Network.FirstCoefficient
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Network.LeadingWeights
import EyringKramer.Multiwell.Spectral.Network.MatrixBoundsCompact

/-! # Exact normalization of network conductances and masses -/

public noncomputable section

namespace EyringKramer.Multiwell.Spectral

open Classical in
/-- The network data use positive energy scales and their ratios are invariant under a shift
of the energy levels. -/
theorem normalized_data_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (κ : ↥G.E → ℝ) (ε : Noise) :
    (∀ e, Network.normalizedConductance L ε (κ e) = κ e / LocalSaddle.energyScale d L.H ε) ∧
    (∀ v : FreeVertex G D,
      Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε =
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε /
          LocalSaddle.energyScale d h ε) ∧
    normalizedMassMatrix G A D h ε = Matrix.diagonal (fun v : FreeVertex G D =>
      Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) ∧
    0 < LocalSaddle.energyScale d L.H ε ∧ 0 < LocalSaddle.energyScale d h ε ∧
    (∀ a : ℝ, (∀ e, κ e * Real.exp (a / ε) /
      ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(L.H - a) / ε)) =
        Network.normalizedConductance L ε (κ e)) ∧
      ∀ v : FreeVertex G D,
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * Real.exp (a / ε) /
          ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(h - a) / ε)) =
            Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) := by
  refine ⟨fun _ => rfl, fun _ => rfl, rfl, energy_scale_pos d L.H ε,
    energy_scale_pos d h ε, ?_⟩
  intro a
  have shifted_quotient (b x : ℝ) :
      x * Real.exp (a / ε) / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(b - a) / ε)) =
        x / LocalSaddle.energyScale d b ε := by
    rw [LocalSaddle.energyScale, neg_sub, sub_eq_add_neg, add_comm a (-b), add_div,
      Real.exp_add, ← mul_assoc, mul_div_mul_right _ _ (Real.exp_ne_zero _)]
  exact ⟨fun e => shifted_quotient L.H (κ e), fun v =>
    shifted_quotient h (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)⟩

/-- The normalized conductance expansion has a common remainder bound over all edges. -/
theorem conductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) :
    (∀ e, capCoeff (F e).data (p e) (hp e) 0 = 1) ∧
    ∀ K : ℕ, ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ e,
      |Network.normalizedConductance L ε (κ ε e) - saddleLeading e.val *
        ∑ n ∈ Finset.range (K + 1), capCoeff (F e).data (p e) (hp e) n * (ε : ℝ) ^ n| ≤
          B * (ε : ℝ) ^ (K + 1) := by
  exact conductance_expansion_uniform G A D h N κ hκ F p hp

open Classical in
/-- The cluster masses have uniform expansions with the supplied Hessian certificates.
Their coefficients are the height-filtered Gaussian weights, and vanish on relay vertices. -/
theorem mass_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hslow : (slowVertices G A D h).Nonempty)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) :
    ((∀ v : FreeVertex G D,
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q 0 =
        clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)) ∧
    (∀ v : RelayVertex G A D h, ∀ n,
      clusterMassCoeff A h (G.vertex_cluster v.val.val.val v.val.val.property) Q n = 0) ∧
    (∀ v : SlowVertex G A D h,
      0 < clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) ∧
      clusterMassCoeff A h (G.vertex_cluster v.val.val.val v.val.val.property) Q 1 =
        clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) *
          clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q) ∧
    ∀ K : ℕ, ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ v : FreeVertex G D,
      |Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε -
        ∑ n ∈ Finset.range (K + 1),
          clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n * (ε : ℝ) ^ n| ≤
            B * (ε : ℝ) ^ (K + 1)) ∧
    (∀ (v : FreeVertex G D) (n : ℕ),
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n =
        (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = h),
          minimumMassLeading A m * gaussMean (hessianMatrix U.U U.smooth m.val) (Q m)
            (weightPoly (jet U.U U.smooth m.val) (2 * n)))) := by
  obtain ⟨ref, hlowest⟩ := Interfaces.exists_lowest_references G A
  obtain ⟨P, _, rfl, rfl, _, _⟩ :=
    exists_clusterStart_of_slowVertices_nonempty G A D h hh hD hne hdepth hslow ref hlowest
  obtain ⟨hcoeff, hrelay⟩ :=
    mass_coefficient_identification G A P.D P.h hh hD hne hdepth hslow Q
  refine ⟨⟨Mass.clusterMassCoeff_zero P Q, hrelay, ?_, ?_⟩, hcoeff⟩
  · intro v
    exact ⟨(leading_factors_eq G A P.D P.h Q).2.2.2.1 v,
      Network.cluster_mass_coeff_one_eq_mul P Q v.val⟩
  · intro K
    choose B η hη hrem using fun v : FreeVertex G P.D =>
      (Mass.cluster_mass_series P Q v K).1
    obtain ⟨C, hC⟩ := Finite.exists_le B
    obtain ⟨ε₀, hε₀⟩ := Finite.exists_ge fun v => (⟨η v, hη v⟩ : Set.Ioi (0 : ℝ))
    refine ⟨C, ε₀, ε₀.property, fun ε hε v => ?_⟩
    exact (hrem v ε (hε.trans (hε₀ v))).trans
      (mul_le_mul_of_nonneg_right (hC v) (pow_nonneg ε.property.1.le _))

open Classical in
/-- The network coefficients are grounded Laplacians and the diagonal mass coefficients
are supported on the slow vertices. -/
theorem coefficient_matrices_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) :
    (∀ n, Network.networkMatrixCoeff G D (fun e : ↥G.E => saddleLeading e.val)
      (fun e n => capCoeff (F e).data (p e) (hp e) n) n =
        groundedLaplacian G D (fun e => saddleLeading e.val * capCoeff (F e).data (p e) (hp e) n)) ∧
    Network.networkMatrixCoeff G D (fun e : ↥G.E => saddleLeading e.val)
      (fun e n => capCoeff (F e).data (p e) (hp e) n) 0 =
        groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val) ∧
    (∀ n, massCoefficientMatrix G A D h Q n = Matrix.diagonal (fun v : FreeVertex G D =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n)) ∧
    (∀ n, slowBlock G A D h (massCoefficientMatrix G A D h Q n) =
      Matrix.diagonal (fun v : SlowVertex G A D h =>
        clusterMassCoeff A h (G.vertex_cluster v.val.val.val v.val.val.property) Q n)) ∧
    ∀ n (v : RelayVertex G A D h) (w : FreeVertex G D),
      massCoefficientMatrix G A D h Q n v.val w = 0 ∧
        massCoefficientMatrix G A D h Q n w v.val = 0 := by
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩
  · unfold Network.networkMatrixCoeff
    apply congrArg (groundedLaplacian G D)
    funext e
    dsimp only
    rw [(LocalSaddle.saddle_series_coefficient_formula (F e) (p e) (hp e)).1, mul_one]
  · intro n
    rw [slowBlock, massCoefficientMatrix]
    exact Matrix.submatrix_diagonal _ _ Subtype.val_injective
  · intro n v w
    rw [massCoefficientMatrix]
    by_cases hw : v.val = w
    · subst w
      rw [Matrix.diagonal_apply_eq]
      have hnotSlow := (mem_relayVertices_iff G A D h v.val).mp v.property
      have hzero : clusterMassCoeff A h (G.vertex_cluster v.val.val.val v.val.val.property) Q n =
          0 := by
        unfold clusterMassCoeff
        apply Finset.sum_eq_zero
        intro m hm
        exact (hnotSlow (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, m, (Finset.mem_filter.mp hm).2⟩)).elim
      exact ⟨hzero, hzero⟩
    · exact ⟨Matrix.diagonal_apply_ne _ hw, Matrix.diagonal_apply_ne' _ hw⟩

open Classical in
/-- The network and mass truncations are entrywise polynomials. The network truncation is
the grounded Laplacian of the truncated weights, and the mass truncation vanishes on relays. -/
theorem truncations_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) (K : ℕ) (t : ℝ) :
    matrixTruncation (Network.networkMatrixCoeff G D (fun e : ↥G.E => saddleLeading e.val)
      (fun e n => capCoeff (F e).data (p e) (hp e) n)) K t =
      groundedLaplacian G D (fun e => saddleLeading e.val * ∑ n ∈ Finset.range (K + 1),
        capCoeff (F e).data (p e) (hp e) n * t ^ n) ∧
    matrixTruncation (massCoefficientMatrix G A D h Q) K t =
      Matrix.diagonal (fun v : FreeVertex G D => ∑ n ∈ Finset.range (K + 1),
        clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n * t ^ n) ∧
    slowBlock G A D h (matrixTruncation (massCoefficientMatrix G A D h Q) K t) =
      matrixTruncation (fun n => slowBlock G A D h (massCoefficientMatrix G A D h Q n)) K t ∧
    (∀ v : RelayVertex G A D h, ∀ w : FreeVertex G D,
      matrixTruncation (massCoefficientMatrix G A D h Q) K t v.val w = 0 ∧
      matrixTruncation (massCoefficientMatrix G A D h Q) K t w v.val = 0) ∧
    (∀ i j, ∃ q : Polynomial ℝ, ∀ t : ℝ,
      matrixTruncation (Network.networkMatrixCoeff G D (fun e : ↥G.E => saddleLeading e.val)
        (fun e n => capCoeff (F e).data (p e) (hp e) n)) K t i j = q.eval t) ∧
    (∀ i j, ∃ q : Polynomial ℝ, ∀ t : ℝ,
      matrixTruncation (massCoefficientMatrix G A D h Q) K t i j = q.eval t) := by
  obtain ⟨hNetwork, _, hMass, _, hRelay⟩ := coefficient_matrices_eq G A D h Q F p hp
  have entryPolynomial (B : ℕ → FreeMatrix G D) (i j : FreeVertex G D) :
      ∃ q : Polynomial ℝ, ∀ x : ℝ, matrixTruncation B K x i j = q.eval x := by
    refine ⟨∑ n ∈ Finset.range (K + 1), Polynomial.monomial n (B n i j), fun x => ?_⟩
    simp only [matrixTruncation, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, entryPolynomial _, entryPolynomial _⟩
  · ext i j
    simp only [matrixTruncation, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hNetwork, groundedLaplacian, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun n _ => by ring
  · ext i j
    simp only [matrixTruncation, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hMass]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, mul_comm]
    · simp only [Matrix.diagonal_apply_ne _ hij, mul_zero, Finset.sum_const_zero]
  · ext i j
    simp only [slowBlock, Matrix.submatrix_apply, matrixTruncation, Matrix.sum_apply,
      Matrix.smul_apply]
  · intro v w
    have hRow (n : ℕ) := (hRelay n v w).1
    have hCol (n : ℕ) := (hRelay n v w).2
    simp only [matrixTruncation, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hRow, hCol, mul_zero, Finset.sum_const_zero, and_self]

open Set in
private theorem normalized_conductance_bound {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    1 ≤ conductanceBound G κ ∧ ∀ ε e,
      (conductanceBound G κ)⁻¹ ≤ Network.normalizedConductance L ε (κ ε e) ∧
        Network.normalizedConductance L ε (κ ε e) ≤ conductanceBound G κ := by
  let g (ε : Noise) (e : ↥G.E) := Network.normalizedConductance L ε (κ ε e)
  obtain ⟨F, _, _⟩ := frame_witnesses A h N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  obtain ⟨hcoeff, hseries⟩ :=
    conductance_expansion G A D h N κ hκ (fun e => F e.val) (fun e => p e.val)
      (fun e => hp e.val)
  obtain ⟨B, η, hη, hrem⟩ := hseries 0
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hedge (e : ↥G.E) : ∃ a b : ℝ, 0 < a ∧ ∀ ε, a ≤ g ε e ∧ g ε e ≤ b := by
    let l := saddleLeading e.val
    have hl : 0 < l := Network.saddle_leading_pos G e
    let τ : Noise := ⟨min 1 (min η ((l / 2) / M)),
      lt_min zero_lt_one (lt_min hη (div_pos (half_pos hl) hM)), min_le_left _ _⟩
    obtain ⟨a, b, ha, _, hlarge⟩ := conductance_compact_noise (N.box e.val) τ
    refine ⟨min (l / 2) a, max (2 * l) b, lt_min (half_pos hl) ha, fun ε => ?_⟩
    by_cases hε : (ε : ℝ) ≤ τ
    · have hsmall : (ε : ℝ) ≤ min η ((l / 2) / M) := hε.trans (min_le_right _ _)
      have herr : |g ε e - l| ≤ B * (ε : ℝ) := by
        simpa only [g, l, Nat.zero_add, Finset.sum_range_one, hcoeff e, pow_zero, pow_one,
          mul_one] using hrem ε (hsmall.trans (min_le_left _ _)) e
      have ⟨hlo, hhi⟩ := abs_le.mp (herr.trans
        ((mul_le_mul_of_nonneg_right (le_max_left B 1) ε.property.1.le).trans
          ((le_div_iff₀' hM).mp (hsmall.trans (min_le_right _ _)))))
      exact ⟨(min_le_left _ _).trans (by linarith only [hlo]),
        (show g ε e ≤ 2 * l by linarith only [hhi, hl]).trans (le_max_left _ _)⟩
    · have hs := normalized_data_eq G A D h (κ ε) ε
      have hscale := hs.2.2.2.1
      have ⟨hlo, hhi⟩ := hlarge ε (κ ε e) (le_of_not_ge hε) (hκ ε e)
      rw [show g ε e = _ from hs.1 e]
      exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hscale).mpr hlo),
        ((div_le_iff₀ hscale).mpr hhi).trans (le_max_right _ _)⟩
  choose a b ha hw using hedge
  obtain ⟨K, hK⟩ := Finite.exists_le fun e => max (a e)⁻¹ (b e)
  let S : Set ℝ := {r | ∃ ε e, r = g ε e}
  let T : Set ℝ := {r | ∃ ε e, r = (g ε e)⁻¹}
  have hg (ε : Noise) (e : ↥G.E) : 0 < g ε e := (ha e).trans_le (hw e ε).1
  have hS : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro r ⟨ε, e, he⟩
    rw [he]
    exact (hw e ε).2.trans ((le_max_right _ _).trans (hK e))
  have hT : BddAbove T := by
    refine ⟨K, ?_⟩
    rintro r ⟨ε, e, he⟩
    rw [he]
    exact ((inv_le_inv₀ (hg ε e) (ha e)).mpr (hw e ε).1).trans
      ((le_max_left _ _).trans (hK e))
  let C := conductanceBound G κ
  change 1 ≤ C ∧ _
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨hC, fun ε e => ⟨?_, ?_⟩⟩
  · have hi : (g ε e)⁻¹ ≤ C := (le_csSup hT ⟨ε, e, rfl⟩).trans
      ((le_max_right (sSup S) (sSup T)).trans (le_max_right 1 _))
    exact (inv_le_comm₀ (zero_lt_one.trans_le hC) (hg ε e)).mpr hi
  · exact (le_csSup hS ⟨ε, e, rfl⟩).trans
      ((le_max_left (sSup S) (sSup T)).trans (le_max_right 1 _))

open Set Matrix in
private theorem unit_mass_matrix_bounds {I : Type*} [Fintype I] [Nonempty I]
    {C : Matrix I I ℝ} (hC : C.PosDef) :
    0 < pencilInf C (fun _ => 1) ⊤ ∧ 0 < pencilSup C (fun _ => 1) ⊤ ∧
      C ∈ matrixBox (pencilInf C (fun _ => 1) ⊤) (pencilSup C (fun _ => 1) ⊤) := by
  classical
  have hs := isHermitian_iff_isSymm.mp hC.isHermitian
  obtain ⟨ν, x, hν, heig, horth, hdiag⟩ :=
    generalized_spectral_basis C (fun _ => 1) hs (fun _ => zero_lt_one)
  let j₀ : Fin (Fintype.card I) := ⟨0, Fintype.card_pos⟩
  have hpos : 0 < ν j₀ := by
    have h := hC.dotProduct_mulVec_pos (x.ne_zero j₀)
    rw [star_trivial, heig] at h
    simp only [one_mul, dotProduct_smul, smul_eq_mul] at h
    have hnorm : x j₀ ⬝ᵥ x j₀ = 1 := by
      simpa only [one_mul, ite_true, dotProduct] using horth j₀ j₀
    rwa [hnorm, mul_one] at h
  obtain ⟨M, hM⟩ := Finite.exists_le ν
  let R := pencilRayleigh C (fun _ => 1) '' {c | c ∈ (⊤ : Submodule ℝ (I → ℝ)) ∧ c ≠ 0}
  have hsum (c : I → ℝ) (hc : c ≠ 0) : 0 < ∑ i, c i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hbounded : R ⊆ Icc (ν j₀) M := by
    rintro _ ⟨c, hc, rfl⟩
    let a := x.equivFun c
    have ha : x.equivFun.symm a = c := x.equivFun.symm_apply_apply c
    obtain ⟨hm, hq⟩ := hdiag a
    rw [ha] at hm hq
    simp only [one_mul] at hm
    change ν j₀ ≤ _ ∧ _ ≤ M
    rw [pencilRayleigh]
    simp only [one_mul]
    refine ⟨(le_div_iff₀ (hsum c hc.2)).mpr ?_, (div_le_iff₀ (hsum c hc.2)).mpr ?_⟩
    · rw [hm, hq, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hν (Nat.zero_le j.val)) (sq_nonneg _)
    · rw [hm, hq, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hM j) (sq_nonneg _)
  have hR : R.Nonempty := ⟨_, x j₀, ⟨Submodule.mem_top, x.ne_zero j₀⟩, rfl⟩
  have hbelow : BddBelow R := ⟨_, fun _ hr => (hbounded hr).1⟩
  have habove : BddAbove R := ⟨_, fun _ hr => (hbounded hr).2⟩
  have hlo : 0 < sInf R := hpos.trans_le (le_csInf hR fun _ hr => (hbounded hr).1)
  have hhi : 0 < sSup R := hlo.trans_le (csInf_le_csSup hR hbelow habove)
  refine ⟨hlo, hhi, hs, fun c => ?_⟩
  by_cases hc : c = 0
  · subst c
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero,
      mulVec_zero, dotProduct_zero, le_refl, and_self]
  · have hcR : pencilRayleigh C (fun _ => 1) c ∈ R := ⟨c, ⟨Submodule.mem_top, hc⟩, rfl⟩
    have hlow := csInf_le hbelow hcR
    have hupp := le_csSup habove hcR
    simp only [pencilRayleigh, one_mul] at hlow hupp
    exact ⟨(le_div_iff₀ (hsum c hc)).mp hlow, (div_le_iff₀ (hsum c hc)).mp hupp⟩

open Set Matrix in
open scoped MatrixOrder in
private theorem matrix_box_eq_Icc {I : Type*} [Fintype I] [DecidableEq I] (γ Γ : ℝ) :
    matrixBox (I := I) γ Γ = Icc (γ • (1 : Matrix I I ℝ)) (Γ • 1) := by
  classical
  have herm (r : ℝ) : (r • (1 : Matrix I I ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_one.smul r)
  have q (r : ℝ) (c : I → ℝ) : c ⬝ᵥ ((r • (1 : Matrix I I ℝ)) *ᵥ c) =
      r * ∑ i, c i ^ 2 := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, pow_two]
  ext X
  change (X.IsSymm ∧ ∀ c : I → ℝ, _ ∧ _) ↔ _ ∧ _
  simp only [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hs, hb⟩
    have hx := isHermitian_iff_isSymm.mpr hs
    constructor
    · refine ⟨hx.sub (herm γ), fun c => ?_⟩
      rw [star_trivial, sub_mulVec, dotProduct_sub, q]
      exact sub_nonneg.mpr (hb c).1
    · refine ⟨(herm Γ).sub hx, fun c => ?_⟩
      rw [star_trivial, sub_mulVec, dotProduct_sub, q]
      exact sub_nonneg.mpr (hb c).2
  · rintro ⟨⟨hs, hl⟩, ⟨_, hu⟩⟩
    have hx : X.IsHermitian := by
      simpa only [sub_add_cancel] using hs.add (herm γ)
    refine ⟨isHermitian_iff_isSymm.mp hx, fun c => ?_⟩
    have hlc := hl c
    have huc := hu c
    rw [star_trivial, sub_mulVec, dotProduct_sub, q] at hlc huc
    exact ⟨sub_nonneg.mp hlc, sub_nonneg.mp huc⟩

open Set Matrix in
private theorem matrix_box_compact_convex {I : Type*} [Fintype I] (γ Γ : ℝ) :
    IsCompact (matrixBox (I := I) γ Γ) ∧ Convex ℝ (matrixBox (I := I) γ Γ) := by
  classical
  constructor
  · open scoped MatrixOrder in
    rw [matrix_box_eq_Icc]
    exact matrix_bounds_isCompact_Icc _ _
  · intro X hX Y hY a b ha hb hab
    refine ⟨(hX.1.smul a).add (hY.1.smul b), fun c => ?_⟩
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have hl := add_le_add (mul_le_mul_of_nonneg_left (hX.2 c).1 ha)
      (mul_le_mul_of_nonneg_left (hY.2 c).1 hb)
    have hu := add_le_add (mul_le_mul_of_nonneg_left (hX.2 c).2 ha)
      (mul_le_mul_of_nonneg_left (hY.2 c).2 hb)
    rw [← add_mul, hab, one_mul] at hl hu
    exact ⟨hl, hu⟩

set_option linter.unusedVariables false in
open Set Matrix in
/-- The normalized conductances lie in `[Cκ⁻¹, Cκ]` for all allowed noise and all edges,
with `Cκ ≥ 1`. The normalized grounded Laplacians lie in the compact convex set
`matrixBox γ Γ` for all allowed noise, and the leading grounded Laplacian lies in
`matrixBox (2 * γ) (Γ / 2)`, where `γ, Γ > 0`. -/
theorem matrix_bounds {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hfree : Nonempty (FreeVertex G D)) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    1 ≤ Cκ ∧ 0 < γ ∧ 0 < Γ ∧
      (∀ ε e, Cκ⁻¹ ≤ Network.normalizedConductance L ε (κ ε e) ∧
        Network.normalizedConductance L ε (κ ε e) ≤ Cκ) ∧
      IsCompact (matrixBox (I := FreeVertex G D) γ Γ) ∧
      Convex ℝ (matrixBox (I := FreeVertex G D) γ Γ) ∧
      (∀ ε : Noise, (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e))) ∈ matrixBox γ Γ) ∧
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) ∈
        matrixBox (2 * γ) (Γ / 2) := by
  classical
  dsimp only
  let C := conductanceBound G κ
  let lower := min C⁻¹ (leadingEdgeMin G)
  let upper := max C (leadingEdgeMax G)
  obtain ⟨hC, hw⟩ := normalized_conductance_bound G A D h N κ hκ
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hupper : 0 < upper := hCpos.trans_le (le_max_left _ _)
  let w₀ (e : ↥G.E) := saddleLeading e.val
  have hleading : 0 < leadingEdgeMin G ∧ ∀ e, leadingEdgeMin G ≤ w₀ e ∧
      w₀ e ≤ leadingEdgeMax G := by
    by_cases he : G.E.Nonempty
    · let : Nonempty (↥G.E) := he.coe_sort
      have hfinite := finite_range w₀
      obtain ⟨r, hr, hmin⟩ := exists_min_image (range w₀) id hfinite (range_nonempty w₀)
      have hleast : IsLeast (range w₀) r := ⟨hr, hmin⟩
      obtain ⟨e, heq⟩ := hr
      rw [leadingEdgeMin, ite_eq_left he, hleast.csInf_eq]
      exact ⟨heq ▸ Network.saddle_leading_pos G e, fun e =>
        ⟨hleast.2 (mem_range_self e), le_csSup hfinite.bddAbove (mem_range_self e)⟩⟩
    · refine ⟨?_, fun e => (he ⟨e.val, e.property⟩).elim⟩
      rw [leadingEdgeMin, ite_eq_right he]
      exact one_pos
  have hlower : 0 < lower := lt_min (inv_pos.mpr hCpos) hleading.1
  let X := groundedLaplacian G D (fun _ => 1)
  let l := pencilInf X (fun _ => 1) ⊤
  let u := pencilSup X (fun _ => 1) ⊤
  have hX : X.PosDef :=
    (Network.grounded_laplacian_posDef G D hD hne _ (fun _ => zero_lt_one)).2.1
  obtain ⟨hl, hu, hunit⟩ := unit_mass_matrix_bounds hX
  have hl' : 0 < lower * l := mul_pos hlower hl
  have hu' : 0 < upper * u := mul_pos hupper hu
  have hγ : 0 < pencilGamma G D C := by
    change 0 < (1 / 2 : ℝ) * lower * l
    rw [mul_assoc]
    exact mul_pos (by norm_num) hl'
  have hΓ : 0 < pencilBigGamma G D C := by
    change 0 < 2 * upper * u
    rw [mul_assoc]
    exact mul_pos two_pos hu'
  have hcompare (w : ↥G.E → ℝ) (hlo : ∀ e, lower ≤ w e) (hhi : ∀ e, w e ≤ upper) :
      groundedLaplacian G D w ∈ matrixBox (lower * l) (upper * u) := by
    obtain ⟨hs, hq⟩ := Interfaces.groundedLaplacian_quadratic G D w
    have hsum := (Interfaces.groundedLaplacian_quadratic G D (fun _ => 1)).2
    refine ⟨hs, fun c => ?_⟩
    have hunitc := hunit.2 c
    rw [hsum] at hunitc
    rw [hq]
    simp only [one_mul] at hunitc
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hunitc.1 hlower.le).trans (by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hlo e) (sq_nonneg _))
    · rw [mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hunitc.2 hupper.le)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hhi e) (sq_nonneg _)
  obtain ⟨hcompact, hconvex⟩ := matrix_box_compact_convex (I := FreeVertex G D) _ _
  refine ⟨hC, hγ, hΓ, hw, hcompact, hconvex, fun ε => ?_, ?_⟩
  · obtain ⟨hs, hq⟩ := hcompare (fun e => Network.normalizedConductance L ε (κ ε e))
      (fun e => (min_le_left _ _).trans (hw ε e).1)
      (fun e => (hw ε e).2.trans (le_max_left _ _))
    refine ⟨hs, fun c => ?_⟩
    have hn : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlow : pencilGamma G D C ≤ lower * l := by
      change (1 / 2 : ℝ) * lower * l ≤ _
      linarith only [hl']
    have hhigh : upper * u ≤ pencilBigGamma G D C := by
      change _ ≤ 2 * upper * u
      linarith only [hu']
    exact ⟨(mul_le_mul_of_nonneg_right hlow hn).trans (hq c).1,
      (hq c).2.trans (mul_le_mul_of_nonneg_right hhigh hn)⟩
  · have hlow : 2 * pencilGamma G D C = lower * l := by
      change 2 * ((1 / 2 : ℝ) * lower * l) = _
      ring
    have hhigh : pencilBigGamma G D C / 2 = upper * u := by
      change (2 * upper * u) / 2 = _
      ring
    rw [hlow, hhigh]
    exact hcompare w₀ (fun e => (min_le_right _ _).trans (hleading.2 e).1)
      (fun e => (hleading.2 e).2.trans (le_max_right _ _))

open Set in
/-- The slow leading masses determine positive mass bounds and the uniform spectral ceiling. -/
theorem pencil_constants {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let Γ := (pencilBigGamma G D Cκ)
    let Λ := (pencilLambda G A D h Cκ hslow)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    0 < ml ∧ ml ≤ mu ∧ (∀ v : SlowVertex G A D h,
      2 * ml ≤ clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) ∧
      clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) ≤ mu / 2) ∧
      Λ = Γ / ml ∧ 0 < Λ := by
  classical
  dsimp only
  obtain ⟨slow₀⟩ := hslow.coe_sort
  have hfree : Nonempty (FreeVertex G D) := ⟨slow₀.val⟩
  have hΓ := (matrix_bounds G A D h hh hD hne N κ hκ hfree).2.2.1
  obtain ⟨Q, _⟩ := hessian_witnesses A
  let mass (v : SlowVertex G A D h) :=
    clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property)
  have hmass (v : SlowVertex G A D h) : 0 < mass v :=
    (leading_factors_eq G A D h Q).2.2.2.1 v
  have hfinite := finite_range mass
  obtain ⟨r, hr, hmin⟩ :=
    exists_min_image (range mass) id hfinite ⟨mass slow₀, mem_range_self slow₀⟩
  have hleast : IsLeast (range mass) r := ⟨hr, hmin⟩
  obtain ⟨v, rfl⟩ := hr
  have hml : 0 < pencilMassLower G A D h hslow := by
    change 0 < (1 / 2 : ℝ) * sInf (range mass)
    rw [hleast.csInf_eq]
    exact mul_pos (by norm_num) (hmass v)
  have hbounds (v : SlowVertex G A D h) :
      2 * pencilMassLower G A D h hslow ≤ mass v ∧
        mass v ≤ pencilMassUpper G A D h hslow / 2 := by
    change 2 * ((1 / 2 : ℝ) * sInf (range mass)) ≤ mass v ∧
      mass v ≤ 2 * sSup (range mass) / 2
    constructor
    · rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, hleast.csInf_eq]
      exact hleast.2 (mem_range_self v)
    · rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact le_csSup hfinite.bddAbove (mem_range_self v)
  have horder := hbounds slow₀
  exact ⟨hml, by linarith only [hml, horder.1, horder.2], hbounds, rfl, div_pos hΓ hml⟩

open Matrix in
/-- The cluster mass quadratic form is the normalized mass form times its exact scale. -/
theorem mass_norm_eq_normalized {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (ε : Noise) (c : FreeVertex G D → ℝ) :
    (∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v ^ 2) =
      LocalSaddle.energyScale d h ε *
        dotProduct c (normalizedMassMatrix G A D h ε *ᵥ c) := by
  classical
  have hdata := normalized_data_eq G A D h (fun _ => 0) ε
  rw [hdata.2.2.1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp_rw [hdata.2.1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc
    _ = (LocalSaddle.energyScale d h ε *
        (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε /
          LocalSaddle.energyScale d h ε)) * c v ^ 2 := by
      rw [mul_div_cancel₀ _ hdata.2.2.2.2.1.ne']
    _ = _ := by ring

set_option linter.unusedVariables false in
open MeasureTheory Set in
/-- The normalized mass of every relay is positive and bounded by the common exponential
envelope at sufficiently small noise. -/
theorem relay_mass_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) :
    ((relayVertices G A D h).Nonempty →
      h < sInf (relayHeights G A D h) ∧ sInf (relayHeights G A D h) < L.H ∧
      0 < relayMassConstant G A D h ∧ sInf (relayHeights G A D h) ∈ relayHeights G A D h) ∧
    (¬ (relayVertices G A D h).Nonempty →
      relayMassConstant G A D h = 0 ∧ ∀ ε, relayMassEnvelope G A D h ε = 0) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      ∀ v : RelayVertex G A D h,
      0 < Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val.val v.val.val.property) ε ∧
      Network.normalizedClusterMass A h (G.vertex_cluster v.val.val.val v.val.val.property) ε ≤
        relayMassEnvelope G A D h ε := by
  classical
  by_cases hr : (relayVertices G A D h).Nonempty
  case neg =>
    have : IsEmpty (RelayVertex G A D h) := ⟨fun v => hr ⟨v.val, v.property⟩⟩
    refine ⟨fun hnonempty => (hr hnonempty).elim, fun _ => ⟨?_, fun ε => ?_⟩,
      1, one_pos, fun _ _ v => isEmptyElim v⟩
    · rw [relayMassConstant, range_eq_empty, Real.sSup_empty, mul_zero]
    · rw [relayMassEnvelope, ite_eq_right hr]
  let R := RelayVertex G A D h
  let S (v : R) := Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val.val)
  have hcluster (v : R) := G.vertex_cluster v.val.val.val v.val.val.property
  have hS (v : R) : (S v).Nonempty := by
    obtain ⟨x, hx, hv⟩ := hcluster v
    obtain ⟨m, hm, hlocal, _⟩ :=
      (Geometry.sublevel_component_geometry U.U U.smooth
        (Geometry.isCompact_sublevel U) L.H x hx).2.2.1
    exact ⟨⟨m, (A.mem_minima m).mpr hlocal⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hv.symm ▸ hm⟩⟩
  let r₀ : R := Classical.choice hr.coe_sort
  obtain ⟨m₀, hm₀⟩ := hS r₀
  have hheightMin : IsLeast (relayHeights G A D h) (sInf (relayHeights G A D h)) := by
    have hfinite : (relayHeights G A D h).Finite := by
      apply (finite_range (fun m : ↥A.minima => U.U m.val)).subset
      rintro t ⟨_, m, _, hmt⟩
      exact ⟨m, hmt⟩
    obtain ⟨t, ht, hmin⟩ := Set.exists_min_image (relayHeights G A D h) id hfinite
      ⟨U.U m₀.val, r₀, m₀, (Finset.mem_filter.mp hm₀).2, rfl⟩
    have hleast : IsLeast (relayHeights G A D h) t := ⟨ht, hmin⟩
    rwa [hleast.csInf_eq]
  have hheight (t : ℝ) (ht : t ∈ relayHeights G A D h) : h < t ∧ t < L.H := by
    obtain ⟨v, m, hm, rfl⟩ := ht
    obtain ⟨x, _, hv⟩ := hcluster v
    have hmx : m.val ∈ connectedComponentIn {y | U.U y < L.H} x := hv ▸ hm
    have houtside : ∀ w ∈ D, m.val ∉ w := by
      intro w hw hmw
      obtain ⟨y, _, hy⟩ := G.vertex_cluster w (hD hw)
      have hmy : m.val ∈ connectedComponentIn {y | U.U y < L.H} y := hy ▸ hmw
      have hvw := hv.trans ((connectedComponentIn_eq hmx).trans
        ((connectedComponentIn_eq hmy).symm.trans hy.symm))
      exact v.val.property (hvw ▸ hw)
    refine ⟨lt_of_le_of_ne (hdepth m houtside).1 (fun heq => ?_),
      connectedComponentIn_subset _ _ hmx⟩
    exact (mem_relayVertices_iff G A D h v.val).mp v.property
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, heq.symm⟩)
  obtain ⟨Q, _⟩ := (EyringKramer.Multiwell.first_local_coefficients A).1
  have hleading (m : ↥A.minima) : 0 < minimumMassLeading A m := by
    rw [(leading_factors_eq G A D h Q).1 m]
    exact div_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
      (Real.sqrt_pos.mpr (Q m).det_pos)
  let total (v : R) := ∑ m ∈ S v, minimumMassLeading A m
  have htotal (v : R) : total v ≤ sSup (range total) :=
    le_csSup (finite_range total).bddAbove ⟨v, rfl⟩
  have hconstant : 0 < relayMassConstant G A D h :=
    mul_pos two_pos ((Finset.sum_pos (fun m _ => hleading m) (hS r₀)).trans_le (htotal r₀))
  obtain ⟨hlow, hhigh⟩ := hheight _ hheightMin.1
  refine ⟨fun _ => ⟨hlow, hhigh, hconstant, hheightMin.1⟩, fun hn => (hn hr).elim, ?_⟩
  let mass (m : ↥A.minima) (ε : Noise) := ∫ x in A.ball m, gibbsDensity U.U ε x
  have hscale (b : ℝ) (ε : Noise) : 0 < LocalSaddle.energyScale d b ε :=
    (normalized_data_eq G A D b (fun _ => 0) ε).2.2.2.2.1
  have hball (m : ↥A.minima) : ∃ η > (0 : ℝ), ∀ ε : Noise, (ε : ℝ) ≤ η →
      0 < mass m ε ∧ mass m ε / LocalSaddle.energyScale d (U.U m.val) ε ≤
        2 * minimumMassLeading A m := by
    obtain ⟨C, η, hη, hrem⟩ := Mass.minimum_ball_mass_expansion A m (Q m) 0
    have hcoeff :=
      (minimum_weight_identity U.U U.smooth m.val ((A.mem_minima m.val).mp m.property)
        (Q m)).2.2.1
    let c := minimumMassLeading A m
    let K := max C 1
    have hK : 0 < K := one_pos.trans_le (le_max_right C 1)
    refine ⟨min η ((c / 2) / K), lt_min hη (div_pos (half_pos (hleading m)) hK), ?_⟩
    intro ε hε
    have herr : |mass m ε / LocalSaddle.energyScale d (U.U m.val) ε - c| ≤ C * (ε : ℝ) := by
      simpa only [mass, LocalSaddle.energyScale, c, Nat.zero_add, Finset.sum_range_one,
        hcoeff, pow_zero, mul_one, pow_one] using hrem ε (hε.trans (min_le_left _ _))
    have hsmall : (ε : ℝ) * K ≤ c / 2 :=
      (le_div_iff₀ hK).mp (hε.trans (min_le_right _ _))
    have habs : |mass m ε / LocalSaddle.energyScale d (U.U m.val) ε - c| ≤ c / 2 :=
      herr.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1) ε.property.1.le).trans
        ((mul_comm K (ε : ℝ)).le.trans hsmall))
    have ⟨hl, hu⟩ := abs_le.mp habs
    have hc : 0 < c := hleading m
    refine ⟨?_, by change _ ≤ 2 * c; linarith only [hu, hc]⟩
    have hpos : 0 < mass m ε / LocalSaddle.energyScale d (U.U m.val) ε := by
      linarith only [hl, hc]
    simpa only [zero_mul] using (lt_div_iff₀ (hscale (U.U m.val) ε)).mp hpos
  choose η hη hbounds using hball
  have hmins : (Finset.univ : Finset ↥A.minima).Nonempty := ⟨m₀, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hmins η, (Finset.lt_inf'_iff hmins).mpr (fun m _ => hη m),
    fun ε hε v => ?_⟩
  have hsmall (m : ↥A.minima) := hbounds m ε (hε.trans (Finset.inf'_le η (Finset.mem_univ m)))
  have hsum : clusterMass A (hcluster v) ε = ∑ m ∈ S v, mass m ε := by
    have hballs : A.clusterBalls v.val.val.val = ⋃ m ∈ S v, A.ball m := by
      ext x
      simp only [MinimumBalls.mem_clusterBalls, mem_iUnion, exists_prop, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [clusterMass_eq_integral, hballs]
    exact integral_biUnion_finset (S v) (fun _ _ => Metric.isClosed_closedBall.measurableSet)
      (fun _ _ _ _ hmn => A.disjoint hmn) (fun m _ =>
        (continuous_gibbsDensity U.smooth.continuous ε).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _))
  rw [(normalized_data_eq G A D h (fun _ => 0) ε).2.1 v.val, hsum]
  refine ⟨div_pos (Finset.sum_pos (fun m _ => (hsmall m).1) (hS v)) (hscale h ε), ?_⟩
  rw [Finset.sum_div, relayMassEnvelope, ite_eq_left hr]
  let r := sInf (relayHeights G A D h)
  calc
    _ ≤ ∑ m ∈ S v, (2 * minimumMassLeading A m) * Real.exp (-(r - h) / ε) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmr : r ≤ U.U m.val := hheightMin.2 ⟨v, m, (Finset.mem_filter.mp hm).2, rfl⟩
      have hratio : LocalSaddle.energyScale d (U.U m.val) ε / LocalSaddle.energyScale d h ε =
          Real.exp (-(U.U m.val - h) / ε) := by
        rw [LocalSaddle.energyScale, LocalSaddle.energyScale,
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne', ← Real.exp_sub]
        congr 1
        rw [← sub_div]
        ring
      calc
        _ ≤ (2 * minimumMassLeading A m * LocalSaddle.energyScale d (U.U m.val) ε) /
            LocalSaddle.energyScale d h ε :=
          div_le_div_of_nonneg_right ((div_le_iff₀ (hscale (U.U m.val) ε)).mp (hsmall m).2)
            (hscale h ε).le
        _ = (2 * minimumMassLeading A m) * Real.exp (-(U.U m.val - h) / ε) := by
          rw [mul_div_assoc, hratio]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (neg_le_neg (sub_le_sub_right hmr h)) ε.property.1.le))
          (mul_nonneg two_pos.le (hleading m).le)
    _ = (2 * total v) * Real.exp (-(r - h) / ε) := by
      rw [← Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htotal v) two_pos.le)
      (Real.exp_pos _).le

open Filter Set in
open scoped Topology in
/-- The actual data have a common positive noise window, and each polynomial truncation
has a two-sided window within it. -/
theorem network_windows {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    let Λ := (pencilLambda G A D h Cκ hslow)
    ∃ εnet : Noise, (∀ ε : Noise, (ε : ℝ) ≤ εnet →
      (∀ v : SlowVertex G A D h,
        ml ≤ (fun v : FreeVertex G D =>
          Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) v.val ∧
        (fun v : FreeVertex G D =>
          Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) v.val ≤
            mu) ∧
      relayMassEnvelope G A D h ε ≤ mu ∧ relayMassEnvelope G A D h ε * Λ / γ ≤ 1 / 2 ∧
      (∀ v : RelayVertex G A D h,
        0 < (fun v : FreeVertex G D =>
          Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) v.val ∧
        (fun v : FreeVertex G D =>
          Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε) v.val ≤
            relayMassEnvelope G A D h ε)) ∧
      ∀ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ εnet ∧ ∀ t : ℝ, |t| ≤ δ →
        matrixTruncation (Network.networkMatrixCoeff G D (fun e : ↥G.E => saddleLeading e.val)
          (fun e n => capCoeff (F e).data (p e) (hp e) n)) K t ∈ matrixBox γ Γ ∧
        (∀ v : SlowVertex G A D h,
          ml ≤ matrixTruncation (massCoefficientMatrix G A D h Q) K t v.val v.val ∧
          matrixTruncation (massCoefficientMatrix G A D h Q) K t v.val v.val ≤ mu) := by
  classical
  intro Cκ γ Γ ml mu Λ
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  obtain ⟨_, hγ, _, _, _, _, _, hleading⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨hml, horder, hmass, _, hΛ⟩ := pencil_constants G A D h hh hD hne N κ hκ hslow
  have hmu : 0 < mu := hml.trans_le horder
  obtain ⟨⟨hm₀, _, _, hmseries⟩, _⟩ := mass_expansion G A D h hh hD hne hdepth hslow Q
  obtain ⟨B, η, hη, hrem⟩ := hmseries 0
  let r := min ml (mu / 2)
  let ηm := min η (r / max B 1)
  have hB : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have hηm : 0 < ηm := lt_min hη (div_pos (lt_min hml (half_pos hmu)) hB)
  obtain ⟨hrel, hnoRel, ηr, hηr, hrelay⟩ := relay_mass_bound G A D h hh hD hne hdepth
  have henvelope : ∃ ηρ > (0 : ℝ), ∀ ε : Noise, (ε : ℝ) ≤ ηρ →
      relayMassEnvelope G A D h ε ≤ mu ∧ relayMassEnvelope G A D h ε * Λ / γ ≤ 1 / 2 := by
    by_cases hr : (relayVertices G A D h).Nonempty
    · let gap := sInf (relayHeights G A D h) - h
      let C := relayMassConstant G A D h
      have hgap : 0 < gap := sub_pos.mpr (hrel hr).1
      have hdecay : Tendsto (fun t : ℝ => C * Real.exp (-gap / t)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_inv_nhdsGT_zero.const_mul_atTop hgap)).const_mul C
      have htol : 0 < min mu ((1 / 2) * γ / Λ) :=
        lt_min hmu (div_pos (mul_pos (by norm_num) hγ) hΛ)
      obtain ⟨ηρ, hηρ, hsmall⟩ :=
        mem_nhdsGT_iff_exists_Ioc_subset.mp (hdecay.eventually (gt_mem_nhds htol))
      refine ⟨ηρ, hηρ, fun ε hε => ?_⟩
      have hρ : relayMassEnvelope G A D h ε ≤ min mu ((1 / 2) * γ / Λ) := by
        rw [relayMassEnvelope, ite_eq_left hr]
        exact (hsmall ⟨ε.property.1, hε⟩).le
      exact ⟨hρ.trans (min_le_left _ _), (div_le_iff₀ hγ).mpr
        ((le_div_iff₀ hΛ).mp (hρ.trans (min_le_right _ _)))⟩
    · refine ⟨1, one_pos, fun ε _ => ?_⟩
      rw [(hnoRel hr).2 ε, zero_mul, zero_div]
      exact ⟨hmu.le, by norm_num⟩
  obtain ⟨ηρ, hηρ, hρ⟩ := henvelope
  let εnet : Noise := ⟨min 1 (min ηm (min ηr ηρ)),
    lt_min one_pos (lt_min hηm (lt_min hηr hηρ)), min_le_left _ _⟩
  refine ⟨εnet, ?_, ?_⟩
  · intro ε hε
    have hεsmall := hε.trans (min_le_right (1 : ℝ) (min ηm (min ηr ηρ)))
    have hεm := hεsmall.trans (min_le_left ηm (min ηr ηρ))
    have hεr := hεsmall.trans (min_le_right ηm (min ηr ηρ))
    obtain ⟨hρm, hρΛ⟩ := hρ ε (hεr.trans (min_le_right _ _))
    refine ⟨fun v => ?_, hρm, hρΛ, hrelay ε (hεr.trans (min_le_left _ _))⟩
    have herr := hrem ε (hεm.trans (min_le_left _ _)) v.val
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, mul_one, hm₀] at herr
    have hsmall : B * (ε : ℝ) ≤ r :=
      (mul_le_mul_of_nonneg_right (le_max_left B 1) ε.property.1.le).trans
        ((le_div_iff₀' hB).mp (hεm.trans (min_le_right _ _)))
    have hlo := (abs_le.mp (herr.trans (hsmall.trans (min_le_left _ _)))).1
    have hhi := (abs_le.mp (herr.trans (hsmall.trans (min_le_right _ _)))).2
    exact ⟨by linarith only [hlo, (hmass v).1], by linarith only [hhi, (hmass v).2]⟩
  intro K
  let series (a : ℕ → ℝ) (t : ℝ) := ∑ n ∈ Finset.range (K + 1), a n * t ^ n
  have hcont (a : ℕ → ℝ) : Continuous (series a) := by
    unfold series
    fun_prop
  have hzero (a : ℕ → ℝ) : series a 0 = a 0 := by
    unfold series
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one]
    · intro n _ hn
      rw [zero_pow hn, mul_zero]
    · exact fun hn => (hn (Finset.mem_range.mpr (Nat.zero_lt_succ K))).elim
  let b (e : ↥G.E) (n : ℕ) := capCoeff (F e).data (p e) (hp e) n
  let a (v : FreeVertex G D) (n : ℕ) :=
    clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
  have hb₀ := (conductance_expansion G A D h N κ hκ F p hp).1
  have hEdge : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, series (b e) t ∈ Ioo (1 / 2) 2 := by
    refine eventually_all.mpr fun e => (hcont (b e)).continuousAt ?_
    rw [hzero, show b e 0 = 1 from hb₀ e]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hMass : ∀ᶠ t : ℝ in 𝓝 0, ∀ v : SlowVertex G A D h,
      series (a v.val) t ∈ Ioo ml mu := by
    refine eventually_all.mpr fun v => (hcont (a v.val)).continuousAt ?_
    rw [hzero, show a v.val 0 = _ from hm₀ v.val]
    exact Ioo_mem_nhds (by linarith only [hml, (hmass v).1])
      (by linarith only [hmu, (hmass v).2])
  obtain ⟨s, hs, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp (hEdge.and hMass)
  refine ⟨min (s / 2) (εnet : ℝ), lt_min (half_pos hs) εnet.property.1, min_le_right _ _,
    fun t ht => ?_⟩
  have hball : t ∈ Metric.ball (0 : ℝ) s := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hs)
  obtain ⟨hedge, hmass_t⟩ := hlocal t hball
  obtain ⟨hnet, hdiag, _⟩ := truncations_eq G A D h Q F p hp K t
  rw [hnet, hdiag]
  refine ⟨?_, fun v => by
    rw [Matrix.diagonal_apply_eq]
    exact ⟨(hmass_t v).1.le, (hmass_t v).2.le⟩⟩
  let w₀ (e : ↥G.E) := saddleLeading e.val
  let w (e : ↥G.E) := w₀ e * series (b e) t
  obtain ⟨hsymm, hq⟩ := Interfaces.groundedLaplacian_quadratic G D w
  have hq₀ := (Interfaces.groundedLaplacian_quadratic G D w₀).2
  change groundedLaplacian G D w ∈ matrixBox γ Γ
  refine ⟨hsymm, fun c => ?_⟩
  have ⟨hlo, hhi⟩ := hleading.2 c
  rw [hq₀] at hlo hhi
  rw [hq]
  constructor
  · have hl : γ * ∑ i, c i ^ 2 ≤ (1 / 2) * ∑ e, w₀ e * (edgeDifference G D e c) ^ 2 := by
      linarith only [hlo]
    refine hl.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hedge e).1.le (Network.saddle_leading_pos G e).le) (sq_nonneg _)
  · have hu : 2 * ∑ e, w₀ e * (edgeDifference G D e c) ^ 2 ≤ Γ * ∑ i, c i ^ 2 := by
      linarith only [hhi]
    refine le_trans ?_ hu
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_assoc, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hedge e).2.le (Network.saddle_leading_pos G e).le) (sq_nonneg _)

end EyringKramer.Multiwell.Spectral
