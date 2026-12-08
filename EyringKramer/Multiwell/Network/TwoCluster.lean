/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
import EyringKramer.Coefficients.TimeCoefficients
import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
import EyringKramer.Multiwell.Analytic.AnalyticTime
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Comparison.ExactNetwork
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Geometry.Targets
import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.LocalSaddle.FirstLocalCoefficients
import EyringKramer.Multiwell.LocalSaddle.FrameTransport
import EyringKramer.Multiwell.LocalSaddle.PolynomialRecursion
import EyringKramer.Multiwell.Mass.ClusterExpansion
import EyringKramer.Multiwell.Mass.FirstCoefficient
import EyringKramer.Multiwell.Mass.LeadingMass
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Network.LeadingWeights
import EyringKramer.Time.SeriesQuotient

/-!
# The grounded matrix and mean time for two clusters

With one starting cluster and one target cluster, the free vertex index is a singleton.
The unique joining saddle contributes its weight to the sole matrix entry; loops vanish.
The scalar mass/conductance quotient gives the first relative mean-time correction, and the
exact network comparison transfers its quadratic remainder to the analytic hitting time.
-/

public noncomputable section

open Set Asymptotics Filter Topology Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Network

/-- The two-cluster grounded matrix and mass vector each have just the starting coordinate. -/
theorem two_cluster_grounded_laplacian_apply
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (target : Set (EuclideanSpace ℝ (Fin d))) (_hD : P.D = {target})
    (_hV : G.V = {P.u.val.val, target}) (z : ↥G.E)
    (_hz : G.tail z.val ≠ G.head z.val)
    (_hE : ∀ e : ↥G.E, G.tail e.val ≠ G.head e.val → e = z) (g : ↥G.E → ℝ) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let m (ε : Ioc (0 : ℝ) 1) (v : I) :=
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
    (∀ v : I, v = P.u) ∧
      (∀ v w : I, groundedLaplacian G P.D g v w = g z) ∧
      (∀ ε v, m ε v = m ε P.u) ∧
      (∀ e : ↥G.E, G.tail e.val = G.head e.val →
        ∀ f : I → ℝ, edgeDifference G P.D e f = 0) := by
  classical
  let I := {v : ↥G.V // v.val ∉ P.D}
  have hfree (v : I) : v = P.u := by
    have hv := v.val.property
    simp only [_hV, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · exact Subtype.ext (Subtype.ext hv)
    · apply False.elim
      apply v.property
      simpa only [_hD, Finset.mem_singleton] using hv
  have hsum (f : I → ℝ) : ∑ v, f v = f P.u :=
    Fintype.sum_eq_single P.u (fun v hv => (hv (hfree v)).elim)
  have hloop (e : ↥G.E) (he : G.tail e.val = G.head e.val) (f : I → ℝ) :
      edgeDifference G P.D e f = 0 := by
    simp only [edgeDifference, he, sub_self]
  have hut : P.u.val.val ≠ target := by
    intro h
    apply P.u.property
    simpa only [_hD, Finset.mem_singleton] using h
  have hsign : edgeDifference G P.D z (fun a : I => if a = P.u then 1 else 0) = 1 ∨
      edgeDifference G P.D z (fun a : I => if a = P.u then 1 else 0) = -1 := by
    obtain ⟨ht, hh⟩ := G.endpoints_mem z.val z.property
    simp only [_hV, Finset.mem_insert, Finset.mem_singleton] at ht hh
    rcases ht with ht | ht <;> rcases hh with hh | hh
    · exact False.elim (_hz (ht.trans hh.symm))
    · right
      unfold edgeDifference
      rw [hsum, hsum]
      simp only [ht, hh, hut, ite_false, ite_true, zero_sub]
    · left
      unfold edgeDifference
      rw [hsum, hsum]
      simp only [ht, hh, hut, ite_false, ite_true, sub_zero]
    · exact False.elim (_hz (ht.trans hh.symm))
  refine ⟨hfree, ?_, ?_, hloop⟩
  · intro v w
    rw [hfree v, hfree w]
    simp only [groundedLaplacian, Matrix.of_apply]
    rw [Finset.sum_eq_single z]
    · rcases hsign with hs | hs <;> rw [hs] <;> ring
    · intro e _ he
      have heloop : G.tail e.val = G.head e.val := by
        by_contra h
        exact he (_hE e h)
      simp only [hloop e heloop, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · intro ε v
    rw [hfree v]

-- The extension adapter follows Time/ClassicalTime.lean (Apache-2.0, Benny Avelin).
-- That adapter is private; here only the quadratic remainder is needed.
private theorem two_cluster_extend_remainder (f : Ioc (0 : ℝ) 1 → ℝ) (g : ℝ → ℝ)
    {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ → |f ε - g ε| ≤ C * (ε : ℝ) ^ 2) :
    (fun e => Function.extend Subtype.val f (fun _ => 0) e - g e)
      =O[𝓝[>] (0 : ℝ)] (fun e => e ^ 2) := by
  refine IsBigO.of_bound C ((nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mpr
    ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩)
  intro e he
  let ε : Ioc (0 : ℝ) 1 := ⟨e, he.1, he.2.trans (min_le_right _ _)⟩
  have hext : Function.extend Subtype.val f (fun _ => 0) e = f ε :=
    Subtype.val_injective.extend_apply f (fun _ => 0) ε
  rw [hext, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg e)]
  exact h ε (he.2.trans (min_le_left _ _))

/-- The order-one scalar quotient on the noise interval. -/
private theorem two_cluster_scalar_series (m g : Ioc (0 : ℝ) 1 → ℝ)
    (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hm : ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ →
      |m ε - ∑ n ∈ Finset.range 2, a n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ 2)
    (hg : ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ →
      |g ε - ∑ n ∈ Finset.range 2, b n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ 2) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ →
      |m ε / g ε - (1 + (ε : ℝ) * (a 1 - b 1))| ≤ C * (ε : ℝ) ^ 2 := by
  obtain ⟨Cm, δm, hδm, hm⟩ := hm
  obtain ⟨Cg, δg, hδg, hg⟩ := hg
  let A := Function.extend Subtype.val m (fun _ => 0)
  let B := Function.extend Subtype.val g (fun _ => 0)
  have hA := two_cluster_extend_remainder m (fun e => ∑ n ∈ Finset.range 2, a n * e ^ n) hδm hm
  have hB := two_cluster_extend_remainder g (fun e => ∑ n ∈ Finset.range 2, b n * e ^ n) hδg hg
  have hdivision := Time.normalized_series_quotient A B a b 1 ha hb hA hB
  have hquot := hdivision.2.2.2
  obtain ⟨C, hC, hbound⟩ := hquot.exists_pos
  obtain ⟨δ, hδ, hlocal⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hbound.bound
  refine ⟨C, δ, hC, hδ, fun ε hε => ?_⟩
  have h := hlocal ⟨ε.property.1, hε⟩
  have hAε : A ε = m ε := Subtype.val_injective.extend_apply _ _ ε
  have hBε : B ε = g ε := Subtype.val_injective.extend_apply _ _ ε
  simpa only [hAε, hBε, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, hdivision.1,
    (timeCoeff_one_two a b).1, mul_one, mul_comm,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ε : ℝ))] using h

/-- For two clusters, division of the mass and conductance series gives the relative
first correction, uniformly on compact subsets of the starting cluster. -/
theorem two_cluster_mean_time_quotient
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (target : Set (EuclideanSpace ℝ (Fin d))) (_hD : P.D = {target})
    (_hV : G.V = {P.u.val.val, target}) (z : ↥G.E)
    (_hz : G.tail z.val ≠ G.head z.val)
    (_hE : ∀ e : ↥G.E, G.tail e.val ≠ G.head e.val → e = z)
    (hB : IsMinimumBallTarget U (absorbingSet P))
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SaddleFrame z.val) (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (_hT : ∀ ε, IsNetworkMeanHittingTime U hB ε (T ε))
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) :
    let hv := G.vertex_cluster P.u.val.val P.u.val.property;
    let M₀ := clusterMassLeading A P.h hv;
    let g₀ := saddleLeading z.val;
    let c₁ := clusterMassFirst A P.h hv Q - capCoeff F.data p hp 1;
    let mLead (ε : Ioc (0 : ℝ) 1) :=
      (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε) * M₀;
    let gLead (ε : Ioc (0 : ℝ) 1) :=
      (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) * g₀;
    (∀ ε, 0 < mLead ε ∧ 0 < gLead ε) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁)| ≤
            B * (ε : ℝ) ^ 2) := by
  classical
  intro hv M₀ g₀ c₁ mLead gLead
  have hM : 0 < M₀ := Mass.starting_cluster_massLeading_pos P
  have hg : 0 < g₀ := saddle_leading_pos G z
  have hlead (ε : Ioc (0 : ℝ) 1) : 0 < mLead ε ∧ 0 < gLead ε :=
    ⟨mul_pos (mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)) hM,
      mul_pos (mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)) hg⟩
  refine ⟨hlead, ?_⟩
  obtain ⟨⟨N⟩, hB', hnetwork⟩ := Comparison.mean_time_network P
  obtain ⟨κ, hdet, T', hκ, hT', hS, herror⟩ := hnetwork N
  have hTeq (ε) : T' ε = T ε :=
    (Analytic.network_mean_hitting_time_existsUnique U (absorbingSet P) hB ε).unique
      (hT' ε) (_hT ε)
  let I := {v : ↥G.V // v.val ∉ P.D}
  have hmatrix := two_cluster_grounded_laplacian_apply P target _hD _hV z _hz _hE
  have hfree : ∀ v : I, v = P.u := (hmatrix (κ ⟨1, by norm_num⟩)).1
  have : Subsingleton I := ⟨fun v w => (hfree v).trans (hfree w).symm⟩
  let mass (ε : Ioc (0 : ℝ) 1) := clusterMass A hv ε
  let S (ε : Ioc (0 : ℝ) 1) := mass ε / κ ε z
  have hSeq (ε) :
      (groundedGreen G P.D (κ ε) (hdet ε) *ᵥ fun v =>
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u = S ε := by
    rw [groundedGreen, Matrix.inv_subsingleton]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single P.u (fun v hv => (hv (hfree v)).elim)]
    simp only [Matrix.diagonal_apply_eq, (hmatrix (κ ε)).2.1, Ring.inverse_eq_inv]
    exact (div_eq_inv_mul _ _).symm
  have hSpos (ε) : 0 < S ε := hSeq ε ▸ hS ε
  let a (n : ℕ) := clusterMassCoeff A P.h hv Q n / M₀
  let b (n : ℕ) := capCoeff F.data p hp n
  have ha : a 0 = 1 := by
    dsimp only [a]
    rw [Mass.clusterMassCoeff_zero P Q P.u, div_self hM.ne']
  have hb : b 0 = 1 := (LocalSaddle.saddle_series_coefficient_formula F p hp).1
  have hc : a 1 - b 1 = c₁ := by
    dsimp only [c₁]
    rw [clusterMassFirst, ite_eq_left hM]
  let m := fun ε => mass ε / mLead ε
  let g := fun ε => κ ε z / gLead ε
  have hm : ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ →
      |m ε - ∑ n ∈ Finset.range 2, a n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ 2 := by
    obtain ⟨C, δ, hδ, hbound⟩ := (Mass.cluster_mass_series P Q P.u 1).1
    refine ⟨C / M₀, δ, hδ, fun ε hε => ?_⟩
    have heq : m ε - ∑ n ∈ Finset.range 2, a n * (ε : ℝ) ^ n =
        (mass ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) -
          ∑ n ∈ Finset.range 2, clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n) / M₀ := by
      simp only [m, a, mLead, div_mul_eq_div_div, sub_div, Finset.sum_div,
        div_mul_eq_mul_div]
    rw [heq, abs_div, abs_of_pos hM, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound ε hε) hM.le
  have hgs : ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ δ →
      |g ε - ∑ n ∈ Finset.range 2, b n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ 2 := by
    obtain ⟨C, δ, hδ, hbound⟩ := LocalSaddle.canonical_conductance_expansion
      (N.box z.val) F p hp A (N.avoids_balls z.val) (fun ε => κ ε z)
      (fun ε => hκ ε z) 1
    refine ⟨C / g₀, δ, hδ, fun ε hε => ?_⟩
    have heq : g ε - ∑ n ∈ Finset.range 2, b n * (ε : ℝ) ^ n =
        (κ ε z / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) -
          g₀ * ∑ n ∈ Finset.range 2, b n * (ε : ℝ) ^ n) / g₀ := by
      dsimp only [g, gLead]
      rw [div_mul_eq_div_div, sub_div, mul_div_cancel_left₀ _ hg.ne']
    rw [heq, abs_div, abs_of_pos hg, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound ε hε) hg.le
  obtain ⟨Cq, δq, hCq, hδq, hquot⟩ := two_cluster_scalar_series m g a b ha hb hm hgs
  have hratio (ε) : S ε / (mLead ε / gLead ε) = m ε / g ε := by
    dsimp only [S, m, g]
    field_simp
  intro K hK hKu
  obtain ⟨Ct, c, δt, hcpos, hδt, htime⟩ := herror K hK hKu
  obtain ⟨Ce, hCe, hexp⟩ := Analytic.inv_rpow_mul_exp_le 2 (by norm_num) c hcpos
  let D := 1 + |c₁| + Cq
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨|Ct| * Ce * D + Cq, min δt δq, lt_min hδt hδq, ?_⟩
  intro ε hε x hx
  have hquotε : |S ε / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁)| ≤
      Cq * (ε : ℝ) ^ 2 := by
    rw [hratio]
    simpa only [hc] using hquot ε (hε.trans (min_le_right _ _))
  have hratioBound : |S ε / (mLead ε / gLead ε)| ≤ D := by
    have he := ε.property.2
    have he0 := ε.property.1.le
    have he2 : (ε : ℝ) ^ 2 ≤ 1 := pow_le_one₀ he0 he
    calc
      |S ε / (mLead ε / gLead ε)| ≤
          |S ε / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁)| +
            |1 + (ε : ℝ) * c₁| := by
        simpa only [sub_zero] using abs_sub_le
          (S ε / (mLead ε / gLead ε)) (1 + (ε : ℝ) * c₁) 0
      _ ≤ Cq * (ε : ℝ) ^ 2 + (1 + (ε : ℝ) * |c₁|) := by
        apply add_le_add hquotε
        simpa only [abs_one, abs_mul, abs_of_nonneg he0] using
          abs_add_le (1 : ℝ) ((ε : ℝ) * c₁)
      _ ≤ D := by
        dsimp only [D]
        nlinarith only [mul_le_mul_of_nonneg_left he2 hCq.le,
          mul_le_mul_of_nonneg_right he (abs_nonneg c₁)]
  have hexpε : Real.exp (-c / (ε : ℝ)) ≤ Ce * (ε : ℝ) ^ 2 := by
    have h := (hexp ε).1
    rw [Real.rpow_neg ε.property.1.le, Real.rpow_two, inv_mul_eq_div] at h
    exact (div_le_iff₀ (sq_pos_of_pos ε.property.1)).mp h
  have htimeε : |T ε x / S ε - 1| ≤ |Ct| * Ce * (ε : ℝ) ^ 2 := by
    have h := htime ε (hε.trans (min_le_left _ _)) x hx
    dsimp only at h
    rw [hTeq ε, hSeq ε] at h
    exact h.trans ((mul_le_mul (le_abs_self Ct) hexpε (Real.exp_pos _).le
      (abs_nonneg Ct)).trans_eq (mul_assoc _ _ _).symm)
  have hfactor : T ε x / (mLead ε / gLead ε) =
      (T ε x / S ε) * (S ε / (mLead ε / gLead ε)) := by
    field_simp [(hSpos ε).ne']
  calc
    |T ε x / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁)| =
        |(T ε x / S ε - 1) * (S ε / (mLead ε / gLead ε)) +
          (S ε / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁))| := by
      rw [hfactor]
      congr 1
      ring
    _ ≤ |T ε x / S ε - 1| * |S ε / (mLead ε / gLead ε)| +
        |S ε / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁)| := by
      simpa only [abs_mul] using abs_add_le
        ((T ε x / S ε - 1) * (S ε / (mLead ε / gLead ε)))
        (S ε / (mLead ε / gLead ε) - (1 + (ε : ℝ) * c₁))
    _ ≤ (|Ct| * Ce * (ε : ℝ) ^ 2) * D + Cq * (ε : ℝ) ^ 2 :=
      add_le_add (mul_le_mul htimeε hratioBound (abs_nonneg _) (by positivity)) hquotε
    _ = _ := by ring

open Classical in
/-- The first two-cluster correction is the depth-filtered minimum average minus the
saddle Laplace term plus the correction from the same characterized saddle sequence. -/
theorem two_cluster_first_coefficient_eq
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (target : Set (EuclideanSpace ℝ (Fin d))) (_hD : P.D = {target})
    (_hV : G.V = {P.u.val.val, target}) (z : ↥G.E)
    (_hz : G.tail z.val ≠ G.head z.val)
    (_hE : ∀ e : ↥G.E, G.tail e.val ≠ G.head e.val → e = z)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SaddleFrame z.val) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq F.data p) :
    let hv := G.vertex_cluster P.u.val.val P.u.val.property
    let M₀ := clusterMassLeading A P.h hv
    0 < M₀ → 0 < saddleLeading z.val →
      clusterMassFirst A P.h hv Q - capCoeff F.data p hp 1 =
        (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
            m.val ∈ P.u.val.val ∧ U.U m.val = P.h),
          minimumMassLeading A m *
            laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) / M₀ -
          laplaceTerm U.U U.smooth z.val.val z.val.precision⁻¹ + saddleCorrection F p hp := by
  dsimp only
  intro hM _hg
  rw [clusterMassFirst, ite_eq_left hM, clusterMassCoeff]
  simp_rw [Mass.minimum_massCoeff_one A _ (Q _)]
  rw [(LocalSaddle.first_saddle_coefficient F p hp).1]
  ring

open Classical in
/-- The two-cluster mean hitting time has a quadratic relative remainder after the
explicit first correction, uniformly on compact subsets of the starting cluster. -/
theorem two_cluster_mean_time
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (target : Set (EuclideanSpace ℝ (Fin d))) (hD : P.D = {target})
    (hV : G.V = {P.u.val.val, target}) (z : ↥G.E)
    (hz : G.tail z.val ≠ G.head z.val)
    (hE : ∀ e : ↥G.E, G.tail e.val ≠ G.head e.val → e = z) :
    let B := absorbingSet P
    let hv := G.vertex_cluster P.u.val.val P.u.val.property
    let M₀ := clusterMassLeading A P.h hv
    let g₀ := saddleLeading z.val
    ∃ (hB : IsMinimumBallTarget U B)
        (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : SaddleFrame z.val)
        (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
        (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
      let c₁ := clusterMassFirst A P.h hv Q - capCoeff F.data p hp 1
      let lead := fun (ε : Ioc (0 : ℝ) 1) =>
        ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε) * M₀) /
          ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) * g₀)
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      0 < M₀ ∧ 0 < g₀ ∧
      c₁ = ((∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
          m.val ∈ P.u.val.val ∧ U.U m.val = P.h),
        minimumMassLeading A m *
          laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) / M₀) -
        laplaceTerm U.U U.smooth z.val.val z.val.precision⁻¹ + saddleCorrection F p hp ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / lead ε - (1 + (ε : ℝ) * c₁)| ≤ C * (ε : ℝ) ^ 2) := by
  classical
  intro B hv M₀ g₀
  have hB : IsMinimumBallTarget U B := Geometry.absorbingSet_isMinimumBallTarget P
  choose T hT using fun ε =>
    (Analytic.network_mean_hitting_time_existsUnique U B hB ε).exists
  have Q (m : ↥A.minima) : (hessianMatrix U.U U.smooth m.val).PosDef :=
    Geometry.hessian_posDef_of_isLocalMin U m.val ((A.mem_minima m.val).mp m.property)
  obtain ⟨hlam, hnorm, _, _, _, _, hpos, _⟩ := Geometry.height_saddle_axis_spec z.val
  let F : SaddleFrame z.val := ⟨hlam, hnorm, hpos⟩
  obtain ⟨p, hp, _⟩ := LocalSaddle.corrector_sequence_exists_unique F
  obtain ⟨hlead, hbound⟩ := two_cluster_mean_time_quotient P target hD hV z hz hE hB Q F T hT p hp
  let ε : Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  obtain ⟨hm, hg⟩ := hlead ε
  have hM : 0 < M₀ :=
    (mul_pos_iff_of_pos_left
      (mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _))).mp hm
  have hg₀ : 0 < g₀ :=
    (mul_pos_iff_of_pos_left
      (mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _))).mp hg
  exact ⟨hB, Q, F, p, hp, T, hT, hM, hg₀,
    two_cluster_first_coefficient_eq P target hD hV z hz hE Q F p hp hM hg₀, hbound⟩

end EyringKramer.Multiwell.Network

end
