/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Network.Blocks
public import EyringKramer.Multiwell.Spectral.Network.DataObjects
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronReduction
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Spectral.Analytic.TimeInput
import EyringKramer.Multiwell.Spectral.Coefficients.Witnesses
import EyringKramer.Multiwell.Spectral.Comparison
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Spectral.Network.DefinitePencil
import EyringKramer.Multiwell.Spectral.Network.ExponentialTransfer
import EyringKramer.Multiwell.Spectral.Network.KronBounds
import EyringKramer.Multiwell.Spectral.Network.NormalizedData
import EyringKramer.Multiwell.Spectral.Network.Schur
import EyringKramer.Frozen.Thm.Multiwell.MeanTimeNetwork
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Analytic.AnalyticTime
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Algebra.Order.Ring.Abs

/-! # Analytic mean hitting time for the one-slow-well comparison -/

set_option autoImplicit false

public section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral.OneSlowWell

/-- The least nonnegative analytic mean hitting time is unique on the target exterior. -/
theorem analytic_time_unique {d : ℕ} (U : MorsePotential d) (B : Set (Point d))
    (hB : IsMinimumBallTarget U B) (ε : Noise) (T T' : Point d → ℝ)
    (hT : IsNetworkMeanHittingTime U hB ε T) (hT' : IsNetworkMeanHittingTime U hB ε T') :
    ∀ x ∈ Bᶜ, T x = T' x := by
  intro x _
  have hUnique := Multiwell.Analytic.network_mean_hitting_time_existsUnique U B hB ε
  exact congrFun (hUnique.unique hT hT') x

/-- One analytic time family has the network estimate on every compact of the starting well. -/
theorem analytic_time_family {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hB : IsMinimumBallTarget U (absorbingSet P)) :
    ∃ T : Noise → Point d → ℝ,
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      ∀ N : SaddleNeighborhoods A P.h, ∀ κ : Noise → ↥G.E → ℝ,
        (∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) →
        let S := fun ε => ((groundedLaplacian G P.D (κ ε))⁻¹ *ᵥ
          fun v : FreeVertex G P.D =>
            clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
        (∀ ε, 0 < S ε) ∧
        ∀ K : Set (Point d), IsCompact K → K ⊆ P.u.val.val →
          ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
            ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
              |T ε x / S ε - 1| ≤ C * Real.exp (-c / ε) := by
  classical
  choose T hT using fun ε : Noise =>
    (Multiwell.Analytic.network_mean_hitting_time_existsUnique U (absorbingSet P) hB ε).exists
  refine ⟨T, hT, ?_⟩
  intro N κ hκ
  obtain ⟨_, hB₀, hnetwork⟩ := meanTime_network P
  obtain ⟨κ₀, Q, T₀, hκ₀, hT₀, hpos, herror⟩ := hnetwork N
  have hκeq : κ₀ = κ := by
    funext ε z
    exact (saddleConductance_existsUnique (N.box z.val) ε).1.unique (hκ₀ ε z) (hκ ε z)
  have hTeq : T₀ = T := by
    funext ε
    exact (Multiwell.Analytic.network_mean_hitting_time_existsUnique
      U (absorbingSet P) hB ε).unique (hT₀ ε) (hT ε)
  subst κ₀ T₀
  refine ⟨hpos, ?_⟩
  intro K hK hKu
  obtain ⟨C, c, ε₀, hc, hε₀, hrel⟩ := herror K hK hKu
  refine ⟨max C 1, c, min ε₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hc, lt_min hε₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro ε hε x hx
  exact (hrel ε (hε.trans (min_le_left _ _)) x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

set_option linter.unusedVariables false in
/-- The given analytic time has the relative network estimate on compacts of the starting well. -/
theorem analytic_network_input {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u})
    (hB : IsMinimumBallTarget U (absorbingSet P)) (N : SaddleNeighborhoods A P.h)
    (T : Noise → Point d → ℝ) (hT : ∀ ε, IsNetworkMeanHittingTime U hB ε (T ε))
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) :
    let S := fun ε => ((groundedLaplacian G P.D (κ ε))⁻¹ *ᵥ fun v : FreeVertex G P.D =>
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
    (∀ ε, 0 < S ε) ∧ ∀ K : Set (Point d), IsCompact K → K ⊆ P.u.val.val →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
        ∀ x ∈ K, |T ε x / S ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨T₀, hT₀, hnetwork⟩ := analytic_time_family P hB
  have hTeq : T = T₀ := by
    funext ε
    exact (Multiwell.Analytic.network_mean_hitting_time_existsUnique
      U (absorbingSet P) hB ε).unique (hT ε) (hT₀ ε)
  subst T
  exact hnetwork N κ hκ

/-- Conductances on the same saddle boxes determine the same grounded inverse load. -/
theorem conductance_family_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h)
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z))
    (κ' : Noise → ↥G.E → ℝ) (hκ' : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ' ε z)) :
    κ = κ' ∧ ∀ ε,
      ((groundedLaplacian G P.D (κ ε))⁻¹ *ᵥ fun v : FreeVertex G P.D =>
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) =
      ((groundedLaplacian G P.D (κ' ε))⁻¹ *ᵥ fun v : FreeVertex G P.D =>
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) := by
  have hEq : κ = κ' := by
    funext ε z
    exact (saddleConductance_existsUnique (N.box z.val) ε).1.unique (hκ ε z) (hκ' ε z)
  refine ⟨hEq, ?_⟩
  intro ε
  rw [hEq]

open scoped Matrix.Norms.L2Operator in
/-- At one slow vertex, the inverse load is the reciprocal reduced eigenvalue up to a
relative correction controlled by the total relay mass bound. -/
theorem inverse_mass_reduction {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) (N : SaddleNeighborhoods A P.h)
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) :
    let γ := pencilGamma G P.D (conductanceBound G κ)
    let hslow : (slowVertices G A P.D P.h).Nonempty :=
      (by rw [hsingle]; exact Finset.singleton_nonempty _)
    let Λ := pencilLambda G A P.D P.h (conductanceBound G κ) hslow
    let Cr := relayMassConstant G A P.D P.h
    let gap := if (relayVertices G A P.D P.h).Nonempty then
      sInf (relayHeights G A P.D P.h) - P.h else 1
    ∃ ε₀ : ℝ, 0 < γ ∧ 0 < Λ ∧ 0 ≤ Cr ∧ 0 < gap ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
        let Xmat := groundedLaplacian G P.D (fun z =>
          EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε z))
        let rr := relayBlock G A P.D P.h Xmat
        let red := Xmat P.u P.u - (fun v : RelayVertex G A P.D P.h => Xmat P.u v.val) ⬝ᵥ
          (rr⁻¹ *ᵥ fun v : RelayVertex G A P.D P.h => Xmat v.val P.u)
        let M := fun v : FreeVertex G P.D =>
          EyringKramer.Multiwell.Network.normalizedClusterMass A P.h
            (G.vertex_cluster v.val.val v.val.property) ε
        let ν := red / M P.u
        let ms := fun v : SlowVertex G A P.D P.h => M v.val
        ∃ (hR : IsUnit rr.det) (hs : (kronReduction G A P.D P.h Xmat hR).IsSymm)
          (hm : ∀ v, 0 < ms v)
          (hrs : (pencilPolynomial (kronReduction G A P.D P.h Xmat hR) ms).roots.card =
            Fintype.card (SlowVertex G A P.D P.h))
          (k : Fin (Fintype.card (SlowVertex G A P.D P.h))),
          k.val = 0 ∧ ν = pencilEigenvalue (kronReduction G A P.D P.h Xmat hR) ms hs hm hrs k ∧
          0 < ν ∧ ν ≤ Λ ∧
          (∀ c : FreeVector G P.D, γ * ‖c‖ ^ 2 ≤ WithLp.ofLp c ⬝ᵥ (Xmat *ᵥ WithLp.ofLp c)) ∧
          (∀ v : RelayVertex G A P.D P.h, 0 < M v.val ∧
            M v.val ≤ relayMassEnvelope G A P.D P.h ε) ∧
          ∃ r : ℝ,
            let S := fun ε => ((groundedLaplacian G P.D (κ ε))⁻¹ *ᵥ fun v : FreeVertex G P.D =>
              clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
            S ε = Real.exp ((L.H - P.h) / ε) * (1 + r) / ν ∧
            |r| ≤ Λ * (Fintype.card (RelayVertex G A P.D P.h) : ℝ) / γ *
              relayMassEnvelope G A P.D P.h ε ∧
            ((relayVertices G A P.D P.h).card = 0 → r = 0) := by
  classical
  intro γ hslow Λ Cr gap
  obtain ⟨hdepth, hh, hD, hne, _, _⟩ :=
    Analytic.clusterStart_depth_and_targets P hpath hsingle
  obtain ⟨hCκ, hγ, _, hweights, _, _, hbox, _⟩ :=
    matrix_bounds G A P.D P.h hh hD hne N κ hκ ⟨P.u⟩
  obtain ⟨hml, _, _, hΛeq, hΛ⟩ := pencil_constants G A P.D P.h hh hD hne N κ hκ hslow
  obtain ⟨hhigher, hempty, εr, hεr, hrelay⟩ := relay_mass_bound G A P.D P.h hh hD hne hdepth
  have hCrGap : 0 ≤ Cr ∧ 0 < gap := by
    by_cases hr : (relayVertices G A P.D P.h).Nonempty
    · exact ⟨(hhigher hr).2.2.1.le, by
        simpa only [gap, ite_eq_left hr] using sub_pos.mpr (hhigher hr).1⟩
    · exact ⟨(hempty hr).1.ge, by simpa only [gap, ite_eq_right hr] using one_pos⟩
  obtain ⟨Q, _⟩ := hessian_witnesses A
  obtain ⟨F, _, _, _⟩ := frame_witnesses A P.h N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  obtain ⟨εs, hwindow, _⟩ :=
    network_windows G A P.D P.h hh hD hne hdepth N κ hκ hslow Q
      (fun e => F e.val) (fun e => p e.val) (fun e => hp e.val)
  refine ⟨min (εs : ℝ) εr, hγ, hΛ, hCrGap.1, hCrGap.2, lt_min εs.property.1 hεr,
    (min_le_left _ _).trans εs.property.2, ?_⟩
  intro ε hε Xmat rr red M ν ms
  let u : SlowVertex G A P.D P.h := ⟨P.u, by rw [hsingle]; exact Finset.mem_singleton_self _⟩
  let : Unique (SlowVertex G A P.D P.h) :=
    { default := u
      uniq := fun v => Subtype.ext (Finset.mem_singleton.mp (hsingle ▸ v.property)) }
  let k : Fin (Fintype.card (SlowVertex G A P.D P.h)) := ⟨0, Fintype.card_pos⟩
  obtain ⟨hM, _, _, hR, hs, hrs, _, _⟩ := reduced_pencil G A P.D P.h hh hD hne N κ hκ ε
  obtain ⟨_, _, _, _, hredBox, hinvNorm, _, hinvSlow⟩ := schur G A P.D P.h γ
    (pencilBigGamma G P.D (conductanceBound G κ)) hγ Xmat (hbox ε)
  let Y := kronReduction G A P.D P.h Xmat hR
  change Y ∈ matrixBox γ (pencilBigGamma G P.D (conductanceBound G κ)) at hredBox
  have hdiag : Y u u = red := by
    simp only [Y, kronReduction, red, rr, relayBlock, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.mul_assoc, Matrix.mul_apply, mulVec, dotProduct, u]
  have huDefault : (default : SlowVertex G A P.D P.h) = u := rfl
  have hredBounds : γ ≤ red ∧ red ≤ pencilBigGamma G P.D (conductanceBound G κ) := by
    simpa only [dotProduct, mulVec, Fintype.sum_unique, one_pow, mul_one, one_mul,
      huDefault, hdiag] using hredBox.2 (fun _ => 1)
  have hred : 0 < red := hγ.trans_le hredBounds.1
  let eig := pencilEigenvalue Y ms hs (fun v => hM v.val) hrs k
  have heig : ν = eig := by
    have hroot : (pencilPolynomial Y ms).IsRoot eig := by
      apply Polynomial.isRoot_of_mem_roots
      rw [← Multiset.mem_sort (· ≤ ·)]
      exact List.get_mem _ _
    change (pencilPolynomial Y ms).eval eig = 0 at hroot
    rw [pencilPolynomial,
      @det_eq_elem_of_subsingleton _ (Classical.decEq _) _ _ _ _ _ u] at hroot
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      hdiag] at hroot
    apply (div_eq_iff (hM P.u).ne').mpr
    exact sub_eq_zero.mp hroot
  have hν : 0 < ν := div_pos hred (hM P.u)
  have hupper : ν ≤ Λ := by
    have hmassLower := ((hwindow ε (hε.trans (min_le_left _ _))).1 u).1
    change red / M P.u ≤ pencilLambda G A P.D P.h (conductanceBound G κ) hslow
    rw [hΛeq]
    exact (div_le_div_of_nonneg_right hredBounds.2 (hM P.u).le).trans
      (div_le_div_of_nonneg_left (hred.le.trans hredBounds.2) hml hmassLower)
  have hcoercive (c : FreeVector G P.D) : γ * ‖c‖ ^ 2 ≤
      WithLp.ofLp c ⬝ᵥ (Xmat *ᵥ WithLp.ofLp c) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact ((hbox ε).2 (WithLp.ofLp c)).1
  have hmass := hrelay ε (hε.trans (min_le_right _ _))
  refine ⟨hR, hs, fun v => hM v.val, hrs, k, rfl, heig, hν, hupper, hcoercive, hmass, ?_⟩
  have hslowInv : Xmat⁻¹ P.u P.u = red⁻¹ := by
    change slowBlock G A P.D P.h Xmat⁻¹ = Y⁻¹ at hinvSlow
    calc
      _ = Y⁻¹ u u := congrArg (fun B => B u u) hinvSlow
      _ = red⁻¹ := by
        rw [← det_eq_elem_of_subsingleton Y⁻¹ u, det_nonsing_inv, Ring.inverse_eq_inv,
          det_eq_elem_of_subsingleton Y u, hdiag]
  -- Split the inverse load into the starting coordinate and the relay sum.
  let relayLoad := ∑ v : RelayVertex G A P.D P.h, Xmat⁻¹ P.u v.val * M v.val
  have hsplit : (Xmat⁻¹ *ᵥ M) P.u = 1 / ν + relayLoad := by
    simp only [mulVec, dotProduct]
    rw [← (freeSplit G A P.D P.h).symm.sum_comp, Fintype.sum_sum_type]
    simp only [freeSplit_symm_inl, freeSplit_symm_inr, Fintype.sum_unique]
    rw [huDefault]
    change Xmat⁻¹ P.u P.u * M P.u + relayLoad = _
    rw [hslowInv, show ν = red / M P.u from rfl, one_div, inv_div, div_eq_inv_mul]
  have hentry (v : RelayVertex G A P.D P.h) : |Xmat⁻¹ P.u v.val| ≤ 1 / γ := by
    have hb : ‖Xmat⁻¹‖ ≤ 1 / γ := by
      simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, matrixL2Norm]
        using hinvNorm
    calc
      |Xmat⁻¹ P.u v.val| ≤ ‖Xmat⁻¹‖ := by
        simpa only [Real.norm_eq_abs] using
          Matrix.norm_apply_le_l2_opNorm Xmat⁻¹ P.u v.val
      _ ≤ 1 / γ := hb
  let ρ := relayMassEnvelope G A P.D P.h ε
  have hload : |relayLoad| ≤ (Fintype.card (RelayVertex G A P.D P.h) : ℝ) * (1 / γ * ρ) := by
    calc
      _ ≤ ∑ v : RelayVertex G A P.D P.h, |Xmat⁻¹ P.u v.val * M v.val| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : RelayVertex G A P.D P.h, (1 / γ * ρ) :=
        Finset.sum_le_sum fun v _ => by
          rw [abs_mul, abs_of_pos (hmass v).1]
          exact mul_le_mul (hentry v) (hmass v).2 (hmass v).1.le (div_nonneg zero_le_one hγ.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  let r := ν * relayLoad
  refine ⟨r, ?_, ?_, ?_⟩
  · dsimp only
    obtain ⟨hg, hmdata, _, ha, hb, _⟩ := normalized_data_eq G A P.D P.h (κ ε) ε
    let a := LocalSaddle.energyScale d L.H ε
    let b := LocalSaddle.energyScale d P.h ε
    have hscaled : Xmat = a⁻¹ • groundedLaplacian G P.D (κ ε) := by
      unfold Xmat
      simp_rw [hg]
      simpa only [div_eq_inv_mul] using Interfaces.groundedLaplacian_smul G P.D (κ ε) a⁻¹
    have hraw : groundedLaplacian G P.D (κ ε) = a • Xmat := by
      rw [hscaled, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have hmraw : (fun v : FreeVertex G P.D =>
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) = b • M := by
      funext v
      change _ = b * M v
      rw [show M v = _ from hmdata v, mul_div_cancel₀ _ hb.ne']
    have hXunit : IsUnit Xmat.det :=
      (Network.grounded_laplacian_posDef G P.D hD hne _ (fun z =>
        (inv_pos.mpr (one_pos.trans_le hCκ)).trans_le (hweights ε z).1)).2.2
    have hratio : b / a = Real.exp ((L.H - P.h) / ε) := by
      dsimp only [a, b, LocalSaddle.energyScale]
      rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne',
        ← Real.exp_sub, ← sub_div, neg_sub_neg]
    let := invertibleOfNonzero (show a ≠ 0 from ha.ne')
    rw [hraw, hmraw, Matrix.inv_smul _ _ hXunit, invOf_eq_inv, smul_mulVec, mulVec_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hsplit, ← hratio]
    dsimp only [r]
    field_simp [hν.ne', ha.ne']
  · change |ν * relayLoad| ≤ Λ * _ / γ * ρ
    rw [abs_mul, abs_of_pos hν]
    calc
      _ ≤ Λ * |relayLoad| := mul_le_mul_of_nonneg_right hupper (abs_nonneg _)
      _ ≤ Λ * ((Fintype.card (RelayVertex G A P.D P.h) : ℝ) * (1 / γ * ρ)) :=
        mul_le_mul_of_nonneg_left hload hΛ.le
      _ = _ := by ring
  · intro hcard
    let : IsEmpty (RelayVertex G A P.D P.h) :=
      ⟨fun v => (Finset.card_pos.mpr ⟨v.val, v.property⟩).ne' hcard⟩
    simp only [r, relayLoad, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]

set_option linter.unusedVariables false in
/-- The first min–max value at a single slow start has the comparison and Kron factors. -/
theorem comparison_at_start {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) (N : SaddleNeighborhoods A P.h)
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) :
    let γ := pencilGamma G P.D (conductanceBound G κ)
    let hslow : (slowVertices G A P.D P.h).Nonempty :=
      (by rw [hsingle]; exact Finset.singleton_nonempty _)
    let Λ := pencilLambda G A P.D P.h (conductanceBound G κ) hslow
    let Cr := relayMassConstant G A P.D P.h
    let gap := if (relayVertices G A P.D P.h).Nonempty then
      sInf (relayHeights G A P.D P.h) - P.h else 1
    ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < gap ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
        let Xmat := groundedLaplacian G P.D (fun z =>
          EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε z))
        let rr := relayBlock G A P.D P.h Xmat
        let red := Xmat P.u P.u - (fun v : RelayVertex G A P.D P.h => Xmat P.u v.val) ⬝ᵥ
          (rr⁻¹ *ᵥ fun v : RelayVertex G A P.D P.h => Xmat v.val P.u)
        let M := fun v : FreeVertex G P.D =>
          EyringKramer.Multiwell.Network.normalizedClusterMass A P.h
            (G.vertex_cluster v.val.val v.val.property) ε
        let ν := red / M P.u
        ∃ rA rK : ℝ, minmaxValue A P.D ε 1 =
          Real.exp (-(L.H - P.h) / ε) * ν * (1 + rA) * (1 + rK) ∧
          |rA| ≤ C * Real.exp (-c / ε) ∧ |rK| ≤ Λ / γ * relayMassEnvelope G A P.D P.h ε ∧
          ((relayVertices G A P.D P.h).card = 0 → rK = 0) := by
  classical
  intro γ hslow Λ Cr gap
  obtain ⟨hdepth, hh, hD, hne, _, _⟩ :=
    Analytic.clusterStart_depth_and_targets P hpath hsingle
  obtain ⟨κA, hmA, hcA, hrA, hκA, c, C, εA, hc, hC, hεA, hεA₁, hA⟩ :=
    (Comparison.networkComparison G A P.D P.h hh hD hne hdepth hpath).2 N
  have hκeq := Network.conductance_identification G (fun z => N.box z.val) κA κ hκA hκ
  subst κA
  obtain ⟨εK, hεK, _, hK⟩ := kron_bound G A P.D P.h hh hD hne hdepth N κ hκ hslow
  obtain ⟨εS, _, _, _, hgap, hεS, _, hS⟩ := inverse_mass_reduction P hpath hsingle N κ hκ
  refine ⟨C, c, min εA (min εK εS), hC, hc, hgap, lt_min hεA (lt_min hεK hεS),
    (min_le_left _ _).trans hεA₁, ?_⟩
  intro ε hε Xmat rr red M ν
  have hεKS := hε.trans (min_le_right _ _)
  let kA : Fin (slowVertices G A P.D P.h).card := ⟨0, Finset.card_pos.mpr hslow⟩
  let kf : Fin (Fintype.card (FreeVertex G P.D)) := ⟨0, Fintype.card_pos_iff.mpr ⟨P.u⟩⟩
  obtain ⟨hrelA, hlowA, _⟩ := hA ε (hε.trans (min_le_left _ _)) kA
  obtain ⟨hX, hM, hroots, hR, hsym, hrs, hKε⟩ :=
    hK ε (hεKS.trans (min_le_left _ _))
  obtain ⟨_, _, _, _, k, hk, hν, hνpos, _, _, _, _⟩ :=
    hS ε (hεKS.trans (min_le_right _ _))
  change ν = pencilEigenvalue (kronReduction G A P.D P.h Xmat hR)
    (fun v => M v.val) hsym (fun v => hM v.val) hrs k at hν
  obtain ⟨_, _, hrelK, hKempty⟩ := hKε k kf hk
  rw [← hν] at hrelK hKempty
  obtain ⟨_, _, _, _, _, _, hscale, _⟩ :=
    network_eigenvalue_scale G A P.D P.h hh hD hne N κ hκ ε
  let raw := pencilEigenvalue (groundedLaplacian G P.D (κ ε))
    (fun v : FreeVertex G P.D => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    (hcA ε) (hmA ε) (hrA ε) kf
  let normalized := pencilEigenvalue Xmat M hX hM hroots kf
  have hraw : 0 < raw := (mul_pos (inv_pos.mpr hC) (Real.exp_pos _)).trans_le hlowA
  have hrawScale : raw = Real.exp (-(L.H - P.h) / ε) * normalized := hscale kf
  let rA := minmaxValue A P.D ε 1 / raw - 1
  let rK := normalized / ν - 1
  refine ⟨rA, rK, ?_, hrelA, ?_, ?_⟩
  · have hAeq : raw * (1 + rA) = minmaxValue A P.D ε 1 := by
      dsimp only [rA]
      rw [add_comm 1, sub_add_cancel, mul_div_cancel₀ _ hraw.ne']
    have hKeq : ν * (1 + rK) = normalized := by
      dsimp only [rK]
      rw [add_comm 1, sub_add_cancel, mul_div_cancel₀ _ hνpos.ne']
    rw [← hAeq, hrawScale, ← hKeq]
    ring
  · rw [div_mul_eq_mul_div]
    exact hrelK
  · intro hcard
    have hnoRelay : ¬ (relayVertices G A P.D P.h).Nonempty :=
      fun hrelay => (Finset.card_pos.mpr hrelay).ne' hcard
    have hnormalized : normalized = ν := hKempty hnoRelay
    dsimp only [rK]
    rw [hnormalized, div_self hνpos.ne', sub_self]

/-- The absorbing set is a minimum-ball target, and there is a family `T` giving, for
every `0 < ε ≤ 1`, the least nonnegative classical solution of the exterior Poisson
problem with zero data on that target. For each compact subset `K` of the unique slow
cluster, there are `C, c > 0` and `ε₀ ∈ (0, 1]` such that
`|λ₁(ε) * T ε x - 1| ≤ C * exp (-c / ε)` for every `x ∈ K` and `0 < ε ≤ ε₀`. -/
theorem oneSlowWell {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) :
  let B := absorbingSet P
  ∃ (hB : IsMinimumBallTarget U B)
      (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
          |minmaxValue A P.D ε 1 * T ε x - 1| ≤ C * Real.exp (-c / ε) := by
  classical
  obtain ⟨⟨N⟩, _, hnetwork⟩ := meanTime_network P
  obtain ⟨κ, _, T, hκ, hT, _, _⟩ := hnetwork N
  obtain ⟨hB⟩ := Analytic.absorbingSet_target P |>.2
  refine ⟨hB, T, hT, ?_⟩
  let S := fun ε : Noise => ((groundedLaplacian G P.D (κ ε))⁻¹ *ᵥ
    fun v : FreeVertex G P.D =>
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
  obtain ⟨hSpos, htime⟩ := analytic_network_input P hpath hsingle hB N T hT κ hκ
  obtain ⟨CA, cA, εA, hCA, hcA, _, hεA, hεAone, hminmax⟩ :=
    comparison_at_start P hpath hsingle N κ hκ
  obtain ⟨εS, hγ, hΛ, hCr, hgap, hεS, _, hload⟩ :=
    inverse_mass_reduction P hpath hsingle N κ hκ
  let hslow : (slowVertices G A P.D P.h).Nonempty :=
    hsingle ▸ Finset.singleton_nonempty P.u
  let Λ := pencilLambda G A P.D P.h (conductanceBound G κ) hslow
  let γ := pencilGamma G P.D (conductanceBound G κ)
  let Cr := relayMassConstant G A P.D P.h
  let gap := if (relayVertices G A P.D P.h).Nonempty then
    sInf (relayHeights G A P.D P.h) - P.h else 1
  let RK := Λ / γ
  let RS := Λ * (Fintype.card (RelayVertex G A P.D P.h) : ℝ) / γ
  have hRK : 0 ≤ RK := div_nonneg hΛ.le hγ.le
  have hRS : 0 ≤ RS := div_nonneg (mul_nonneg hΛ.le (Nat.cast_nonneg _)) hγ.le
  have henvelope (ε : Noise) :
      relayMassEnvelope G A P.D P.h ε ≤ Cr * Real.exp (-gap / ε) := by
    by_cases hr : (relayVertices G A P.D P.h).Nonempty
    · dsimp only [gap]
      rw [relayMassEnvelope, ite_eq_left hr, ite_eq_left hr]
    · rw [relayMassEnvelope, ite_eq_right hr]
      exact mul_nonneg hCr (Real.exp_pos _).le
  intro K hK hKu
  obtain ⟨CT, cT, εT, _, hcT, hεT, _, htimeK⟩ := htime K hK hKu
  let c := min cA (min gap cT)
  let B := max CA (max (RK * Cr) (max (RS * Cr) CT))
  have hBA : CA ≤ B := le_max_left _ _
  have hBK : RK * Cr ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBS : RS * Cr ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBT : CT ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBpos : 0 < B := hCA.trans_le hBA
  let D := B * (2 + B)
  have hDpos : 0 < D := mul_pos hBpos (by positivity)
  refine ⟨D * (2 + D), c, min εA (min εS εT), mul_pos hDpos (by positivity),
    lt_min hcA (lt_min hgap hcT), lt_min hεA (lt_min hεS hεT),
    (min_le_left _ _).trans hεAone, ?_⟩
  intro ε hε x hx
  have hεST := hε.trans (min_le_right _ _)
  obtain ⟨rA, rK, hminmaxEq, hrA, hrK, _⟩ := hminmax ε (hε.trans (min_le_left _ _))
  obtain ⟨_, _, _, _, _, _, _, hνpos, _, _, _, rS, hloadEq, hrS, _⟩ :=
    hload ε (hεST.trans (min_le_left _ _))
  let Δ := (L.H - P.h) / (ε : ℝ)
  have hreduced : ∃ ν : ℝ, 0 < ν ∧
      minmaxValue A P.D ε 1 = Real.exp (-Δ) * ν * (1 + rA) * (1 + rK) ∧
      S ε = Real.exp Δ * (1 + rS) / ν := by
    rw [show -Δ = -(L.H - P.h) / ε from (neg_div _ _).symm]
    exact ⟨_, hνpos, hminmaxEq, hloadEq⟩
  obtain ⟨ν, hν, hminmaxEq, hS⟩ := hreduced
  let rT := T ε x / S ε - 1
  have hrT : |rT| ≤ CT * Real.exp (-cT / ε) := htimeK ε (hεST.trans (min_le_right _ _)) x hx
  have hTeq : T ε x = (1 + rT) * S ε := by
    dsimp only [rT]
    rw [add_comm 1, sub_add_cancel, div_mul_cancel₀ _ (hSpos ε).ne']
  -- The reciprocal spectral and time scales cancel at the common reduced eigenvalue.
  have hscale :
      Real.exp (-Δ) * ν * (Real.exp Δ * (1 + rS) / ν) = 1 + rS := by
    rw [Real.exp_neg]
    field_simp [hν.ne', (Real.exp_pos _).ne']
  have hprod :
      minmaxValue A P.D ε 1 * T ε x = ((1 + rA) * (1 + rK)) * ((1 + rS) * (1 + rT)) := by
    calc
      _ = (Real.exp (-Δ) * ν * (Real.exp Δ * (1 + rS) / ν)) *
          ((1 + rA) * (1 + rK) * (1 + rT)) := by
        rw [hTeq, hminmaxEq, hS]
        ring
      _ = _ := by
        rw [hscale]
        ring
  let t := Real.exp (-c / ε)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (lt_min hcA (lt_min hgap hcT)).le) ε.property.1.le)
  have widen {a b : ℝ} (haB : a ≤ B) (hcb : c ≤ b) :
      a * Real.exp (-b / ε) ≤ B * t :=
    mul_le_mul haB (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hcb) ε.property.1.le)) (Real.exp_pos _).le hBpos.le
  have relayError {R r : ℝ} (hR : 0 ≤ R) (hRB : R * Cr ≤ B)
      (hr : |r| ≤ R * relayMassEnvelope G A P.D P.h ε) : |r| ≤ B * t := calc
    _ ≤ R * relayMassEnvelope G A P.D P.h ε := hr
    _ ≤ R * (Cr * Real.exp (-gap / ε)) := mul_le_mul_of_nonneg_left (henvelope ε) hR
    _ = (R * Cr) * Real.exp (-gap / ε) := (mul_assoc _ _ _).symm
    _ ≤ B * t := widen hRB ((min_le_right _ _).trans (min_le_left _ _))
  have hrA' : |rA| ≤ B * t := hrA.trans (widen hBA (min_le_left _ _))
  have hrK' : |rK| ≤ B * t := relayError hRK hBK hrK
  have hrS' : |rS| ≤ B * t := relayError hRS hBS hrS
  have hrT' : |rT| ≤ B * t :=
    hrT.trans (widen hBT ((min_le_right _ _).trans (min_le_right _ _)))
  have pairBound {M a b : ℝ} (hM : 0 ≤ M) (ha : |a - 1| ≤ M * t) (hb : |b - 1| ≤ M * t) :
      |a * b - 1| ≤ (M * (2 + M)) * t := by
    have h := TauCeti.abs_mul_sub_mul_self_le ha hb zero_le_one (by rw [one_mul, mul_one])
    calc
      _ ≤ M * t * (2 + M * t) := by simpa only [mul_one] using h
      _ ≤ M * t * (2 + M) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_of_le_one_right hM ht₁)) (mul_nonneg hM ht)
      _ = (M * (2 + M)) * t := mul_right_comm _ _ _
  have factorError {r : ℝ} (hr : |r| ≤ B * t) : |1 + r - 1| ≤ B * t := by
    simpa only [add_sub_cancel_left] using hr
  rw [hprod]
  exact pairBound hDpos.le
    (pairBound hBpos.le (factorError hrA') (factorError hrK'))
    (pairBound hBpos.le (factorError hrS') (factorError hrT'))

end EyringKramer.Multiwell.Spectral.OneSlowWell

end
