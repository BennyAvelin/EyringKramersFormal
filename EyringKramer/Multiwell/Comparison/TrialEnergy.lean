/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.Trial
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
import EyringKramer.Multiwell.Comparison.TrialEstimates
import EyringKramer.Multiwell.Comparison.TrialSupport
import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.Collar
import EyringKramer.Multiwell.LocalSaddle.ConductanceExpansion
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.FrameTransport
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Poisson.Sobolev
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Glued trial energy and the trial gradient remainder -/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

local notation "X[" d "]" => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L} {h : ℝ}

private theorem trial_classical_weak {f : X[d] → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsWeakGradient f (gradient f) :=
  Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hf.of_le (by simp)).contDiffOn)

private theorem trial_energy_of_gap (ε : Ioc (0 : ℝ) 1) {f : X[d] → X[d]}
    {K : Set X[d]} (hK : IsCompact K) (hf : Continuous f) {M a : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ M) (hs : tsupport f ⊆ K)
    (hgap : tsupport f ⊆ {x | L.H + a ≤ U.U x}) :
    gibbsEnergy U.U ε f f ≤ (M ^ 2 * volume.real K) * Real.exp (-(L.H + a) / ε) := by
  let E := Real.exp (-(L.H + a) / ε)
  rw [gibbsEnergy]
  simp only [real_inner_self_eq_norm_sq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), norm_zero, zero_pow (by decide)])]
  rw [gibbs_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
    (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hK.measurableSet]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
  have hi : IntegrableOn (fun x => gibbsDensity U.U ε x * ‖f x‖ ^ 2) K :=
    ((continuous_gibbsDensity U.smooth.continuous ε).mul
      (hf.norm.pow 2)).continuousOn.integrableOn_compact hK
  have hm := setIntegral_mono_on hi
    (integrableOn_const (C := E * M ^ 2) hK.measure_lt_top.ne) hK.measurableSet
    (fun x _ => show gibbsDensity U.U ε x * ‖f x‖ ^ 2 ≤ E * M ^ 2 from by
      by_cases hx : x ∈ tsupport f
      · have he : gibbsDensity U.U ε x ≤ E := Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (hgap hx)) ε.property.1.le)
        exact mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
          (sq_nonneg _) (Real.exp_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow (by decide), mul_zero]
        exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  calc
    _ ≤ (ε : ℝ) * (∫ _ in K, E * M ^ 2 ∂volume) :=
      mul_le_mul_of_nonneg_left hm ε.property.1.le
    _ ≤ 1 * (∫ _ in K, E * M ^ 2 ∂volume) :=
      mul_le_mul_of_nonneg_right ε.property.2 (integral_nonneg fun _ => by positivity)
    _ = _ := by simp only [setIntegral_const, smul_eq_mul, E]; ring

private theorem trial_energy_sum {ι : Type*} [Fintype ι] (ε : Ioc (0 : ℝ) 1)
    (v : ι → X[d] → X[d]) (hv : ∀ i, MemLp (v i) 2 (gibbs U.U ε)) :
    gibbsEnergy U.U ε (fun x => ∑ i, v i x) (fun x => ∑ i, v i x) ≤
      (Fintype.card ι : ℝ) * ∑ i, gibbsEnergy U.U ε (v i) (v i) := by
  classical
  have hsum : MemLp (fun x => ∑ i, v i x) 2 (gibbs U.U ε) :=
    memLp_finsetSum Finset.univ fun i _ => hv i
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
  have hi := integral_mono hsum.norm.integrable_sq
    ((integrable_finsetSum _ fun i _ => (hv i).norm.integrable_sq).const_mul
      (Fintype.card ι : ℝ)) fun x =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i x‖)))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hv i).norm.integrable_sq)] at hi
  calc
    _ ≤ (ε : ℝ) * ((Fintype.card ι : ℝ) * ∑ i, ∫ x, ‖v i x‖ ^ 2 ∂gibbs U.U ε) :=
      mul_le_mul_of_nonneg_left hi ε.property.1.le
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem trial_gradient_cutoff_zero {z : HeightSaddle L} (N : SaddleBox z)
    {χ : X[d] → ℝ} (hχ : LocalSaddle.IsBoxCutoff N χ) {x : X[d]}
    (hx : x ∉ LocalSaddle.collar N) : gradient χ x = 0 := by
  by_cases hdom : x ∈ N.domain
  · have hg : (saddleQuadratics z x).1 < N.r := by
      by_contra! hle
      exact hx ⟨hdom, Or.inl hle⟩
    have hj : (saddleQuadratics z x).2 < N.r / 4 := by
      by_contra! hle
      exact hx ⟨hdom, Or.inr hle⟩
    have hone := hχ.2.2.2.2.1 x (by linarith [N.radius_pos]) (by linarith [N.radius_pos])
    have hmax : IsMaxOn χ univ x := fun y _ => hone ▸ (hχ.2.1 y).2
    rw [gradient, (hmax.isLocalMax univ_mem).fderiv_eq_zero, map_zero]
  · exact TauCeti.gradient_of_notMem_tsupport (fun hx => hdom (hχ.2.2.1 hx))

private theorem trial_collar_energy (ε : Ioc (0 : ℝ) 1) {z : HeightSaddle L}
    (N : SaddleBox z) {χ : X[d] → ℝ} (hχ : LocalSaddle.IsBoxCutoff N χ)
    {w : X[d] → ℝ} (hw : MemLp w 2 volume) {a M : ℝ} (ha : |a| ≤ 1)
    (hbound : ∀ x, ‖gradient χ x‖ ≤ M) :
    let v := fun x => (a * w x) • gradient χ x
    MemLp v 2 (gibbs U.U ε) ∧
      gibbsEnergy U.U ε v v ≤ M ^ 2 * (∫ x in LocalSaddle.collar N, |w x| ^ 2 ∂gibbs U.U ε) := by
  intro v
  have hww := memLp_two_gibbs_of_volume (U := U) ε hw
  have hχc := (hχ.1.of_le (by simp) : ContDiff ℝ 1 χ).continuous_gradient one_ne_zero
  have hχlp := hχc.memLp_top_of_hasCompactSupport hχ.2.2.2.1.gradient (gibbs U.U ε)
  have hv : MemLp v 2 (gibbs U.U ε) := (hww.const_smul a).smul hχlp
  refine ⟨hv, ?_⟩
  have hi : (∫ x in LocalSaddle.collar N, ‖v x‖ ^ 2 ∂gibbs U.U ε) ≤
      ∫ x in LocalSaddle.collar N, M ^ 2 * |w x| ^ 2 ∂gibbs U.U ε := by
    apply integral_mono hv.norm.integrable_sq.integrableOn
    · simpa only [Real.norm_eq_abs] using
        ((hww.restrict (LocalSaddle.collar N)).norm.integrable_sq.const_mul (M ^ 2))
    · intro x
      have hnorm : ‖v x‖ ≤ M * |w x| := by
        simp only [v, norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ (1 * |w x|) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (hbound x)
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [integral_const_mul] at hi
  rw [gibbsEnergy]
  simp only [real_inner_self_eq_norm_sq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := LocalSaddle.collar N)
    (fun x hx => by simp only [v, trial_gradient_cutoff_zero N hχ hx, smul_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0)])]
  have hnonneg : 0 ≤ M ^ 2 * ∫ x in LocalSaddle.collar N, |w x| ^ 2 ∂gibbs U.U ε :=
    mul_nonneg (sq_nonneg M) (integral_nonneg fun _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hi ε.property.1.le).trans
    (by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right ε.property.2 hnonneg))

private theorem trial_gradient_formula [Fintype (HeightSaddle L)]
    (N : SaddleNeighborhoods A h) (G : ClusterGraph L) (B : ClusterBumps N)
    (χ : HeightSaddle L → X[d] → ℝ) (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (c : ↥G.V → ℝ) (q : ↥G.E → X[d] → ℝ) (g : ↥G.E → X[d] → X[d])
    (hq : ∀ e : ↥G.E, IsWeakGradient (fun x => orientProfile G e.val (q e x))
      (fun x => orientGradient G e.val (g e x))) :
    IsWeakGradient (gluedTrial N B G c χ q)
      (fun x => (∑ e : ↥G.E, (χ e.val x * clusterDifference G c e.val) •
        orientGradient G e.val (g e x)) +
        ((1 - ∑ z : HeightSaddle L, χ z x) • gradient (exteriorLift B G c) x +
        ∑ z : HeightSaddle L,
          (boxInterpolation G c q z x - exteriorLift B G c x) • gradient (χ z) x)) := by
  classical
  let F := exteriorLift B G c
  let Q := boxInterpolation G c q
  let j (z : HeightSaddle L) (x : X[d]) : X[d] := if hz : z ∈ G.E then
    clusterDifference G c z • orientGradient G z (g ⟨z, hz⟩ x) else 0
  have hF := trial_classical_weak (exteriorLift_contDiff B G c)
  have hQ (z : HeightSaddle L) : IsWeakGradient (Q z) (j z) := by
    have ht := trial_classical_weak
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : X[d] => clusterValue G c (G.tail z)))
    have ht0 : gradient (fun _ : X[d] => clusterValue G c (G.tail z)) = 0 :=
      funext fun _ => gradient_fun_const _ _
    rw [ht0] at ht
    by_cases hz : z ∈ G.E
    · have hval : Q z = (fun _ => clusterValue G c (G.tail z)) +
          clusterDifference G c z • (fun x => orientProfile G z (q ⟨z, hz⟩ x)) := by
        funext x
        simp only [Q, boxInterpolation, dite_eq_left hz, localInterpolation,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hgrad : j z = 0 +
          clusterDifference G c z • (fun x => orientGradient G z (g ⟨z, hz⟩ x)) := by
        funext x
        simp only [j, dite_eq_left hz, zero_add, Pi.smul_apply]
      rw [hval, hgrad]
      exact ht.add ((hq ⟨z, hz⟩).const_smul (clusterDifference G c z))
    · have hval : Q z = fun _ => clusterValue G c (G.tail z) := by
        funext x
        simp only [Q, boxInterpolation, dite_eq_right hz]
      have hgrad : j z = 0 := by
        funext x
        simp only [j, dite_eq_right hz, Pi.zero_apply]
      rwa [hval, hgrad]
  let P (z : HeightSaddle L) (x : X[d]) := χ z x * (Q z x - F x)
  let D (z : HeightSaddle L) (x : X[d]) :=
    χ z x • (j z x - gradient F x) + (Q z x - F x) • gradient (χ z) x
  have hP (z : HeightSaddle L) : IsWeakGradient (P z) (D z) := by
    apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    simpa only [P, D, smul_eq_mul, Pi.sub_apply] using
      (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp ((hQ z).sub hF)
        ).contDiff_smul_gradient (hχ z).1
  have hsum (s : Finset (HeightSaddle L)) : IsWeakGradient
      (fun x => ∑ z ∈ s, P z x) (fun x => ∑ z ∈ s, D z x) := by
    induction s using Finset.induction_on with
    | empty => exact isWeakGradient_zero
    | @insert z s hz ih =>
      simp only [Finset.sum_insert hz]
      exact (hP z).add ih
  have hpatch (z : HeightSaddle L) (x : X[d]) : (N.box z).domain.indicator (P z) x = P z x := by
    by_cases hx : x ∈ (N.box z).domain
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [P, image_eq_zero_of_notMem_tsupport (fun hy => hx ((hχ z).2.2.1 hy)), zero_mul]
  have htrial : gluedTrial N B G c χ q = F + (fun x => ∑ z, P z x) := by
    funext x
    change F x + ∑ᶠ z : HeightSaddle L, (N.box z).domain.indicator (P z) x = _
    simp only [hpatch, finsum_eq_sum_of_fintype, Pi.add_apply]
  have hactive (x : X[d]) : (∑ z : HeightSaddle L, χ z x • j z x) =
      ∑ e : ↥G.E, (χ e.val x * clusterDifference G c e.val) •
        orientGradient G e.val (g e x) := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G.E)]
    have hzero : (∑ z ∈ Finset.univ.filter (fun z => z ∉ G.E), χ z x • j z x) = 0 :=
      Finset.sum_eq_zero fun z hz => by
        simp only [j, dite_eq_right (Finset.mem_filter.mp hz).2, smul_zero]
    rw [hzero, add_zero, Finset.sum_subtype (p := (· ∈ G.E)) _ (fun z => by simp)]
    exact Finset.sum_congr rfl fun e _ => by simp only [j, dite_eq_left e.property, smul_smul]
  rw [htrial]
  convert hF.add (hsum Finset.univ) using 1
  funext x
  simp only [Pi.add_apply, D, smul_sub, sub_smul, one_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hactive, Finset.sum_smul]
  abel

private theorem trial_exterior_bound [Fintype (HeightSaddle L)]
    {N : SaddleNeighborhoods A h} (G : ClusterGraph L) (B : ClusterBumps N)
    (χ : HeightSaddle L → X[d] → ℝ) (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∃ (K : Set X[d]) (M : ℝ), IsCompact K ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) →
      let F := fun x => (1 - ∑ z : HeightSaddle L, χ z x) • gradient (exteriorLift B G c) x
      tsupport F ⊆ K ∧ ∀ x, ‖F x‖ ≤ M := by
  classical
  let b (v : ↥G.V) := gradient (B.bump v.val)
  have hb (v : ↥G.V) : HasCompactSupport (b v) :=
    (B.compact v.val (G.vertex_cluster _ v.property)).gradient
  have hbc (v : ↥G.V) : Continuous (b v) :=
    (((B.smooth v.val (G.vertex_cluster _ v.property)).of_le (by simp) :
      ContDiff ℝ 1 (B.bump v.val))).continuous_gradient one_ne_zero
  choose M hMb using fun v => (hb v).exists_bound_of_continuous (hbc v)
  let K := ⋃ v : ↥G.V, tsupport (b v)
  have hK : IsCompact K := isCompact_iUnion hb
  refine ⟨K, (1 + (Fintype.card (HeightSaddle L) : ℝ)) * ∑ v, M v, hK, ?_⟩
  intro c hc F
  have hgrad (x : X[d]) : gradient (exteriorLift B G c) x = ∑ v : ↥G.V, c v • b v x := by
    change gradient (fun y => ∑ v : ↥G.V, c v * B.bump v.val y) x = _
    have hd (v : ↥G.V) := (B.smooth v.val (G.vertex_cluster _ v.property)).differentiable
      (by simp) x
    rw [gradient, fderiv_fun_sum (fun v _ => (hd v).const_mul (c v)), map_sum]
    simp only [fderiv_const_mul (hd _), map_smul, b, gradient]
  refine ⟨closure_minimal (fun x hx => ?_) hK.isClosed, fun x => ?_⟩
  · by_contra hn
    have hz (v : ↥G.V) : b v x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hv => hn (mem_iUnion.mpr ⟨v, hv⟩))
    exact hx (by simp only [F, hgrad, hz, smul_zero, Finset.sum_const_zero])
  · have hs : (0 : ℝ) ≤ ∑ z : HeightSaddle L, χ z x :=
      Finset.sum_nonneg fun z _ => ((hχ z).2.1 x).1
    have ht : (∑ z : HeightSaddle L, χ z x) ≤ (Fintype.card (HeightSaddle L) : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using
        (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => ((hχ z).2.1 x).2)
    have hcard : (0 : ℝ) ≤ Fintype.card (HeightSaddle L) := Nat.cast_nonneg _
    have ha : |1 - ∑ z : HeightSaddle L, χ z x| ≤ 1 + (Fintype.card (HeightSaddle L) : ℝ) :=
      abs_le.mpr ⟨by linarith only [ht], by linarith only [hs, hcard]⟩
    simp only [F, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ha ?_ (norm_nonneg _) (by positivity)
    rw [hgrad]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc v).1]
    simpa only [one_mul] using mul_le_mul (hc v).2 (hMb v x) (norm_nonneg _) zero_le_one

private theorem trial_clusterDifference_abs_le_one (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (hc : ∀ v, c v ∈ Icc 0 1) (z : HeightSaddle L) :
    |clusterDifference G c z| ≤ 1 := by
  simpa only [Real.dist_eq, clusterDifference] using Real.dist_le_of_mem_Icc_01
    (clusterValue_mem_Icc G c hc (G.head z)) (clusterValue_mem_Icc G c hc (G.tail z))

private theorem trial_clusterDifference_sq_le_one (G : ClusterGraph L) (c : ↥G.V → ℝ)
    (hc : ∀ v, c v ∈ Icc 0 1) (z : HeightSaddle L) :
    clusterDifference G c z ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (trial_clusterDifference_abs_le_one G c hc z)

private theorem trial_attains_minimum {z : HeightSaddle L} (N : SaddleBox z)
    (ε : Ioc (0 : ℝ) 1) {gw : X[d] → X[d]} {k : ℝ}
    (hk : IsSaddleConductance N ε k) :
    let E := fun g : X[d] → X[d] =>
      gibbsEnergyOn U.U ε N.domain
        (fun x => gradient (LocalSaddle.lifting N) x + g x)
        (fun x => gradient (LocalSaddle.lifting N) x + g x)
    E gw = k → ∀ w g, LocalSaddle.MemVariation N w g → E gw ≤ E g := by
  intro E heq
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class N
  exact fun w g hw => heq.trans_le (((hconductance ε k).mp hk).2 w g hw)

private theorem trial_lifting_range (G : ClusterGraph L) (c : ↥G.V → ℝ)
    {z : HeightSaddle L} (N : SaddleBox z) (x : X[d])
    (ht : clusterValue G c (G.tail z) ∈ Icc 0 1)
    (hh : clusterValue G c (G.head z) ∈ Icc 0 1) :
    localInterpolation G c z (LocalSaddle.lifting N) x ∈ Icc 0 1 := by
  have hp : LocalSaddle.lifting N x ∈ Icc 0 1 := N.bounds _
  have ho : orientProfile G z (LocalSaddle.lifting N x) ∈ Icc 0 1 := by
    unfold orientProfile
    split
    · exact hp
    · exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  simpa only [AffineMap.lineMap_apply_ring', mul_comm (orientProfile G z _), add_comm,
    localInterpolation, clusterDifference] using
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).lineMap_mem ht hh ho

private theorem trial_weakGradient_ae_eq (ε : Ioc (0 : ℝ) 1)
    {u : X[d] → ℝ} {g₁ g₂ : X[d] → X[d]}
    (h₁ : IsWeakGradient u g₁) (h₂ : IsWeakGradient u g₂) :
    g₁ =ᵐ[gibbs U.U ε] g₂ := by
  have heq := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp h₁).ae_eq
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp h₂)
  rw [Opens.coe_top, Measure.restrict_univ] at heq
  exact gibbs_absolutelyContinuous U.U ε
    (heq.mono fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx)

/-- The oriented local gradients give the trial gradient up to an exponentially small field. -/
theorem glued_trial_gradient_remainder {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (B : ClusterBumps N) (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) →
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ∀ (w : ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
        (gw : ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ↥G.E → ℝ),
      (∀ e : ↥G.E, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
        IsSaddleConductance (N.box e.val) ε (k e) ∧
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = k e) →
      let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
      let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
      ∃ b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        MemWeightedH1 U.U ε (gluedTrial N B G c χ qz)
          (fun x => (fun x => ∑ e : ↥G.E, (χ e.val x * clusterDifference G c e.val) •
            orientGradient G e.val (gz e x)) x + b x) ∧
        gibbsEnergy U.U ε b b ≤ C * Real.exp (-(L.H + δ) / ε) := by
  classical
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Fintype (HeightSaddle L) := hfinite.fintype
  obtain ⟨a, ha, hagap⟩ := exterior_lift_gradient_gap N G B χ hχ
  obtain ⟨s, hs, hsgap⟩ := local_lifting_matches_exterior_lift N G B χ hχ
  obtain ⟨K, M, hK, hKM⟩ := trial_exterior_bound G B χ hχ
  have hχc (z : HeightSaddle L) : Continuous (gradient (χ z)) :=
    ((hχ z).1.of_le (by simp) : ContDiff ℝ 1 (χ z)).continuous_gradient one_ne_zero
  have hχK (z : HeightSaddle L) : HasCompactSupport (gradient (χ z)) :=
    (hχ z).2.2.2.1.gradient
  choose D hDb using fun z => (hχK z).exists_bound_of_continuous (hχc z)
  choose C₁ σ hC₁ hσ hcollar using fun e : ↥G.E => LocalSaddle.collar_estimate (N.box e.val)
  -- Index the exterior term, the smooth mismatches, and the active-edge variations together.
  let ι := Option (HeightSaddle L ⊕ ↥G.E)
  let rate : ι → ℝ := Option.elim' a (Sum.elim (fun _ => s) σ)
  let cost : ι → ℝ := Option.elim' (M ^ 2 * volume.real K) (Sum.elim
    (fun z => D z ^ 2 * volume.real (tsupport (gradient (χ z))))
    (fun e => D e.val ^ 2 * C₁ e))
  let S := Finset.univ.image rate
  have hS : S.Nonempty := ⟨rate none, Finset.mem_image_of_mem rate (Finset.mem_univ none)⟩
  let δ := S.min' hS
  have hδle (i : ι) : δ ≤ rate i :=
    S.min'_le _ (Finset.mem_image_of_mem rate (Finset.mem_univ i))
  have hδ : 0 < δ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.min'_mem hS)
    change 0 < S.min' hS
    rw [← hi]
    rcases i with _ | (z | e)
    · exact ha
    · exact hs
    · exact hσ e
  have hcost (i : ι) : 0 ≤ cost i := by
    rcases i with _ | (z | e)
    · exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    · exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    · exact mul_nonneg (sq_nonneg _) (hC₁ e).le
  let C := (Fintype.card ι : ℝ) * (∑ i, cost i) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hcost i)) zero_lt_one
  refine ⟨C, δ, 1, hC, hδ, zero_lt_one, ?_⟩
  intro c hc ε _ w gw k hw qz gz
  have hvalue := clusterValue_mem_Icc G c hc
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  let F := exteriorLift B G c
  let p (z : HeightSaddle L) := if z ∈ G.E then
    localInterpolation G c z (LocalSaddle.lifting (N.box z))
    else fun _ => clusterValue G c (G.tail z)
  let exterior (x : X[d]) := (1 - ∑ z : HeightSaddle L, χ z x) • gradient F x
  let mismatch (z : HeightSaddle L) (x : X[d]) := (p z x - F x) • gradient (χ z) x
  let coefficient (e : ↥G.E) := clusterDifference G c e.val * (G.orientation e.val).val
  let variation (e : ↥G.E) (x : X[d]) := (coefficient e * w e x) • gradient (χ e.val) x
  let field : ι → X[d] → X[d] := Option.elim' exterior (Sum.elim mismatch variation)
  have hF := exteriorLift_contDiff B G c
  have hexterior : Continuous exterior := by
    dsimp only [exterior]
    exact (continuous_const.sub (continuous_finsetSum _ (fun z _ => (hχ z).1.continuous))).smul
      ((hF.of_le (by simp) : ContDiff ℝ 1 F).continuous_gradient one_ne_zero)
  have hmismatch (z : HeightSaddle L) : Continuous (mismatch z) := by
    have hl : Continuous (LocalSaddle.lifting (N.box z)) := by
      unfold LocalSaddle.lifting
      exact (N.box z).smooth.continuous.comp ((continuous_id.sub continuous_const).inner
        continuous_const)
    have hp : Continuous (p z) := by
      unfold p
      split
      · unfold localInterpolation orientProfile
        split <;> fun_prop
      · exact continuous_const
    exact (hp.sub hF.continuous).smul (hχc z)
  obtain ⟨heK, heM⟩ := hKM c hc
  have hegap : tsupport exterior ⊆ {x | L.H + a ≤ U.U x} := by
    simpa only [exterior, finsum_eq_sum_of_fintype] using (hagap c hc).2
  have hmK (z : HeightSaddle L) : tsupport (mismatch z) ⊆ tsupport (gradient (χ z)) :=
    tsupport_smul_subset_right _ _
  have hmD (z : HeightSaddle L) (x : X[d]) : ‖mismatch z x‖ ≤ D z := by
    have hp : p z x ∈ Icc 0 1 := by
      by_cases hz : z ∈ G.E
      · simpa only [p, ite_eq_left hz] using
          trial_lifting_range G c (N.box z) x (hvalue (G.tail z)) (hvalue (G.head z))
      · simpa only [p, ite_eq_right hz] using hvalue (G.tail z)
    have hx := exteriorLift_mem_Icc B G c hc x
    have habs : |p z x - F x| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hp.1, hx.2], by linarith only [hp.2, hx.1]⟩
    simpa only [mismatch, norm_smul, Real.norm_eq_abs, one_mul] using
      mul_le_mul habs (hDb z x) (norm_nonneg _) zero_le_one
  have hv (e : ↥G.E) : MemLp (variation e) 2 μ ∧ gibbsEnergy U.U ε (variation e) (variation e) ≤
      (D e.val ^ 2 * C₁ e) * Real.exp (-(L.H + σ e) / ε) := by
    have hdiff := trial_clusterDifference_abs_le_one G c hc e.val
    have hcoeff : |coefficient e| ≤ 1 := by
      rcases (G.orientation e.val).property with hs | hs <;>
        simpa only [coefficient, hs, mul_one, mul_neg, abs_neg] using hdiff
    have hfield := trial_collar_energy ε (N.box e.val) (hχ e.val) (hw e).1.2.1
      hcoeff (hDb e.val)
    have hcest := hcollar e ε (w e) (gw e) (hw e).1
      (trial_attains_minimum (N.box e.val) ε (hw e).2.1 (hw e).2.2)
    have henergy : 0 ≤ gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box e.val))
        (gz e) (gz e) := by
      simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
      exact mul_nonneg ε.property.1.le (integral_nonneg fun _ => sq_nonneg _)
    have hcollar' := (le_add_of_nonneg_right henergy).trans hcest
    refine ⟨hfield.1, hfield.2.trans ?_⟩
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcollar' (sq_nonneg (D e.val))
  have hfield (i : ι) : MemLp (field i) 2 μ ∧
      gibbsEnergy U.U ε (field i) (field i) ≤ cost i * Real.exp (-(L.H + rate i) / ε) := by
    rcases i with _ | (z | e)
    · exact ⟨hexterior.memLp_of_hasCompactSupport
          (hK.of_isClosed_subset (isClosed_tsupport _) heK),
        trial_energy_of_gap ε hK hexterior heM heK hegap⟩
    · exact ⟨(hmismatch z).memLp_of_hasCompactSupport
          ((hχK z).of_isClosed_subset (isClosed_tsupport _) (hmK z)),
        trial_energy_of_gap ε (hχK z) (hmismatch z) (hmD z) (hmK z) (hsgap c hc z).2⟩
    · exact hv e
  let b (x : X[d]) := ∑ i, field i x
  refine ⟨b, ?_, ?_⟩
  · have hq (e : ↥G.E) := (oriented_interpolation_energy e.val (N.box e.val) c ε
      (w e) (gw e) (k e) (hw e)).1
    have hweak := trial_gradient_formula N G B χ hχ c qz gz hq
    have hb (x : X[d]) : b x = exterior x + ∑ z : HeightSaddle L,
        (boxInterpolation G c qz z x - F x) • gradient (χ z) x := by
      change (∑ i : Option (HeightSaddle L ⊕ ↥G.E), field i x) = _
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      change exterior x + ((∑ z, mismatch z x) + ∑ e, variation e x) = _
      congr 1
      let v (z : HeightSaddle L) := if hz : z ∈ G.E then variation ⟨z, hz⟩ x else 0
      have hvsum : (∑ e : ↥G.E, variation e x) = ∑ z : HeightSaddle L, v z := by
        calc
          _ = ∑ e : ↥G.E, v e.val := Finset.sum_congr rfl fun e _ => by
            simp only [v, dite_eq_left e.property]
          _ = ∑ z ∈ Finset.univ.filter (· ∈ G.E), v z :=
            (Finset.sum_subtype (p := (· ∈ G.E)) _ (fun z => by simp) v).symm
          _ = _ := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun z _ => by by_cases hz : z ∈ G.E <;> simp [v, hz]
      rw [hvsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ G.E
      · rcases (G.orientation z).property with ho | ho <;>
          simp only [v, mismatch, p, boxInterpolation, hz, ite_true, dite_eq_left, variation,
            coefficient, qz, localInterpolation, orientProfile, ho, mul_one, mul_neg,
            show (-1 : ℝ) ≠ 1 by norm_num, ite_false, ← add_smul] <;> ring_nf
      · simp only [v, mismatch, p, boxInterpolation, dite_eq_right hz, ite_eq_right hz, add_zero]
    have hgrad : IsWeakGradient (gluedTrial N B G c χ qz)
        (fun x => (∑ e : ↥G.E, (χ e.val x * clusterDifference G c e.val) •
          orientGradient G e.val (gz e x)) + b x) := by
      simpa only [hb, exterior, F] using hweak
    obtain ⟨g, hg⟩ := (glued_trial_memWeightedH1 N G B χ hχ c hc ε w gw k hw).1
    exact ⟨hgrad, hg.2.1, hg.2.2.ae_eq (trial_weakGradient_ae_eq (U := U) ε hg.1 hgrad)⟩
  · have hterm (i : ι) : gibbsEnergy U.U ε (field i) (field i) ≤
        cost i * Real.exp (-(L.H + δ) / ε) := by
      apply (hfield i).2.trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right (hδle i) L.H))
          ε.property.1.le)) (hcost i)
    calc
      _ ≤ (Fintype.card ι : ℝ) * ∑ i, gibbsEnergy U.U ε (field i) (field i) :=
        trial_energy_sum ε field (fun i => (hfield i).1)
      _ ≤ (Fintype.card ι : ℝ) * ∑ i, cost i * Real.exp (-(L.H + δ) / ε) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

private theorem trial_conductance_bound (N : SaddleNeighborhoods A h) (G : ClusterGraph L) :
    ∃ M η : ℝ, 0 < M ∧ 0 < η ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      ∀ e : ↥G.E, ∀ k : ℝ, IsSaddleConductance (N.box e.val) ε k →
        k ≤ M * Real.exp (-L.H / ε) := by
  classical
  have hedge (e : ↥G.E) : ∃ M η : ℝ, 0 < M ∧ 0 < η ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
        ∀ k : ℝ, IsSaddleConductance (N.box e.val) ε k →
          k ≤ M * Real.exp (-L.H / ε) := by
    obtain ⟨F, κ, hκ, hexp⟩ :=
      LocalSaddle.conductance_expansion (N.box e.val) A (N.avoids_balls e.val)
    obtain ⟨p, hp⟩ := (LocalSaddle.canonical_corrector_transport F).1
    obtain ⟨C, η, hη, hbound⟩ := hexp p hp 0
    let a := saddleLeading e.val * capCoeff F.data p hp 0
    let M := |a| + |C| + 1
    refine ⟨M, η, by dsimp only [M]; positivity, hη, ?_⟩
    intro ε hε k hk
    have heq : k = κ ε := (LocalSaddle.conductance_exists_unique (N.box e.val) ε).1.unique
      hk (hκ ε)
    have hscale : 0 < (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) :=
      mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
    have hb : |k / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) - a| ≤ |C| := by
      have hb := hbound ε hε
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        pow_one, ← heq] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) ε.property.1.le).trans
        (mul_le_of_le_one_right (abs_nonneg C) ε.property.2))
    have hkM : k ≤ M * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) := by
      apply (div_le_iff₀ hscale).mp
      have := (le_abs_self (k / ((ε : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-L.H / ε)) - a)).trans hb
      dsimp only [M]
      linarith only [this, le_abs_self a]
    exact hkM.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_nonneg _) (Real.rpow_le_one ε.property.1.le
        ε.property.2 (by positivity))) (by dsimp only [M]; positivity))
  choose M η hM hη hbound using hedge
  let S := insert 1 (Finset.univ.image η)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨1 + ∑ e, M e, S.min' hS,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun e _ => (hM e).le), ?_, ?_⟩
  · have hm := S.min'_mem hS
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]; exact zero_lt_one
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
      rw [← he]; exact hη e
  · intro ε hε e k hk
    apply (hbound e ε (hε.trans (S.min'_le _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem η (Finset.mem_univ e))))) k hk).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact (Finset.single_le_sum (fun e _ => (hM e).le) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem trial_cutoff_energy {z : HeightSaddle L} (N : SaddleBox z)
    {χ : X[d] → ℝ} (hχ : LocalSaddle.IsBoxCutoff N χ) (ε : Ioc (0 : ℝ) 1)
    (f : X[d] → X[d]) (hf : MemLp f 2 ((gibbs U.U ε).restrict N.domain)) :
    let v := fun x => χ x • f x
    MemLp v 2 (gibbs U.U ε) ∧
      0 ≤ gibbsEnergyOn U.U ε N.domain f f - gibbsEnergy U.U ε v v ∧
      gibbsEnergyOn U.U ε N.domain f f - gibbsEnergy U.U ε v v ≤
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar N) f f := by
  intro v
  obtain ⟨hN, _, _, _⟩ := LocalSaddle.affine_trace_class N
  have hvD : MemLp v 2 ((gibbs U.U ε).restrict N.domain) :=
    (hχ.1.continuous.memLp_top_of_hasCompactSupport hχ.2.2.2.1 _).smul hf
  have hvzero (x) (hx : x ∉ N.domain) : v x = 0 := by
    rw [show v x = χ x • f x from rfl,
      image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2.1 h)), zero_smul]
  have hv : MemLp v 2 (gibbs U.U ε) := by
    rw [← indicator_eq_self.mpr (Function.support_subset_iff'.mpr hvzero)]
    exact (memLp_indicator_iff_restrict hN.measurableSet.nullMeasurableSet).mpr hvD
  have hd : IntegrableOn (fun x => ‖f x‖ ^ 2 - ‖v x‖ ^ 2) N.domain (gibbs U.U ε) :=
    hf.norm.integrable_sq.sub hvD.norm.integrable_sq
  have hfI : IntegrableOn (fun x => ‖f x‖ ^ 2) N.domain (gibbs U.U ε) :=
    hf.norm.integrable_sq
  have hnorm (x) : ‖v x‖ ^ 2 = χ x ^ 2 * ‖f x‖ ^ 2 := by
    simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hdiff : gibbsEnergyOn U.U ε N.domain f f - gibbsEnergy U.U ε v v =
      (ε : ℝ) * ∫ x in N.domain, ‖f x‖ ^ 2 - ‖v x‖ ^ 2 ∂gibbs U.U ε := by
    have hvint : (∫ x, ‖v x‖ ^ 2 ∂gibbs U.U ε) =
        ∫ x in N.domain, ‖v x‖ ^ 2 ∂gibbs U.U ε :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := N.domain)
        (fun x hx => by rw [hvzero x hx, norm_zero, zero_pow (by decide)])).symm
    rw [gibbsEnergyOn, gibbsEnergy]
    simp only [real_inner_self_eq_norm_sq]
    rw [hvint, integral_sub hf.norm.integrable_sq hvD.norm.integrable_sq, mul_sub]
  have hnonneg (x) : 0 ≤ ‖f x‖ ^ 2 - ‖v x‖ ^ 2 := by
    rw [hnorm]
    have hsq : χ x ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hχ.2.1 x).1 (hχ.2.1 x).2 2
    exact sub_nonneg.mpr (mul_le_of_le_one_left (sq_nonneg _) hsq)
  refine ⟨hv, hdiff ▸ mul_nonneg ε.property.1.le (integral_nonneg hnonneg), ?_⟩
  rw [hdiff]
  have heq : (∫ x in N.domain, ‖f x‖ ^ 2 - ‖v x‖ ^ 2 ∂gibbs U.U ε) =
      ∫ x in LocalSaddle.innerCollar N, ‖f x‖ ^ 2 - ‖v x‖ ^ 2 ∂gibbs U.U ε := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hN.measurableSet
      inter_subset_left
    intro x hx
    have hx' : ¬ (2 * N.r ≤ (saddleQuadratics z x).1 ∨
        N.r / 2 ≤ (saddleQuadratics z x).2) := fun hn => hx.2 ⟨hx.1, hn⟩
    have hone := hχ.2.2.2.2.1 x (not_le.mp (fun h => hx' (Or.inl h))).le
      (not_le.mp (fun h => hx' (Or.inr h))).le
    rw [hnorm, hone, one_pow, one_mul, sub_self]
  rw [heq, gibbsEnergyOn]
  simp only [real_inner_self_eq_norm_sq]
  apply mul_le_mul_of_nonneg_left _ ε.property.1.le
  exact integral_mono (hd.mono_set inter_subset_left)
    (hfI.mono_set inter_subset_left)
      fun x => sub_le_self _ (sq_nonneg _)

private theorem trial_disjoint_energy (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (χ : HeightSaddle L → X[d] → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ε : Ioc (0 : ℝ) 1) (f : ↥G.E → X[d] → X[d])
    (hf : ∀ e, MemLp (fun x => χ e.val x • f e x) 2 (gibbs U.U ε)) :
    gibbsEnergy U.U ε (fun x => ∑ e, χ e.val x • f e x)
        (fun x => ∑ e, χ e.val x • f e x) =
      ∑ e, gibbsEnergy U.U ε (fun x => χ e.val x • f e x)
        (fun x => χ e.val x • f e x) := by
  classical
  have hpoint (x : X[d]) : ‖∑ e : ↥G.E, χ e.val x • f e x‖ ^ 2 =
      ∑ e : ↥G.E, ‖χ e.val x • f e x‖ ^ 2 := by
    by_cases hx : ∃ e : ↥G.E, χ e.val x ≠ 0
    · obtain ⟨e, he⟩ := hx
      have hzero (j : ↥G.E) (hj : j ≠ e) : χ j.val x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hjx
        exact Set.disjoint_left.mp (N.disjoint (fun h => hj (Subtype.ext h)))
          (subset_closure ((hχ j.val).2.2.1 hjx))
          (subset_closure ((hχ e.val).2.2.1 (subset_closure he)))
      rw [Finset.sum_eq_single e (fun j _ hj => by rw [hzero j hj, zero_smul])
          (fun h => (h (Finset.mem_univ e)).elim),
        Finset.sum_eq_single e (fun j _ hj => by
          rw [hzero j hj, zero_smul, norm_zero, zero_pow (by decide)])
          (fun h => (h (Finset.mem_univ e)).elim)]
    · have hz (e : ↥G.E) : χ e.val x = 0 := not_ne_iff.mp (fun he => hx ⟨e, he⟩)
      simp only [hz, zero_smul, Finset.sum_const_zero, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq, hpoint]
  rw [integral_finsetSum _ (fun e _ => (hf e).norm.integrable_sq), Finset.mul_sum]

private theorem trial_network_sum (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (ε : Ioc (0 : ℝ) 1) (k : ↥G.E → ℝ)
    (hk : ∀ e, IsSaddleConductance (N.box e.val) ε (k e)) (c : ↥G.V → ℝ) :
    networkEnergy G ∅ k (fun v => c v.val) =
      ∑ e : ↥G.E, k e * clusterDifference G c e.val ^ 2 := by
  classical
  have hsum (v : Set X[d]) (hv : v ∈ G.V) :
      (∑ u : {u : ↥G.V // u.val ∉ (∅ : Finset (Set X[d]))},
        if u.val.val = v then c u.val else 0) = c ⟨v, hv⟩ := by
    let i : {u : ↥G.V // u.val ∉ (∅ : Finset (Set X[d]))} :=
      ⟨⟨v, hv⟩, Finset.notMem_empty _⟩
    rw [Finset.sum_eq_single i]
    · simp only [i, ite_true]
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (Subtype.ext (Subtype.ext hj)))
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [Network.exact_network_energy_eq_sum N ∅ ε k hk]
  apply Finset.sum_congr rfl
  intro e _
  rw [edgeDifference, hsum _ (G.endpoints_mem _ e.property).2,
    hsum _ (G.endpoints_mem _ e.property).1]
  simp only [clusterDifference, clusterValue, dite_eq_left (G.endpoints_mem _ e.property).1,
    dite_eq_left (G.endpoints_mem _ e.property).2]

private theorem trial_energy_perturbation (ε : Ioc (0 : ℝ) 1)
    {f b : X[d] → X[d]} (hf : MemLp f 2 (gibbs U.U ε))
    (hb : MemLp b 2 (gibbs U.U ε)) {t : ℝ} (ht : 0 < t) :
    |gibbsEnergy U.U ε (f + b) (f + b) - gibbsEnergy U.U ε f f| ≤
      t * gibbsEnergy U.U ε f f + (1 + t⁻¹) * gibbsEnergy U.U ε b b := by
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U.U ε) f b hf hb).2
  have hy := two_mul_le_add_mul_sq (a := Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂gibbs U.U ε))
    (b := Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂gibbs U.U ε)) ht
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hy
  have hcross : 2 * |gibbsEnergy U.U ε f b| ≤
      t * gibbsEnergy U.U ε f f + t⁻¹ * gibbsEnergy U.U ε b b := by
    have habs := (abs_integral_le_integral_abs (f := fun x => ⟪f x, b x⟫)).trans hcs
    simp only [gibbsEnergy, abs_mul, abs_of_nonneg ε.property.1.le,
      real_inner_self_eq_norm_sq]
    calc
      _ ≤ (ε : ℝ) * (2 * (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂gibbs U.U ε) *
          Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂gibbs U.U ε))) := by
        nlinarith only [mul_le_mul_of_nonneg_left habs ε.property.1.le]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hy ε.property.1.le
        nlinarith only [hh]
  have hb0 : 0 ≤ gibbsEnergy U.U ε b b := by
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
    exact mul_nonneg ε.property.1.le (integral_nonneg fun _ => sq_nonneg _)
  rw [gibbsEnergy_add_add_self U.U ε hf hb, add_assoc, add_sub_cancel_left]
  calc
    _ ≤ |2 * gibbsEnergy U.U ε f b| + |gibbsEnergy U.U ε b b| := abs_add_le _ _
    _ = 2 * |gibbsEnergy U.U ε f b| + gibbsEnergy U.U ε b b := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hb0]
    _ ≤ _ := by linarith only [hcross]

private theorem trial_edge_cutoff (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (e : ↥G.E) {χ : X[d] → ℝ} (hχ : LocalSaddle.IsBoxCutoff (N.box e.val) χ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) →
      ∀ (ε : Ioc (0 : ℝ) 1) (w : X[d] → ℝ) (gw : X[d] → X[d]) (k : ℝ),
      (LocalSaddle.MemVariation (N.box e.val) w gw ∧
        IsSaddleConductance (N.box e.val) ε k ∧
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x) = k) →
      let gz := fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x
      let f := fun x => clusterDifference G c e.val • orientGradient G e.val (gz x)
      let v := fun x => χ x • f x
      MemLp v 2 (gibbs U.U ε) ∧
        0 ≤ k * clusterDifference G c e.val ^ 2 - gibbsEnergy U.U ε v v ∧
        k * clusterDifference G c e.val ^ 2 - gibbsEnergy U.U ε v v ≤
          C * Real.exp (-(L.H + σ) / ε) := by
  obtain ⟨C, σ, hC, hσ, hcollar⟩ := LocalSaddle.collar_estimate (N.box e.val)
  refine ⟨C, σ, hC, hσ, ?_⟩
  intro c hc ε w gw k hw gz f v
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  let K := {x | U.U x ≤ L.H + 2 * (N.box e.val).r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hDK : (N.box e.val).domain ⊆ K :=
    LocalSaddle.box_subset_potential_sublevel (N.box e.val)
  have hlift := LocalSaddle.lifting_contDiff_one (N.box e.val)
  have hgz : MemLp gz 2 (μ.restrict (N.box e.val).domain) :=
    (((hlift.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact
      hK hK.measurableSet Subset.rfl 2).mono_measure
        (Measure.restrict_mono hDK le_rfl)).add
      ((memLp_two_gibbs_of_volume (U := U) ε hw.1.2.2.1).restrict _)
  have hf : MemLp f 2 (μ.restrict (N.box e.val).domain) :=
    (hgz.const_smul (G.orientation e.val).val).const_smul (clusterDifference G c e.val)
  obtain ⟨hv, hnonneg, hcut⟩ := trial_cutoff_energy (N.box e.val) hχ ε f hf
  have hraw := (oriented_interpolation_energy e.val (N.box e.val) c ε w gw k hw).2.2
  change gibbsEnergyOn U.U ε (N.box e.val).domain f f =
    k * clusterDifference G c e.val ^ 2 at hraw
  rw [hraw] at hnonneg hcut
  refine ⟨hv, hnonneg, hcut.trans ?_⟩
  have hsquare := trial_clusterDifference_sq_le_one G c hc e.val
  have hinner : 0 ≤ gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box e.val)) gz gz := by
    simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
    exact mul_nonneg ε.property.1.le (integral_nonneg fun _ => sq_nonneg _)
  have horient : gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box e.val)) f f =
      clusterDifference G c e.val ^ 2 *
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box e.val)) gz gz := by
    have hpoint (x) : ⟪f x, f x⟫ = clusterDifference G c e.val ^ 2 * ⟪gz x, gz x⟫ := by
      rcases (G.orientation e.val).property with hs | hs <;>
        simp only [f, orientGradient, hs, one_smul, neg_one_smul,
          inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right] <;>
        ring
    simp only [gibbsEnergyOn, hpoint, integral_const_mul]
    ring
  have hcest := hcollar ε w gw hw.1
    (trial_attains_minimum (N.box e.val) ε hw.2.1 hw.2.2)
  rw [horient]
  exact (mul_le_of_le_one_left hinner hsquare).trans
    ((le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans hcest)

/-- The glued trial energy agrees with the exact network energy up to an exponential error. -/
theorem glued_trial_energy_error {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (B : ClusterBumps N) (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc 0 1) →
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ∀ (w : ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
        (gw : ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ↥G.E → ℝ),
      (∀ e : ↥G.E, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
        IsSaddleConductance (N.box e.val) ε (k e) ∧
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = k e) →
      let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
      let _gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
      ∀ (gΦ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsWeakGradient (gluedTrial N B G c χ qz) gΦ →
        |gibbsEnergy U.U ε gΦ gΦ - networkEnergy G ∅ k (fun v => c v.val)| ≤
          C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) * Real.exp (-δ / ε) := by
  classical
  obtain ⟨C₀, σ₀, η₀, hC₀, hσ₀, hη₀, hglue⟩ :=
    glued_trial_gradient_remainder N G B χ hχ
  obtain ⟨M, η, hM, hη, hconductance⟩ := trial_conductance_bound N G
  choose C₁ σ hC₁ hσ hlocal using fun e : ↥G.E => trial_edge_cutoff N G e (hχ e.val)
  let S := insert σ₀ (Finset.univ.image σ)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let s := S.min' hS
  have hs : 0 < s := by
    rcases Finset.mem_insert.mp (S.min'_mem hS) with heq | hm
    · rw [show s = σ₀ from heq]; exact hσ₀
    · obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
      rw [show s = σ e from heq.symm]; exact hσ e
  have hs₀ : s ≤ σ₀ := S.min'_le _ (Finset.mem_insert_self _ _)
  have hse (e : ↥G.E) : s ≤ σ e := S.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem σ (Finset.mem_univ e)))
  let ρ := s / 2
  let δ := s / 4
  have hρ : 0 < ρ := div_pos hs (by norm_num)
  have hδ : 0 < δ := div_pos hs (by norm_num)
  let D := (Fintype.card ↥G.E : ℝ) * M + 2 * C₀ + ∑ e, C₁ e
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hM.le)
      (mul_pos (by norm_num) hC₀)) (Finset.sum_nonneg fun e _ => (hC₁ e).le)
  obtain ⟨P, hP, hloss⟩ := Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity)
    δ hδ
  refine ⟨D * P, δ, min η₀ η, mul_pos hD hP, hδ, lt_min hη₀ hη, ?_⟩
  intro c hc ε hε w gw k hw qz gz gΦ hgΦ
  let f (e : ↥G.E) (x : X[d]) :=
    clusterDifference G c e.val • orientGradient G e.val (gz e x)
  let v (e : ↥G.E) (x : X[d]) := χ e.val x • f e x
  let F (x : X[d]) := ∑ e, v e x
  have hlocal' (e : ↥G.E) : MemLp (v e) 2 (gibbs U.U ε) ∧
      0 ≤ k e * clusterDifference G c e.val ^ 2 - gibbsEnergy U.U ε (v e) (v e) ∧
      k e * clusterDifference G c e.val ^ 2 - gibbsEnergy U.U ε (v e) (v e) ≤
        C₁ e * Real.exp (-(L.H + s) / ε) := by
    obtain ⟨hv, hn, hb⟩ := hlocal e c hc ε (w e) (gw e) (k e) (hw e)
    refine ⟨hv, hn, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right (hse e) L.H))
        ε.property.1.le)) (hC₁ e).le
  have hF : MemLp F 2 (gibbs U.U ε) :=
    memLp_finsetSum Finset.univ fun e _ => (hlocal' e).1
  have hEF : gibbsEnergy U.U ε F F = ∑ e, gibbsEnergy U.U ε (v e) (v e) :=
    trial_disjoint_energy N G χ hχ ε f (fun e => (hlocal' e).1)
  have hnet := trial_network_sum N G ε k (fun e => (hw e).2.1) c
  have hgap : 0 ≤ networkEnergy G ∅ k (fun v => c v.val) - gibbsEnergy U.U ε F F := by
    rw [hnet, hEF, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun e _ => (hlocal' e).2.1
  have hgapbound : networkEnergy G ∅ k (fun v => c v.val) - gibbsEnergy U.U ε F F ≤
      (∑ e, C₁ e) * Real.exp (-(L.H + s) / ε) := by
    rw [hnet, hEF, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => (hlocal' e).2.2
  have hnetbound : networkEnergy G ∅ k (fun v => c v.val) ≤
      ((Fintype.card ↥G.E : ℝ) * M) * Real.exp (-L.H / ε) := by
    have hdiff (e : ↥G.E) := trial_clusterDifference_sq_le_one G c hc e.val
    have hk0 (e : ↥G.E) : 0 ≤ k e :=
      ((LocalSaddle.conductance_exists_unique (N.box e.val) ε).2 (k e) (hw e).2.1).le
    rw [hnet]
    calc
      _ ≤ ∑ _e : ↥G.E, M * Real.exp (-L.H / ε) :=
        Finset.sum_le_sum fun e _ =>
          (mul_le_of_le_one_right (hk0 e) (hdiff e)).trans
            (hconductance ε (hε.trans (min_le_right _ _)) e (k e) (hw e).2.1)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  obtain ⟨b, hbH, hbE⟩ := hglue c hc ε (hε.trans (min_le_left _ _)) w gw k hw
  have hbH' : MemWeightedH1 U.U ε (gluedTrial N B G c χ qz) (F + b) := by
    change MemWeightedH1 U.U ε (gluedTrial N B G c χ qz) (fun x => F x + b x)
    simpa only [F, v, f, smul_smul, qz, gz] using hbH
  have hb : MemLp b 2 (gibbs U.U ε) := by
    simpa only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left] using hbH'.2.2.sub hF
  have hbE' : gibbsEnergy U.U ε b b ≤ C₀ * Real.exp (-(L.H + s) / ε) :=
    hbE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right hs₀ L.H)) ε.property.1.le))
      hC₀.le)
  have hgrad : gΦ =ᵐ[gibbs U.U ε] F + b :=
    trial_weakGradient_ae_eq (U := U) ε hgΦ hbH'.1
  have henergy : gibbsEnergy U.U ε gΦ gΦ = gibbsEnergy U.U ε (F + b) (F + b) := by
    unfold gibbsEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx]
  let t := Real.exp (-ρ / (ε : ℝ))
  have ht : 0 < t := Real.exp_pos _
  have hexp : t * Real.exp (-L.H / ε) = Real.exp (-(L.H + ρ) / ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexpinv : t⁻¹ * Real.exp (-(L.H + s) / ε) = Real.exp (-(L.H + ρ) / ε) := by
    rw [show t⁻¹ = Real.exp (ρ / (ε : ℝ)) by
      dsimp only [t]; rw [← Real.exp_neg]; congr 1; ring, ← Real.exp_add]
    congr 1
    dsimp only [ρ]
    ring
  have hexple : Real.exp (-(L.H + s) / ε) ≤ Real.exp (-(L.H + ρ) / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by dsimp only [ρ]; linarith only [hs]) ε.property.1.le)
  have hperturb : |gibbsEnergy U.U ε (F + b) (F + b) - gibbsEnergy U.U ε F F| ≤
      (((Fintype.card ↥G.E : ℝ) * M) + 2 * C₀) * Real.exp (-(L.H + ρ) / ε) := by
    apply (trial_energy_perturbation ε hF hb ht).trans
    have hterm₁ := mul_le_mul_of_nonneg_left
      ((sub_nonneg.mp hgap).trans hnetbound) ht.le
    have hterm₂ := mul_le_mul_of_nonneg_left hbE' (by positivity : 0 ≤ 1 + t⁻¹)
    calc
      _ ≤ t * (((Fintype.card ↥G.E : ℝ) * M) * Real.exp (-L.H / ε)) +
          (1 + t⁻¹) * (C₀ * Real.exp (-(L.H + s) / ε)) := add_le_add hterm₁ hterm₂
      _ = ((Fintype.card ↥G.E : ℝ) * M) * Real.exp (-(L.H + ρ) / ε) +
          C₀ * Real.exp (-(L.H + s) / ε) + C₀ * Real.exp (-(L.H + ρ) / ε) := by
        calc
          _ = ((Fintype.card ↥G.E : ℝ) * M) * (t * Real.exp (-L.H / ε)) +
              C₀ * Real.exp (-(L.H + s) / ε) +
              C₀ * (t⁻¹ * Real.exp (-(L.H + s) / ε)) := by ring
          _ = _ := by rw [hexp, hexpinv]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hexple hC₀.le
        nlinarith only [hh]
  have herror : |gibbsEnergy U.U ε gΦ gΦ - networkEnergy G ∅ k (fun v => c v.val)| ≤
      D * Real.exp (-(L.H + ρ) / ε) := by
    rw [henergy]
    have hcoll : |gibbsEnergy U.U ε F F - networkEnergy G ∅ k (fun v => c v.val)| ≤
        (∑ e, C₁ e) * Real.exp (-(L.H + ρ) / ε) := by
      rw [abs_sub_comm, abs_of_nonneg hgap]
      exact hgapbound.trans (mul_le_mul_of_nonneg_left hexple
        (Finset.sum_nonneg fun e _ => (hC₁ e).le))
    exact (abs_sub_le _ _ _).trans ((add_le_add hperturb hcoll).trans_eq (by
      dsimp only [D]; ring))
  have habsorb : Real.exp (-(L.H + ρ) / ε) ≤
      P * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) * Real.exp (-δ / ε) := by
    have hp := (hloss ε).2 (L.H + ρ) (L.H + δ) (by dsimp only [ρ, δ]; ring)
    calc
      _ = (ε : ℝ) ^ ((d : ℝ) / 2) *
          ((ε : ℝ) ^ (-((d : ℝ) / 2)) * Real.exp (-(L.H + ρ) / ε)) := by
        rw [Real.rpow_neg ε.property.1.le, ← mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos ε.property.1 _).ne', one_mul]
      _ ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * (P * Real.exp (-(L.H + δ) / ε)) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg ε.property.1.le _)
      _ = _ := by
        rw [show Real.exp (-(L.H + δ) / (ε : ℝ)) =
          Real.exp (-L.H / ε) * Real.exp (-δ / ε) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
  exact herror.trans ((mul_le_mul_of_nonneg_left habsorb hD.le).trans_eq (by ring))

end EyringKramer.Multiwell.Comparison
