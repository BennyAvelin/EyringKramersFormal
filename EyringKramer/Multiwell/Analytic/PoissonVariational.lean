/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Multiwell.Foundations.Variational
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import EyringKramer.Multiwell.Analytic.Coercivity
import EyringKramer.Multiwell.Analytic.Hilbert
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.SobolevCalculus
import EyringKramer.Multiwell.Analytic.WeightedDensity
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-! # Gibbs variational forms and the minimizer with prescribed values on balls -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

-- The closed weak-gradient graph is intersected with the inverse image of the
-- closed subspace of L² functions vanishing on the prescribed set.
private theorem committor_zero_space_complete {d : ℕ} (U : MorsePotential d)
    (ε : Ioc (0 : ℝ) 1) (F : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (weightedH1ZeroOn U.smooth.continuous.measurable ε F) := by
  have hU := U.smooth.continuous.measurable
  have hgrad := (Poisson.weighted_weak_gradient_closed (gibbsDensity U.U ε)
    (continuous_gibbsDensity U.smooth.continuous ε) (gibbsDensity_pos U.U ε)).1.1
  let ν := (gibbs U.U ε).restrict
    (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))
  let value := TauCeti.Sobolev1JetLp.valueL (mu := gibbs U.U ε) (Omega := ⊤) (p := 2)
  have hzero :=
    (Lp.isClosed_setOf_ae_notMem_imp_eq_zero (μ := ν) (F := ℝ) (p := 2) Fᶜ).preimage
      value.continuous
  have hset : {J : H1Jet U.U ε | ∀ᵐ x ∂volume, x ∈ F → jetValue J x = 0} =
      value ⁻¹' {v : Lp ℝ 2 ν | ∀ᵐ x ∂ν, x ∉ Fᶜ → v x = 0} := by
    ext J
    simp only [value, mem_ofPred_eq, mem_preimage, TauCeti.Sobolev1JetLp.valueL_apply,
      mem_compl_iff, not_not]
    change (∀ᵐ x ∂volume, x ∈ F → jetValue J x = 0) ↔
      ∀ᵐ x ∂ν, x ∈ F → jetValue J x = 0
    rw [show ν = gibbs U.U ε from gibbs_restrict_top U.U ε]
    exact (ae_gibbs_iff hU ε).symm
  rw [← hset] at hzero
  exact (hgrad.inter hzero).completeSpace_coe

-- Use target-only coercivity, since variations on the union vanish on the target.
private theorem committor_energy_coercive {d : ℕ} (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    {B F : Set (EuclideanSpace ℝ (Fin d))} (hB : IsMinimumBallTarget U B) (hBF : B ⊆ F)
    (i : weightedH1ZeroOn U.smooth.continuous.measurable ε F →L[ℝ]
      weightedH1 U.smooth.continuous.measurable ε)
    (hi : ∀ J, (i J : H1Jet U.U ε) = J.val) :
    IsCoercive ((gibbsEnergyBilin U.smooth.continuous.measurable ε).bilinearComp i i) := by
  obtain ⟨J, _, hJ⟩ := (gibbs_dirichlet_coercivity U).2.2 B hB
  obtain ⟨C, hC, hbound⟩ := hJ 1 zero_lt_one
  let M := C * (ε : ℝ)⁻¹ * Real.exp ((J + 1) / ε) + (ε : ℝ)⁻¹
  have hε := ε.property.1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, fun w => ?_⟩
  have hw := mem_weightedH1ZeroOn.mp w.property
  have hwB := hw.2.mono fun _ hx hxB => hx (hBF hxB)
  have hvalue := hbound ε _ _ ⟨hw.1, hwB⟩
  have hintegral : (∫ x, jetValue w.val x ^ 2 ∂exteriorGibbs U.U ε B) =
      ∫ x, jetValue w.val x ^ 2 ∂gibbs U.U ε := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ((ae_gibbs_iff U.smooth.continuous.measurable ε).mpr hwB).mono fun x hx hxB => by
      rw [hx (not_not.mp hxB), zero_pow two_ne_zero]
  rw [hintegral] at hvalue
  have hnorm : ‖w‖ ^ 2 = (∫ x, jetValue w.val x ^ 2 ∂gibbs U.U ε) +
      ∫ x, ‖jetGradient w.val x‖ ^ 2 ∂gibbs U.U ε :=
    (Poisson.weighted_weak_gradient_closed (gibbsDensity U.U ε)
      (continuous_gibbsDensity U.smooth.continuous ε) (gibbsDensity_pos U.U ε)).1.2.2.1 w.val
  have hgrad : (∫ x, ‖jetGradient w.val x‖ ^ 2 ∂gibbs U.U ε) =
      (ε : ℝ)⁻¹ * gibbsEnergy U.U ε (jetGradient w.val) (jetGradient w.val) := by
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq, ← mul_assoc,
      inv_mul_cancel₀ hε.ne', one_mul]
  rw [ContinuousLinearMap.bilinearComp_apply, gibbsEnergyBilin_apply, hi]
  have hle : ‖w‖ ^ 2 ≤ M * gibbsEnergy U.U ε (jetGradient w.val) (jetGradient w.val) := by
    rw [hnorm, hgrad]
    dsimp only [M]
    rw [add_mul]
    exact add_le_add_left hvalue _
  calc
    M⁻¹ * ‖w‖ * ‖w‖ = M⁻¹ * ‖w‖ ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ M⁻¹ * (M * gibbsEnergy U.U ε (jetGradient w.val) (jetGradient w.val)) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

/-- On the closed target Dirichlet space, the Gibbs energy is coercive and integration
against the exterior Gibbs measure is a continuous linear functional. -/
theorem poisson_energy_coercive_and_load {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    let V := weightedH1ZeroOn U.smooth.continuous.measurable ε B
    IsClosed (V : Set (H1Jet U.U ε)) ∧
      (∃ (a : V →L[ℝ] V →L[ℝ] ℝ) (load : V →L[ℝ] ℝ), IsCoercive a ∧
        (∀ J K : V, a J K = gibbsEnergy U.U ε (jetGradient J.val) (jetGradient K.val)) ∧
        ∀ J : V, load J = ∫ x, jetValue J.val x ∂exteriorGibbs U.U ε B) := by
  intro V
  let hU := U.smooth.continuous.measurable
  have hclosed : IsClosed (V : Set (H1Jet U.U ε)) :=
    (completeSpace_coe_iff_isComplete.mp (committor_zero_space_complete U ε B)).isClosed
  have hmem {J : H1Jet U.U ε} (hJ : J ∈ V) : J ∈ weightedH1 hU ε := by
    obtain ⟨M, r, _, hr, hdisj, hEq⟩ := isMinimumBallTarget_iff.mp hB
    have hballs : Pairwise fun m n : ↥M =>
        Disjoint (Metric.ball m.val (r m)) (Metric.ball n.val (r n)) :=
      fun _ _ hne => (hdisj hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hz := (weighted_zero_ball_space U.U U.smooth Subtype.val r
      (fun m => (hr m).2) hballs ε).1 J
    change J ∈ weightedH1ZeroOn hU ε B at hJ
    rw [hEq] at hJ
    exact (hz.mp hJ).1
  let i : V →L[ℝ] weightedH1 hU ε := V.subtypeL.codRestrict _ (fun J => hmem J.property)
  let a := (gibbsEnergyBilin hU ε).bilinearComp i i
  obtain ⟨hopen, _, ⟨b, hb⟩, hext⟩ := exterior_gibbs_restrict U B hB ε
  let ν := (gibbs U.U ε).restrict
    (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))
  have hmass : ν Bᶜ < ⊤ := by
    rw [show ν = gibbs U.U ε from gibbs_restrict_top U.U ε]
    exact ((gibbs_tailmass_le U).2 ε Bᶜ hopen.measurableSet b
      (fun x hx => hb (mem_image_of_mem U.U hx))).trans_lt ENNReal.ofReal_lt_top
  let value : V →L[ℝ] Lp ℝ 2 ν := TauCeti.Sobolev1JetLp.valueL.comp V.subtypeL
  let load : V →L[ℝ] ℝ := (Set.setIntegralLp (𝕜 := ℝ) Bᶜ hmass).comp value
  refine ⟨hclosed, a, load, committor_energy_coercive U ε hB Subset.rfl i (fun _ => rfl),
    fun J K => ?_, fun J => ?_⟩
  · exact gibbsEnergyBilin_apply hU (i J) (i K)
  · simp only [load, value, ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
      Submodule.subtypeL_apply, TauCeti.Sobolev1JetLp.valueL_apply]
    change (∫ x in Bᶜ, jetValue J.val x ∂ν) =
      ∫ x, jetValue J.val x ∂exteriorGibbs U.U ε B
    rw [show ν = gibbs U.U ε from gibbs_restrict_top U.U ε, hext]

/-- The exterior Poisson equation has a unique weighted Sobolev jet vanishing on the target. -/
theorem variational_poisson_existsUnique {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    ∃! J : weightedH1ZeroOn U.smooth.continuous.measurable ε B,
      IsVariationalPoisson U.U B ε (jetValue J.val) (jetGradient J.val) := by
  let hU := U.smooth.continuous.measurable
  let V := weightedH1ZeroOn hU ε B
  obtain ⟨hclosed, a, load, ha, henergy, hload⟩ := poisson_energy_coercive_and_load U B hB ε
  let : CompleteSpace V := hclosed.completeSpace_coe
  obtain ⟨J, hJ, hunique⟩ := lax_milgram_existsUnique a ha load
  refine ⟨J, ⟨mem_weightedH1ZeroOn.mp J.property, ?_⟩, ?_⟩
  · intro φ k hφ
    let K : V := ⟨toH1Jet hφ.1, toH1Jet_mem_weightedH1ZeroOn hU hφ⟩
    have hgrad := (ae_eq_gibbs_iff hU ε).mpr (jetGradient_toH1Jet hU hφ.1)
    have hvalue := (ae_eq_gibbs_iff hU ε).mpr (jetValue_toH1Jet hU hφ.1)
    calc
      gibbsEnergy U.U ε (jetGradient J.val) k =
          gibbsEnergy U.U ε (jetGradient J.val) (jetGradient K.val) := by
        unfold gibbsEnergy
        congr 1
        exact integral_congr_ae (hgrad.mono fun x hx =>
          congrArg (fun y => ⟪jetGradient J.val x, y⟫) hx.symm)
      _ = a J K := (henergy J K).symm
      _ = load K := hJ K
      _ = ∫ x, jetValue K.val x ∂exteriorGibbs U.U ε B := hload K
      _ = ∫ x, φ x ∂exteriorGibbs U.U ε B := integral_congr_ae (ae_restrict_of_ae hvalue)
  · intro J' hJ'
    apply hunique J'
    intro K
    rw [henergy J' K, hload K]
    exact hJ'.2 _ _ (mem_weightedH1ZeroOn.mp K.property)

/-- Every variational Poisson solution is nonnegative Lebesgue almost everywhere. -/
theorem variational_poisson_nonneg {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U B ε T g) : ∀ᵐ x ∂volume, 0 ≤ T x := by
  have hw := hT.1.1
  have hU := U.smooth.continuous
  have hlocal : Poisson.MemH1LocOn ⊤ T g := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw.1, fun K hK _ => ?_⟩
    have hρ := (continuous_gibbsDensity hU ε).continuousOn (s := K)
    have hpos : ∀ x ∈ K, 0 < gibbsDensity U.U ε x := fun x _ => gibbsDensity_pos U.U ε x
    exact ⟨memLp_restrict_of_memLp_withDensity hK hρ hpos hw.2.1,
      memLp_restrict_of_memLp_withDensity hK hρ hpos hw.2.2⟩
  let F : ℝ → ℝ := fun t => max (-t) 0
  let v := F ∘ T
  let k := {x | T x < 0}.indicator (-g)
  have hF : LipschitzWith 1 F := LipschitzWith.id.neg.max_const 0
  have hvlocal : Poisson.MemH1LocOn ⊤ v k :=
    (sobolev_parts_clip_powers U.dim_pos ⊤ T g hlocal).1.1
  have hv : MemWeightedH1ZeroOn U.U ε B v k := by
    refine ⟨⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hvlocal.1,
      hF.comp_memLp (by simp only [F, neg_zero, max_self]) hw.2.1, ?_⟩, ?_⟩
    · exact hw.2.2.neg.indicator
        (nullMeasurableSet_lt hw.2.1.aemeasurable aemeasurable_const)
    · filter_upwards [hT.1.2] with x hx hxB
      change max (-T x) 0 = 0
      rw [hx hxB, neg_zero, max_self]
  have henergy : gibbsEnergy U.U ε g k = -gibbsEnergy U.U ε k k := by
    simp only [gibbsEnergy, ← mul_neg, ← integral_neg]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : T x < 0
    · simp only [k, indicator_apply, mem_ofPred_eq, hx, ite_true, Pi.neg_apply,
        inner_neg_right, inner_neg_left, neg_neg]
    · simp only [k, indicator_apply, mem_ofPred_eq, hx, ite_false, inner_zero_right, neg_zero]
  have hle : gibbsEnergy U.U ε k k ≤ 0 := by
    apply neg_nonneg.mp
    rw [← henergy, hT.2 v k hv]
    exact integral_nonneg fun x => le_max_right (-T x) 0
  obtain ⟨J, _, hJ⟩ := (gibbs_dirichlet_coercivity U).2.2 B hB
  obtain ⟨C, hC, hbound⟩ := hJ 1 zero_lt_one
  have hCε : 0 ≤ C * (ε : ℝ)⁻¹ * Real.exp ((J + 1) / ε) :=
    mul_nonneg (mul_nonneg hC.le (inv_nonneg.mpr ε.property.1.le)) (Real.exp_pos _).le
  have hsq : (∫ x, v x ^ 2 ∂exteriorGibbs U.U ε B) = 0 :=
    le_antisymm ((hbound ε v k hv).trans (mul_nonpos_of_nonneg_of_nonpos hCε hle))
      (integral_nonneg fun x => sq_nonneg (v x))
  have hrestrict : (∫ x, v x ^ 2 ∂exteriorGibbs U.U ε B) =
      ∫ x, v x ^ 2 ∂gibbs U.U ε := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [(ae_gibbs_iff hU.measurable ε).mpr hv.2] with x hx hxB
    rw [hx (not_not.mp hxB), zero_pow two_ne_zero]
  rw [hrestrict] at hsq
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v x))
    hv.1.2.1.integrable_sq).mp hsq
  apply (ae_gibbs_iff hU.measurable ε).mp
  filter_upwards [hzero] with x hx
  have hmax : max (-T x) 0 = 0 := sq_eq_zero_iff.mp hx
  exact neg_nonpos.mp (hmax ▸ le_max_left (-T x) 0)

-- The compact smooth lifting works for any closed ball, including radius zero.
set_option linter.unusedVariables false in
/-- The Gibbs-energy minimizer with values one on the start ball and zero on the target
satisfies the homogeneous variational equation and is unique almost everywhere. -/
theorem committor_exists_unique {d : ℕ} (U : MorsePotential d)
    (m : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (hdisj : Disjoint (Metric.closedBall m r) B) (ε : Ioc (0 : ℝ) 1) :
    ∃ (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsBallCommittor U.U ε (Metric.closedBall m r) B q g ∧
      (∀ φ k, MemWeightedH1ZeroOn U.U ε (Metric.closedBall m r ∪ B) φ k →
        gibbsEnergy U.U ε g k = 0) ∧
      ∀ q' g', IsBallCommittor U.U ε (Metric.closedBall m r) B q' g' →
        q' =ᵐ[volume] q ∧ g' =ᵐ[volume] g := by
  let A := Metric.closedBall m r
  let hU := U.smooth.continuous.measurable
  let V := weightedH1ZeroOn hU ε (A ∪ B)
  let i : V →L[ℝ] weightedH1 hU ε := V.subtypeL.codRestrict _ (fun w => w.property.1)
  let b := gibbsEnergyBilin hU ε
  let a := b.bilinearComp i i
  have hBclosed : IsClosed B := by
    obtain ⟨M, radii, _, _, _, hEq⟩ := isMinimumBallTarget_iff.mp hB
    rw [hEq]
    exact (isCompact_closedBallUnion Subtype.val radii univ).isClosed
  obtain ⟨ζ, hζ, hζc, hζsupp, _, hζA⟩ := Poisson.smooth_cutoffs.1 A Bᶜ
    (isCompact_closedBall m r) hBclosed.isOpen_compl (disjoint_left.mp hdisj)
  let : IsLocallyFiniteMeasure (gibbs U.U ε) := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hζH : MemWeightedH1 U.U ε ζ (gradient ζ) := by
    have hζ₁ : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
    exact ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hζ₁.contDiffOn),
      hζ.continuous.memLp_of_hasCompactSupport hζc, hζc.memLp_gradient hζ₁⟩
  let Z := toWeightedH1 hU hζH
  let : CompleteSpace V := committor_zero_space_complete U ε (A ∪ B)
  have ha : IsCoercive a := committor_energy_coercive U ε hB subset_union_right i (fun _ => rfl)
  let l : V →L[ℝ] ℝ := -((b Z).comp i)
  obtain ⟨w, hw, _⟩ := lax_milgram_existsUnique a ha l
  let Q : weightedH1 hU ε := i w + Z
  let q := jetValue (Q : H1Jet U.U ε)
  let g := jetGradient (Q : H1Jet U.U ε)
  have hQ : IsBallCommittorAdmissible U.U ε A B q g := by
    have hv := (mem_weightedH1ZeroOn.mp w.property).2
    have hq : q =ᵐ[volume] jetValue w.val + ζ := by
      filter_upwards [jetValue_add hU w.val (Z : H1Jet U.U ε), jetValue_toH1Jet hU hζH]
        with x hadd hZ
      change q x = _ at hadd
      change jetValue (Z : H1Jet U.U ε) x = ζ x at hZ
      simp only [hadd, Pi.add_apply, hZ]
    refine ⟨mem_weightedH1.mp Q.property, ?_, ?_⟩
    · filter_upwards [hq, hv] with x hx hzero hxA
      rw [hx, Pi.add_apply, hzero (Or.inl hxA), zero_add, hζA.self_of_nhdsSet x hxA]
    · filter_upwards [hq, hv] with x hx hzero hxB
      rw [hx, Pi.add_apply, hzero (Or.inr hxB), zero_add]
      exact image_eq_zero_of_notMem_tsupport fun hxζ => hζsupp hxζ hxB
  have henergy (P K : weightedH1 hU ε)
      {p k : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
      (hp : jetGradient (P : H1Jet U.U ε) =ᵐ[volume] p)
      (hk : jetGradient (K : H1Jet U.U ε) =ᵐ[volume] k) :
      b P K = gibbsEnergy U.U ε p k := by
    change gibbsEnergyBilin hU ε P K = _
    rw [gibbsEnergyBilin_apply, gibbsEnergy, gibbsEnergy]
    congr 1
    apply integral_congr_ae
    filter_upwards [(ae_eq_gibbs_iff hU ε).mpr hp, (ae_eq_gibbs_iff hU ε).mpr hk]
      with x hx hy
    rw [hx, hy]
  have htest (φ : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (k : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)))
      (hφ : MemWeightedH1ZeroOn U.U ε (A ∪ B) φ k) :
      gibbsEnergy U.U ε g k = 0 := by
    let v : V := ⟨toH1Jet hφ.1, toH1Jet_mem_weightedH1ZeroOn hU hφ⟩
    have hv : b (i w) (i v) = -b Z (i v) := hw v
    rw [← henergy Q (i v) Filter.EventuallyEq.rfl (jetGradient_toH1Jet hU hφ.1)]
    change b (i w + Z) (i v) = 0
    rw [map_add, add_apply, hv, neg_add_cancel]
  obtain ⟨c, hc, hcoercive⟩ := ha
  have hcompare (q' : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (g' : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)))
      (hq' : IsBallCommittorAdmissible U.U ε A B q' g') :
      gibbsEnergy U.U ε g g ≤ gibbsEnergy U.U ε g' g' ∧
      (gibbsEnergy U.U ε g' g' = gibbsEnergy U.U ε g g →
        q' =ᵐ[volume] q ∧ g' =ᵐ[volume] g) := by
    have hdiff : MemWeightedH1ZeroOn U.U ε (A ∪ B) (q' - q) (g' - g) := by
      refine ⟨⟨hq'.1.1.sub hQ.1.1, hq'.1.2.1.sub hQ.1.2.1, hq'.1.2.2.sub hQ.1.2.2⟩, ?_⟩
      filter_upwards [hq'.2.1, hQ.2.1, hq'.2.2, hQ.2.2] with x h₁ h₂ h₃ h₄ hx
      rcases hx with hx | hx
      · rw [Pi.sub_apply, h₁ hx, h₂ hx, sub_self]
      · rw [Pi.sub_apply, h₃ hx, h₄ hx, sub_self]
    let v : V := ⟨toH1Jet hdiff.1, toH1Jet_mem_weightedH1ZeroOn hU hdiff⟩
    have hv := jetGradient_toH1Jet hU hdiff.1
    have hcontrol : c * ‖v‖ * ‖v‖ ≤ gibbsEnergy U.U ε (g' - g) (g' - g) :=
      (hcoercive v).trans_eq (henergy (i v) (i v) hv hv)
    have hgap := gibbsEnergy_add_add_self U.U ε hQ.1.2.2 hdiff.1.2.2
    rw [htest _ _ hdiff, mul_zero, add_zero, add_sub_cancel] at hgap
    refine ⟨?_, fun heq => ?_⟩
    · rw [hgap]
      exact le_add_of_nonneg_right ((by positivity : 0 ≤ c * ‖v‖ * ‖v‖).trans hcontrol)
    · have hzero : gibbsEnergy U.U ε (g' - g) (g' - g) = 0 := by
        rw [heq, eq_comm, add_eq_left] at hgap
        exact hgap
      rw [hzero] at hcontrol
      have hvzero : v = 0 := by
        by_contra hne
        exact (not_lt_of_ge hcontrol) (mul_pos (mul_pos hc (norm_pos_iff.mpr hne))
          (norm_pos_iff.mpr hne))
      have hval := jetValue_toH1Jet hU hdiff.1
      change jetValue v.val =ᵐ[volume] _ at hval
      change jetGradient v.val =ᵐ[volume] _ at hv
      rw [hvzero] at hval hv
      refine ⟨?_, ?_⟩
      · filter_upwards [hval.symm.trans (jetValue_zero hU (ε := ε))] with x hx
        exact sub_eq_zero.mp hx
      · filter_upwards [hv.symm.trans (jetGradient_zero hU (ε := ε))] with x hx
        exact sub_eq_zero.mp hx
  refine ⟨q, g, ⟨hQ, fun q' g' hq' => (hcompare q' g' hq').1⟩, htest, ?_⟩
  intro q' g' hq'
  have hcmp := hcompare q' g' hq'.isBallCommittorAdmissible
  exact hcmp.2 (le_antisymm (hq'.energy_le hQ) hcmp.1)

/-- Every ball committor takes values in the unit interval Lebesgue almost everywhere. -/
theorem committor_ae_mem_unit_interval {d : ℕ} (U : MorsePotential d)
    (m : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (hdisj : Disjoint (Metric.closedBall m r) B) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (Metric.closedBall m r) B q g) :
    ∀ᵐ x ∂volume, q x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hw, hstart, htarget⟩ := hq.isBallCommittorAdmissible
  have hlocal : Poisson.MemH1LocOn ⊤ q g := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw.1, fun K hK _ => ?_⟩
    have hρ := (continuous_gibbsDensity U.smooth.continuous ε).continuousOn (s := K)
    have hpos : ∀ x ∈ K, 0 < gibbsDensity U.U ε x := fun x _ => gibbsDensity_pos U.U ε x
    exact ⟨memLp_restrict_of_memLp_withDensity hK hρ hpos hw.2.1,
      memLp_restrict_of_memLp_withDensity hK hρ hpos hw.2.2⟩
  let clip : ℝ → ℝ := fun t => min 1 (max 0 t)
  let v := clip ∘ q
  let k := {x | 0 < q x ∧ q x < 1}.indicator g
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.const_max 0).const_min 1
  have hclip₀ : clip 0 = 0 := by simp only [clip, max_self, min_eq_right zero_le_one]
  have hclip₁ : clip 1 = 1 := by simp only [clip, max_eq_right zero_le_one, min_self]
  have hvlocal : Poisson.MemH1LocOn ⊤ v k :=
    (sobolev_parts_clip_powers U.dim_pos ⊤ q g hlocal).1.2.2.1
  have hk : MemLp k 2 (gibbs U.U ε) :=
    hw.2.2.indicator ((nullMeasurableSet_lt aemeasurable_const hw.2.1.aemeasurable).inter
      (nullMeasurableSet_lt hw.2.1.aemeasurable aemeasurable_const))
  have hv : IsBallCommittorAdmissible U.U ε (Metric.closedBall m r) B v k := by
    refine ⟨⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hvlocal.1,
      hclip.comp_memLp hclip₀ hw.2.1, hk⟩, ?_, ?_⟩
    · filter_upwards [hstart] with x hx hxA
      change clip (q x) = 1
      rw [hx hxA, hclip₁]
    · filter_upwards [htarget] with x hx hxB
      change clip (q x) = 0
      rw [hx hxB, hclip₀]
  have henergy : gibbsEnergy U.U ε k k ≤ gibbsEnergy U.U ε g g := by
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
    apply mul_le_mul_of_nonneg_left _ ε.property.1.le
    refine integral_mono (hk.integrable_norm_pow two_ne_zero)
      (hw.2.2.integrable_norm_pow two_ne_zero) fun x => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self g x) 2
  have hvc : IsBallCommittor U.U ε (Metric.closedBall m r) B v k :=
    ⟨hv, fun _ _ h => henergy.trans (hq.energy_le h)⟩
  obtain ⟨q₀, g₀, _, _, hunique⟩ := committor_exists_unique U m r hr B hB hdisj ε
  have hqv : q =ᵐ[volume] v := (hunique q g hq).1.trans (hunique v k hvc).1.symm
  filter_upwards [hqv] with x hx
  rw [hx]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

end EyringKramer.Multiwell.Analytic

end
