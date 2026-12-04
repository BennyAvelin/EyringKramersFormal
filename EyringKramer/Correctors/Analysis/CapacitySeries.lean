/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Capacity.Normalization
import EyringKramer.Correctors.Algebra.LeadingCoefficient
import EyringKramer.Correctors.Analysis.CutoffExistence
import EyringKramer.Correctors.Analysis.EnergyExpansion
import EyringKramer.Correctors.Analysis.GlobalCorrector
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.FunctionalAnalysis.DirichletOrthogonality
import EyringKramer.Passage.Profile
import EyringKramer.Passage.SaddlePassage
import EyringKramer.Poisson.Poisson
import TauCeti.Analysis.Asymptotics.Lemmas

/-! # Capacity expansion from the global corrector

The residual bounds the excess trial energy above capacity. Matching the expansions of
`capacity Tm ε` after normalization by `saddleK V ε` identifies their common coefficients
`capCoeff`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace EyringKramer.CorrectorAnalysis

/-- Transfer a squared residual bound to the energy excess in the capacity affine space. -/
private theorem capacity_excess_le_of_residual {d : ℕ} (V : EKPotential d)
    (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (u h : EuclideanSpace ℝ (Fin d) → ℝ)
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu : IsCapacityAdmissible Tm ε u g) (hh : IsCommittor Tm ε h k) (B : ℝ)
    (hres : ∀ v w, MemVD Tm ε v w → energyForm V ε w w ≤ 1 →
      |energyForm V ε g w| ^ 2 ≤ B) :
    0 ≤ energyForm V ε g g - (capacity Tm ε).toReal ∧
      energyForm V ε g g - (capacity Tm ε).toReal ≤ B := by
  let H := toWeightedH1 hh.1.1
  let U := toWeightedH1 hu.1
  let a := (energyBilin V ε).toBilinForm
  let S := (spaceVD Tm ε).comap (weightedH1 V ε).subtype
  have happ (J K : weightedH1 V ε) :
      a J K = energyForm V ε (jetGradient J.val) (jetGradient K.val) :=
    energyBilin_apply V ε J K
  have hnonneg (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
      0 ≤ energyForm V ε w w := by
    unfold energyForm
    exact mul_nonneg (noise_pos ε).le (integral_nonneg fun x =>
      (real_inner_self_eq_norm_sq (w x)).symm ▸ sq_nonneg ‖w x‖)
  have ha : a.IsPosSemidef := by
    refine ⟨⟨fun J K => ?_⟩, ⟨fun J => ?_⟩⟩
    · rw [happ, happ]
      unfold energyForm
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    · rw [happ]
      exact hnonneg _
  have hsub (J K : H1Jet V ε) :
      jetValue (J - K) =ᵐ[volume] jetValue J - jetValue K := by
    have hvalue : TauCeti.Sobolev1JetLp.value (J - K) =
        TauCeti.Sobolev1JetLp.value J - TauCeti.Sobolev1JetLp.value K := by
      simpa only [TauCeti.Sobolev1JetLp.valueL_apply] using
        map_sub TauCeti.Sobolev1JetLp.valueL J K
    unfold jetValue
    rw [hvalue]
    apply (ae_gibbs_iff V ε).mp
    exact (Lp.coeFn_sub _ _).filter_mono (by rw [gibbs_restrict_top])
  have hHv : jetValue H.val =ᵐ[volume] h := jetValue_toH1Jet hh.1.1
  have hHg : jetGradient H.val =ᵐ[volume] k := jetGradient_toH1Jet hh.1.1
  have hUv : jetValue U.val =ᵐ[volume] u := jetValue_toH1Jet hu.1
  have hUg : jetGradient U.val =ᵐ[volume] g := jetGradient_toH1Jet hu.1
  have haff (J : weightedH1 V ε) :
      J - H ∈ S ↔ IsCapacityAdmissible Tm ε (jetValue J.val) (jetGradient J.val) := by
    constructor
    · intro hJ
      have hv := memVD_jet hJ
      refine ⟨memWeightedH1_jet J.property, ?_, ?_⟩
      · filter_upwards [hv.2.1, hsub J.val H.val, hHv, hh.1.2.1] with x hx hs he hhx hxA
        have hz := hx hxA
        change jetValue (J.val - H.val) x = 0 at hz
        rw [hs, Pi.sub_apply, he, hhx hxA] at hz
        exact sub_eq_zero.mp hz
      · filter_upwards [hv.2.2, hsub J.val H.val, hHv, hh.1.2.2] with x hx hs he hhx hxB
        have hz := hx hxB
        change jetValue (J.val - H.val) x = 0 at hz
        rw [hs, Pi.sub_apply, he, hhx hxB, sub_zero] at hz
        exact hz
    · intro hJ
      change (J.val - H.val) ∈ spaceVD Tm ε
      refine ⟨⟨(J - H).property, ?_⟩, ?_⟩
      · filter_upwards [hsub J.val H.val, hHv, hh.1.2.1, hJ.2.1]
          with x hs he hhx hJx hxA
        rw [hs, Pi.sub_apply, he, hhx hxA, hJx hxA, sub_self]
      · filter_upwards [hsub J.val H.val, hHv, hh.1.2.2, hJ.2.2]
          with x hs he hhx hJx hxB
        rw [hs, Pi.sub_apply, he, hhx hxB, hJx hxB, sub_self]
  have hHenergy : a H H = energyForm V ε k k := by
    rw [happ]
    unfold energyForm
    congr 1
    exact integral_congr_ae (((ae_gibbs_iff V ε).mpr hHg).mono fun x hx =>
      congrArg (fun z => ⟪z, z⟫) hx)
  have hUenergy : a U U = energyForm V ε g g := by
    rw [happ]
    unfold energyForm
    congr 1
    exact integral_congr_ae (((ae_gibbs_iff V ε).mpr hUg).mono fun x hx =>
      congrArg (fun z => ⟪z, z⟫) hx)
  have hcap : (capacity Tm ε).toReal = a H H := by
    rw [← hh.2, energy_eq_ofReal_energyForm V ε hh.1.1.2.2,
      ENNReal.toReal_ofReal (hnonneg k), hHenergy]
  have hmin (J : weightedH1 V ε) (hJ : J - H ∈ S) : a H H ≤ a J J := by
    have hadm := (haff J).mp hJ
    have hc := capacity_le_energy hadm
    rw [← hh.2, energy_eq_ofReal_energyForm V ε hh.1.1.2.2,
      energy_eq_ofReal_energyForm V ε hadm.1.2.2] at hc
    rw [hHenergy, happ]
    exact (ENNReal.ofReal_le_ofReal_iff (hnonneg _)).mp hc
  have hU : U - H ∈ S := by
    apply (haff U).mpr
    refine ⟨memWeightedH1_jet U.property, ?_, ?_⟩
    · filter_upwards [hUv, hu.2.1] with x hx hux hxA
      exact (hx.trans (hux hxA))
    · filter_upwards [hUv, hu.2.2] with x hx hux hxB
      exact (hx.trans (hux hxB))
  have hH : H - H ∈ S := by rw [sub_self]; exact S.zero_mem
  have hexcess := bilin_energy_excess_eq_dual_norm a ha S H H hH hmin U hU
  have hbound (J : weightedH1 V ε) (hJ : J ∈ S) (hE : a J J ≤ 1) :
      |a U J| ^ 2 ≤ B := by
    have hr := hres (jetValue J.val) (jetGradient J.val) (memVD_jet hJ)
      (by rwa [← happ])
    have heq : a U J = energyForm V ε g (jetGradient J.val) := by
      rw [happ]
      unfold energyForm
      congr 1
      exact integral_congr_ae (((ae_gibbs_iff V ε).mpr hUg).mono fun x hx =>
        congrArg (fun z => ⟪z, jetGradient J.val x⟫) hx)
    rw [heq]
    exact hr
  rw [hcap, ← hUenergy, hexcess.1]
  refine ⟨ha.isNonneg.nonneg _, ?_⟩
  rcases (ha.isNonneg.nonneg (U - H)).eq_or_lt with hz | hpos
  · have hzero := hbound 0 S.zero_mem (by rw [a.zero_left]; exact zero_le_one)
    simpa only [← hz, a.zero_right, abs_zero, zero_pow (by decide : 2 ≠ 0)] using hzero
  · obtain ⟨J, _, hJ, hE, hvalue⟩ :=
      (bilin_residual_dual_norm a ha S H H hH hmin U hU).2.1 hpos
    have hb := hbound J hJ hE.le
    rwa [hvalue, Real.sq_sqrt hpos.le] at hb

/-- The trial energy exceeds or equals `capacity Tm ε`. At each truncation order `M`, the excess is
bounded by a constant times `ε^(M+1) * saddleK V ε` for `0 < ε ≤ 1`. -/
theorem trial_energy_excess {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (hN : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    (ς : ℝ) (hς : IsWellAOrientation V ς) (q : ℝ → ℝ) (hq : IsNeckProfile (neckj V r) q)
    (Z : Separator V Tm r ς q) (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsCutoffPair V r χs χy) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
        0 ≤ energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε)
          (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) -
          (capacity Tm ε).toReal ∧
        energyForm V ε (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε)
          (trialGradient Z χs χy (saddleCorrectorData V hS) p M ε) -
          (capacity Tm ε).toReal ≤ C * (ε : ℝ) ^ (M + 1) * saddleK V ε := by
  obtain ⟨hS, hglobal⟩ := global_corrector V Tm r hN ς hς q hq Z χs χy hχ
  refine ⟨hS, fun p hp M => ?_⟩
  obtain ⟨u, g, rfl, rfl, hadm, ⟨C, hres⟩, _⟩ := hglobal p hp M
  refine ⟨C, fun ε => ?_⟩
  obtain ⟨h, _, k, _, hh, _⟩ := (Poisson.poisson_variational_and_averaging V Tm).1 ε
  exact capacity_excess_le_of_residual V Tm ε _ h _ k (hadm ε) hh
    (C * (ε : ℝ) ^ (M + 1) * saddleK V ε) (hres ε)

/-- For each corrector sequence and truncation order `M`, the capacity divided by `saddleK V ε`
differs from the degree `M` polynomial with coefficients `energyCoeff` by `O(ε^(M+1))` as `ε`
decreases to zero. -/
theorem capacity_beta_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(capacity Tm ε).toReal / saddleK V ε -
          (∑ n ∈ Finset.range (M + 1),
            energyCoeff (saddleCorrectorData V hS) p M n * (ε : ℝ) ^ n)| ≤
          C * (ε : ℝ) ^ (M + 1) := by
  obtain ⟨ρ, hρ, hpassage⟩ := exists_saddle_passage Tm
  obtain ⟨hscale, hN, ⟨ς, hς, _, hseparator⟩, _⟩ := hpassage ρ ⟨hρ, le_rfl⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hscale⟩
  have hLam := (saddleAxis_spec V).1
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr (div_pos hρ (mul_pos (by norm_num) hLam))
  obtain ⟨q, hq⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hseparator q hq
  obtain ⟨χs, χy, hχ⟩ := (exists_cutoff_pair V r).1
  obtain ⟨hS, hexpansion⟩ := trial_energy_expansion V Tm r hN ς hς q hq Z χs χy hχ
  obtain ⟨_, hexcess⟩ := trial_energy_excess V Tm r hN ς hς q hq Z χs χy hχ
  refine ⟨hS, fun p hp M => ?_⟩
  obtain ⟨C₁, ε₀, hε₀, h₁⟩ := hexpansion p hp M
  obtain ⟨C₂, h₂⟩ := hexcess p hp M
  refine ⟨C₂ + C₁, ε₀, hε₀, fun ε hε => ?_⟩
  have hεpos := noise_pos ε
  have hK : 0 < saddleK V ε := by
    rw [saddle_capacity_normalization Tm ε]
    have hdet := abs_pos.mpr V.isEKPotential.det_z_ne_zero
    positivity
  let g := trialGradient Z χs χy (saddleCorrectorData V hS) p M ε
  let trialEnergy := energyForm V ε g g
  let cap := (capacity Tm ε).toReal
  let K := saddleK V ε
  let series := ∑ n ∈ Finset.range (M + 1),
    energyCoeff (saddleCorrectorData V hS) p M n * (ε : ℝ) ^ n
  obtain ⟨hnonneg, hbound⟩ := h₂ ε
  have hnormalized : |cap / K - trialEnergy / K| ≤ C₂ * (ε : ℝ) ^ (M + 1) := by
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg hnonneg hK.le)]
    exact (div_le_iff₀ hK).mpr hbound
  change |cap / K - series| ≤ _
  rw [add_mul]
  exact (abs_sub_le (cap / K) (trialEnergy / K) series).trans (add_le_add hnormalized (h₁ ε hε))

/-- Terms above `n` in a finite power sum are negligible relative to `x ^ n`. -/
private theorem power_sum_tail_isLittleO (a : ℕ → ℝ) (M n : ℕ) (hn : n ≤ M) :
    (fun x : ℝ => (∑ k ∈ Finset.range (M + 1), a k * x ^ k) -
      ∑ k ∈ Finset.range (n + 1), a k * x ^ k) =o[𝓝[>] 0] fun x => x ^ n := by
  have htail : (fun x : ℝ =>
      ∑ k ∈ Finset.range (M + 1) \ Finset.range (n + 1), a k * x ^ k)
      =o[𝓝[>] 0] fun x => x ^ n := by
    apply Asymptotics.IsLittleO.fun_sum
    intro k hk
    have hnk : n < k := by
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      omega
    exact ((Asymptotics.isLittleO_pow_pow hnk).const_mul_left (a k)).mono
      nhdsWithin_le_nhds
  refine htail.congr_left fun x => ?_
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (Finset.range_mono (by omega)))

/-- For a fixed corrector sequence, the energy coefficients computed at truncation orders `M` and
`M'` agree at every index `n ≤ min M M'`. -/
theorem energy_coeff_consistency {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
      ∀ M M' n : ℕ, n ≤ min M M' →
        energyCoeff (saddleCorrectorData V hS) p M n =
          energyCoeff (saddleCorrectorData V hS) p M' n := by
  obtain ⟨hS, hexpansion⟩ := capacity_beta_expansion V Tm
  refine ⟨hS, fun p hp M M' n => ?_⟩
  let a := energyCoeff (saddleCorrectorData V hS) p M
  let b := energyCoeff (saddleCorrectorData V hS) p M'
  obtain ⟨C₁, ε₁, hε₁, h₁⟩ := hexpansion p hp M
  obtain ⟨C₂, ε₂, hε₂, h₂⟩ := hexpansion p hp M'
  have hpoly : (fun x : ℝ => (∑ k ∈ Finset.range (M + 1), a k * x ^ k) -
      ∑ k ∈ Finset.range (M' + 1), b k * x ^ k)
      =O[𝓝[>] 0] fun x => x ^ (min M M' + 1) := by
    apply Asymptotics.IsBigOWith.isBigO (c := |C₁| + |C₂|)
    apply Asymptotics.IsBigOWith.of_bound
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      (eventually_le_nhds hε₁).filter_mono nhdsWithin_le_nhds,
      (eventually_le_nhds hε₂).filter_mono nhdsWithin_le_nhds] with x hx hx1 hxε₁ hxε₂
    have hxpos : 0 < x := hx
    let ε : Ioc (0 : ℝ) 1 := ⟨x, hxpos, hx1⟩
    have ha := h₁ ε hxε₁
    have hb := h₂ ε hxε₂
    have hpow₁ := pow_le_pow_of_le_one hxpos.le hx1
      (Nat.add_le_add_right (min_le_left M M') 1)
    have hpow₂ := pow_le_pow_of_le_one hxpos.le hx1
      (Nat.add_le_add_right (min_le_right M M') 1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxpos.le _)]
    calc
      _ ≤ |(capacity Tm ε).toReal / saddleK V ε -
            (∑ k ∈ Finset.range (M + 1), a k * x ^ k)| +
          |(capacity Tm ε).toReal / saddleK V ε -
            (∑ k ∈ Finset.range (M' + 1), b k * x ^ k)| := by
        simpa only [abs_sub_comm] using abs_sub_le
          (∑ k ∈ Finset.range (M + 1), a k * x ^ k)
          ((capacity Tm ε).toReal / saddleK V ε)
          (∑ k ∈ Finset.range (M' + 1), b k * x ^ k)
      _ ≤ C₁ * x ^ (M + 1) + C₂ * x ^ (M' + 1) := add_le_add ha hb
      _ ≤ |C₁| * x ^ (M + 1) + |C₂| * x ^ (M' + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg hxpos.le _))
          (mul_le_mul_of_nonneg_right (le_abs_self C₂) (pow_nonneg hxpos.le _))
      _ ≤ |C₁| * x ^ (min M M' + 1) + |C₂| * x ^ (min M M' + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow₁ (abs_nonneg C₁))
          (mul_le_mul_of_nonneg_left hpow₂ (abs_nonneg C₂))
      _ = _ := (add_mul _ _ _).symm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hnM := hn.trans (min_le_left M M')
    have hnM' := hn.trans (min_le_right M M')
    have hsum (x : ℝ) : (∑ k ∈ Finset.range n, a k * x ^ k) =
        ∑ k ∈ Finset.range n, b k * x ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact congrArg (fun c : ℝ => c * x ^ k)
        (ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).le.trans hn))
    have hsmall := hpoly.trans_isLittleO
      ((Asymptotics.isLittleO_pow_pow (by omega : n < min M M' + 1)).mono
        nhdsWithin_le_nhds)
    have hcoeff : (fun x : ℝ => x ^ n • (a n - b n))
        =o[𝓝[>] 0] fun x => x ^ n := by
      refine ((hsmall.sub (power_sum_tail_isLittleO a M n hnM)).add
        (power_sum_tail_isLittleO b M' n hnM')).congr_left fun x => ?_
      simp only [Finset.sum_range_succ, hsum, smul_eq_mul]
      ring
    have hne : ∃ᶠ x : ℝ in 𝓝[>] 0, ‖x ^ n‖ ≠ 0 := by
      apply Filter.Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact norm_ne_zero_iff.mpr (pow_ne_zero n (ne_of_gt hx))
    exact sub_eq_zero.mp ((Asymptotics.isLittleO_smul_const_self_iff
      (Filter.Eventually.of_forall fun x => norm_nonneg (x ^ n)) hne
      (fun r : ℝ => norm_smul r (a n - b n))).mp hcoeff)

/-- For a corrector sequence, the coefficient `energyCoeff` at truncation order `M` and index
`n ≤ M` equals `capCoeff` at index `n`. -/
theorem energy_coeff_eq_capCoeff {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        ∀ n M : ℕ, n ≤ M →
          energyCoeff (saddleCorrectorData V hS) p M n =
            capCoeff (saddleCorrectorData V hS) p hp n := by
  obtain ⟨hS, hconsistency⟩ := energy_coeff_consistency V Tm
  refine ⟨hS, fun p hp n M hn => ?_⟩
  rw [hconsistency p hp M n n (le_min hn le_rfl)]
  unfold energyCoeff energyPolynomial capCoeff
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  have hkj : k + j ≤ 2 * n := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact ite_eq_left hkj

/-- The capacity divided by `saddleK V ε` has an expansion with coefficients `capCoeff` for each
corrector sequence. The constant coefficient is one, and truncation at degree `M` gives an error of
`O(ε^(M+1))` as `ε` decreases to zero. -/
theorem capacity_all_orders {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 0 = 1 ∧
        ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |(capacity Tm ε).toReal / saddleK V ε -
              (∑ n ∈ Finset.range (M + 1),
                capCoeff (saddleCorrectorData V hS) p hp n * (ε : ℝ) ^ n)| ≤
              C * (ε : ℝ) ^ (M + 1) := by
  obtain ⟨hS, hexpansion⟩ := capacity_beta_expansion V Tm
  obtain ⟨_, hcoeff⟩ := energy_coeff_eq_capCoeff V Tm
  obtain ⟨_, hzero⟩ := capCoeff_zero V
  refine ⟨hS, fun p hp => ⟨hzero p hp, fun M => ?_⟩⟩
  obtain ⟨C, ε₀, hε₀, hbound⟩ := hexpansion p hp M
  refine ⟨C, ε₀, hε₀, fun ε hε => ?_⟩
  have hsum : (∑ n ∈ Finset.range (M + 1),
      energyCoeff (saddleCorrectorData V hS) p M n * (ε : ℝ) ^ n) =
      ∑ n ∈ Finset.range (M + 1),
        capCoeff (saddleCorrectorData V hS) p hp n * (ε : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hcoeff p hp n M (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  rw [← hsum]
  exact hbound ε hε

end EyringKramer.CorrectorAnalysis
