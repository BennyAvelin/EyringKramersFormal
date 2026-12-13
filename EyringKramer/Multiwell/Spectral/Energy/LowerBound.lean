/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Energy.Pairing
import EyringKramer.Multiwell.Spectral.Analytic.Constants
import EyringKramer.Multiwell.Spectral.Energy.GroundedExtension
import EyringKramer.Multiwell.Spectral.Local.Trial
import EyringKramer.Multiwell.Spectral.Local.ConductanceBounds
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Poisson.Sobolev

/-! # The arbitrary-function energy lower bound -/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral.Energy

open Classical in
set_option linter.unusedVariables false in
/-- Complete the square against the signed trial at the reference means of `f`.
The constants are uniform in the noise and all attained minimizing representatives. -/
theorem energy_completion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    let θ := fun z : HeightSaddle L => (193 / 1024 : ℝ) * (N.box z).r
    let δb := if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c1 c2 : ℝ, 0 < c1 → c1 < σmin → c1 < σ0 / 2 →
      0 < c2 → c2 < δb / 2 → c2 < σ0 / 2 →
      ∃ C2 Ctr : ℝ, 0 ≤ C2 ∧ 0 ≤ Ctr ∧ ∀ c3 : ℝ, 0 < c3 → c3 ≤ min c1 c2 →
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf →
          let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
          let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          let K := LocalSaddle.energyScale d L.H ε
          let y := gibbsEnergy U.U ε gf gf
          let n := networkEnergy G D κ (fun v => cf v)
          let x2 := K * ‖cf‖ ^ 2
          let δ := Real.exp (-c3 / ε)
          n - C2 * δ * (3 * x2 + y) - Ctr * δ * x2 ≤ y := by
  classical
  intro σ σmin θ δb
  choose w₀ g₀ hv₀ hm₀ hs₀ hu₀ using fun (t : Noise) (e : ↥G.E) =>
    LocalSaddle.box_minimizer_exists_unique (N.box e.val) t
  let q₀ := fun t (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w₀ t e x
  let gz₀ := fun t (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + g₀ t e x
  let κ₀ := fun t (e : ↥G.E) =>
    gibbsEnergyOn U.U t (N.box e.val).domain (gz₀ t e) (gz₀ t e)
  have hw₀ (t : Noise) (e : ↥G.E) :
      LocalSaddle.MemVariation (N.box e.val) (w₀ t e) (g₀ t e) ∧
        IsSaddleConductance (N.box e.val) t (κ₀ t e) ∧
        gibbsEnergyOn U.U t (N.box e.val).domain (gz₀ t e) (gz₀ t e) = κ₀ t e := by
    obtain ⟨_, _, _, hc⟩ := LocalSaddle.affine_trace_class (N.box e.val)
    exact ⟨hv₀ t e, (hc t (κ₀ t e)).mpr ⟨⟨w₀ t e, g₀ t e, hv₀ t e, rfl⟩,
      hm₀ t e⟩, rfl⟩
  have htrial := signed_trial_estimates G N Bump χ hχ w₀ g₀ hv₀ hm₀
  obtain ⟨σtr, _, hσtr, _, htr⟩ := htrial.2.2
  obtain ⟨σp, hσp, hp⟩ := network_pairing G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
  refine ⟨min σtr σp, lt_min hσtr hσp, ?_⟩
  intro c1 c2 hc1 hcσ hc1tr hc2 hcδ hc2p
  have hrate : minCollarRate N = σmin := (collarRateMin_eq_minCollarRate N).symm
  obtain ⟨Ctr, htr⟩ := htr c1 hc1 (lt_min (by rwa [hrate])
    (hc1tr.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))))
  obtain ⟨C2, hC2, hp⟩ := hp c2 hc2 hcδ
    (hc2p.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  refine ⟨C2, max Ctr 0, hC2.le, le_max_right _ _, ?_⟩
  intro c3 _hc3 hc3 ε w gw κ hw f gf hf qz gz cf K y n x2 δ
  have hκ : κ = κ₀ ε := by
    funext e
    exact (LocalSaddle.conductance_exists_unique (N.box e.val) ε).1.unique
      (hw e).2.1 (hw₀ ε e).2.1
  let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => cf v)
  let gt := trialGradient N Bump G χ (q₀ ε) (gz₀ ε) cb
  have hH1 := (htrial.2.1 ε cb).1
  have hsplit := pairing_split G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
    ε (w₀ ε) (g₀ ε) (κ₀ ε) (hw₀ ε) f gf hf cf
  have hpair := hp ε (w₀ ε) (g₀ ε) (κ₀ ε) (hw₀ ε) f gf hf cf
  have heq := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hsplit.1.1).ae_eq
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hH1.1)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at heq
  have heqg : _ =ᵐ[gibbs U.U ε] _ := gibbs_absolutelyContinuous U.U ε
    (heq.mono fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx)
  have hepair := congrArg ((ε : ℝ) * ·) (integral_congr_ae
    (heqg.mono fun x hx => congrArg (fun v => inner ℝ v (gf x)) hx))
  change gibbsEnergy U.U ε _ gf = gibbsEnergy U.U ε gt gf at hepair
  dsimp only at hpair
  rw [hepair, ← hκ] at hpair
  change |gibbsEnergy U.U ε gt gf - n| ≤
    C2 * Real.exp (-c2 / ε) * Real.sqrt x2 * Real.sqrt (x2 + y) at hpair
  have hcb : ‖(WithLp.toLp 2 cb : EuclideanSpace ℝ ↥G.V)‖ = ‖cf‖ :=
    extendGrounded_norm G D cf
  have hnet : (∑ e : ↥G.E, κ₀ ε e *
      EyringKramer.Multiwell.Comparison.clusterDifference G cb e.val *
      EyringKramer.Multiwell.Comparison.clusterDifference G cb e.val) = n := by
    simp only [cb, clusterDifference_extendGrounded, ← hκ]
    rfl
  have henergy := htr ε cb cb
  change |gibbsEnergy U.U ε gt gt - _| ≤ _ at henergy
  rw [hnet, hcb] at henergy
  have hK : 0 ≤ K :=
    mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
  have hx2 : 0 ≤ x2 := mul_nonneg hK (sq_nonneg _)
  have hy : 0 ≤ y :=
    mul_nonneg ε.property.1.le (integral_nonneg fun _ => real_inner_self_nonneg)
  have hdecay (r : ℝ) (hr : c3 ≤ r) : Real.exp (-r / ε) ≤ δ :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)
  have hpair' : n - C2 * δ * Real.sqrt x2 * Real.sqrt (x2 + y) ≤
      gibbsEnergy U.U ε gt gf := by
    have hb := (abs_le.mp hpair).1
    have hd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdecay c2 (hc3.trans (min_le_right _ _))) hC2.le)
        (Real.sqrt_nonneg x2)) (Real.sqrt_nonneg (x2 + y))
    linarith only [hb, hd]
  have henergy' : gibbsEnergy U.U ε gt gt ≤ n + max Ctr 0 * δ * x2 := by
    have he := (abs_le.mp henergy).2
    have hd : Ctr * K * Real.exp (-c1 / ε) * ‖cf‖ * ‖cf‖ ≤
        max Ctr 0 * δ * x2 := calc
      _ = Ctr * Real.exp (-c1 / ε) * x2 := by dsimp only [x2]; ring
      _ ≤ max Ctr 0 * Real.exp (-c1 / ε) * x2 := by
        gcongr
        exact le_max_left _ _
      _ ≤ max Ctr 0 * δ * x2 := by
        gcongr
        exact hdecay c1 (hc3.trans (min_le_left _ _))
    linarith only [he, hd]
  have hnonneg := gibbsEnergy_self_nonneg U ε (gf + -gt)
  rw [gibbsEnergy_add_add_self U.U ε hf.1.2.2 hH1.2.2.neg] at hnonneg
  simp only [gibbsEnergy, Pi.neg_apply, inner_neg_right, inner_neg_left, neg_neg,
    integral_neg, mul_neg] at hnonneg
  change 0 ≤ y + -(2 * gibbsEnergy U.U ε gf gt) + gibbsEnergy U.U ε gt gt at hnonneg
  rw [gibbsEnergy_comm U.U ε gf gt] at hnonneg
  have hsqrt : 2 * Real.sqrt x2 * Real.sqrt (x2 + y) ≤ 3 * x2 + y := by
    have hs := two_mul_le_add_sq (Real.sqrt x2) (Real.sqrt (x2 + y))
    rw [Real.sq_sqrt hx2, Real.sq_sqrt (add_nonneg hx2 hy)] at hs
    linarith only [hs, hx2]
  have hsqrt' := mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg hC2.le (Real.exp_nonneg (-c3 / ε)))
  linarith only [hnonneg, hpair', henergy', hsqrt']


open Classical in
set_option linter.unusedVariables false in
/-- Absorb the homogeneous completion errors using all-noise grounded coercivity. -/
theorem energy_absorption {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    let θ := fun z : HeightSaddle L => (193 / 1024 : ℝ) * (N.box z).r
    let δb := if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c1 c2 : ℝ, 0 < c1 → c1 < σmin → c1 < σ0 / 2 →
      0 < c2 → c2 < δb / 2 → c2 < σ0 / 2 →
      ∀ c3 : ℝ, 0 < c3 → c3 ≤ min c1 c2 → ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf →
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          (1 - C * Real.exp (-c3 / ε)) * networkEnergy G D κ (fun v => cf v) ≤
            gibbsEnergy U.U ε gf gf := by
  classical
  intro σ σmin θ δb
  obtain ⟨σ0, hσ0, hcompletion⟩ :=
    energy_completion G A D N Bump χ hχ ref ηa η hηa haη hη Q hgap
  refine ⟨σ0, hσ0, ?_⟩
  intro c1 c2 hc1 hcσ hc1σ hc2 hcδ hc2σ c3 hc3 hc3le
  by_cases hVD : G.V = D
  · let : IsEmpty (FreeVertex G D) := ⟨fun v => v.property (hVD ▸ v.val.property)⟩
    refine ⟨1, zero_lt_one, ?_⟩
    intro ε w gw κ hw f gf hf cf
    have hzero : networkEnergy G D κ (fun v => cf v) = 0 := by
      simp only [networkEnergy_eq_sum, edgeDifference, Finset.univ_eq_empty,
        Finset.sum_empty, sub_self, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero]
    rw [hzero, mul_zero]
    exact mul_nonneg ε.property.1.le (integral_nonneg fun _ => real_inner_self_nonneg)
  choose κ₀ hκ₀ using fun (ε : Noise) (e : ↥G.E) =>
    (LocalSaddle.conductance_exists_unique (N.box e.val) ε).1.exists
  obtain ⟨Cκ, hCκ, _, hground⟩ := conductance_size_bounds G N κ₀ hκ₀
  obtain ⟨lambdaD, hlambdaD, _, _, hground⟩ := hground D hD hne hVD
  let k := lambdaD / Cκ
  have hk : 0 < k := div_pos hlambdaD (zero_lt_one.trans_le hCκ)
  obtain ⟨C2, Ctr, hC2, hCtr, hcompletion⟩ :=
    hcompletion c1 c2 hc1 hcσ hc1σ hc2 hcδ hc2σ
  let C := (3 * C2 + Ctr) / k + C2 + 1
  have hA : 0 ≤ (3 * C2 + Ctr) / k :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) hC2) hCtr) hk.le
  refine ⟨C, add_pos_of_nonneg_of_pos (add_nonneg hA hC2) zero_lt_one, ?_⟩
  intro ε w gw κ hw f gf hf cf
  have hκ : κ₀ ε = κ := by
    funext e
    exact (LocalSaddle.conductance_exists_unique (N.box e.val) ε).1.unique
      (hκ₀ ε e) (hw e).2.1
  let x2 := LocalSaddle.energyScale d L.H ε * ‖cf‖ ^ 2
  let n := networkEnergy G D κ (fun v => cf v)
  let y := gibbsEnergy U.U ε gf gf
  let δ := Real.exp (-c3 / ε)
  have hδ : 0 ≤ δ := Real.exp_nonneg _
  have hx2 : 0 ≤ x2 := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)) (sq_nonneg _)
  have hcoerc : k * x2 ≤ n := by
    have hc := (hground ε cf).1
    rw [hκ] at hc
    exact (mul_assoc k _ _).symm.trans_le hc
  have hn : 0 ≤ n := (mul_nonneg hk.le hx2).trans hcoerc
  have hx : x2 ≤ n / k := (le_div_iff₀ hk).mpr (by
    simpa only [mul_comm] using hcoerc)
  have herror := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC2) hCtr) hδ)
  have hcomp := hcompletion c3 hc3 hc3le ε w gw κ hw f gf hf
  change n - C2 * δ * (3 * x2 + y) - Ctr * δ * x2 ≤ y at hcomp
  let a := (3 * C2 + Ctr) / k * δ
  let b := C2 * δ
  have ha : 0 ≤ a := mul_nonneg hA hδ
  have hb : 0 ≤ b := mul_nonneg hC2 hδ
  have herror' : (3 * C2 + Ctr) * δ * x2 ≤ a * n := by
    exact herror.trans_eq (by dsimp only [a]; ring)
  have hmain : (1 - a) * n ≤ (1 + b) * y := by
    dsimp only [b]
    nlinarith only [hcomp, herror']
  have hratio : (1 - a - b) * (1 + b) ≤ 1 - a := by
    nlinarith only [mul_nonneg ha hb, sq_nonneg b]
  have hresult : (1 - a - b) * n ≤ y := by
    apply (mul_le_mul_iff_right₀ (add_pos_of_pos_of_nonneg zero_lt_one hb)).mp
    calc
      (1 + b) * ((1 - a - b) * n) = ((1 - a - b) * (1 + b)) * n := by ring
      _ ≤ (1 - a) * n := mul_le_mul_of_nonneg_right hratio hn
      _ ≤ (1 + b) * y := hmain
  have hprefactor : 1 - C * δ ≤ 1 - a - b := by
    dsimp only [C, a, b]
    nlinarith only [hδ]
  exact (mul_le_mul_of_nonneg_right hprefactor hn).trans hresult

open Classical in
set_option linter.unusedVariables false in
/-- The network energy of the free reference means gives a relative lower bound for
the Gibbs energy of every admissible function at every noise level. -/
theorem energy_lower_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (N : SaddleNeighborhoods A 0) (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (hgap : ∀ z : HeightSaddle L,
      (193 / 1024 : ℝ) * (N.box z).r + η < (439 / 2048 : ℝ) * (N.box z).r) :
    let σ := fun z : HeightSaddle L => (439 / 2048 : ℝ) * (N.box z).r
    let σmin := if Nonempty (HeightSaddle L) then sInf (Set.range σ) else 1
    let θ := fun z : HeightSaddle L => (193 / 1024 : ℝ) * (N.box z).r
    let δb := if Nonempty (HeightSaddle L) then
      sInf (Set.range (fun z => σ z - θ z - η)) else 1
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c1 c2 : ℝ, 0 < c1 → c1 < σmin → c1 < σ0 / 2 →
      0 < c2 → c2 < δb / 2 → c2 < σ0 / 2 →
      ∀ c3 : ℝ, 0 < c3 → c3 ≤ min c1 c2 → ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, ∀ (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d)
        (κ : ↥G.E → ℝ)
        (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
          IsSaddleConductance (N.box e.val) ε (κ e) ∧
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e),
        ∀ (f : Point d → ℝ) (gf : Point d → Point d),
          MemWeightedH1ZeroOn U.U ε (targetSet A D) f gf →
          let cf : FreeVector G D := WithLp.toLp 2
            (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)
          (1 - C * Real.exp (-c3 / ε)) * networkEnergy G D κ (fun v => cf v) ≤
            gibbsEnergy U.U ε gf gf :=
  energy_absorption G A D hD hne N Bump χ hχ ref ηa η hηa haη hη Q hgap

end EyringKramer.Multiwell.Spectral.Energy
