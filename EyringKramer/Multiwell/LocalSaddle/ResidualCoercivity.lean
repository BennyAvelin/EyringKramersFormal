/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Multiwell.Analytic.Coercivity
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.ProfileCalculus
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Multiwell.LocalSaddle.ResidualFields
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Multiwell.LocalSaddle.TrialPatch
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # All-minima coercivity and the saddle-box residual -/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

/-- A zero-trace box variation belongs to the all-minima Dirichlet class when the box closure
misses the minimum balls. Its whole-space Gibbs norm is controlled by its energy on the box. -/
theorem variation_all_minima_coercivity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        MemVariation N v g → MemWeightedH1ZeroOn U.U ε A.allBalls v g ∧
          (∫ x, |v x| ^ 2 ∂gibbs U.U ε) ≤
            C * (ε : ℝ)⁻¹ * Real.exp (η / ε) * gibbsEnergyOn U.U ε N.domain g g := by
  intro η hη
  obtain ⟨C, hC, hcoerc⟩ := (Analytic.gibbs_dirichlet_coercivity U).2.1 L A η hη
  obtain ⟨_, htrace, _, _⟩ := affine_trace_class N
  obtain ⟨a, ha, b, hbound⟩ := U.quadratic_lower
  have hlower (x : EuclideanSpace ℝ (Fin d)) : -b ≤ U.U x := by
    calc
      -b = 0 - b := (zero_sub b).symm
      _ ≤ a * ‖x‖ ^ 2 - b := sub_le_sub_right (mul_nonneg ha.le (sq_nonneg ‖x‖)) b
      _ ≤ U.U x := hbound x
  refine ⟨C, hC, fun ε v g hvar => ?_⟩
  obtain ⟨hweak, hv, hg, hvOutside⟩ := (memVariation_iff N v g).mp hvar
  obtain ⟨w, ⟨_, hgEq⟩, _⟩ := (htrace v g).mp hvar
  have hgOutside : ∀ᵐ x ∂gibbs U.U ε, x ∉ N.domain → g x = 0 := by
    filter_upwards [gibbs_absolutelyContinuous U.U ε hgEq] with x hx houtside
    exact hx.trans (indicator_of_notMem houtside _)
  have hμ : gibbs U.U ε ≤ ENNReal.ofReal (Real.exp (b / ε)) • volume := by
    rw [gibbs_eq_withDensity, ← withDensity_const]
    apply withDensity_mono
    refine ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (by simpa only [neg_neg] using neg_le_neg (hlower x)) ε.property.1.le
  have hvZero : ∀ᵐ x ∂volume, x ∈ A.allBalls → v x = 0 := by
    filter_upwards [hvOutside] with x hx hxA
    obtain ⟨m, hm⟩ := MinimumBalls.mem_allBalls.mp hxA
    exact hx fun hxN => Set.disjoint_left.mp (hA m) (subset_closure hxN) hm
  have hweighted : MemWeightedH1ZeroOn U.U ε A.allBalls v g :=
    ⟨⟨hweak, (hv.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ,
      (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ⟩, hvZero⟩
  have hvalue : (∫ x, (v x) ^ 2 ∂exteriorGibbs U.U ε A.allBalls) =
      ∫ x, (v x) ^ 2 ∂gibbs U.U ε := by
    rw [exteriorGibbs]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [gibbs_absolutelyContinuous U.U ε hvZero] with x hx houtside
    rw [hx (notMem_compl_iff.mp houtside), zero_pow (by decide : 2 ≠ 0)]
  have henergy : gibbsEnergy U.U ε g g = gibbsEnergyOn U.U ε N.domain g g := by
    rw [gibbsEnergy, gibbsEnergyOn]
    congr 1
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hgOutside] with x hx houtside
    rw [hx houtside, inner_zero_right]
  refine ⟨hweighted, ?_⟩
  simpa only [hvalue, henergy, sq_abs, zero_add] using hcoerc ε v g hweighted

/-- At fixed noise the scalar cutoff source is square-integrable against the Gibbs measure. -/
private theorem cutoff_source_memLp {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} {N : SaddleBox z} (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ)
    (ε : Ioc (0 : ℝ) 1) :
    MemLp (cutoffSource F p χ n ε) 2 (gibbs U.U ε) := by
  let δ := Real.sqrt (ε : ℝ)
  let ξ := fun x : EuclideanSpace ℝ (Fin d) => δ⁻¹ • (x - z.val)
  let J := fun y : EuclideanSpace ℝ (Fin d) =>
    ∑ m ∈ Finset.range (n + 1), δ ^ m • current F.data p m y
  have hξ : Continuous ξ := by
    dsimp only [ξ]
    fun_prop
  have hCurrent (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (current F.data p m) := by
    apply ContDiff.sum
    intro k _
    exact (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := (⊤ : ℕ∞))
      (weightPoly F.data.P (m - k))).smul (profile_gradient_contDiff F p hp k)
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J :=
    ContDiff.sum fun m _ => (hCurrent m).const_smul (δ ^ m)
  have hExponent := (weight_exponent_continuation U.U U.smooth z.val ∅
    (starConvex_empty _) Bornology.isBounded_empty z.precision F.posDef z.property.1
    (by simp)).1.continuous
  have hScale : Continuous (fun y : EuclideanSpace ℝ (Fin d) => (δ, y)) :=
    (continuous_const (y := δ)).prodMk continuous_id
  have hθ : Continuous (fun x => normalizedWeight U.U z.val δ (ξ x)) := by
    change Continuous (Real.exp ∘
      ((fun q : ℝ × EuclideanSpace ℝ (Fin d) => weightExponent U.U z.val q.1 q.2) ∘
        (fun y => (δ, y))) ∘ ξ)
    exact (Real.continuous_exp.comp (hExponent.comp hScale)).comp hξ
  have hcoef : Continuous (fun x => -δ / normalizedWeight U.U z.val δ (ξ x)) :=
    (continuous_const (y := -δ)).div hθ (fun _ => Real.exp_ne_zero _)
  have hgrad : Continuous (gradient χ) := hχ.1.continuous_gradient (by simp)
  have hSource : Continuous (cutoffSource F p χ n ε) :=
    hcoef.mul ((hJ.continuous.comp hξ).inner hgrad)
  have hcompact : HasCompactSupport (cutoffSource F p χ n ε) :=
    hχ.2.2.2.1.mono_of_forall_gradient fun x _ hx => by
      simp only [cutoffSource, hx, inner_zero_right, mul_zero]
  let : IsLocallyFiniteMeasure (gibbs U.U ε) := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  exact hSource.memLp_of_hasCompactSupport hcompact

/-- The cutoff source pairs with a zero-trace box variation at an exponentially small rate.
The gap is fixed before the loss in all-minima coercivity is chosen.
This adapts the pairing argument in `Correctors/Analysis/Source.lean`. -/
theorem cutoff_source_pairing {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m)))
    (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → η < c / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
        ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N v g →
          |∫ x in N.domain, cutoffSource F p χ n ε x * v x ∂gibbs U.U ε| ≤
            C * (Real.sqrt (ε : ℝ))⁻¹ * Real.exp (-(L.H + c - η) / (2 * (ε : ℝ))) *
              Real.sqrt (gibbsEnergyOn U.U ε N.domain g g) := by
  obtain ⟨B, c₀, hB, hc₀, hsource⟩ := cutoff_current_source N F p hp χ hχ n
  let c := c₀ / 2
  refine ⟨c, half_pos hc₀, fun η hη _ => ?_⟩
  obtain ⟨D, hD, hcoerc⟩ := variation_all_minima_coercivity N A hA η hη
  refine ⟨Real.sqrt (B * D), Real.sqrt_pos.mpr (mul_pos hB hD), fun ε v g hv => ?_⟩
  let μ := gibbs U.U ε
  let S := cutoffSource F p χ n ε
  let E := gibbsEnergyOn U.U ε N.domain g g
  obtain ⟨hweighted, htest⟩ := hcoerc ε v g hv
  have hvLp : MemLp v 2 μ := hweighted.1.2.1
  have hvAbsSq : Integrable (fun x => |v x| ^ 2) μ := by
    simpa only [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm hvLp.aestronglyMeasurable).mp hvLp
  have hvBox : (∫ x in N.domain, |v x| ^ 2 ∂μ) ≤
      D * (ε : ℝ)⁻¹ * Real.exp (η / ε) * E :=
    (setIntegral_le_integral hvAbsSq (ae_of_all _ fun _ => sq_nonneg _)).trans htest
  have hSBox : (∫ x in N.domain, |S x| ^ 2 ∂μ) ≤ B * Real.exp (-(L.H + c) / ε) := by
    refine (hsource ε).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    exact div_le_div_of_nonneg_right
      (neg_le_neg (add_le_add le_rfl (half_le_self hc₀.le))) ε.property.1.le
  have hcs : (∫ x in N.domain, |S x * v x| ∂μ) ≤
      Real.sqrt (∫ x in N.domain, |S x| ^ 2 ∂μ) *
        Real.sqrt (∫ x in N.domain, |v x| ^ 2 ∂μ) := by
    simpa only [RCLike.inner_apply', conj_trivial, Real.norm_eq_abs] using
      (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (μ.restrict N.domain) S v
        ((cutoff_source_memLp F p hp χ hχ n ε).mono_measure Measure.restrict_le_self)
        (hvLp.mono_measure Measure.restrict_le_self)).2
  calc
    |∫ x in N.domain, S x * v x ∂μ| ≤ _ := abs_integral_le_integral_abs.trans hcs
    _ ≤ Real.sqrt (B * Real.exp (-(L.H + c) / ε)) *
        Real.sqrt (D * (ε : ℝ)⁻¹ * Real.exp (η / ε) * E) :=
      mul_le_mul (Real.sqrt_le_sqrt hSBox) (Real.sqrt_le_sqrt hvBox)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (B * D * (ε : ℝ)⁻¹ * Real.exp (-(L.H + c - η) / ε) * E) := by
      rw [← Real.sqrt_mul (mul_nonneg hB.le (Real.exp_nonneg _))]
      congr 1
      rw [show -(L.H + c - η) / (ε : ℝ) = -(L.H + c) / ε + η / ε by ring, Real.exp_add]
      ring
    _ = _ := by
      have hcoef : 0 ≤ B * D * (ε : ℝ)⁻¹ :=
        mul_nonneg (mul_nonneg hB.le hD.le) (inv_nonneg.mpr ε.property.1.le)
      rw [Real.sqrt_mul (mul_nonneg hcoef (Real.exp_nonneg _)), Real.sqrt_mul hcoef,
        Real.sqrt_mul (mul_nonneg hB.le hD.le), Real.sqrt_inv, ← Real.exp_half]
      rw [show -(L.H + c - η) / (ε : ℝ) / 2 = -(L.H + c - η) / (2 * (ε : ℝ)) by ring]

/-- The field remainder, cutoff source and patch bound the trial residual at order
`(√ε) ^ (n + 1)` in units of the saddle scale and the test energy.
This adapts the assembly in `Correctors/Analysis/Residual.lean`. -/
theorem trial_residual_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m)))
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N v g →
        |gibbsEnergyOn U.U ε N.domain (gradient (trial N F p χ n ε)) g| ≤
          C * (Real.sqrt (ε : ℝ)) ^ (n + 1) * Real.sqrt (energyScale d L.H ε) *
            Real.sqrt (gibbsEnergyOn U.U ε N.domain g g) := by
  obtain ⟨Cr, _, hCr, _, hr⟩ := weighted_field_pairing N F p hp χ hχ n
  obtain ⟨c, hc, hsource⟩ := cutoff_source_pairing N F p hp χ hχ A hA n
  obtain ⟨Cs, hCs, hs⟩ := hsource (c / 4) (by positivity) (by linarith only [hc])
  obtain ⟨Cp, cp, hCp, hcp, hpenergy⟩ := patch_energy_bound N F p hp χ hχ n
  obtain ⟨_, _, _, _, hcurrent⟩ := cutoff_current_source N F p hp χ hχ n
  obtain ⟨_, _, htest⟩ := variation_all_minima_coercivity N A hA (c / 4) (by positivity)
  let γ := min cp (c - c / 4)
  let a : ℝ := ↑(n + 1 : ℕ) + (d : ℝ) / 2
  have hγ : 0 < γ := lt_min hcp (by linarith only [hc])
  obtain ⟨T, hT, hdecay⟩ := Analytic.inv_rpow_mul_exp_le (a + 1) (by positivity) γ hγ
  refine ⟨Cr + Cs * Real.sqrt T + Real.sqrt Cp * Real.sqrt T, by positivity, ?_⟩
  intro ε v g hv
  let X := EuclideanSpace ℝ (Fin d)
  let μ := (gibbs U.U ε).restrict N.domain
  let pair := gibbsEnergyOn U.U ε N.domain
  let m := mainField F p χ n ε
  let b := patchField N F p χ n ε
  let r := residualField F p χ n ε
  let s := ∫ x in N.domain, cutoffSource F p χ n ε x * v x ∂gibbs U.U ε
  let W := (ε : ℝ)⁻¹ * Real.exp (-(L.H + γ) / ε)
  let q := (Real.sqrt (ε : ℝ)) ^ (n + 1) * Real.sqrt (energyScale d L.H ε)
  let G := Real.sqrt (pair g g)
  have he := ε.property.1
  have hphase {t : ℝ} (ht : γ ≤ t) :
      Real.exp (-(L.H + t) / (ε : ℝ)) ≤ Real.exp (-(L.H + γ) / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right ht _)) he.le)
  -- The common exponential bound absorbs the inverse noise from the cutoff source.
  have hW : Real.sqrt W ≤ Real.sqrt T * q := by
    have hpow : (ε : ℝ) ^ a * Real.exp (-L.H / ε) =
        (ε : ℝ) ^ (n + 1) * energyScale d L.H ε := by
      dsimp only [a]
      rw [Real.rpow_add he, Real.rpow_natCast, energyScale, mul_assoc]
    have hbound : W ≤ T * ((ε : ℝ) ^ (n + 1) * energyScale d L.H ε) := by
      calc
        W = (ε : ℝ) ^ a * ((ε : ℝ) ^ (-(a + 1)) * Real.exp (-(L.H + γ) / ε)) := by
          rw [← mul_assoc, ← Real.rpow_add he, show a + -(a + 1) = -1 by ring,
            Real.rpow_neg_one]
        _ ≤ (ε : ℝ) ^ a * (T * Real.exp (-L.H / ε)) :=
          mul_le_mul_of_nonneg_left ((hdecay ε).2 _ _ (by ring)) (Real.rpow_nonneg he.le _)
        _ = _ := by rw [mul_left_comm, hpow]
    have hsqrtPow : Real.sqrt ((ε : ℝ) ^ (n + 1)) = (Real.sqrt (ε : ℝ)) ^ (n + 1) := by
      simp only [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul he.le]
      rw [mul_comm]
    simpa only [q, Real.sqrt_mul hT.le, Real.sqrt_mul (pow_nonneg he.le _), hsqrtPow]
      using Real.sqrt_le_sqrt hbound
  have hs' : |s| ≤ Cs * Real.sqrt T * q * G := by
    have hcoef : (Real.sqrt (ε : ℝ))⁻¹ * Real.exp (-(L.H + c - c / 4) / (2 * (ε : ℝ))) ≤
        Real.sqrt W := by
      rw [show -(L.H + c - c / 4) / (2 * (ε : ℝ)) = -(L.H + (c - c / 4)) / ε / 2 by ring,
        Real.exp_half, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr he.le)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hphase (min_le_right _ _))
        (inv_nonneg.mpr he.le))
    calc
      |s| ≤ Cs * ((Real.sqrt (ε : ℝ))⁻¹ *
          Real.exp (-(L.H + c - c / 4) / (2 * (ε : ℝ)))) * G := by
        simpa only [← mul_assoc] using hs ε v g hv
      _ ≤ Cs * (Real.sqrt T * q) * G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef.trans hW) hCs.le)
          (Real.sqrt_nonneg _)
      _ = _ := by simp only [mul_assoc]
  have hξ : Continuous (fun x : X => (Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) := by fun_prop
  have hm : Continuous m :=
    (hχ.1.continuous.div_const _).smul (continuous_finsetSum _ fun k _ =>
      (continuous_const (y := (Real.sqrt (ε : ℝ)) ^ k)).smul
        ((profile_gradient_contDiff F p hp k).continuous.comp hξ))
  have hQ : Continuous (profileSum F.data p n (Real.sqrt (ε : ℝ))) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul
      (show Differentiable ℝ (profile F.data p k) from fun x =>
        ((profile_gradient F p hp).1 k x).differentiableAt).continuous
  have hb : Continuous b := by
    have hb' : b = fun x => (1 - χ x) • gradient (lifting N) x +
        (profileSum F.data p n (Real.sqrt (ε : ℝ))
          ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x) • gradient χ x := by
      funext x
      change patchField N F p χ n ε x = _
      rw [patchField, (trial_variation_and_gradient N F p hp χ hχ n ε).2 x]
      abel
    rw [hb']
    have hl := lifting_contDiff_one N
    exact ((continuous_const.sub hχ.1.continuous).smul
      (hl.continuous_gradient one_ne_zero)).add
        (((hQ.comp hξ).sub hl.continuous).smul (hχ.1.continuous_gradient (by simp)))
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hN := (affine_trace_class N).choose.measurableSet
  have hmem {f : X → X} (hf : Continuous f) : MemLp f 2 μ :=
    hf.continuousOn.memLp_restrict_of_subset_isCompact
      (Geometry.isCompact_sublevel U _) hN (box_subset_potential_sublevel N) 2
  have hg : MemLp g 2 μ := (htest ε v g hv).1.1.2.2.mono_measure Measure.restrict_le_self
  have hmPair := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ m g (hmem hm) hg).1
  have hbPair := integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ b g (hmem hb) hg
  have hbCS : |pair b g| ≤ Real.sqrt (pair b b) * G := by
    simp only [pair, G, gibbsEnergyOn, abs_mul, abs_of_nonneg he.le,
      real_inner_self_eq_norm_sq, Real.sqrt_mul he.le]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt he.le]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hbPair.2) he.le
  have hb' : |pair b g| ≤ Real.sqrt Cp * Real.sqrt T * q * G := by
    have hbound : pair b b ≤ Cp * W := by
      refine (hpenergy ε).trans (mul_le_mul_of_nonneg_left (?_) hCp.le)
      exact (hphase (min_le_left _ _)).trans (le_mul_of_one_le_left (Real.exp_nonneg _)
        (one_le_inv₀ he |>.mpr ε.property.2))
    have hsqrt := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_mul hCp.le] at hsqrt
    have h := hsqrt.trans (mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg Cp))
    simpa only [mul_assoc] using hbCS.trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  have hsplit : pair (gradient (trial N F p χ n ε)) g = pair m g + pair b g := by
    have heq : gradient (trial N F p χ n ε) = m + b := by
      funext x
      simp only [Pi.add_apply, b, patchField, m, add_sub_cancel]
    rw [heq]
    simp only [pair, gibbsEnergyOn, Pi.add_apply, inner_add_left]
    rw [integral_add hmPair hbPair.1, mul_add]
  have hm' : pair m g = pair r g + s :=
    (sub_eq_iff_eq_add.mp ((hcurrent ε).2 v g hv)).trans (add_comm _ _)
  suffices h : |pair (gradient (trial N F p χ n ε)) g| ≤
      (Cr + Cs * Real.sqrt T + Real.sqrt Cp * Real.sqrt T) * q * G by
    simpa only [pair, q, G, mul_assoc] using h
  rw [hsplit, hm']
  calc
    |pair r g + s + pair b g| ≤ |pair r g| + |s| + |pair b g| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ Cr * q * G + Cs * Real.sqrt T * q * G + Real.sqrt Cp * Real.sqrt T * q * G :=
      add_le_add (add_le_add (by simpa only [q, G, pair, r, mul_assoc] using hr ε v g hv) hs') hb'
    _ = _ := by ring

end EyringKramer.Multiwell.LocalSaddle

end
