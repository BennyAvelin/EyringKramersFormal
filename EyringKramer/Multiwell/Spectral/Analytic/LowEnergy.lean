/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Analytic.Localization
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
import EyringKramer.Multiwell.Analytic.Normalization
public import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Comparison.ReferenceCubes
import EyringKramer.Multiwell.Spectral.Analytic.Minmax
public import EyringKramer.Multiwell.Spectral.Interfaces.Anchors
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-! # Exponential rates for low-energy functions -/

public section

namespace EyringKramer.Multiwell.Spectral

set_option linter.unusedVariables false in
/-- Functions with vanishing slow anchors satisfy coercivity at the fast scale. -/
theorem fast_coercivity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
      DirichletGradient U ε (targetSet A D) f g → slowAnchor G A D 0 (a ε f) = 0 →
      massSq U ε f ≤ C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g := by
  intro J _γ₀ c₀ a _M Sμ _Fμ
  obtain ⟨C, hC⟩ := localization G A D hD hne N ref href h₁ ηa hηa Q η hη
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ε f g hfg hAnchor
  have hS : Sμ ε f = 0 := by
    simp only [Sμ, hAnchor, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero]
  have hUpper : massSq U ε f ≤ (1 + 1 + C * Real.exp (-c₀ / ε)) * Sμ ε f +
      C * (1 : ℝ)⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g :=
    (hC ε 1 zero_lt_one le_rfl f g hfg).1
  have hEnergy : 0 ≤ formEnergy U ε g := by
    rw [formEnergy_eq_gibbsEnergy]
    exact gibbsEnergy_self_nonneg U ε g
  calc
    massSq U ε f ≤ C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g := by
      simpa only [hS, mul_zero, zero_add, inv_one, mul_one] using hUpper
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (inv_nonneg.mpr ε.property.1.le))
        (Real.exp_nonneg _)) hEnergy

open MeasureTheory in
/-- The supplied reference-cube averages form a linear map on the weighted L² classes. -/
@[expose] noncomputable def l2AnchorLinearMap {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L}
    (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa : ℝ) (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (ε : Noise) : ScalarL2 U ε →ₗ[ℝ] FreeVector G D := by
  let a (f : ScalarL2 U ε) := anchorVector G D ref ηa Q f
  have hInt (f : ScalarL2 U ε) (v : ↥G.V) : IntegrableOn f (Q v).cube.set volume := by
    let K := A.ball (ref v).val
    have hK : IsCompact K := isCompact_closedBall _ _
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hLp : MemLp f 2 (volume.restrict K) :=
      memLp_restrict_of_memLp_withDensity hK
        (continuous_gibbsDensity U.smooth.continuous ε).continuousOn
        (fun x _ => Real.exp_pos _) (Lp.memLp f)
    have hIntK : IntegrableOn f K volume := hLp.integrable one_le_two
    exact hIntK.mono_set (fun _ hx => (Q v).inside_ball (subset_closure hx))
  have hlinear (f g : ScalarL2 U ε) (b c : ℝ) :
      a (b • f + c • g) = b • a f + c • a g := by
    have hae : (↑(b • f + c • g) : Point d → ℝ) =ᵐ[gibbs U.U ε]
        (fun x => b * f x + c * g x) := by
      refine (Lp.coeFn_add (b • f) (c • g)).trans ?_
      filter_upwards [Lp.coeFn_smul b f, Lp.coeFn_smul c g] with x hfx hgx
      exact congrArg₂ (· + ·) hfx hgx
    calc
      _ = anchorVector G D ref ηa Q (fun x => b * f x + c * g x) :=
        anchorVector_congr_ae G D ref ηa Q _ _
          ((ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mp hae)
      _ = _ := anchorVector_add_smul G D ref ηa Q f g (hInt f) (hInt g) b c
  exact
    { toFun := a
      map_add' := fun f g => by simpa only [one_smul] using hlinear f g 1 1
      map_smul' := fun b f => by
        simpa only [RingHom.id_apply, zero_smul, add_zero] using hlinear f f b 0 }

/-- The first min–max value above the slow dimension has a fast-scale lower bound. -/
theorem fast_minmax_lower {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (η : ℝ) (hη : 0 < η) :
    ∃ Qη : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val (η / 2),
      ∃ Cη : ℝ, 0 < Cη ∧
        let aη (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D :=
          (WithLp.toLp 2 (fun v =>
            EyringKramer.Multiwell.Comparison.referenceMean (Qη v.val).cube.set f))
        (∀ (ε : Noise) (W : Submodule ℝ (ScalarL2 U ε)),
          Module.finrank ℝ W = (slowVertices G A D 0).card + 1 →
          (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) →
          ∃ f ∈ W, f ≠ 0 ∧ slowAnchor G A D 0 (aη ε f) = 0 ∧
            ∀ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g →
              Cη⁻¹ * Real.exp (-(fastBarrier G A D hD hne 0 ref href + η) / ε) ≤
                rayleighValue U ε f g) ∧
        (∀ ε : Noise, Cη⁻¹ * Real.exp (-(fastBarrier G A D hD hne 0 ref href + η) / ε) ≤
          minmaxValue A D ε ⟨(slowVertices G A D 0).card + 1, Nat.succ_pos _⟩) := by
  classical
  have hhalf : 0 < η / 2 := half_pos hη
  let Qη : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val (η / 2) :=
    fun v => (EyringKramer.Multiwell.Comparison.exists_reference_cube
      (ref v).val (η / 2) hhalf).some
  obtain ⟨C, hC, hcoercivity⟩ :=
    fast_coercivity G A D hD hne N ref href h₁ (η / 2) hhalf Qη (η / 2) le_rfl
  let J := fastBarrier G A D hD hne 0 ref href
  let Cη := C / (η / 2)
  let lower (ε : Noise) := Cη⁻¹ * Real.exp (-(J + η) / ε)
  let k : ℕ+ := ⟨(slowVertices G A D 0).card + 1, Nat.succ_pos _⟩
  refine ⟨Qη, Cη, div_pos hC hhalf, ?_⟩
  intro aη
  have hexists (ε : Noise) (W : Submodule ℝ (ScalarL2 U ε))
      (hdim : Module.finrank ℝ W = (k : ℕ)) :
      ∃ f ∈ W, f ≠ 0 ∧ slowAnchor G A D 0 (aη ε f) = 0 ∧
        ∀ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g →
          lower ε ≤ rayleighValue U ε f g := by
    let full := l2AnchorLinearMap G D ref (η / 2) Qη ε
    let T := (restrictSlow G A D 0).comp (full.comp W.subtype)
    have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (hdim.symm ▸ k.property)
    have hlt : Module.finrank ℝ (SlowVector G A D 0) < Module.finrank ℝ W := by
      simp only [SlowVector, finrank_euclideanSpace, Fintype.card_coe, hdim]
      exact Nat.lt_succ_self (slowVertices G A D 0).card
    obtain ⟨f, hf, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hlt)
    have hfne : f.val ≠ 0 := fun h => hf₀ (Subtype.ext h)
    have hslow : slowAnchor G A D 0 (aη ε f.val) = 0 :=
      (slowAnchor_eq_restrict G A D ref (η / 2) Qη ε f.val 0).1.trans
        (LinearMap.mem_ker.mp hf)
    refine ⟨f.val, f.property, hfne, hslow, fun g hg => ?_⟩
    let κ := C * (ε : ℝ)⁻¹ * Real.exp ((J + η / 2) / ε)
    have hκ : 0 < κ := mul_pos (mul_pos hC (inv_pos.mpr ε.property.1)) (Real.exp_pos _)
    have hmass : 0 < massSq U ε f.val := Analytic.integral_sq_pos _ f.val hfne
    have hquot : κ⁻¹ ≤ rayleighValue U ε f.val g := by
      rw [rayleighValue_eq, le_div_iff₀ hmass]
      calc
        κ⁻¹ * massSq U ε f.val ≤ κ⁻¹ * (κ * formEnergy U ε g) :=
          mul_le_mul_of_nonneg_left (hcoercivity ε f.val g hg hslow) (inv_nonneg.mpr hκ.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    have hεexp : η / 2 ≤ (ε : ℝ) * Real.exp ((η / 2) / ε) := by
      rw [mul_comm]
      exact (div_le_iff₀ ε.property.1).mp
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hexp : Real.exp (-(J + η) / ε) * Real.exp ((η / 2) / ε) =
        Real.exp (-(J + η / 2) / ε) := by
      rw [← Real.exp_add, ← add_div]
      congr 2
      ring
    calc
      lower ε = (C⁻¹ * Real.exp (-(J + η) / ε)) * (η / 2) := by
        dsimp only [lower, Cη]
        rw [inv_div, div_eq_mul_inv]
        ring
      _ ≤ (C⁻¹ * Real.exp (-(J + η) / ε)) * ((ε : ℝ) * Real.exp ((η / 2) / ε)) :=
        mul_le_mul_of_nonneg_left hεexp (mul_nonneg (inv_nonneg.mpr hC.le) (Real.exp_nonneg _))
      _ = κ⁻¹ := by
        calc
          _ = (C⁻¹ * (ε : ℝ)) * (Real.exp (-(J + η) / ε) * Real.exp ((η / 2) / ε)) := by
            ring
          _ = _ := by
            rw [hexp, neg_div, Real.exp_neg]
            simp only [κ, mul_inv_rev, inv_inv, mul_comm]
      _ ≤ _ := hquot
  refine ⟨fun ε W hdim _ => hexists ε W hdim, fun ε => ?_⟩
  obtain ⟨_, _, _, _, _, hminmax⟩ := Analytic.minmax_variational A D ε k
  apply hminmax (lower ε)
  intro W hdim hadm
  obtain ⟨f, hfW, hf₀, _, hf⟩ := hexists ε W hdim
  obtain ⟨g, hg⟩ := hadm f hfW
  have hpos : 0 < Module.finrank ℝ W := hdim.symm ▸ k.property
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos hpos
  have hW : W ≠ ⊥ := Submodule.one_le_finrank_iff.mp hpos
  obtain ⟨_, _, _, hsup⟩ := Analytic.finite_rayleigh_set A D ε W hW hadm
  exact (hf g hg).trans (hsup f hfW hf₀ g hg)

set_option linter.unusedVariables false in
/-- Fast coercivity and the min–max lower bound above the slow dimension. -/
theorem fast_functions {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D :=
      (WithLp.toLp 2 (fun v =>
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    (∀ η : ℝ, ηa ≤ η → ∃ C : ℝ, 0 < C ∧
      ∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g → slowAnchor G A D 0 (a ε f) = 0 →
        massSq U ε f ≤ C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) ∧
    (∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 < Cη ∧ ∀ ε : Noise,
      Cη⁻¹ * Real.exp (-(J + η) / ε) ≤
        minmaxValue A D ε ⟨(slowVertices G A D 0).card + 1, Nat.succ_pos _⟩) := by
  intro J _γ₀ _c₀ a _M _Sμ _Fμ
  constructor
  · intro η hη
    exact fast_coercivity G A D hD hne N ref href h₁ ηa hηa Q η hη
  · intro η hη
    obtain ⟨_, Cη, hCη, hBounds⟩ := fast_minmax_lower G A D hD hne N ref href h₁ η hη
    exact ⟨Cη, hCη, hBounds.2⟩

private theorem clusterMass_mul_sq_nonneg {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) {v : Set (Point d)}
    (hv : IsCluster L v) (ε : Noise) (x : ℝ) : 0 ≤ clusterMass A hv ε * x ^ 2 :=
  mul_nonneg ((Interfaces.clusterMass_eq_gibbs A v hv ε).1.symm ▸
    MeasureTheory.measureReal_nonneg) (sq_nonneg x)

set_option linter.unusedVariables false in
/-- The localization error factors have a common exponential bound and a small-noise cutoff. -/
theorem low_energy_rates {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (h₂ : PathCondition G A D hD hne 0)
    (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (hηH : η < L.H - fastBarrier G A D hD hne 0 ref href) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D :=
      (WithLp.toLp 2 (fun v =>
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    let cStar := ((1 / 2 : ℝ) * min c₀ ((L.H - J - η) / 2))
    0 < cStar ∧ ∀ (CE C : ℝ),
      let τ := (fun ε : Noise => Real.exp (-(L.H - J - η) / (2 * (ε : ℝ))))
      let β := (fun ε : Noise => C * CE * (ε : ℝ)⁻¹ *
        Real.exp (-(L.H - J - η) / (2 * (ε : ℝ))))
      ∃ B : ℝ, 0 < B ∧ ∃ ε₁ : Noise,
        (∀ ε : Noise, |β ε| ≤ B * Real.exp (-cStar / ε) ∧
          τ ε ≤ B * Real.exp (-cStar / ε) ∧
          Real.exp (-c₀ / ε) ≤ B * Real.exp (-cStar / ε)) ∧
        (∀ ε : Noise, (ε : ℝ) ≤ ε₁ → β ε ≤ 1 / 2) := by
  intro J γ₀ c₀ _a _M _Sμ _Fμ cStar
  have hγ : 0 < γ₀ := (offcore G A D hD hne (N.above_h.trans N.below_H) h₁).1
  have hc₀ : 0 < c₀ := by
    rw [show c₀ = γ₀ / 4 from (offCoreGap_eq G A D hD hne).2.2.1]
    exact div_pos hγ (by norm_num)
  let rate := (L.H - J - η) / 2
  have hrate : 0 < rate := div_pos (sub_pos.mpr hηH) (by norm_num)
  have hcStar : 0 < cStar := mul_pos (by norm_num) (lt_min hc₀ hrate)
  have hcStar_rate : cStar < rate := by
    change (1 / 2 : ℝ) * min c₀ rate < rate
    linarith only [min_le_right c₀ rate, hrate]
  have hcStar_core : cStar ≤ c₀ := by
    change (1 / 2 : ℝ) * min c₀ rate ≤ c₀
    linarith only [min_le_left c₀ rate, hc₀]
  refine ⟨hcStar, ?_⟩
  intro CE C τ β
  obtain ⟨K, _, hK⟩ := EyringKramer.Multiwell.Analytic.inv_rpow_mul_exp_le
    1 zero_le_one (rate - cStar) (sub_pos.mpr hcStar_rate)
  let B := max 1 (|C * CE| * K)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hτ (ε : Noise) : τ ε = Real.exp (-rate / ε) := by
    dsimp only [τ, rate]
    simp only [neg_div, div_div]
  have hβ (ε : Noise) : |β ε| ≤ B * Real.exp (-cStar / ε) := by
    have hdecay : (ε : ℝ)⁻¹ * Real.exp (-rate / ε) ≤ K * Real.exp (-cStar / ε) := by
      simpa only [Real.rpow_neg_one] using (hK ε).2 rate cStar rfl
    change |C * CE * (ε : ℝ)⁻¹ * τ ε| ≤ _
    rw [hτ, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ε.property.1.le),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    calc
      _ ≤ |C * CE| * (K * Real.exp (-cStar / ε)) :=
        mul_le_mul_of_nonneg_left hdecay (abs_nonneg _)
      _ = (|C * CE| * K) * Real.exp (-cStar / ε) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hexp (ε : Noise) (r : ℝ) (hr : cStar ≤ r) :
      Real.exp (-r / ε) ≤ B * Real.exp (-cStar / ε) := by
    calc
      _ ≤ Real.exp (-cStar / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  let ε₁ : Noise := ⟨min 1 (cStar / (2 * B)),
    lt_min zero_lt_one (div_pos hcStar (by positivity)), min_le_left _ _⟩
  refine ⟨B, hB, ε₁, fun ε => ⟨hβ ε, hτ ε ▸ hexp ε rate hcStar_rate.le,
    hexp ε c₀ hcStar_core⟩, ?_⟩
  intro ε hε
  have hε' : (ε : ℝ) ≤ cStar / (2 * B) := hε.trans (min_le_right _ _)
  have hquot : 2 * B ≤ cStar / (ε : ℝ) := by
    rw [le_div_iff₀ ε.property.1, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 hε'
  calc
    β ε ≤ |β ε| := le_abs_self _
    _ ≤ B * Real.exp (-cStar / ε) := hβ ε
    _ = B / Real.exp (cStar / ε) := by
      rw [neg_div, Real.exp_neg]
      exact (div_eq_mul_inv _ _).symm
    _ ≤ 1 / 2 := (div_le_iff₀ (Real.exp_pos _)).2
      (by linarith only [hquot, Real.add_one_le_exp (cStar / ε)])

set_option linter.unusedVariables false in
/-- At the slow energy scale, the weighted slow-anchor mass determines the full mass. -/
theorem low_energy_mass_bounds {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (h₂ : PathCondition G A D hD hne 0)
    (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (hηH : η < L.H - fastBarrier G A D hD hne 0 ref href) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D :=
      (WithLp.toLp 2 (fun v =>
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    let cStar := ((1 / 2 : ℝ) * min c₀ ((L.H - J - η) / 2))
    0 < cStar ∧ ∀ CE : ℝ, ∃ ε₁ : Noise, ∃ C : ℝ, ∀ (ε : Noise), (ε : ℝ) ≤ ε₁ →
      ∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
        formEnergy U ε g ≤ CE * Real.exp (-L.H / ε) * massSq U ε f →
        ((1 - C * Real.exp (-cStar / ε)) * Sμ ε f ≤ massSq U ε f ∧
          massSq U ε f ≤ (1 + C * Real.exp (-cStar / ε)) * Sμ ε f) := by
  intro J _γ₀ c₀ a M Sμ _Fμ cStar
  obtain ⟨C, hloc⟩ := localization G A D hD hne N ref href h₁ ηa hηa Q η hη
  obtain ⟨hcStar, hrates⟩ := low_energy_rates G A D hD hne N ref href h₁ h₂ ηa hηa Q η hη hηH
  refine ⟨hcStar, fun CE => ?_⟩
  let c := |C|
  have hc : 0 ≤ c := abs_nonneg C
  obtain ⟨B, hB, ε₁, herr, hcut⟩ := hrates CE c
  let K := 3 + c + 2 * (1 + c) * B
  refine ⟨ε₁, K * B, ?_⟩
  intro ε hε f g hfg hE
  have he := ε.property.1
  let x := -(L.H - J - η) / (2 * (ε : ℝ))
  let τ := Real.exp x
  let β := c * CE * (ε : ℝ)⁻¹ * τ
  have hτ : 0 < τ := Real.exp_pos _
  have hτ₁ : τ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hηH).le) (by positivity))
  let z := Real.exp (-c₀ / ε)
  let δ := B * Real.exp (-cStar / ε)
  have hz : 0 ≤ z := Real.exp_nonneg _
  have hδ : 0 ≤ δ := mul_nonneg hB.le (Real.exp_nonneg _)
  have hδB : δ ≤ B := mul_le_of_le_one_right hB.le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcStar.le) he.le))
  have ⟨hβabs, hτerr, hzerr⟩ : |β| ≤ δ ∧ τ ≤ δ ∧ z ≤ δ := herr ε
  have hβerr : β ≤ δ := (le_abs_self β).trans hβabs
  have hβcut : β ≤ 1 / 2 := hcut ε hε
  let m := massSq U ε f
  let s := Sμ ε f
  let t := τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g
  have hm : 0 ≤ m := by
    rw [show m = massSq U ε f from rfl, massSq_eq_integral]
    exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hs : 0 ≤ s := by
    change 0 ≤ ∑ v : SlowVertex G A D 0, M ε v.val * slowAnchor G A D 0 (a ε f) v ^ 2
    exact Finset.sum_nonneg fun v _ =>
      clusterMass_mul_sq_nonneg A (G.vertex_cluster _ v.val.val.property) ε _
  have ht : 0 ≤ t := by
    dsimp only [t]
    rw [formEnergy_eq_gibbsEnergy]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hτ.le) (inv_nonneg.mpr he.le)) (Real.exp_nonneg _))
      (gibbsEnergy_self_nonneg U ε g)
  have hexp : τ⁻¹ * Real.exp ((J + η) / ε) * Real.exp (-L.H / ε) = τ := by
    dsimp only [τ]
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [x]
    rw [mul_comm (2 : ℝ), ← div_div]
    ring
  have htE : c * t ≤ β * m := calc
    _ ≤ c * (τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) *
        (CE * Real.exp (-L.H / ε) * m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) hc
    _ = (c * CE * (ε : ℝ)⁻¹) *
        (τ⁻¹ * Real.exp ((J + η) / ε) * Real.exp (-L.H / ε)) * m := by ring
    _ = β * m := by rw [hexp]
  obtain ⟨hu, hl⟩ := hloc ε τ hτ hτ₁ f g hfg
  let base := (1 + τ) * m
  have hbase : 0 ≤ base := mul_nonneg (by positivity) hm
  have hu' : m ≤ (1 + τ + C * z) * s + C * t := by
    simpa only [s, m, z, t, mul_assoc] using hu
  have hl' : s ≤ (1 + C * z) * (base + C * t) := by
    simpa only [s, m, z, t, base, mul_assoc] using hl
  -- The localization interface allows a signed constant.
  have habs (u v : ℝ) (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) : |u + C * v| ≤ u + c * v := by
    simpa only [c, abs_of_nonneg hu₀, abs_of_nonneg hv₀, abs_mul] using abs_add_le u (C * v)
  have hlu : s ≤ (1 + c * z) * (base + c * t) := calc
    _ ≤ (1 + C * z) * (base + C * t) := hl'
    _ ≤ |(1 + C * z) * (base + C * t)| := le_abs_self _
    _ = |1 + C * z| * |base + C * t| := abs_mul _ _
    _ ≤ _ := mul_le_mul (habs 1 z zero_le_one hz) (habs base t hbase ht)
      (abs_nonneg _) (by positivity)
  have hcz : c * z ≤ c * δ := mul_le_mul_of_nonneg_left hzerr hc
  have hβm : β * m ≤ δ * m := mul_le_mul_of_nonneg_right hβerr hm
  have hupper : m ≤ (1 + (1 + c) * δ) * s + β * m := by
    refine hu'.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hs)
      ((mul_le_mul_of_nonneg_right (le_abs_self C) ht).trans htE))
    have hCz := (mul_le_mul_of_nonneg_right (le_abs_self C) hz).trans hcz
    linarith only [hCz, hτerr]
  have hmrough : m ≤ 2 * (1 + (1 + c) * B) * s := by
    have hcoef := mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hδB (by positivity : 0 ≤ 1 + c)) 1) hs
    linarith only [hupper, hcoef, mul_le_mul_of_nonneg_right hβcut hm]
  have hmupper : m ≤ (1 + K * δ) * s := by
    dsimp only [K]
    linarith only [hupper, hβm, mul_le_mul_of_nonneg_left hmrough hδ]
  have hlower : s ≤ (1 + K * δ) * m := calc
    _ ≤ (1 + c * z) * (base + c * t) := hlu
    _ ≤ (1 + c * δ) * ((1 + 2 * δ) * m) := by
      refine mul_le_mul (add_le_add_right hcz 1) ?_ (add_nonneg hbase (mul_nonneg hc ht))
        (by positivity)
      dsimp only [base]
      linarith only [htE, hβm, mul_le_mul_of_nonneg_right hτerr hm]
    _ = (1 + (c + 2 + 2 * c * δ) * δ) * m := by ring
    _ ≤ _ := by
      have hcoef : c + 2 + 2 * c * δ ≤ K := by
        dsimp only [K]
        linarith only [mul_le_mul_of_nonneg_left hδB (by positivity : 0 ≤ 2 * c), hB.le]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_right hcoef hδ) 1) hm
  have hden : 0 < 1 + K * δ := by dsimp only [K]; positivity
  have hmlower : (1 - K * δ) * s ≤ m := calc
    _ ≤ s / (1 + K * δ) := (le_div_iff₀ hden).2 (calc
      _ = (1 - (K * δ) ^ 2) * s := by ring
      _ ≤ s := mul_le_of_le_one_left hs (sub_le_self _ (sq_nonneg _)))
    _ ≤ m := (div_le_iff₀ hden).2 (by simpa only [mul_comm m] using hlower)
  exact ⟨by simpa only [δ, mul_assoc] using hmlower,
    by simpa only [δ, mul_assoc] using hmupper⟩

open MeasureTheory in
set_option linter.unusedVariables false in
/-- Slow anchors determine low-energy subspaces, with a mass bound by the full anchor vector. -/
theorem low_energy_injective {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (h₂ : PathCondition G A D hD hne 0)
    (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (hηH : η < L.H - fastBarrier G A D hD hne 0 ref href) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D :=
      (WithLp.toLp 2 (fun v =>
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    let cStar := ((1 / 2 : ℝ) * min c₀ ((L.H - J - η) / 2))
    0 < cStar ∧ ∀ CE : ℝ, ∃ ε₁ : Noise, ∃ C : ℝ,
      (∀ (ε : Noise), (ε : ℝ) ≤ ε₁ → ∀ W : Submodule ℝ (ScalarL2 U ε),
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g ∧
          formEnergy U ε g ≤ CE * Real.exp (-L.H / ε) * massSq U ε f) →
        Function.Injective (fun f : W => slowAnchor G A D 0 (a ε f.val)) ∧
        Module.finrank ℝ W ≤ (slowVertices G A D 0).card ∧
        (∀ f ∈ W, massSq U ε f ≤ (1 + C * Real.exp (-cStar / ε)) * Fμ ε f)) := by
  classical
  intro _J _γ₀ _c₀ a M Sμ Fμ cStar
  obtain ⟨hcStar, hbounds⟩ :=
    low_energy_mass_bounds G A D hD hne N ref href h₁ h₂ ηa hηa Q η hη hηH
  refine ⟨hcStar, fun CE => ?_⟩
  obtain ⟨ε₁, C, hbounds⟩ := hbounds CE
  refine ⟨ε₁, max C 0, ?_⟩
  intro ε hε W hW
  have hmass (f : ScalarL2 U ε) (hf : f ∈ W) :
      massSq U ε f ≤ (1 + C * Real.exp (-cStar / ε)) * Sμ ε f := by
    obtain ⟨g, hfg, hE⟩ := hW f hf
    exact (hbounds ε hε f g hfg hE).2
  let full := l2AnchorLinearMap G D ref ηa Q ε
  let T := (restrictSlow G A D 0).comp (full.comp W.subtype)
  have hT (f : W) : slowAnchor G A D 0 (a ε f.val) = T f :=
    (slowAnchor_eq_restrict G A D ref ηa Q ε f.val 0).1
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun f hf => by
    have hzero : Sμ ε f.val = 0 := by
      dsimp only [Sμ]
      simp only [hT f, hf, PiLp.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        Finset.sum_const_zero]
    have hle := hmass f.val f.property
    rw [hzero, mul_zero] at hle
    have hnorm : ‖f.val‖ ^ 2 = massSq U ε f.val :=
      L2.norm_sq_eq_integral_sq_of_ae_eq Filter.EventuallyEq.rfl
    exact Subtype.ext (norm_eq_zero.mp ((sq_nonpos_iff _).mp (hnorm.le.trans hle)))
  refine ⟨fun f g h => hinj ((hT f).symm.trans (h.trans (hT g))), ?_, ?_⟩
  · simpa only [SlowVector, finrank_euclideanSpace, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  · intro f hf
    have hterm (v : FreeVertex G D) : 0 ≤ M ε v * (a ε f v) ^ 2 := by
      exact clusterMass_mul_sq_nonneg A (G.vertex_cluster _ v.val.property) ε _
    have hslow : 0 ≤ Sμ ε f := Finset.sum_nonneg fun v _ => hterm v.val
    have hslow_full : Sμ ε f ≤ Fμ ε f := by
      change (∑ v : SlowVertex G A D 0, M ε v.val * (a ε f v.val) ^ 2) ≤ _
      rw [Finset.sum_coe_sort (slowVertices G A D 0) (fun v => M ε v * (a ε f v) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hterm v
    have hcoef := add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg (-cStar / ε))) 1
    exact (hmass f hf).trans <| mul_le_mul hcoef hslow_full hslow (by positivity)

set_option linter.unusedVariables false in
/-- Low-energy mass localization and slow-anchor injectivity share uniform constants. -/
theorem low_energy_localization {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (h₂ : PathCondition G A D hD hne 0)
    (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (hηH : η < L.H - fastBarrier G A D hD hne 0 ref href) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D :=
      (WithLp.toLp 2 (fun v =>
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    let cStar := ((1 / 2 : ℝ) * min c₀ ((L.H - J - η) / 2))
    0 < cStar ∧ ∀ CE : ℝ, ∃ ε₁ : Noise, ∃ C : ℝ,
      (∀ (ε : Noise), (ε : ℝ) ≤ ε₁ →
        ∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
        formEnergy U ε g ≤ CE * Real.exp (-L.H / ε) * massSq U ε f →
        ((1 - C * Real.exp (-cStar / ε)) * Sμ ε f ≤ massSq U ε f ∧
          massSq U ε f ≤ (1 + C * Real.exp (-cStar / ε)) * Sμ ε f)) ∧
      (∀ (ε : Noise), (ε : ℝ) ≤ ε₁ → ∀ W : Submodule ℝ (ScalarL2 U ε),
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g ∧
          formEnergy U ε g ≤ CE * Real.exp (-L.H / ε) * massSq U ε f) →
        Function.Injective (fun f : W => slowAnchor G A D 0 (a ε f.val)) ∧
        Module.finrank ℝ W ≤ (slowVertices G A D 0).card ∧
        (∀ f ∈ W, massSq U ε f ≤ (1 + C * Real.exp (-cStar / ε)) * Fμ ε f)) := by
  classical
  intro _J _γ₀ _c₀ a M Sμ Fμ cStar
  obtain ⟨hcStar, hbounds⟩ :=
    low_energy_mass_bounds G A D hD hne N ref href h₁ h₂ ηa hηa Q η hη hηH
  obtain ⟨_, hinjection⟩ :=
    low_energy_injective G A D hD hne N ref href h₁ h₂ ηa hηa Q η hη hηH
  refine ⟨hcStar, fun CE => ?_⟩
  obtain ⟨εb, Cb, hb⟩ := hbounds CE
  obtain ⟨εi, Ci, hi⟩ := hinjection CE
  let ε₁ : Noise := ⟨min (εb : ℝ) (εi : ℝ),
    lt_min εb.property.1 εi.property.1, (min_le_left _ _).trans εb.property.2⟩
  have hterm (ε : Noise) (f : ScalarL2 U ε) (v : FreeVertex G D) :
      0 ≤ M ε v * (a ε f v) ^ 2 := by
    exact clusterMass_mul_sq_nonneg A (G.vertex_cluster _ v.val.property) ε _
  refine ⟨ε₁, max Cb Ci, ?_, ?_⟩
  · intro ε hε f g hfg hE
    obtain ⟨hl, hu⟩ := hb ε (hε.trans (min_le_left _ _)) f g hfg hE
    have hs : 0 ≤ Sμ ε f := Finset.sum_nonneg fun v _ => hterm ε f v.val
    have hC := mul_le_mul_of_nonneg_right (le_max_left Cb Ci)
      (Real.exp_nonneg (-cStar / ε))
    exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hC 1) hs).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (add_le_add_right hC 1) hs)⟩
  · intro ε hε W hW
    obtain ⟨hinj, hdim, hmass⟩ := hi ε (hε.trans (min_le_right _ _)) W hW
    refine ⟨hinj, hdim, fun f hf => ?_⟩
    have hfull : 0 ≤ Fμ ε f := Finset.sum_nonneg fun v _ => hterm ε f v
    exact (hmass f hf).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right Cb Ci)
        (Real.exp_nonneg (-cStar / ε))) 1) hfull)

end EyringKramer.Multiwell.Spectral

end
