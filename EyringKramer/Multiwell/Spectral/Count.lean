/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Network.KronBounds
public import EyringKramer.Multiwell.Spectral.Foundations.MinmaxBridge
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Multiwell.Comparison.Labels
import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Spectral.Analytic.LowEnergy
import EyringKramer.Multiwell.Spectral.Analytic.Minmax
import EyringKramer.Multiwell.Spectral.Analytic.Valley
import EyringKramer.Multiwell.Spectral.Comparison
import EyringKramer.Multiwell.Spectral.Normalization.Barriers
import EyringKramer.Multiwell.Spectral.Normalization.Geometry
import EyringKramer.Multiwell.Spectral.Normalization.Count
import EyringKramer.Multiwell.Spectral.Geometry.Cores
import EyringKramer.Multiwell.Spectral.Geometry.FastBarrier
import EyringKramer.Multiwell.Spectral.Network.DefinitePencil
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import EyringKramer.Multiwell.Spectral.Local.Trial
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Spectral.Analytic.DirichletSpace
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Interfaces.Targets
import EyringKramer.Multiwell.Spectral.Local.Cutoffs
import EyringKramer.Poisson.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Trial subspaces for the spectral count -/

public section

open Filter MeasureTheory Metric Set Matrix
open scoped Topology

namespace EyringKramer.Multiwell.Spectral.Count

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- Signed trials preserve a common absolute bound for the vertex values. -/
private theorem trial_abs_bound {G : ClusterGraph L} {A : MinimumBalls L}
    (N : SaddleNeighborhoods A 0) (B : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (cut : HeightSaddle L → Point d → ℝ)
    (hcut : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (cut z))
    (q : ↥G.E → Point d → ℝ)
    (hq : ∀ e, ∀ᵐ x ∂volume.restrict (N.box e.val).domain, q e x ∈ Icc (0 : ℝ) 1)
    (c : ↥G.V → ℝ) (R : ℝ) (hR : 0 ≤ R) (hc : ∀ v, |c v| ≤ R) :
    ∀ᵐ x ∂volume,
      |EyringKramer.Multiwell.Comparison.gluedTrial N B G c cut q x| ≤ R := by
  classical
  have hcv (v : Set (Point d)) :
      |EyringKramer.Multiwell.Comparison.clusterValue G c v| ≤ R := by
    unfold EyringKramer.Multiwell.Comparison.clusterValue
    split_ifs with hv
    · exact hc ⟨v, hv⟩
    · simpa only [abs_zero] using hR
  have hext (x : Point d) :
      |EyringKramer.Multiwell.Comparison.exteriorLift B G c x| ≤ R := by
    have hb (v : ↥G.V) := B.range v.val (G.vertex_cluster _ v.property) x
    have hsum : (∑ v : ↥G.V, B.bump v.val x) ≤ 1 := by
      simpa only [EyringKramer.Multiwell.Comparison.exteriorLift, one_mul] using
        (EyringKramer.Multiwell.Comparison.exteriorLift_mem_Icc B G (fun _ => 1)
          (fun _ => ⟨zero_le_one, le_rfl⟩) x).2
    calc
      _ ≤ ∑ v : ↥G.V, |c v * B.bump v.val x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : ↥G.V, R * B.bump v.val x := Finset.sum_le_sum fun v _ => by
        rw [abs_mul, abs_of_nonneg (hb v).1]
        exact mul_le_mul_of_nonneg_right (hc v) (hb v).1
      _ = R * ∑ v : ↥G.V, B.bump v.val x := (Finset.mul_sum _ _ _).symm
      _ ≤ R := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum hR
  have hq' : ∀ᵐ x ∂volume, ∀ e : ↥G.E,
      x ∈ (N.box e.val).domain → q e x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro e
    exact (ae_restrict_iff' (LocalSaddle.affine_trace_class (N.box e.val)).choose.measurableSet).mp
      (hq e)
  filter_upwards [hq'] with x hx
  have hformula := glued_trial_formula G N B cut hcut q c
  by_cases hz : ∃ z : HeightSaddle L, x ∈ (N.box z).domain
  · obtain ⟨z, hz⟩ := hz
    have hbox : |EyringKramer.Multiwell.Comparison.boxInterpolation G c q z x| ≤ R := by
      unfold EyringKramer.Multiwell.Comparison.boxInterpolation
      split_ifs with he
      · have ho : EyringKramer.Multiwell.Comparison.orientProfile G z (q ⟨z, he⟩ x) ∈
            Icc (0 : ℝ) 1 := by
          have hp := hx ⟨z, he⟩ hz
          unfold EyringKramer.Multiwell.Comparison.orientProfile
          split_ifs
          · exact hp
          · exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
        apply abs_le.mpr
        simpa only [EyringKramer.Multiwell.Comparison.localInterpolation,
          EyringKramer.Multiwell.Comparison.clusterDifference, AffineMap.lineMap_apply_ring',
          mul_comm (EyringKramer.Multiwell.Comparison.orientProfile G z (q ⟨z, he⟩ x)),
          add_comm, Set.mem_Icc] using
          (convex_Icc (𝕜 := ℝ) (-R) R).lineMap_mem
            (abs_le.mp (hcv (G.tail z))) (abs_le.mp (hcv (G.head z))) ho
      · exact hcv _
    rw [hformula.1 z x hz]
    have hline :
        cut z x * EyringKramer.Multiwell.Comparison.boxInterpolation G c q z x +
          (1 - cut z x) * EyringKramer.Multiwell.Comparison.exteriorLift B G c x =
        AffineMap.lineMap (EyringKramer.Multiwell.Comparison.exteriorLift B G c x)
          (EyringKramer.Multiwell.Comparison.boxInterpolation G c q z x) (cut z x) := by
      rw [AffineMap.lineMap_apply_ring']
      ring
    rw [hline]
    exact abs_le.mpr ((convex_Icc (𝕜 := ℝ) (-R) R).lineMap_mem
      (abs_le.mp (hext x)) (abs_le.mp hbox) ((hcut z).2.1 x))
  · rw [hformula.2.1 x (not_exists.mp hz)]
    exact hext x

/-- Profiles in `[0,1]` give a uniform square bound for grounded signed trials. -/
private theorem grounded_trial_sq_bound {G : ClusterGraph L} {A : MinimumBalls L}
    (D : Finset (Set (Point d))) (N : SaddleNeighborhoods A 0)
    (B : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (cut : HeightSaddle L → Point d → ℝ)
    (hcut : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (cut z))
    (ε : Noise) (w : ↥G.E → Point d → ℝ)
    (hq : ∀ e : ↥G.E, ∀ᵐ x ∂volume.restrict (N.box e.val).domain,
      LocalSaddle.lifting (N.box e.val) x + w e x ∈ Icc (0 : ℝ) 1)
    (c : FreeVertex G D → ℝ) :
    ∀ᵐ x ∂gibbs U.U ε,
      (EyringKramer.Multiwell.Comparison.gluedTrial N B G
        (EyringKramer.Multiwell.Comparison.extendGrounded G D c) cut
        (fun z x => LocalSaddle.lifting (N.box z.val) x + w z x) x) ^ 2 ≤
      ∑ v : FreeVertex G D, (c v) ^ 2 := by
  classical
  let S := ∑ v : FreeVertex G D, (c v) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => sq_nonneg (c v)
  have hc (v : ↥G.V) :
      |EyringKramer.Multiwell.Comparison.extendGrounded G D c v| ≤ Real.sqrt S := by
    by_cases hv : v.val ∉ D
    · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_left hv]
      exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (c j))
        (Finset.mem_univ (⟨v, hv⟩ : FreeVertex G D)))
    · rw [EyringKramer.Multiwell.Comparison.extendGrounded, dite_eq_right hv, abs_zero]
      exact Real.sqrt_nonneg S
  have hb := gibbs_absolutelyContinuous U.U ε (trial_abs_bound N B cut hcut _ hq
    (EyringKramer.Multiwell.Comparison.extendGrounded G D c) (Real.sqrt S)
    (Real.sqrt_nonneg S) hc)
  filter_upwards [hb] with x hx
  have hsquare := pow_le_pow_left₀ (abs_nonneg _) hx 2
  simpa only [sq_abs, Real.sq_sqrt hS, S] using hsquare

/-- A mass ratio on the support of the valley gives the required coercivity. -/
private theorem valley_noncancellation_of_mass_ratio (μ : Measure (Point d))
    (O : Set (Point d)) (hO : MeasurableSet O) (χ Φ : Point d → ℝ)
    (hχ : MemLp χ 2 μ) (hΦ : MemLp Φ 2 μ)
    (hz : ∀ x ∉ O, χ x = 0) {Langle : ℝ} (hL : 0 < Langle)
    (hmass : (∫ x in O, (Φ x) ^ 2 ∂μ) ≤ Langle * ∫ x in Oᶜ, (Φ x) ^ 2 ∂μ) :
    let θ := Real.sqrt (Langle / (1 + Langle))
    ∀ a : ℝ,
      (1 - θ) * (a ^ 2 * (∫ x, (χ x) ^ 2 ∂μ) + ∫ x, (Φ x) ^ 2 ∂μ) ≤
        ∫ x, (a * χ x + Φ x) ^ 2 ∂μ := by
  intro θ
  have hden : 0 < 1 + Langle := by linarith only [hL]
  have hfrac : 0 < Langle / (1 + Langle) := div_pos hL hden
  have hθ : 0 < θ := Real.sqrt_pos.mpr hfrac
  have hθsq : θ ^ 2 = Langle / (1 + Langle) := Real.sq_sqrt hfrac.le
  intro a
  have hsplit := integral_add_compl hO hΦ.integrable_sq
  have hratio : (∫ x in O, (Φ x) ^ 2 ∂μ) ≤
      θ ^ 2 * ∫ x, (Φ x) ^ 2 ∂μ := by
    rw [hθsq, div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    rw [← hsplit]
    nlinarith only [hmass]
  have hind := hΦ.integrable_sq.indicator hO
  have hright : Integrable (fun x =>
      θ * (1 - θ) * a ^ 2 * (χ x) ^ 2 + θ * (Φ x) ^ 2 -
        O.indicator (fun x => (Φ x) ^ 2) x) μ :=
    ((hχ.integrable_sq.const_mul _).add (hΦ.integrable_sq.const_mul _)).sub hind
  have hleft := ((hχ.const_mul a).add hΦ).integrable_sq.const_mul θ
  have hineq := integral_mono hright hleft (fun x => show
      θ * (1 - θ) * a ^ 2 * (χ x) ^ 2 + θ * (Φ x) ^ 2 -
        O.indicator (fun x => (Φ x) ^ 2) x ≤ θ * (a * χ x + Φ x) ^ 2 from by
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
      nlinarith only [sq_nonneg (θ * a * χ x + Φ x)]
    · rw [indicator_of_notMem hx, hz x hx]
      ring_nf
      exact le_refl _)
  rw [integral_sub (f := fun x =>
      θ * (1 - θ) * a ^ 2 * (χ x) ^ 2 + θ * (Φ x) ^ 2)
      ((hχ.integrable_sq.const_mul _).add (hΦ.integrable_sq.const_mul _)) hind,
    integral_add (f := fun x => θ * (1 - θ) * a ^ 2 * (χ x) ^ 2)
      (hχ.integrable_sq.const_mul _) (hΦ.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator hO] at hineq
  change θ * (1 - θ) * a ^ 2 * (∫ x, (χ x) ^ 2 ∂μ) +
    θ * (∫ x, (Φ x) ^ 2 ∂μ) - (∫ x in O, (Φ x) ^ 2 ∂μ) ≤
      θ * (∫ x, (a * χ x + Φ x) ^ 2 ∂μ) at hineq
  apply (mul_le_mul_iff_left₀ hθ).mp
  nlinarith only [hineq, hratio]

/-- The reference balls outside the valley control all slow coordinates, uniformly in noise. -/
private theorem reference_mass_le_complement {G : ClusterGraph L} {A : MinimumBalls L}
    (D : Finset (Set (Point d))) (h : ℝ) (O : Set (Point d))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (havoid : ∀ v : SlowVertex G A D h, Disjoint O (A.ball (ref v.val.val).val))
    (hheight : ∀ v : SlowVertex G A D h, U.U (ref v.val.val).val.val = 0) :
    ∃ cA > (0 : ℝ), ∀ (ε : Noise) (f : Point d → ℝ) (c : FreeVertex G D → ℝ),
      MemLp f 2 (gibbs U.U ε) →
      (∀ v : SlowVertex G A D h,
        ∀ᵐ x ∂volume.restrict (A.ball (ref v.val.val).val), f x = c v.val) →
      cA * (ε : ℝ) ^ ((d : ℝ) / 2) * (∑ v : SlowVertex G A D h, c v.val ^ 2) ≤
        (Fintype.card (SlowVertex G A D h) : ℝ) *
          ∫ x in Oᶜ, (f x) ^ 2 ∂gibbs U.U ε := by
  classical
  obtain ⟨cA, hcA, hmass⟩ := minimum_ball_mass_lower A
  refine ⟨cA, hcA, fun ε f c hf hballs => ?_⟩
  have hsingle (v : SlowVertex G A D h) :
      cA * (ε : ℝ) ^ ((d : ℝ) / 2) * c v.val ^ 2 ≤
        ∫ x in Oᶜ, (f x) ^ 2 ∂gibbs U.U ε := by
    have hb := hmass (ref v.val.val).val ε
    rw [hheight v, neg_zero, zero_div, Real.exp_zero, mul_one] at hb
    have hmeas : MeasurableSet (A.ball (ref v.val.val).val) := isClosed_closedBall.measurableSet
    have heq : ∀ᵐ x ∂(gibbs U.U ε).restrict (A.ball (ref v.val.val).val), f x = c v.val :=
      (ae_restrict_iff' hmeas).mpr
        (gibbs_absolutelyContinuous U.U ε ((ae_restrict_iff' hmeas).mp (hballs v)))
    calc
      _ ≤ (∫ x in A.ball (ref v.val.val).val, (1 : ℝ) ∂gibbs U.U ε) * c v.val ^ 2 :=
        mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ = ∫ x in A.ball (ref v.val.val).val, (f x) ^ 2 ∂gibbs U.U ε := by
        rw [integral_congr_ae (heq.mono fun _ hx => congrArg (fun a : ℝ => a ^ 2) hx)]
        simp only [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ _ := setIntegral_mono_set hf.integrable_sq.integrableOn
        (Eventually.of_forall fun x => sq_nonneg (f x))
        (Eventually.of_forall fun x hx hxO => disjoint_left.mp (havoid v) hxO hx)
  calc
    _ = ∑ v : SlowVertex G A D h, cA * (ε : ℝ) ^ ((d : ℝ) / 2) * c v.val ^ 2 :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _v : SlowVertex G A D h, ∫ x in Oᶜ, (f x) ^ 2 ∂gibbs U.U ε :=
      Finset.sum_le_sum fun v _ => hsingle v
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Valley and reference-ball masses bound the supplied grounded trials on both sides. -/
private theorem valley_trial_mass_bounds {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {G :
    ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD :
    D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD
    hne h) (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val}) (href : ∀ v m, U.U (ref v).val.val
    ≤ U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) (hzero : h = 0) (η : ℝ) (hη : 0 < η)
    (hηJ : η < fastBarrier G A D hD hne h ref href) (m : ↥A.minima) (b : ℝ) (hmax : ((b - U.U
    m.val = fastBarrier G A D hD hne h ref href) ∧ ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈
    v.val.val.val), b = EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val ⟨m, hmv⟩
    (ref v.val.val)) ∨ (m ∈ fastMinima G A D h ∧ (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val)
    ∧ b = targetBarrier G A D hD hne m)))) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧
    (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ b - 2 * η / 3, ψ s = 1) ∧ (∀ s, b - η / 2 ≤ s → ψ s = 0))
    (N : SaddleNeighborhoods A h) (B : EyringKramer.Multiwell.Comparison.ClusterBumps N) (cut :
    HeightSaddle L → Point d → ℝ) (hcut : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (cut z)) (w :
    Noise → ↥G.E → Point d → ℝ) (gw : Noise → ↥G.E → Point d → Point d) (κ : Noise → ↥G.E → ℝ) (hw
    : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧ IsSaddleConductance (N.box
    e.val) ε (κ ε e) ∧ gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => gradient
    (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) (fun x => gradient (LocalSaddle.lifting
    (N.box e.val)) x + gw ε e x) = κ ε e) :
    let t := b - η / 3
    let O := connectedComponentIn {x | U.U x < t} m.val
    let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
    ∃ Cv cA : ℝ, 0 < Cv ∧ 0 < cA ∧ ∀ ε : Noise,
      MemLp χ 2 (gibbs U.U ε) ∧ ∀ c : FreeVertex G D → ℝ,
      let Φ := EyringKramer.Multiwell.Comparison.gluedTrial N B G
        (EyringKramer.Multiwell.Comparison.extendGrounded G D c) cut
        (fun z x => LocalSaddle.lifting (N.box z.val) x + w ε z x)
      MemLp Φ 2 (gibbs U.U ε) ∧
        (∫ x in O, (Φ x) ^ 2 ∂gibbs U.U ε) ≤
          Cv * (ε : ℝ) ^ ((d : ℝ) / 2) * (∑ v : FreeVertex G D, c v ^ 2) ∧
        cA * (ε : ℝ) ^ ((d : ℝ) / 2) * (∑ v : SlowVertex G A D h, c v.val ^ 2) ≤
          (Fintype.card (SlowVertex G A D h) : ℝ) *
            ∫ x in Oᶜ, (Φ x) ^ 2 ∂gibbs U.U ε := by
  classical
  subst h
  intro t O χ
  have hbounded : Bornology.IsBounded O := (Geometry.isCompact_sublevel U t).isBounded.subset
    (fun x hx => show U.U x ≤ t from
      (show U.U x < t from connectedComponentIn_subset _ _ hx).le)
  have havoid := (Analytic.valley_avoidance D 0 hh hD hne hdepth hpath ref href
    η hη hηJ m b hmax).2.2
  have hheight (v : SlowVertex G A D 0) : U.U (ref v.val.val).val.val = 0 :=
    (slow_reference_height_and_climb G A D hD hne 0 N ref href hdepth v).1
  obtain ⟨cA, hcA, hrefmass⟩ := reference_mass_le_complement D 0 O ref havoid hheight
  obtain ⟨Cv, hCv, hvalmass⟩ := (Analytic.valley_mass D 0 hh hD hne hdepth hpath ref href
    η hη hηJ m b hmax rfl).2
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ b - η / 3 - η / 3, ψ s = 1) ∧
      (∀ s, b - η / 3 - η / 6 ≤ s → ψ s = 0) := by
    have ha : b - η / 3 - η / 3 = b - 2 * η / 3 := by ring
    have hz : b - η / 3 - η / 6 = b - η / 2 := by ring
    simpa only [ha, hz] using hψ
  have hχdata := (Analytic.valley_cutoff D 0 hh hD hne hdepth hpath ref href
    η hη hηJ m b hmax).2 ψ hψ'
  have hmin (ε : Noise) (z : ↥G.E) (v : Point d → ℝ) (vg : Point d → Point d)
      (hv : LocalSaddle.MemVariation (N.box z.val) v vg) :
      gibbsEnergyOn U.U ε (N.box z.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box z.val)) x + gw ε z x)
        (fun x => gradient (LocalSaddle.lifting (N.box z.val)) x + gw ε z x) ≤
      gibbsEnergyOn U.U ε (N.box z.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box z.val)) x + vg x)
        (fun x => gradient (LocalSaddle.lifting (N.box z.val)) x + vg x) :=
    saddleConductance_attains_minimum (N.box z.val) ε
      (hw ε z).2.1 (hw ε z).2.2 v vg hv
  have hq (ε : Noise) (z : ↥G.E) : ∀ᵐ x ∂volume.restrict (N.box z.val).domain,
      LocalSaddle.lifting (N.box z.val) x + w ε z x ∈ Icc (0 : ℝ) 1 :=
    (local_minimizer_range_stationary (N.box z.val) ε (w ε z) (gw ε z)
      (hw ε z).1 (hmin ε z)).1
  have htrial := (signed_trial_estimates G N B cut hcut w gw
    (fun ε z => (hw ε z).1) hmin).2.1
  refine ⟨Cv, cA, hCv, hcA, fun ε => ?_⟩
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have : IsFiniteMeasure ((gibbs U.U ε).restrict O) :=
    isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  refine ⟨(hχdata.2.2.2.2 ε).2.2.1, fun c => ?_⟩
  intro Φ
  have hΦ : MemLp Φ 2 (gibbs U.U ε) :=
    (htrial ε (EyringKramer.Multiwell.Comparison.extendGrounded G D c)).1.2.1
  refine ⟨hΦ, ?_, ?_⟩
  · have hp := ae_restrict_of_ae (s := O)
      (grounded_trial_sq_bound D N B cut hcut ε (w ε) (hq ε) c)
    have hi := integral_mono_ae hΦ.integrable_sq.integrableOn
      (integrable_const (∑ v : FreeVertex G D, c v ^ 2)) hp
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hi
    calc
      _ ≤ (gibbs U.U ε O).toReal * (∑ v : FreeVertex G D, c v ^ 2) := hi
      _ ≤ Cv * (ε : ℝ) ^ ((d : ℝ) / 2) * (∑ v : FreeVertex G D, c v ^ 2) :=
        mul_le_mul_of_nonneg_right (hvalmass ε)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · apply hrefmass ε Φ c hΦ
    intro v
    have hv := (htrial ε (EyringKramer.Multiwell.Comparison.extendGrounded G D c)).2.1
      v.val.val (ref v.val.val)
    simpa only [EyringKramer.Multiwell.Comparison.extendGrounded,
      dite_eq_left v.val.property] using hv

set_option linter.unusedVariables false in
/-- Slow network trials have a uniform angle from the prescribed valley function. -/
theorem valley_trial_angle {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {G : ClusterGraph
    L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val}) (href : ∀ v m, U.U (ref v).val.val ≤ U.U
    (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) (hzero : h = 0) (η : ℝ) (hη : 0 < η) (hηJ : η
    < fastBarrier G A D hD hne h ref href) (m : ↥A.minima) (b : ℝ) (hmax : ((b - U.U m.val =
    fastBarrier G A D hD hne h ref href) ∧ ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈
    v.val.val.val), b = EyringKramer.Multiwell.Comparison.referencePathHeight v.val.val ⟨m, hmv⟩
    (ref v.val.val)) ∨ (m ∈ fastMinima G A D h ∧ (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val)
    ∧ b = targetBarrier G A D hD hne m)))) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧
    (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ b - 2 * η / 3, ψ s = 1) ∧ (∀ s, b - η / 2 ≤ s → ψ s = 0))
    (N : SaddleNeighborhoods A h) (B : EyringKramer.Multiwell.Comparison.ClusterBumps N) (cut :
    HeightSaddle L → Point d → ℝ) (hcut : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (cut z)) (w :
    Noise → ↥G.E → Point d → ℝ) (gw : Noise → ↥G.E → Point d → Point d) (κ : Noise → ↥G.E → ℝ) (hw
    : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧ IsSaddleConductance (N.box
    e.val) ε (κ ε e) ∧ gibbsEnergyOn U.U ε (N.box e.val).domain (fun x => gradient
    (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) (fun x => gradient (LocalSaddle.lifting
    (N.box e.val)) x + gw ε e x) = κ ε e) (hnh : 1 ≤ (slowVertices G A D h).card) :
    let t := b - η / 3
    let O := connectedComponentIn {x | U.U x < t} m.val
    let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
    ∃ Langle ε₀ : ℝ, 0 < Langle ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      let θ := Real.sqrt (Langle / (1 + Langle))
      θ < 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
        ∀ (e : Module.Basis (Fin (Fintype.card (FreeVertex G D))) ℝ (FreeVertex G D → ℝ))
          (ν : Fin (Fintype.card (FreeVertex G D)) → ℝ) (hord : Monotone ν)
          (heig : ∀ i, groundedLaplacian G D
            (fun z => EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε z)) *ᵥ
              (e i) = ν i • (fun v : FreeVertex G D =>
                EyringKramer.Multiwell.Network.normalizedClusterMass A h
                  (G.vertex_cluster v.val.val v.val.property) ε * e i v))
          (horth : ∀ i j, (∑ v : FreeVertex G D,
            EyringKramer.Multiwell.Network.normalizedClusterMass A h
              (G.vertex_cluster v.val.val v.val.property) ε * e i v * e j v) =
                if i = j then 1 else 0),
          let X := slowSpectralSpan e (slowVertices G A D h).card
          let Φ := fun (c : FreeVertex G D → ℝ) =>
            EyringKramer.Multiwell.Comparison.gluedTrial N B G
              (EyringKramer.Multiwell.Comparison.extendGrounded G D c) cut
              (fun z x => LocalSaddle.lifting (N.box z.val) x + w ε z x)
          (∀ c ∈ X, (∫ x in O, (Φ c x) ^ 2 ∂(gibbs U.U ε)) ≤
            Langle * ∫ x in Oᶜ, (Φ c x) ^ 2 ∂(gibbs U.U ε)) ∧
          (∀ a : ℝ, ∀ c ∈ X,
            (1 - θ) * (a ^ 2 * (∫ x, (χ x) ^ 2 ∂(gibbs U.U ε)) +
              ∫ x, (Φ c x) ^ 2 ∂(gibbs U.U ε)) ≤
                ∫ x, (a * χ x + Φ c x) ^ 2 ∂(gibbs U.U ε)) := by
  classical
  subst h
  intro t O χ
  obtain ⟨Cv, cA, hCv, hcA, hdata⟩ := valley_trial_mass_bounds D 0 hh hD hne hdepth hpath
    ref href rfl η hη hηJ m b hmax ψ hψ N B cut hcut w gw κ hw
  have hslow : (slowVertices G A D 0).Nonempty := Finset.card_pos.mp hnh
  let Cκ := conductanceBound G κ
  let γ := pencilGamma G D Cκ
  let Λ := pencilLambda G A D 0 Cκ hslow
  let mu := pencilMassUpper G A D 0 hslow
  let M := max 1 (2 * Λ * mu / γ)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let n : ℝ := Fintype.card (SlowVertex G A D 0)
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card (SlowVertex G A D 0) : ℝ)
    exact_mod_cast (show 0 < Fintype.card (SlowVertex G A D 0) by
      simpa only [Fintype.card_coe] using lt_of_lt_of_le Nat.zero_lt_one hnh)
  let Langle := Cv * M * n / cA
  have hL : 0 < Langle := div_pos (mul_pos (mul_pos hCv hM) hn) hcA
  obtain ⟨ε₀, hε₀, hε₀one, hspan⟩ := slow_span_bounds G A D 0 hh hD hne hdepth N κ
    (fun ε z => (hw ε z).2.1) hslow
  refine ⟨Langle, ε₀, hL, hε₀, hε₀one, ?_⟩
  intro θ
  have hθ : θ < 1 := by
    change Real.sqrt (Langle / (1 + Langle)) < 1
    apply (Real.sqrt_lt' zero_lt_one).mpr
    rw [one_pow]
    exact (div_lt_one (by linarith only [hL])).mpr (by linarith)
  refine ⟨hθ, fun ε hε e ν hord heig horth => ?_⟩
  intro X Φ
  obtain ⟨hc, hm, hr, hR, hs, hrs, hb⟩ := hspan ε hε
  have hread := ordered_root_identification _ _ hc hm hr ν e hord heig horth
  let k : Fin (Fintype.card (SlowVertex G A D 0)) :=
    ⟨(slowVertices G A D 0).card - 1, by
      simpa only [Fintype.card_coe] using Nat.sub_lt hnh (by decide : 0 < 1)⟩
  have hcard : Fintype.card (SlowVertex G A D 0) ≤ Fintype.card (FreeVertex G D) :=
    Fintype.card_le_of_injective (fun v : SlowVertex G A D 0 => v.val) Subtype.val_injective
  let kf : Fin (Fintype.card (FreeVertex G D)) := ⟨k.val, k.isLt.trans_le hcard⟩
  have hk : k.val + 1 = (slowVertices G A D 0).card := Nat.sub_add_cancel hnh
  have hnorm (c : FreeVertex G D → ℝ) (hcX : c ∈ X) :
      (∑ v : FreeVertex G D, c v ^ 2) ≤ M * ∑ v : SlowVertex G A D 0, c v.val ^ 2 := by
    have hcspan : c ∈ slowSpectralSpan e (k.val + 1) := by simpa only [hk] using hcX
    have hbnd := (hb ν e hord heig horth (fun j => (hread j).symm)
      k kf rfl c hcspan).2.2.2.2
    exact hbnd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hmass (c : FreeVertex G D → ℝ) (hcX : c ∈ X) :
      (∫ x in O, (Φ c x) ^ 2 ∂gibbs U.U ε) ≤
        Langle * ∫ x in Oᶜ, (Φ c x) ^ 2 ∂gibbs U.U ε := by
    have hscale : 0 < (ε : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ε.property.1 _
    calc
      _ ≤ Cv * (ε : ℝ) ^ ((d : ℝ) / 2) * (M * ∑ v : SlowVertex G A D 0, c v.val ^ 2) :=
        ((hdata ε).2 c).2.1.trans
          (mul_le_mul_of_nonneg_left (hnorm c hcX) (mul_nonneg hCv.le hscale.le))
      _ = (Cv * M / cA) *
          (cA * (ε : ℝ) ^ ((d : ℝ) / 2) * ∑ v : SlowVertex G A D 0, c v.val ^ 2) := by
        field_simp [hcA.ne']
      _ ≤ (Cv * M / cA) * (n * ∫ x in Oᶜ, (Φ c x) ^ 2 ∂gibbs U.U ε) :=
        mul_le_mul_of_nonneg_left ((hdata ε).2 c).2.2 (by positivity)
      _ = _ := by dsimp only [Langle]; ring
  refine ⟨hmass, fun a c hcX => ?_⟩
  have hO : IsOpen O := (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  exact (valley_noncancellation_of_mass_ratio (gibbs U.U ε) O hO.measurableSet χ (Φ c)
    (hdata ε).1 ((hdata ε).2 c).1 (fun x hx => indicator_of_notMem hx _)
    hL (hmass c hcX)) a

/-- A strictly noncancelling valley gives the same dimension for the trial space and
its image in the weighted space used by min–max. -/
private theorem augmented_span_minmax {A : MinimumBalls L} (D : Finset (Set (Point d)))
    (ε : Noise) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (χ : Point d → ℝ) (Φ : V →ₗ[ℝ] (Point d → ℝ))
    (gχ : Point d → Point d) (gΦ : V → Point d → Point d)
    (hχ : MemWeightedH1 U.U ε χ gχ)
    (hΦ : ∀ c, MemWeightedH1 U.U ε (Φ c) (gΦ c))
    (hzχ : ∀ x ∈ targetSet A D, χ x = 0)
    (hzΦ : ∀ c, ∀ x ∈ targetSet A D, Φ c x = 0)
    (hmχ : 0 < ∫ x, (χ x) ^ 2 ∂gibbs U.U ε)
    (hmΦ : ∀ c ≠ 0, 0 < ∫ x, (Φ c x) ^ 2 ∂gibbs U.U ε)
    {θ P Q : ℝ} (hθ : θ < 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hangle : ∀ a c, (1 - θ) * (a ^ 2 * (∫ x, (χ x) ^ 2 ∂gibbs U.U ε) +
      ∫ x, (Φ c x) ^ 2 ∂gibbs U.U ε) ≤ ∫ x, (a * χ x + Φ c x) ^ 2 ∂gibbs U.U ε)
    (heχ : (ε : ℝ) * (∫ x, ‖gχ x‖ ^ 2 ∂gibbs U.U ε) ≤
      P * (∫ x, (χ x) ^ 2 ∂gibbs U.U ε))
    (heΦ : ∀ c, (ε : ℝ) * (∫ x, ‖gΦ c x‖ ^ 2 ∂gibbs U.U ε) ≤
      Q * (∫ x, (Φ c x) ^ 2 ∂gibbs U.U ε)) :
    let W := Submodule.span ℝ (Set.range fun ac : ℝ × V => fun x => ac.1 * χ x + Φ ac.2 x)
    let K := (2 * P + 2 * Q) / (1 - θ)
    Module.finrank ℝ W = Module.finrank ℝ V + 1 ∧
      (∀ f ∈ W, ∃ g : Point d → Point d, MemWeightedH1 U.U ε f g ∧
        (∀ x ∈ targetSet A D, f x = 0) ∧
        (ε : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε) ≤ K * (∫ x, (f x) ^ 2 ∂gibbs U.U ε)) ∧
      minmaxValue A D ε ⟨Module.finrank ℝ V + 1, Nat.succ_pos _⟩ ≤ K := by
  intro W K
  let μ := gibbs U.U ε
  let F : ℝ × V →ₗ[ℝ] (Point d → ℝ) := (LinearMap.toSpanSingleton ℝ _ χ).coprod Φ
  let g (ac : ℝ × V) := ac.1 • gχ + gΦ ac.2
  have H (ac : ℝ × V) : MemWeightedH1 U.U ε (F ac) (g ac) :=
    ⟨(hχ.1.const_smul ac.1).add (hΦ ac.2).1,
      (hχ.2.1.const_smul ac.1).add (hΦ ac.2).2.1,
      (hχ.2.2.const_smul ac.1).add (hΦ ac.2).2.2⟩
  have hz (ac : ℝ × V) : ∀ x ∈ targetSet A D, F ac x = 0 := by
    intro x hx
    change ac.1 * χ x + Φ ac.2 x = 0
    rw [hzχ x hx, hzΦ ac.2 x hx, mul_zero, add_zero]
  let S : ℝ × V →ₗ[ℝ] ScalarL2 U ε :=
    { toFun := fun ac => (H ac).2.1.toLp (F ac)
      map_add' := fun a b => by
        refine (MemLp.toLp_congr _ ((H a).2.1.add (H b).2.1) ?_).trans
          (MemLp.toLp_add (H a).2.1 (H b).2.1)
        exact Eventually.of_forall (congrFun (F.map_add a b))
      map_smul' := fun r ac => by
        refine (MemLp.toLp_congr _ ((H ac).2.1.const_smul r) ?_).trans
          (MemLp.toLp_const_smul r (H ac).2.1)
        exact Eventually.of_forall (congrFun (F.map_smul r ac)) }
  have hmass (ac : ℝ × V) : massSq U ε (S ac) = ∫ x, (F ac x) ^ 2 ∂μ :=
    integral_congr_ae (Filter.EventuallyEq.fun_comp (H ac).2.1.coeFn_toLp (fun t => t ^ 2))
  have hS : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ac hzero
    have hmzero : (∫ x, (F ac x) ^ 2 ∂μ) = 0 := by
      rw [← hmass, hzero]
      have hzeroNorm := L2.norm_sq_eq_integral_sq_of_ae_eq
        (f := (0 : Lp ℝ 2 μ)) (Filter.EventuallyEq.rfl)
      change (∫ x, ((0 : Lp ℝ 2 μ) x) ^ 2 ∂μ) = 0
      rw [← hzeroNorm, norm_zero, zero_pow two_ne_zero]
    have h := hangle ac.1 ac.2
    change (1 - θ) * (ac.1 ^ 2 * (∫ x, (χ x) ^ 2 ∂μ) + ∫ x, (Φ ac.2 x) ^ 2 ∂μ) ≤
      ∫ x, (F ac x) ^ 2 ∂μ at h
    rw [hmzero] at h
    have hnon := nonpos_of_mul_nonpos_right h (sub_pos.mpr hθ)
    have ha : ac.1 = 0 := by
      by_contra hn
      have hp := mul_pos (pow_pos (abs_pos.mpr hn) 2) hmχ
      rw [sq_abs] at hp
      exact (not_lt_of_ge hnon) (add_pos_of_pos_of_nonneg hp (integral_nonneg fun x => sq_nonneg _))
    have hc : ac.2 = 0 := by
      by_contra hn
      exact (not_lt_of_ge hnon)
        (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hmχ.le) (hmΦ _ hn))
    exact Prod.ext ha hc
  have hF : Function.Injective F := by
    intro a b hab
    apply hS
    exact MemLp.toLp_congr (H a).2.1 (H b).2.1 (Eventually.of_forall (congrFun hab))
  have hW : W = F.range := by
    change Submodule.span ℝ (Set.range F) = F.range
    rw [← LinearMap.coe_range, Submodule.span_eq]
  have hdim : Module.finrank ℝ (ℝ × V) = Module.finrank ℝ V + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, add_comm]
  have henergy (ac : ℝ × V) :
      (ε : ℝ) * (∫ x, ‖g ac x‖ ^ 2 ∂μ) ≤ K * (∫ x, (F ac x) ^ 2 ∂μ) := by
    let Mχ := ∫ x, (χ x) ^ 2 ∂μ
    let MΦ := ∫ x, (Φ ac.2 x) ^ 2 ∂μ
    have hMΦ : 0 ≤ MΦ := integral_nonneg fun x => sq_nonneg _
    have hnorm : (∫ x, ‖(ac.1 • gχ) x‖ ^ 2 ∂μ) = ac.1 ^ 2 * ∫ x, ‖gχ x‖ ^ 2 ∂μ := by
      simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
    have hsum := TauCeti.MeasureTheory.setIntegral_norm_add_sq_le (s := Set.univ)
      ((hχ.2.2.const_smul ac.1).integrable_norm_pow two_ne_zero).integrableOn
      ((hΦ ac.2).2.2.integrable_norm_pow two_ne_zero).integrableOn
    simp only [Measure.restrict_univ] at hsum
    change (∫ x, ‖g ac x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖(ac.1 • gχ) x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖gΦ ac.2 x‖ ^ 2 ∂μ) at hsum
    rw [hnorm] at hsum
    have hbound := mul_le_mul_of_nonneg_left hsum ε.property.1.le
    have hχscaled := mul_le_mul_of_nonneg_left heχ (sq_nonneg ac.1)
    have hangle' : (1 - θ) * (ac.1 ^ 2 * Mχ + MΦ) ≤ ∫ x, (F ac x) ^ 2 ∂μ :=
      hangle ac.1 ac.2
    calc
      _ ≤ 2 * P * (ac.1 ^ 2 * Mχ) + 2 * Q * MΦ := by
        dsimp only [Mχ, MΦ]
        nlinarith only [hbound, hχscaled, heΦ ac.2]
      _ ≤ (2 * P + 2 * Q) * (ac.1 ^ 2 * Mχ + MΦ) := by
        nlinarith only [mul_nonneg (mul_nonneg hQ (sq_nonneg ac.1)) hmχ.le, mul_nonneg hP hMΦ]
      _ ≤ _ := by
        have hK : 0 ≤ K := div_nonneg (by positivity) (sub_pos.mpr hθ).le
        have hh := mul_le_mul_of_nonneg_left hangle' hK
        rwa [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hθ).ne'] at hh
  refine ⟨?_, ?_, ?_⟩
  · rw [hW, LinearMap.finrank_range_of_inj hF, hdim]
  · rw [hW]
    rintro f ⟨ac, rfl⟩
    exact ⟨g ac, H ac, hz ac, henergy ac⟩
  · let G (ac : ℝ × V) : VectorL2 U ε := (H ac).2.2.toLp (g ac)
    have hdir (ac : ℝ × V) : DirichletGradient U ε (targetSet A D) (S ac) (G ac) :=
      (Analytic.dirichletGradient_iff_weightedH1 A D ε).1 _ _ (H ac)
        (Eventually.of_forall (hz ac))
    have hadm : ∀ f ∈ S.range, ∃ g' : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g' := by
      rintro f ⟨ac, rfl⟩
      exact ⟨G ac, hdir ac⟩
    refine ((Analytic.minmax_variational A D ε
      ⟨Module.finrank ℝ V + 1, Nat.succ_pos _⟩).2.2.2.2.1 S.range
        ((LinearMap.finrank_range_of_inj hS).trans hdim) hadm).trans ?_
    apply Real.sSup_le
    · rintro q ⟨f, ⟨ac, rfl⟩, hf, g', hg', rfl⟩
      rw [((Analytic.dirichletGradient_iff_weightedH1 A D ε).2 _ _ (hdir ac)).2 g' hg',
        rayleighValue_eq]
      apply (div_le_iff₀ (Analytic.integral_sq_pos μ (S ac) hf)).mpr
      change formEnergy U ε (G ac) ≤ K * massSq U ε (S ac)
      rw [hmass]
      have heq : formEnergy U ε (G ac) = (ε : ℝ) * (∫ x, ‖g ac x‖ ^ 2 ∂μ) :=
        congrArg ((ε : ℝ) * ·) (integral_congr_ae
          (Filter.EventuallyEq.fun_comp (H ac).2.2.coeFn_toLp (fun t => ‖t‖ ^ 2)))
      rw [heq]
      exact henergy ac
    · exact div_nonneg (by positivity) (sub_pos.mpr hθ).le

set_option linter.unusedVariables false in
/-- Adjoining the prescribed valley function gives the next continuum min–max competitor. -/
theorem valley_augmented_span {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤ U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (hzero : h = 0) (η : ℝ) (hη : 0 < η) (hηJ : η < fastBarrier G A D hD hne h ref href)
    (m : ↥A.minima) (b : ℝ)
    (hmax : ((b - U.U m.val = fastBarrier G A D hD hne h ref href) ∧
      ((∃ (v : SlowVertex G A D h) (hmv : m.val ∈ v.val.val.val),
        b = EyringKramer.Multiwell.Comparison.referencePathHeight
          v.val.val ⟨m, hmv⟩ (ref v.val.val)) ∨
      (m ∈ fastMinima G A D h ∧ (∀ v : SlowVertex G A D h, m.val ∉ v.val.val.val) ∧
        b = targetBarrier G A D hD hne m))))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧
      (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ b - 2 * η / 3, ψ s = 1) ∧
      (∀ s, b - η / 2 ≤ s → ψ s = 0))
    (hnh : 1 ≤ (slowVertices G A D h).card) :
    ∃ (N : SaddleNeighborhoods A h) (B : EyringKramer.Multiwell.Comparison.ClusterBumps N)
      (cut : HeightSaddle L → Point d → ℝ)
      (hcut : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (cut z))
      (w : Noise → ↥G.E → Point d → ℝ) (gw : Noise → ↥G.E → Point d → Point d)
      (κ : Noise → ↥G.E → ℝ)
      (hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧
        IsSaddleConductance (N.box e.val) ε (κ ε e) ∧
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) = κ ε e),
      let t := b - η / 3
      let O := connectedComponentIn {x | U.U x < t} m.val
      let χ : Point d → ℝ := O.indicator (fun x => ψ (U.U x))
      let hslow : (slowVertices G A D h).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hnh)
      let Λ := pencilLambda G A D h (conductanceBound G κ) hslow
      ∃ Cv θ ε₀ : ℝ, (∀ ε : Noise, ((ε : ℝ) * ∫ x, ‖gradient χ x‖ ^ 2 ∂(gibbs U.U ε)) ≤
        Cv * Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε) *
          (∫ x, (χ x) ^ 2 ∂(gibbs U.U ε))) ∧
        0 < Cv ∧ 0 < Λ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
          ∀ (e : Module.Basis (Fin (Fintype.card (FreeVertex G D))) ℝ (FreeVertex G D → ℝ))
            (ν : Fin (Fintype.card (FreeVertex G D)) → ℝ) (hord : Monotone ν)
            (heig : ∀ i, groundedLaplacian G D
              (fun z => EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε z)) *ᵥ
                (e i) = ν i • (fun v : FreeVertex G D =>
                  EyringKramer.Multiwell.Network.normalizedClusterMass A h
                    (G.vertex_cluster v.val.val v.val.property) ε * e i v))
            (horth : ∀ i j, (∑ v : FreeVertex G D,
              EyringKramer.Multiwell.Network.normalizedClusterMass A h
                (G.vertex_cluster v.val.val v.val.property) ε * e i v * e j v) =
                  if i = j then 1 else 0),
            let X := slowSpectralSpan e (slowVertices G A D h).card
            let Φ := fun (c : FreeVertex G D → ℝ) =>
              EyringKramer.Multiwell.Comparison.gluedTrial N B G
                (EyringKramer.Multiwell.Comparison.extendGrounded G D c) cut
                (fun z x => LocalSaddle.lifting (N.box z.val) x + w ε z x)
            let W := Submodule.span ℝ (Set.range fun ac : ℝ × X =>
              fun x => ac.1 * χ x + Φ ac.2.val x)
            Module.finrank ℝ W = (slowVertices G A D h).card + 1 ∧
              (∀ f ∈ W, ∃ g : Point d → Point d, MemWeightedH1 U.U ε f g ∧
                (∀ x ∈ targetSet A D, f x = 0) ∧
                ((ε : ℝ) * ∫ x, ‖g x‖ ^ 2 ∂(gibbs U.U ε)) ≤
                  ((2 * Cv + 4 * Λ) / (1 - θ)) *
                    Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε) *
                    (∫ x, (f x) ^ 2 ∂(gibbs U.U ε))) ∧
              minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ ≤
                ((2 * Cv + 4 * Λ) / (1 - θ)) *
                  Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε) := by
  classical
  subst h
  obtain ⟨N, _⟩ := saddle_neighborhoods_exist (A := A) G hh
  obtain ⟨B, _, _⟩ := EyringKramer.Multiwell.Comparison.exists_clusterBumps N
  choose cut hcut _ using fun z : HeightSaddle L => box_cutoff_exists (N.box z)
  choose κ _ hκ w gw hw henergy _ using
    fun (ε : Noise) (e : ↥G.E) => local_conductance_minimizer (N.box e.val) ε
  have hw' (ε : Noise) (e : ↥G.E) :
      LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧
      IsSaddleConductance (N.box e.val) ε (κ ε e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) = κ ε e :=
    ⟨(hw ε e).1, hκ ε e, (henergy ε e).symm⟩
  refine ⟨N, B, cut, hcut, w, gw, κ, hw', ?_⟩
  intro t O χ hslow Λ
  obtain ⟨_, c, Cv, _, hc, hCv, _, _, hvalley⟩ :=
    Analytic.valley_quotient D 0 hh hD hne hdepth hpath ref href η hη hηJ m b hmax ψ hψ
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Antitone ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ (b - η / 3) - η / 3, ψ s = 1) ∧
      (∀ s, (b - η / 3) - η / 6 ≤ s → ψ s = 0) := by
    rwa [show b - η / 3 - η / 3 = b - 2 * η / 3 by ring,
      show b - η / 3 - η / 6 = b - η / 2 by ring]
  have hχ := (Analytic.valley_cutoff D 0 hh hD hne hdepth hpath ref href
    η hη hηJ m b hmax).2 ψ hψ'
  have hχzero (x) (hx : x ∈ targetSet A D) : χ x = 0 :=
    indicator_of_notMem (fun hxO =>
      disjoint_left.mp (Analytic.valley_avoidance D 0 hh hD hne hdepth hpath ref href
        η hη hηJ m b hmax).2.1 hxO hx) _
  obtain ⟨Langle, εangle, _, hεangle, _, hθ, hangle⟩ :=
    valley_trial_angle D 0 hh hD hne hdepth hpath ref href rfl η hη hηJ m b hmax ψ hψ
      N B cut hcut w gw κ hw' hnh
  let θ := Real.sqrt (Langle / (1 + Langle))
  obtain ⟨εp, hεp, _, hpencil⟩ := pencil_size G A D 0 hh hD hne hdepth N κ hκ
  have hΛ : 0 < Λ := (pencil_constants G A D 0 hh hD hne N κ hκ hslow).2.2.2.2
  obtain ⟨hm, hsym, hr, htrial⟩ := Comparison.trial_rayleigh G A D hh hD hne hdepth hpath
    N B cut hcut κ hκ w gw (fun ε e => ⟨(hw ε e).1, (henergy ε e).symm⟩)
  dsimp only at htrial
  obtain ⟨Cu, c₁, εnet, hCu, hc₁, hεnet, hεnet₁, htrial⟩ := htrial
  have hdecay : Tendsto (fun r : ℝ => Cu * Real.exp (-c₁ / r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hc₁)).const_mul Cu
  obtain ⟨δ, hδ, hsmall⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (hdecay.eventually (gt_mem_nhds one_pos))
  let ε₀ := min εnet (min εangle (min εp δ))
  refine ⟨Cv, θ, ε₀, fun ε => (hvalley ε).2, hCv, hΛ, Real.sqrt_nonneg _, hθ,
    lt_min hεnet (lt_min hεangle (lt_min hεp hδ)),
    (min_le_left _ _).trans hεnet₁, ?_⟩
  intro ε hε e ν hord heig horth X Φ W
  have hεa := hε.trans ((min_le_right _ _).trans (min_le_left _ _) :
    ε₀ ≤ εangle)
  have hεp' := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) :
    ε₀ ≤ εp)
  have hεδ := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) :
    ε₀ ≤ δ)
  have hcard : Fintype.card (SlowVertex G A D 0) ≤ Fintype.card (FreeVertex G D) :=
    Fintype.card_le_of_injective (fun v : SlowVertex G A D 0 => v.val) Subtype.val_injective
  let n := (slowVertices G A D 0).card
  let k : Fin (Fintype.card (SlowVertex G A D 0)) :=
    ⟨n - 1, by simpa only [Fintype.card_coe] using Nat.sub_lt hnh (by decide : 0 < 1)⟩
  let kf : Fin (Fintype.card (FreeVertex G D)) := ⟨k.val, k.isLt.trans_le hcard⟩
  have hk : kf.val + 1 = n := Nat.sub_add_cancel hnh
  have hk' : kf.val < n := by omega
  let i := Fin.castLEEmb (Nat.succ_le_of_lt kf.isLt)
  have hi : Set.range i = {j : Fin (Fintype.card (FreeVertex G D)) | j.val < n} := by
    ext j
    constructor
    · rintro ⟨l, rfl⟩
      exact hk ▸ l.isLt
    · intro hj
      have hj' : j.val < kf.val + 1 := hk.symm ▸ hj
      exact ⟨⟨j.val, hj'⟩, Fin.ext rfl⟩
  have hX : X = Submodule.span ℝ (e '' Set.range i) := by rw [hi]; rfl
  have hdimX : Module.finrank ℝ X = n := by
    rw [hX, ← Set.range_comp]
    exact (by simpa only [Fintype.card_fin] using
      finrank_span_eq_card (e.linearIndependent.comp i i.injective) :
        Module.finrank ℝ (Submodule.span ℝ (Set.range (e ∘ i))) = kf.val + 1).trans hk
  obtain ⟨hcN, hmN, hrN, hR, hcS, hrS, hsize, _, _⟩ := hpencil ε hεp'
  have hν := (ordered_root_identification _ _ hcN hmN hrN ν e hord heig horth kf).symm
  have hνΛ : ν kf ≤ Λ := hν.trans_le
    (((hsize hslow).1 k kf rfl).2.1.trans ((hsize hslow).1 k kf rfl).2.2)
  obtain ⟨_, _, _, _, _, _, hscale, hvec⟩ := network_eigenvalue_scale G A D 0 hh hD hne N κ hκ ε
  let rate := Real.exp (-(L.H - 0) / ε)
  have hrate : 0 < rate := Real.exp_pos _
  let net := pencilEigenvalue (groundedLaplacian G D (κ ε))
    (fun v : FreeVertex G D => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    (hsym ε) (hm ε) (hr ε)
  have hnet (j) : net j = rate * ν j := (hscale j).trans (congrArg (rate * ·)
    (ordered_root_identification _ _ hcN hmN hrN ν e hord heig horth j))
  let s := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(0 : ℝ) / ε)
  have hs : 0 < s := energy_scale_pos d 0 ε
  let r := (Real.sqrt s)⁻¹
  have hr' : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs).ne'
  have hrsq : s * r ^ 2 = 1 := by
    rw [show r ^ 2 = s⁻¹ by rw [inv_pow, Real.sq_sqrt hs.le]]
    exact mul_inv_cancel₀ hs.ne'
  let E := (WithLp.linearEquiv 2 ℝ (FreeVertex G D → ℝ)).symm
  let ePhys := (e.unitsSMul (fun _ => Units.mk0 r hr')).map E
  have hbasis (j) : ePhys j = E (r • e j) := by
    rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply]
    rfl
  have hbasis_apply (j v) : ePhys j v = r * e j v := congrArg (fun c : FreeVector G D => c v)
    (hbasis j)
  have hePhys (j v) : (groundedLaplacian G D (κ ε) *ᵥ (fun v => ePhys j v)) v =
      net j * clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * ePhys j v := by
    have hv := congrFun ((hvec (ν j) (e j)).mp (heig j)) v
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    have heq : (fun v => ePhys j v) = r • e j := funext (hbasis_apply j)
    rw [heq, Matrix.mulVec_smul, Pi.smul_apply, hv, hnet]
    simp only [hbasis_apply, smul_eq_mul]
    ring
  have horthPhys (j l) :
      (∑ v : FreeVertex G D, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε *
        ePhys j v * ePhys l v) = if j = l then 1 else 0 := by
    convert horth j l using 2 with v
    rw [hbasis_apply, hbasis_apply]
    let mV := clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
    change mV * (r * e j v) * (r * e l v) = (mV / s) * e j v * e l v
    have hmass : mV = s * (mV / s) := by field_simp
    calc
      _ = (s * r ^ 2) * ((mV / s) * e j v * e l v) := by
        conv_lhs => rw [hmass]
        ring
      _ = _ := by rw [hrsq, one_mul]
  let Y := Submodule.span ℝ (ePhys '' Set.range i)
  have hXY (c₀) (hc₀ : c₀ ∈ X) : E c₀ ∈ Y := by
    apply (show X ≤ Y.comap E.toLinearMap from ?_) hc₀
    rw [hX]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change E (e j) ∈ Y
    have hmem : ePhys j ∈ Y := Submodule.subset_span ⟨j, hj, rfl⟩
    rw [hbasis, map_smul] at hmem
    simpa only [inv_smul_smul₀ hr'] using Y.smul_mem r⁻¹ hmem
  let q := fun z x => LocalSaddle.lifting (N.box z.val) x + w ε z x
  let qg := fun z x => gradient (LocalSaddle.lifting (N.box z.val)) x + gw ε z x
  let ext : (FreeVertex G D → ℝ) →ₗ[ℝ] (↥G.V → ℝ) :=
    { toFun := EyringKramer.Multiwell.Comparison.extendGrounded G D
      map_add' := fun a b => by
        ext v
        simp only [EyringKramer.Multiwell.Comparison.extendGrounded, Pi.add_apply]
        split_ifs <;> simp only [add_zero]
      map_smul' := fun a c₀ => by
        ext v
        simp only [EyringKramer.Multiwell.Comparison.extendGrounded, Pi.smul_apply,
          RingHom.id_apply]
        split_ifs <;> simp only [smul_zero] }
  have hmin (ε : Noise) (z : ↥G.E) := (hw ε z).2
  have hlinear := signed_trial_linear G N B cut hcut w gw (fun ε z => (hw ε z).1) hmin
  let Φₗ := ((hlinear.2.2.1 ε).1.mk' _).comp ext
  let gΦ (c₀ : FreeVertex G D → ℝ) := trialGradient N B G cut q qg (ext c₀)
  have hΦ (c₀) : MemWeightedH1 U.U ε (Φ c₀) (gΦ c₀) :=
    (hlinear.2.2.2 ε (ext c₀)).1
  have hΦzero (c₀ x) (hx : x ∈ targetSet A D) : Φ c₀ x = 0 := by
    obtain ⟨m₀, ⟨v, hv, hmv⟩, hxm⟩ := (mem_targetSet A D x).mp hx
    let V : ↥G.V := ⟨v, hD hv⟩
    have hnear := EyringKramer.Multiwell.Comparison.exteriorLift_eq_near_label B G (ext c₀)
      (G.vertex_cluster v V.property)
      (EyringKramer.Multiwell.Comparison.clusterBalls_subset_labeledPiece N
        (G.vertex_cluster v V.property) (A.mem_clusterBalls.mpr ⟨m₀, hmv, hxm⟩))
    have hout (z : HeightSaddle L) : x ∉ (N.box z).domain := fun hz =>
      disjoint_left.mp (N.avoids_balls z m₀) (subset_closure hz) hxm
    change EyringKramer.Multiwell.Comparison.gluedTrial N B G (ext c₀) cut q x = 0
    rw [(glued_trial_formula G N B cut hcut q (ext c₀)).2.1 x hout]
    change EyringKramer.Multiwell.Comparison.exteriorLift B G (ext c₀) x = 0
    rw [hnear.eq_of_nhds]
    rw [EyringKramer.Multiwell.Comparison.clusterValue, dite_eq_left (hD hv)]
    change EyringKramer.Multiwell.Comparison.extendGrounded G D c₀ V = 0
    exact dite_eq_right (not_not.mpr hv)
  obtain ⟨T, _, hTinj, _, hT⟩ :=
    Comparison.trial_embedding G A D hD N B cut hcut ε (w ε) (gw ε) (κ ε) (hw' ε)
  have hmass (c₀ : FreeVertex G D → ℝ) :
      massSq U ε (T (E c₀)) = ∫ x, (Φ c₀ x) ^ 2 ∂gibbs U.U ε :=
    integral_congr_ae (Filter.EventuallyEq.fun_comp (hT (E c₀)).2.1 (fun t => t ^ 2))
  have hmass_pos (c₀) (hc₀ : c₀ ≠ 0) : 0 < ∫ x, (Φ c₀ x) ^ 2 ∂gibbs U.U ε := by
    rw [← hmass]
    apply Analytic.integral_sq_pos (gibbs U.U ε) (T (E c₀))
    intro hz
    have hz' : T (E c₀) = T (E 0) := by
      rw [map_zero, map_zero]
      exact hz
    exact hc₀ (E.injective (hTinj hz'))
  let expJ := Real.exp (-(fastBarrier G A D hD hne 0 ref href - η) / ε)
  have hrateJ : rate ≤ expJ := by
    have hfast := (fastBarrier_nonneg_lt G A D hD hne 0 N ref href hdepth hpath).2
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith only [hfast, hη]) ε.property.1.le)
  have heΦ (c₀) (hc₀ : c₀ ∈ X) :
      (ε : ℝ) * (∫ x, ‖gΦ c₀ x‖ ^ 2 ∂gibbs U.U ε) ≤
        (2 * Λ * expJ) * (∫ x, (Φ c₀ x) ^ 2 ∂gibbs U.U ε) := by
    let M := ∑ v : FreeVertex G D,
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c₀ v ^ 2
    have hM : 0 ≤ M := Finset.sum_nonneg fun v _ => mul_nonneg (hm ε v).le (sq_nonneg _)
    have hcorr : 1 + Cu * Real.exp (-c₁ / ε) ≤ 2 := by
      have h := hsmall ⟨ε.property.1, hεδ⟩
      change Cu * Real.exp (-c₁ / ε) < 1 at h
      linarith only [h]
    have hnet' : net kf ≤ Λ * expJ := by
      rw [hnet]
      exact ((mul_le_mul_of_nonneg_left hνΛ hrate.le).trans
        (mul_le_mul_of_nonneg_right hrateJ hΛ.le)).trans_eq (mul_comm _ _)
    calc
      _ ≤ (1 + Cu * Real.exp (-c₁ / ε)) * net kf * M := by
        have hphys :=
          htrial ε (hε.trans (min_le_left _ _)) ePhys hePhys horthPhys kf hk' (E c₀) (hXY c₀ hc₀)
        change gibbsEnergy U.U ε (gΦ c₀) (gΦ c₀) ≤
          (1 + Cu * Real.exp (-c₁ / ε)) * net kf * M at hphys
        simpa only [gibbsEnergy, real_inner_self_eq_norm_sq] using hphys
      _ ≤ (2 * Λ * expJ) * M := by
        rw [mul_assoc (2 : ℝ)]
        apply mul_le_mul_of_nonneg_right ?_ hM
        calc
          _ ≤ (1 + Cu * Real.exp (-c₁ / ε)) * (Λ * expJ) :=
            mul_le_mul_of_nonneg_left hnet' (by positivity)
          _ ≤ 2 * (Λ * expJ) := mul_le_mul_of_nonneg_right hcorr
            (mul_nonneg hΛ.le (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [← hmass]
        exact mul_le_mul_of_nonneg_left (hT (E c₀)).2.2 (by positivity)
  have hχmass : 0 < ∫ x, (χ x) ^ 2 ∂gibbs U.U ε :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ε.property.1 _)) (Real.exp_pos _)).trans_le
      (hvalley ε).1
  have hK : (2 * (Cv * expJ) + 2 * (2 * Λ * expJ)) / (1 - θ) =
      ((2 * Cv + 4 * Λ) / (1 - θ)) * expJ := by ring
  have hresult := augmented_span_minmax D ε χ (Φₗ.comp X.subtype) (gradient χ)
    (fun c₀ : X => gΦ c₀.val) (hχ.2.2.2.2 ε).2 (fun c₀ => hΦ c₀.val) hχzero
    (fun c₀ => hΦzero c₀.val) hχmass
    (fun c₀ hc₀ => hmass_pos c₀.val (fun hz => hc₀ (Subtype.ext hz))) hθ
    (mul_nonneg hCv.le (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg zero_le_two hΛ.le) (Real.exp_pos _).le)
    (fun a c₀ => (hangle ε hεa e ν hord heig horth).2 a c₀.val c₀.property)
    (hvalley ε).2 (fun c₀ => heΦ c₀.val c₀.property)
  dsimp only at hresult
  rw [hK, hdimX] at hresult
  exact hresult

/-- Any finite number of disjoint balls fits in a neighborhood of small potential oscillation. -/
private theorem exists_trial_balls (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℝ) (y : Fin n → Point d) (r : ℝ), 0 < r ∧
      (Pairwise fun i j => Disjoint (closedBall (y i) (2 * r)) (closedBall (y j) (2 * r))) ∧
      ∀ i, closedBall (y i) (2 * r) ⊆
        exteriorSet A D ∩ {x | |U.U x - m| < η / 2} := by
  let : Nonempty (Fin d) := ⟨⟨0, U.dim_pos⟩⟩
  have ht := (Interfaces.targetSet_eq_clusterBalls A D).2.2
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).mp ht.1.ne_univ
  let O := exteriorSet A D ∩ {x | |U.U x - U.U p| < η / 2}
  have hO : IsOpen O := ht.2.2.inter
    (isOpen_lt (U.smooth.continuous.sub continuous_const).abs continuous_const)
  have hpO : p ∈ O := ⟨hp, by
    change |U.U p - U.U p| < η / 2
    simpa only [sub_self, abs_zero] using half_pos hη⟩
  let : Infinite ↥O := (infinite_of_mem_nhds p (hO.mem_nhds hpO)).to_subtype
  let y (i : Fin n) : Point d := (Infinite.natEmbedding ↥O i).val
  have hy : Function.Injective y :=
    Subtype.val_injective.comp ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  obtain ⟨V, hV, hsep⟩ := (finite_range y).t2_separation
  have hradius : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ i, closedBall (y i) (2 * r) ⊆ V (y i) ∩ O := by
    rw [eventually_all]
    intro i
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ((hV (y i)).2.inter hO) (y i)
      ⟨(hV (y i)).1, (Infinite.natEmbedding ↥O i).property⟩
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hδ))] with r hr
    exact (closedBall_subset_ball (by linarith only [hr])).trans hball
  obtain ⟨r, hr, hsub⟩ := (eventually_mem_nhdsWithin.and hradius).exists
  refine ⟨U.U p, y, r, hr, ?_, fun i => (hsub i).trans inter_subset_right⟩
  intro i j hij
  exact (hsep (mem_range_self i) (mem_range_self j) (hy.ne hij)).mono
    ((hsub i).trans inter_subset_left) ((hsub j).trans inter_subset_left)

/-- The square norm of a sum with at most one nonzero entry is the sum of the squares. -/
private theorem norm_sum_sq_of_pairwise_zero {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (v : ι → E) (hv : Pairwise fun i j => v i = 0 ∨ v j = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j) (hji : j ≠ i) : v j = 0 := (hv hji).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
    symm
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp only [hz j hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    · simp
  · push Not at h
    simp only [h, Finset.sum_const_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Integrating a squared norm over disjoint supports gives a diagonal quadratic form. -/
private theorem integral_norm_sum_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → Point d → E) (a : ι → ℝ)
    (hv : ∀ x, Pairwise fun i j => v i x = 0 ∨ v j x = 0)
    (hint : ∀ i, Integrable (fun x => ‖v i x‖ ^ 2) volume) :
    ∫ x, ‖∑ i, a i • v i x‖ ^ 2 = ∑ i, a i ^ 2 * ∫ x, ‖v i x‖ ^ 2 := by
  classical
  have hpoint (x : Point d) :
      ‖∑ i, a i • v i x‖ ^ 2 = ∑ i, a i ^ 2 * ‖v i x‖ ^ 2 := by
    have hz : Pairwise fun i j => a i • v i x = 0 ∨ a j • v j x = 0 :=
      fun i j hij => (hv x hij).imp
        (fun hi => by rw [hi, smul_zero]) (fun hj => by rw [hj, smul_zero])
    rw [norm_sum_sq_of_pairwise_zero _ hz]
    exact Finset.sum_congr rfl fun i _ => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∫ x, ∑ i, a i ^ 2 * ‖v i x‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hint i).const_mul (a i ^ 2))]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- An integrand supported where the potential is near `m` admits two Gibbs comparisons. -/
private theorem integral_gibbs_bounds {m δ : ℝ} (ε : Noise) {v : Point d → ℝ}
    (hv : Continuous v) (hc : HasCompactSupport v) (hn : ∀ x, 0 ≤ v x)
    (hs : ∀ x, v x ≠ 0 → |U.U x - m| < δ) :
    Real.exp (-(m + δ) / ε) * (∫ x, v x) ≤ ∫ x, v x ∂(gibbs U.U ε) ∧
      (∫ x, v x ∂(gibbs U.U ε)) ≤ Real.exp (-(m - δ) / ε) * (∫ x, v x) := by
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have hi := hv.integrable_of_hasCompactSupport hc (μ := volume)
  have hiρ := (hρ.mul hv).integrable_of_hasCompactSupport hc.mul_left (μ := volume)
  rw [gibbs_eq_withDensity,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable
      (Eventually.of_forall fun x => (gibbsDensity_pos U.U ε x).le)]
  simp only [smul_eq_mul, ← integral_const_mul]
  constructor
  · apply integral_mono (hi.const_mul _) hiρ
    intro x
    by_cases hx : v x = 0
    · simp only [Pi.mul_apply, hx, mul_zero, le_refl]
    have hu := (abs_lt.mp (hs x hx)).2
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith only [hu]) ε.property.1.le)) (hn x)
  · apply integral_mono hiρ (hi.const_mul _)
    intro x
    by_cases hx : v x = 0
    · simp only [Pi.mul_apply, hx, mul_zero, le_refl]
    have hu := (abs_lt.mp (hs x hx)).1
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith only [hu]) ε.property.1.le)) (hn x)

/-- Exterior bumps give a uniform upper bound for the next min–max value. -/
theorem disjoint_bump_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ) (η : ℝ)
    (hη : 0 < η) :
    ∃ (y : Fin ((slowVertices G A D h).card + 1) → Point d) (r : ℝ)
      (ζ : Fin ((slowVertices G A D h).card + 1) → Point d → ℝ) (C : ℝ),
      0 < r ∧ 0 < C ∧
      (Pairwise fun i j => Disjoint (Metric.closedBall (y i) (2 * r))
        (Metric.closedBall (y j) (2 * r))) ∧
      (∀ i, Metric.closedBall (y i) (2 * r) ⊆ exteriorSet A D ∧
        (∀ x ∈ Metric.closedBall (y i) (2 * r),
          ∀ z ∈ Metric.closedBall (y i) (2 * r), |U.U x - U.U z| < η) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ζ i) ∧ HasCompactSupport (ζ i) ∧
        tsupport (ζ i) ⊆ Metric.ball (y i) (2 * r) ∧
        (∀ x ∈ Metric.closedBall (y i) r, ζ i x = 1)) ∧
      LinearIndependent ℝ ζ ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range ζ)) = (slowVertices G A D h).card + 1 ∧
      ∀ ε : Noise, (∀ a : Fin ((slowVertices G A D h).card + 1) → ℝ,
        let f := fun x => ∑ i, a i * ζ i x
        MemWeightedH1 U.U ε f (gradient f) ∧ (∀ x ∈ targetSet A D, f x = 0) ∧
        ((ε : ℝ) * ∫ x, ‖gradient f x‖ ^ 2 ∂(gibbs U.U ε)) ≤
          C * Real.exp (η / ε) * (∫ x, (f x) ^ 2 ∂(gibbs U.U ε))) ∧
        minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ ≤
          C * Real.exp (η / ε) := by
  classical
  let n := (slowVertices G A D h).card + 1
  obtain ⟨m, y, r, hr, hdisj, hsub⟩ := exists_trial_balls A D n hη
  obtain ⟨ζ, hζ, _⟩ := disjoint_compact_bumps
    (fun i => closedBall (y i) r) (fun i => ball (y i) (2 * r))
    (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_ball)
    (fun _ => closedBall_subset_ball (by linarith only [hr]))
    (fun i j hij => (hdisj hij).mono ball_subset_closedBall ball_subset_closedBall)
  have hone (i : Fin n) : ζ i (y i) = 1 :=
    ((hζ i).2.2.2.2 _ (mem_closedBall_self hr.le)).eq_of_nhds
  have hzero (i : Fin n) {x : Point d} (hx : x ∉ closedBall (y i) (2 * r)) :
      ζ i x = 0 ∧ gradient (ζ i) x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport
      (fun hx' => hx (ball_subset_closedBall ((hζ i).2.2.1 hx')))
  let f (a : Fin n → ℝ) (x : Point d) := ∑ i, a i * ζ i x
  have hfcont (a) : ContDiff ℝ (⊤ : ℕ∞) (f a) :=
    ContDiff.sum fun i _ => contDiff_const.mul (hζ i).1
  have hfcompact (a) : HasCompactSupport (f a) := by
    have hc := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i x => a i * ζ i x) (fun i _ => (hζ i).2.1.mul_left)
    convert hc using 1
    ext x
    simp only [f, Finset.sum_apply]
  have heval (a) (i : Fin n) : f a (y i) = a i := by
    change (∑ j, a j * ζ j (y i)) = a i
    rw [Finset.sum_eq_single i, hone, mul_one]
    · intro j _ hji
      have hyi : y i ∈ closedBall (y i) (2 * r) := mem_closedBall_self (by positivity)
      rw [(hzero j (fun hj => (disjoint_left.mp (hdisj hji)) hj hyi)).1, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  have hind : LinearIndependent ℝ ζ := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have ha' := congrFun ha (y i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha'
    exact (heval a i).symm.trans ha'
  have hgrad (a) (x : Point d) : gradient (f a) x = ∑ i, a i • gradient (ζ i) x := by
    have hd (i : Fin n) : DifferentiableAt ℝ (ζ i) x :=
      ((hζ i).1.differentiable (by simp)).differentiableAt
    change gradient (fun x => ∑ i, a i * ζ i x) x = _
    rw [gradient, fderiv_fun_sum (fun i _ => (hd i).const_mul (a i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [fderiv_const_mul (hd i), map_smul, gradient]
  let N (i : Fin n) := ∫ x, ‖gradient (ζ i) x‖ ^ 2
  let M (i : Fin n) := ∫ x, (ζ i x) ^ 2
  have hM (i) : 0 < M i := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := y i)
      ((hζ i).1.continuous.pow 2) (by simpa only [pow_two] using (hζ i).2.1.mul_right)
      (fun x => sq_nonneg (ζ i x))
    change (ζ i (y i)) ^ 2 ≠ 0
    rw [hone i, one_pow]
    exact one_ne_zero
  have hN (i) : 0 ≤ N i := integral_nonneg fun x => sq_nonneg ‖gradient (ζ i) x‖
  let C := 1 + ∑ i, N i / M i
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ =>
      div_nonneg (hN i) (hM i).le)
  have hNM (i) : N i ≤ C * M i :=
    (div_le_iff₀ (hM i)).mp ((Finset.single_le_sum (f := fun i => N i / M i)
      (fun j _ => div_nonneg (hN j) (hM j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hsquares (a) :
      ∫ x, ‖gradient (f a) x‖ ^ 2 ≤ C * (∫ x, (f a x) ^ 2) := by
    have hd (x : Point d) : Pairwise fun i j =>
        x ∉ closedBall (y i) (2 * r) ∨ x ∉ closedBall (y j) (2 * r) :=
      fun i j hij => not_and_or.mp fun hx => disjoint_left.mp (hdisj hij) hx.1 hx.2
    have hmass := integral_norm_sum_sq ζ a
      (fun x i j hij => (hd x hij).imp (fun hi => (hzero i hi).1) (fun hj => (hzero j hj).1))
      (fun i => (((hζ i).1.continuous.memLp_of_hasCompactSupport (hζ i).2.1 :
        MemLp (ζ i) 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hmass
    change (∫ x, (f a x) ^ 2) = ∑ i, a i ^ 2 * M i at hmass
    have henergy := integral_norm_sum_sq (fun i => gradient (ζ i)) a
      (fun x i j hij => (hd x hij).imp (fun hi => (hzero i hi).2) (fun hj => (hzero j hj).2))
      (fun i => (((hζ i).2.1.memLp_gradient ((hζ i).1.of_le (by simp)) :
        MemLp (gradient (ζ i)) 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))
    rw [hmass, Finset.mul_sum]
    simp only [hgrad, henergy]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hNM i) (sq_nonneg (a i))).trans_eq (by ring)
  refine ⟨y, r, ζ, C, hr, hC, hdisj, ?_, hind, ?_, ?_⟩
  · intro i
    refine ⟨fun x hx => (hsub i hx).1, ?_, (hζ i).1, (hζ i).2.1, (hζ i).2.2.1, ?_⟩
    · intro x hx z hz
      have hx' := abs_lt.mp (show |U.U x - m| < η / 2 from (hsub i hx).2)
      have hz' := abs_lt.mp (show |U.U z - m| < η / 2 from (hsub i hz).2)
      exact abs_lt.mpr ⟨by linarith only [hx'.1, hz'.2], by linarith only [hx'.2, hz'.1]⟩
    · intro x hx
      exact ((hζ i).2.2.2.2 x hx).eq_of_nhds
  · simpa only [Fintype.card_fin] using finrank_span_eq_card hind
  intro ε
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hspan (a : Fin n → ℝ) :
      MemWeightedH1 U.U ε (f a) (gradient (f a)) ∧
        (∀ x ∈ targetSet A D, f a x = 0) ∧
        ((ε : ℝ) * ∫ x, ‖gradient (f a) x‖ ^ 2 ∂(gibbs U.U ε)) ≤
          C * Real.exp (η / ε) * (∫ x, (f a x) ^ 2 ∂(gibbs U.U ε)) := by
    have hf1 : ContDiff ℝ 1 (f a) := (hfcont a).of_le (by simp)
    have houtside {x : Point d} (hx : ∀ i, x ∉ closedBall (y i) (2 * r)) :
        f a x = 0 ∧ gradient (f a) x = 0 := by
      rw [hgrad]
      exact ⟨Finset.sum_eq_zero fun i _ => by rw [(hzero i (hx i)).1, mul_zero],
        Finset.sum_eq_zero fun i _ => by rw [(hzero i (hx i)).2, smul_zero]⟩
    refine ⟨⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf1.contDiffOn),
      hf1.continuous.memLp_of_hasCompactSupport (hfcompact a),
      (hfcompact a).memLp_gradient hf1⟩, ?_, ?_⟩
    · exact fun x hx => (houtside fun i hi => (hsub i hi).1 hx).1
    have hmass := integral_gibbs_bounds (U := U) (m := m) (δ := η / 2)
      (v := fun x => (f a x) ^ 2) ε
      (hf1.continuous.pow 2) ((hfcompact a).mono fun x hx hf => hx (by simp [hf]))
      (fun x => sq_nonneg (f a x)) (by
        intro x hx
        by_contra hn
        exact hx (by simp only [(houtside fun i hi => hn (hsub i hi).2).1, zero_pow
          (by decide : 2 ≠ 0)]))
    have hgcont := hf1.continuous_gradient one_ne_zero
    have hgcomp : HasCompactSupport (fun x => ‖gradient (f a) x‖ ^ 2) :=
      (hfcompact a).gradient.mono (fun x hx hg => hx (by simp [hg]))
    have henergy := integral_gibbs_bounds (U := U) (m := m) (δ := η / 2)
      (v := fun x => ‖gradient (f a) x‖ ^ 2) ε
      (hgcont.norm.pow 2) hgcomp (fun x => sq_nonneg ‖gradient (f a) x‖) (by
        intro x hx
        by_contra hn
        exact hx (by simp [(houtside fun i hi => hn (hsub i hi).2).2]))
    have hexp : Real.exp (-(m - η / 2) / ε) =
        Real.exp (η / ε) * Real.exp (-(m + η / 2) / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ ∫ x, ‖gradient (f a) x‖ ^ 2 ∂(gibbs U.U ε) :=
        mul_le_of_le_one_left (integral_nonneg fun x => sq_nonneg _) ε.property.2
      _ ≤ Real.exp (-(m - η / 2) / ε) * (∫ x, ‖gradient (f a) x‖ ^ 2) := henergy.2
      _ ≤ Real.exp (-(m - η / 2) / ε) * (C * ∫ x, (f a x) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsquares a) (Real.exp_pos _).le
      _ = C * Real.exp (η / ε) * (Real.exp (-(m + η / 2) / ε) * ∫ x, (f a x) ^ 2) := by
        rw [hexp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass.1 (by positivity)
  refine ⟨hspan, ?_⟩
  have hb (i : Fin n) : MemLp (ζ i) 2 (gibbs U.U ε) :=
    (hζ i).1.continuous.memLp_of_hasCompactSupport (hζ i).2.1
  let b (i : Fin n) : ScalarL2 U ε := (hb i).toLp (ζ i)
  have hLp (a : Fin n → ℝ) : (hspan a).1.2.1.toLp (f a) = ∑ i, a i • b i := by
    calc
      _ = ∑ i, ((hb i).const_smul (a i)).toLp (a i • ζ i) :=
        MemLp.toLp_finsetSum (hspan a).1.2.1 (fun i => (hb i).const_smul (a i))
      _ = _ := Finset.sum_congr rfl fun i _ => MemLp.toLp_const_smul _ _
  have hindLp : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hzeroLp : (hspan a).1.2.1.toLp (f a) = 0 := (hLp a).trans ha
    have hae : f a =ᵐ[volume] 0 := (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mp
      ((hspan a).1.2.1.coeFn_toLp.symm.trans (hzeroLp ▸ Lp.coeFn_zero ℝ 2 (gibbs U.U ε)))
    exact (heval a i).symm.trans
      (congrFun (Measure.eq_of_ae_eq hae (hfcont a).continuous continuous_const) (y i))
  let W := Submodule.span ℝ (Set.range b)
  have hdim : Module.finrank ℝ W = n := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hindLp
  have hW (v : ScalarL2 U ε) (hv : v ∈ W) :
      ∃ (a : Fin n → ℝ), (hspan a).1.2.1.toLp (f a) = v := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    exact ⟨a, (hLp a).trans ha⟩
  have hdir (a : Fin n → ℝ) := (Analytic.dirichletGradient_iff_weightedH1 A D ε).1
    (f a) (gradient (f a)) (hspan a).1 (Eventually.of_forall (hspan a).2.1)
  have hadm : ∀ v ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) v g := by
    intro v hv
    obtain ⟨a, rfl⟩ := hW v hv
    exact ⟨_, hdir a⟩
  rw [minmaxValue_eq_rayleighValue A D ε ⟨n, Nat.succ_pos _⟩]
  let R := {q : ℝ | ∃ v ∈ W, v ≠ 0 ∧ ∃ g : VectorL2 U ε,
    DirichletGradient U ε (targetSet A D) v g ∧ q = rayleighValue U ε v g}
  calc
    _ ≤ sSup R := by
      refine csInf_le ?_ ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨V, _, _, rfl⟩
        apply Real.sSup_nonneg
        rintro _ ⟨v, _, _, g, _, rfl⟩
        exact div_nonneg (mul_nonneg ε.property.1.le (integral_nonneg fun x => sq_nonneg _))
          (integral_nonneg fun x => sq_nonneg _)
      · exact ⟨W, hdim, hadm, rfl⟩
    _ ≤ _ := Real.sSup_le (by
      rintro _ ⟨v, hv, _, g, hg, rfl⟩
      obtain ⟨a, rfl⟩ := hW v hv
      have hgeq := ((Analytic.dirichletGradient_iff_weightedH1 A D ε).2 _ _ (hdir a)).2 _ hg
      rw [hgeq]
      have hfa : MemLp (f a) 2 (gibbs U.U ε) := (hspan a).1.2.1
      have hga : MemLp (gradient (f a)) 2 (gibbs U.U ε) := (hspan a).1.2.2
      have hm := integral_congr_ae (hfa.coeFn_toLp.fun_comp fun t => t ^ 2)
      have hg' := integral_congr_ae (hga.coeFn_toLp.fun_comp fun t => ‖t‖ ^ 2)
      simp only [Function.comp_def] at hm hg'
      change ((ε : ℝ) * (∫ x, ‖(hga.toLp _) x‖ ^ 2 ∂(gibbs U.U ε))) /
        (∫ x, ((hfa.toLp _) x) ^ 2 ∂(gibbs U.U ε)) ≤ _
      rw [hm, hg']
      exact div_le_of_le_mul₀ (integral_nonneg fun x => sq_nonneg (f a x)) (by positivity)
        (hspan a).2.2) (by positivity)

/-- The first min–max value above the slow space has the fast-barrier upper bound. -/
theorem next_minmax_upper {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤ U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (hzero : h = 0) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Noise,
      minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ ≤
        C * Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε) := by
  classical
  let J := fastBarrier G A D hD hne h ref href
  by_cases hJ : J ≤ 0
  · obtain ⟨_, _, _, C, _, hC, _, _, _, _, hbump⟩ :=
      disjoint_bump_bound (G := G) (A := A) D h η hη
    refine ⟨C, hC, fun ε => (hbump ε).2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    exact div_le_div_of_nonneg_right (by dsimp only [J] at hJ; linarith only [hJ])
      ε.property.1.le
  have hJpos : 0 < J := lt_of_not_ge hJ
  have hstrict (δ : ℝ) (hδ : 0 < δ) (hδJ : δ < J) :
      ∃ C : ℝ, 0 < C ∧ ∀ ε : Noise,
        minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ ≤
          C * Real.exp (-(J - δ) / ε) := by
    obtain ⟨m, b, ψ, Cv, hmax, hψ, hCv, hvalley⟩ :=
      Analytic.valley_function D h hh hD hne hdepth hpath ref href hzero δ hδ hδJ
    dsimp only at hvalley
    obtain ⟨_, _, _, _, hχcont, _, _, hχne, _, hvalley⟩ := hvalley
    let χ : Point d → ℝ :=
      (connectedComponentIn {x | U.U x < b - δ / 3} m.val).indicator (fun x => ψ (U.U x))
    by_cases hn : (slowVertices G A D h).card = 0
    · refine ⟨2 * Cv, mul_pos zero_lt_two hCv, fun ε => ?_⟩
      have hχ := (hvalley ε).2.2.1
      have hzχ := (hvalley ε).2.2.2
      let : (gibbs U.U ε).IsOpenPosMeasure :=
        (volume_absolutelyContinuous_gibbs U.smooth.continuous.measurable ε).isOpenPosMeasure
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hχne
      have hmass : 0 < ∫ x, (χ x) ^ 2 ∂gibbs U.U ε :=
        integral_pos_of_integrable_nonneg_ne_zero (hχcont.continuous.pow 2)
          hχ.2.1.integrable_sq (fun x => sq_nonneg (χ x)) (pow_ne_zero 2 hx)
      have hzeroH : MemWeightedH1 U.U ε (0 : Point d → ℝ) (0 : Point d → Point d) := by
        simpa only [zero_smul] using
          (show MemWeightedH1 U.U ε ((0 : ℝ) • χ) ((0 : ℝ) • gradient χ) from
            ⟨hχ.1.const_smul 0, hχ.2.1.const_smul 0, hχ.2.2.const_smul 0⟩)
      have hscale (a : ℝ) :
          (∫ x, (a * χ x) ^ 2 ∂gibbs U.U ε) = a ^ 2 * ∫ x, (χ x) ^ 2 ∂gibbs U.U ε := by
        simp only [mul_pow, integral_const_mul]
      have hresult := augmented_span_minmax D ε χ
        (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Point d → ℝ)) (gradient χ) (fun _ => 0)
        hχ (fun _ => hzeroH) hzχ (fun _ _ _ => rfl) hmass
        (fun c hc => (hc (Subsingleton.elim c 0)).elim)
        (θ := 0) (P := Cv * Real.exp (-(J - δ) / ε)) (Q := 0)
        zero_lt_one (mul_nonneg hCv.le (Real.exp_pos _).le) le_rfl
        (fun a _ => by simp only [LinearMap.zero_apply, Pi.zero_apply, zero_pow two_ne_zero,
          integral_zero, sub_zero, one_mul, add_zero, hscale, le_refl])
        (hvalley ε).1 (fun _ => by simp only [LinearMap.zero_apply, Pi.zero_apply, norm_zero,
          zero_pow two_ne_zero, integral_zero, mul_zero, le_refl])
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hn, zero_add,
        mul_zero, add_zero, sub_zero, div_one, mul_assoc] using hresult.2.2
    obtain ⟨N, B, cut, hcut, w, gw, κ, hw, haug⟩ :=
      valley_augmented_span D h hh hD hne hdepth hpath ref href hzero δ hδ hδJ
        m b hmax ψ hψ (by omega)
    dsimp only at haug
    obtain ⟨Cv', θ, ε₀, _, hCv', hΛ, _, hθ, hε₀, _, haug⟩ := haug
    let Λ := pencilLambda G A D h (conductanceBound G κ)
      (Finset.card_pos.mp (by omega))
    let K := (2 * Cv' + 4 * Λ) / (1 - θ)
    have hK : 0 < K := div_pos (add_pos (mul_pos zero_lt_two hCv')
      (mul_pos (by norm_num) hΛ)) (sub_pos.mpr hθ)
    obtain ⟨_, _, _, Cb, _, hCb, _, _, _, _, hbump⟩ :=
      disjoint_bump_bound (G := G) (A := A) D h δ hδ
    refine ⟨max K (Cb * Real.exp (J / ε₀)), hK.trans_le (le_max_left _ _), fun ε => ?_⟩
    by_cases hε : (ε : ℝ) ≤ ε₀
    · obtain ⟨ν, e, hord, heig, horth, _⟩ :=
        slow_span_exists G A D h hh hD hne N κ (fun ε z => (hw ε z).2.1) ε
      exact ((haug ε hε e ν hord heig horth).2.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hdiv : J / (ε : ℝ) ≤ J / ε₀ :=
        div_le_div_of_nonneg_left hJpos.le hε₀ (le_of_not_ge hε)
      have hexp : Real.exp (δ / (ε : ℝ)) ≤
          Real.exp (J / ε₀) * Real.exp (-(J - δ) / ε) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        calc
          δ / (ε : ℝ) = J / ε + -(J - δ) / ε := by ring
          _ ≤ J / ε₀ + -(J - δ) / ε := add_le_add hdiv le_rfl
      calc
        _ ≤ Cb * Real.exp (δ / (ε : ℝ)) := (hbump ε).2
        _ ≤ (Cb * Real.exp (J / ε₀)) * Real.exp (-(J - δ) / ε) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hexp hCb.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  by_cases hηJ : η < J
  · exact hstrict η hη hηJ
  obtain ⟨C, hC, hbound⟩ := hstrict (J / 2) (half_pos hJpos) (by linarith only [hJpos])
  refine ⟨C, hC, fun ε => (hbound ε).trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  apply div_le_div_of_nonneg_right ?_ ε.property.1.le
  change -(J - J / 2) ≤ -(J - η)
  linarith only [le_of_not_gt hηJ, hJpos]

/-- The slow min–max values and the next value separate at each admissible threshold. -/
theorem threshold_separation {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤ U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (hzero : h = 0) (δ : ℝ)
    (hδ : δ ∈ Ioo (0 : ℝ) (L.H - h - fastBarrier G A D hD hne h ref href)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      (∀ k : ℕ+, (k : ℕ) ≤ (slowVertices G A D h).card →
        minmaxValue A D ε k ≤ Real.exp (-(L.H - h - δ) / ε)) ∧
      Real.exp (-(L.H - h - δ) / ε) <
        minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ := by
  classical
  subst h
  simp only [sub_zero] at hδ ⊢
  obtain ⟨N, _⟩ := saddle_neighborhoods_exist (A := A) G hh
  obtain ⟨Q⟩ := Interfaces.reference_cubes_for_given_family G A ref href 1 zero_lt_one
  let J := fastBarrier G A D hD hne 0 ref href
  let η := (L.H - J - δ) / 2
  have hη : 0 < η := by
    dsimp only [η]
    linarith only [hδ.2]
  obtain ⟨C, hC, hlower⟩ :=
    (fast_functions G A D hD hne N ref href hdepth 1 zero_lt_one Q).2 η hη
  choose κ _ hκ _ _ _ _ _ using
    fun (ε : Noise) (e : ↥G.E) => local_conductance_minimizer (N.box e.val) ε
  obtain ⟨Λ, ε₂, hΛ, hε₂, hε₂one, happrox⟩ :=
    Comparison.exists_approximate_subspace G A D hh hD hne hdepth hpath N κ hκ
  have h3Λ : 0 < 3 * Λ := mul_pos (by norm_num) hΛ
  let ε₀ := min ε₂ (min (δ / (3 * Λ)) (η / C))
  refine ⟨ε₀, lt_min hε₂ (lt_min (div_pos hδ.1 h3Λ) (div_pos hη hC)),
    (min_le_left _ _).trans hε₂one, ?_⟩
  intro ε hε
  have hε₂' : (ε : ℝ) ≤ ε₂ := hε.trans (min_le_left _ _)
  have hεδ : (ε : ℝ) ≤ δ / (3 * Λ) :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεη : (ε : ℝ) ≤ η / C :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδquot : 3 * Λ ≤ δ / (ε : ℝ) := by
    rw [le_div_iff₀ ε.property.1, mul_comm]
    exact (le_div_iff₀ h3Λ).mp hεδ
  have hηquot : C ≤ η / (ε : ℝ) := by
    rw [le_div_iff₀ ε.property.1, mul_comm]
    exact (le_div_iff₀ hC).mp hεη
  constructor
  · intro k hk
    let θ := Λ * Real.exp (-L.H / (ε : ℝ))
    have hθ : 0 < θ := mul_pos hΛ (Real.exp_pos _)
    obtain ⟨_, _, _, _, hbound⟩ := happrox ε hε₂' k hk θ hθ le_rfl
    have hslow : minmaxValue A D ε k ≤ 3 * Λ * Real.exp (-L.H / ε) := by
      linarith only [hbound, hθ]
    calc
      _ ≤ 3 * Λ * Real.exp (-L.H / ε) := hslow
      _ ≤ Real.exp (δ / ε) * Real.exp (-L.H / ε) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hδquot, Real.add_one_le_exp (δ / (ε : ℝ))])
          (Real.exp_pos _).le
      _ = Real.exp (-(L.H - δ) / ε) := by
        rw [← Real.exp_add]
        congr 1
        ring
  · have hfactor : 1 < C⁻¹ * Real.exp (η / (ε : ℝ)) :=
      (one_lt_inv_mul₀ hC).mpr
        (by linarith only [hηquot, Real.add_one_le_exp (η / (ε : ℝ))])
    calc
      _ = 1 * Real.exp (-(L.H - δ) / ε) := (one_mul _).symm
      _ < (C⁻¹ * Real.exp (η / ε)) * Real.exp (-(L.H - δ) / ε) :=
        mul_lt_mul_of_pos_right hfactor (Real.exp_pos _)
      _ = C⁻¹ * Real.exp (-(J + η) / ε) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [η]
        ring
      _ ≤ _ := hlower ε

private theorem tendsto_mul_log_of_exp_bounds (value : Noise → ℝ) (J : ℝ)
    (hlower : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, C⁻¹ * Real.exp (-(J + η) / ε) ≤ value ε)
    (hupper : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ ε : Noise, value ε ≤ C * Real.exp (-(J - η) / ε)) :
    Tendsto (fun ε : Noise => (ε : ℝ) * Real.log (value ε))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-J)) := by
  have hεlim : Tendsto (Subtype.val : Noise → ℝ)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hloglim (C a : ℝ) (hC : 0 < C) :
      Tendsto (fun ε : Noise => (ε : ℝ) * Real.log (C * Real.exp (a / ε)))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 a) := by
    have hlim : Tendsto (fun ε : Noise => (ε : ℝ) * Real.log C + a)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 a) := by
      simpa only [zero_mul, zero_add] using (hεlim.mul_const (Real.log C)).add_const a
    refine hlim.congr' (Eventually.of_forall fun ε => ?_)
    dsimp only
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
      mul_div_cancel₀ _ ε.property.1.ne']
  have hpos (ε : Noise) : 0 < value ε := by
    obtain ⟨C, hC, hbound⟩ := hlower 1 zero_lt_one
    exact (mul_pos (inv_pos.mpr hC) (Real.exp_pos _)).trans_le (hbound ε)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    let η := (-J - a) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr ha)
    obtain ⟨C, hC, hbound⟩ := hlower η hη
    have hgap : a < -(J + η) := by
      dsimp [η]
      linarith only [ha]
    filter_upwards [(hloglim C⁻¹ (-(J + η)) (inv_pos.mpr hC)).eventually_const_lt hgap] with ε hε
    exact hε.trans_le (mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos (inv_pos.mpr hC) (Real.exp_pos _)) (hbound ε)) ε.property.1.le)
  · intro a ha
    let η := (a - -J) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr ha)
    obtain ⟨C, hC, hbound⟩ := hupper η hη
    have hgap : -(J - η) < a := by
      dsimp [η]
      linarith only [ha]
    filter_upwards [(hloglim C (-(J - η)) hC).eventually_lt_const hgap] with ε hε
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hpos ε) (hbound ε))
      ε.property.1.le).trans_lt hε

/-- The first min–max value above the slow count has logarithmic rate `-fastBarrier`. -/
theorem next_minmax_log_limit {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤ U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    (hzero : h = 0) :
    Tendsto (fun ε : Noise => (ε : ℝ) * Real.log
      (minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-fastBarrier G A D hD hne h ref href)) := by
  subst h
  obtain ⟨N, _⟩ := saddle_neighborhoods_exist (A := A) G hh
  obtain ⟨Q⟩ := Interfaces.reference_cubes_for_given_family G A ref href 1 zero_lt_one
  exact tendsto_mul_log_of_exp_bounds _ _
    (fast_functions G A D hD hne N ref href hdepth 1 zero_lt_one Q).2
    (next_minmax_upper D 0 hh hD hne hdepth hpath ref href rfl)

/-- Let `nh` be the number of slow vertices, `J` the fast barrier, and `λₖ(ε)` the
min–max value at positive index `k`. For every `η > 0` there is a single `C > 0`
such that `C⁻¹ * exp (-(J + η) / ε) ≤ λₙₕ₊₁(ε) ≤ C * exp (-(J - η) / ε)`
for all `0 < ε ≤ 1`. The limit of `ε * log (λₙₕ₊₁(ε))` as `ε → 0⁺` is `-J`.
For each `0 < δ < L.H - h - J` there is an `ε₀ ∈ (0, 1]` such that for every
`0 < ε ≤ ε₀`, all values with `1 ≤ k ≤ nh` are at most `exp (-(L.H - h - δ) / ε)`
and the value at `nh + 1` is strictly above it. -/
theorem countAndGap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) :
  let nh := (slowVertices G A D h).card
  let J := fastBarrier G A D hD hne h ref href
  (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
    C⁻¹ * Real.exp (-(J + η) / ε) ≤ minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ∧
    minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ≤ C * Real.exp (-(J - η) / ε)) ∧
  Tendsto (fun ε : Ioc (0 : ℝ) 1 =>
    (ε : ℝ) * Real.log (minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩))
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-J)) ∧
  (∀ δ ∈ Ioo (0 : ℝ) (L.H - h - J), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∀ k : ℕ+, (k : ℕ) ≤ nh → minmaxValue A D ε k ≤
        Real.exp (-(L.H - h - δ) / ε)) ∧
      Real.exp (-(L.H - h - δ) / ε) <
        minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩) := by
  classical
  obtain ⟨Uhat, hU, _⟩ := Normalization.exists_shifted_potential U h
  obtain ⟨Lhat, hL, ez, hz⟩ := Normalization.exists_shifted_height (L := L) h Uhat hU
  obtain ⟨Ahat, em, hmin, hmpt, hradius, _, _⟩ :=
    Normalization.exists_shifted_minimum_balls h Uhat hU Lhat hL A
  obtain ⟨Ghat, hV, _⟩ :=
    Normalization.exists_shifted_graph h Uhat hU Lhat hL ez hz G
  have hDhat : D ⊆ Ghat.V := hV.symm ▸ hD
  let ev : ↥G.V ≃ ↥Ghat.V := Equiv.subtypeEquivRight fun v => by rw [hV]
  let ef : FreeVertex G D ≃ FreeVertex Ghat D := ev.subtypeEquiv fun _ => Iff.rfl
  obtain ⟨hdepthHat, hpathHat, _⟩ :=
    Normalization.shifted_conditions h Uhat hU Lhat hL A Ahat em hmpt hradius
      G Ghat hV D hD hne hDhat ef (fun _ => rfl)
  obtain ⟨refhat, hrefpoint⟩ :=
    Normalization.exists_transported_references A Ahat G Ghat em hmpt ev (fun _ => rfl) ref
  obtain ⟨hrefhat, _⟩ :=
    Normalization.shifted_barriers h Uhat hU Lhat hL A Ahat em hmpt hradius
      G Ghat hV D hD hne hDhat ev (fun _ => rfl) ref href refhat hrefpoint
  have hradius' (m' : ↥Ahat.minima) (m : ↥A.minima) (hpoint : m'.val = m.val) :
      Ahat.radius m' = A.radius m := by
    have heq : m' = em m := Subtype.ext (hpoint.trans (hmpt m).symm)
    rw [heq, hradius]
  have hrefeq (v' : ↥Ghat.V) (v : ↥G.V) (hpoint : v'.val = v.val) :
      (refhat v').val.val = (ref v).val.val := by
    have heq : v' = ev v := Subtype.ext hpoint
    rw [heq, hrefpoint]
  apply (Normalization.count_statement_shift_iff D h hh hD hne hdepth hpath ref href
    Ghat Ahat hU hL hV hmin hradius' hDhat refhat hrefhat hrefeq).mpr
  have hH : 0 < Lhat.H := hL.symm ▸ sub_pos.mpr hh
  have hdepth0 := hdepthHat.mpr hdepth
  have hpath0 := hpathHat.mpr hpath
  obtain ⟨N, _⟩ := saddle_neighborhoods_exist (A := Ahat) Ghat hH
  obtain ⟨Q⟩ := Interfaces.reference_cubes_for_given_family Ghat Ahat refhat hrefhat
    1 zero_lt_one
  refine ⟨?_, next_minmax_log_limit D 0 hH hDhat hne hdepth0 hpath0 refhat hrefhat rfl,
    threshold_separation D 0 hH hDhat hne hdepth0 hpath0 refhat hrefhat rfl⟩
  intro η hη
  obtain ⟨Cl, hCl, hlower⟩ :=
    (fast_functions Ghat Ahat D hDhat hne N refhat hrefhat hdepth0 1 zero_lt_one Q).2 η hη
  obtain ⟨Cu, hCu, hupper⟩ :=
    next_minmax_upper D 0 hH hDhat hne hdepth0 hpath0 refhat hrefhat rfl η hη
  refine ⟨max Cl Cu, hCl.trans_le (le_max_left _ _), fun ε => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (inv_anti₀ hCl (le_max_left Cl Cu))
      (Real.exp_nonneg _)).trans (hlower ε)
  · exact (hupper ε).trans
      (mul_le_mul_of_nonneg_right (le_max_right Cl Cu) (Real.exp_nonneg _))

end EyringKramer.Multiwell.Spectral.Count

end
