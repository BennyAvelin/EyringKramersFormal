/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Analytic.MinimumAverages
public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
import EyringKramer.Multiwell.Hierarchy.Analytic.Localization
import EyringKramer.Multiwell.Hierarchy.Comparison.CompactLabels
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.Mass.BallMass
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MinimumBallRealization
import EyringKramer.Multiwell.Mass.MinimumGap
import EyringKramer.Poisson.Sobolev
import EyringKramer.Multiwell.Analytic.LowCubeChains
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.MeasureTheory.Integral.Average

/-! # Plateau lifts and low-energy mass comparison for minimum averages -/

set_option autoImplicit false

public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise)

private theorem minimum_lift_geometry {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    ∃ (r γ : Minimum U → ℝ) (ξ : Minimum U → Point d → ℝ) (B : ℝ),
      0 < B ∧ ∀ m, 0 < r m ∧ r m < A.radius m ∧ 0 < γ m ∧
        ContDiff ℝ (⊤ : ℕ∞) (ξ m) ∧ HasCompactSupport (ξ m) ∧
        tsupport (ξ m) ⊆ Metric.ball m.val (A.radius m) ∧
        (∀ x, ξ m x ∈ Icc 0 1 ∧ ‖gradient (ξ m) x‖ ≤ B) ∧
        (∃ V, IsOpen V ∧ Metric.closedBall m.val (r m) ⊆ V ∧ EqOn (ξ m) 1 V) ∧
        ∀ x ∈ Metric.closedBall m.val (A.radius m) \ Metric.ball m.val (r m),
          U.U m.val + γ m ≤ U.U x := by
  classical
  obtain ⟨H, A', heq, _, _, hrad, _, _⟩ := minimumBallRealization A
  have hg (m : Minimum U) := Multiwell.Mass.minimum_ball_gap A'
    ⟨m.val, heq.symm ▸ m.property⟩ (minimum_curvature_and_local_bound m).1
  have hg' (m : Minimum U) : ∃ r : ℝ, 0 < r ∧ r < A.radius m ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈
        Metric.closedBall m.val (A.radius m) \ Metric.ball m.val r,
        U.U m.val + γ ≤ U.U x := by
    obtain ⟨r, hr, hrr, _, γ, hγ, hgap⟩ := hg m
    rw [hrad m] at hrr
    refine ⟨r, hr, hrr, γ, hγ, ?_⟩
    simpa only [MinimumBalls.ball, hrad m] using hgap
  choose r hr hrr γ hγ hgap using hg'
  obtain ⟨W, ξ, B, hB, hξ, _⟩ := compact_label_bumps (I := Minimum U) (d := d)
    (fun m => Metric.closedBall m.val (r m))
    (fun m => Metric.ball m.val (A.radius m))
    (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
    (fun m => Metric.closedBall_subset_ball (hrr m))
  refine ⟨r, γ, ξ, B, hB, fun m => ?_⟩
  obtain ⟨hW, hKW, _, _, hsm, hc, hsup, hone, hb⟩ := hξ m
  exact ⟨hr m, hrr m, hγ m, hsm, hc, hsup, hb, ⟨W m, hW, hKW, hone⟩, hgap m⟩

-- A fixed inner ball gives a mass lower bound below half the annulus gap.
-- This absorbs both transition errors directly, without polynomial noise factors.
private theorem minimum_lift_ball_estimate {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (m : Minimum U) (r γ B : ℝ)
    (hγ : 0 < γ) (hB : 0 < B) (b : Point d → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hsub : tsupport b ⊆ Metric.ball m.val (A.radius m))
    (hrange : ∀ x, b x ∈ Icc 0 1 ∧ ‖gradient b x‖ ≤ B)
    (hplateau : ∃ V, IsOpen V ∧ Metric.closedBall m.val r ⊆ V ∧ EqOn b 1 V)
    (hgap : ∀ x ∈ Metric.closedBall m.val (A.radius m) \ Metric.ball m.val r,
      U.U m.val + γ ≤ U.U x) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Noise,
      0 ≤ minimumBallMass A m ε - (∫ x, (b x) ^ 2 ∂gibbs U.U ε) ∧
      minimumBallMass A m ε - (∫ x, (b x) ^ 2 ∂gibbs U.U ε) +
          (∫ x, ‖gradient b x‖ ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (-c / ε) * minimumBallMass A m ε := by
  let K := Metric.closedBall m.val (A.radius m)
  obtain ⟨hK, hKmeas, hKpos, hKfin, _⟩ :=
    minimum_ball_weighted_mass A m ⟨1, zero_lt_one, le_rfl⟩
  have hg := hb.continuous_gradient (by simp)
  obtain ⟨V, hV, hKV, hbV⟩ := hplateau
  have hzero (x : Point d) (hx : x ∈ Metric.ball m.val r) :
      b x = 1 ∧ gradient b x = 0 := by
    have hxV := hKV (Metric.ball_subset_closedBall hx)
    have heq : b =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      Filter.eventually_of_mem (hV.mem_nhds hxV) (fun y hy => hbV hy)
    exact ⟨hbV hxV, heq.gradient_eq.trans (gradient_fun_const x 1)⟩
  have hnear : {x : Point d | U.U x < U.U m.val + γ / 2} ∈ 𝓝 m.val :=
    (isOpen_lt U.smooth.continuous continuous_const).mem_nhds (by dsimp; linarith)
  obtain ⟨s, hspos, hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  let t := min s (A.radius m) / 2
  have ht : 0 < t := half_pos (lt_min hspos (A.radius_pos m))
  let D := Metric.closedBall m.val t
  have hDK : D ⊆ K := Metric.closedBall_subset_closedBall
    ((half_le_self (lt_min hspos (A.radius_pos m)).le).trans (min_le_right _ _))
  have hDU (x : Point d) (hx : x ∈ D) : U.U x ≤ U.U m.val + γ / 2 :=
    (hsmall ((Metric.closedBall_subset_ball
      ((half_lt_self (lt_min hspos (A.radius_pos m))).trans_le (min_le_left _ _))) hx)).le
  let v := volume.real D
  have hv : 0 < v := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume m.val ht).ne' measure_closedBall_lt_top.ne
  let M := (1 + B ^ 2) * volume.real K
  have hM : 0 < M := mul_pos (by positivity) (ENNReal.toReal_pos hKpos.ne' hKfin.ne)
  refine ⟨M / v, γ / 2, div_pos hM hv, half_pos hγ, fun ε => ?_⟩
  let ρ := gibbsDensity U.U ε
  have hρ : Continuous ρ := continuous_gibbsDensity U.smooth.continuous ε
  have hρK : IntegrableOn ρ K := (minimum_ball_weighted_mass A m ε).2.2.2.2.1
  have hbK : IntegrableOn (fun x => (b x) ^ 2 * ρ x) K :=
    ((hb.continuous.pow 2).mul hρ).continuousOn.integrableOn_compact hK
  have hgK : IntegrableOn (fun x => ‖gradient b x‖ ^ 2 * ρ x) K :=
    ((hg.norm.pow 2).mul hρ).continuousOn.integrableOn_compact hK
  have hout (x : Point d) (hx : x ∉ K) : b x = 0 ∧ gradient b x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport
      (fun h => hx (Metric.ball_subset_closedBall (hsub h)))
  have hdensity (f : Point d → ℝ) :
      (∫ x in K, f x ∂gibbs U.U ε) = ∫ x in K, f x * ρ x := by
    rw [gibbs_eq_withDensity, restrict_withDensity hKmeas]
    simpa only [smul_eq_mul, mul_comm] using
      (TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume.restrict K)
        hρ.aemeasurable (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le) f)
  have hbm : (∫ x, (b x) ^ 2 ∂gibbs U.U ε) = ∫ x in K, (b x) ^ 2 * ρ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (fun x hx => by rw [(hout x hx).1, zero_pow (by decide : 2 ≠ 0)]),
      hdensity]
  have hge : (∫ x, ‖gradient b x‖ ^ 2 ∂gibbs U.U ε) =
      ∫ x in K, ‖gradient b x‖ ^ 2 * ρ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (fun x hx => by
        rw [(hout x hx).2, norm_zero, zero_pow (by decide : 2 ≠ 0)]), hdensity]
  have hdefect : minimumBallMass A m ε - (∫ x, (b x) ^ 2 ∂gibbs U.U ε) =
      ∫ x in K, (1 - (b x) ^ 2) * ρ x := by
    rw [hbm]
    change (∫ x in K, ρ x) - (∫ x in K, (b x) ^ 2 * ρ x) = _
    rw [← integral_sub hρK hbK]
    congr 1
    funext x
    dsimp only [ρ, gibbsDensity]
    ring
  have hbnon (x : Point d) : 0 ≤ 1 - (b x) ^ 2 := by
    have hx := (hrange x).1
    nlinarith only [hx.1, hx.2]
  refine ⟨hdefect ▸ integral_nonneg (fun x => mul_nonneg (hbnon x)
    (gibbsDensity_pos U.U ε x).le), ?_⟩
  let e := fun x => (1 - (b x) ^ 2 + ‖gradient b x‖ ^ 2) * ρ x
  have hecont : Continuous e :=
    ((continuous_const.sub (hb.continuous.pow 2)).add (hg.norm.pow 2)).mul hρ
  have hei : IntegrableOn e K := hecont.continuousOn.integrableOn_compact hK
  have hdi : IntegrableOn (fun x => (1 - (b x) ^ 2) * ρ x) K :=
    ((continuous_const.sub (hb.continuous.pow 2)).mul hρ).continuousOn.integrableOn_compact hK
  have heq : minimumBallMass A m ε - (∫ x, (b x) ^ 2 ∂gibbs U.U ε) +
      (∫ x, ‖gradient b x‖ ^ 2 ∂gibbs U.U ε) = ∫ x in K, e x := by
    rw [hdefect, hge, ← integral_add hdi hgK]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [e]
    ring
  have hupper : (∫ x in K, e x) ≤ M * Real.exp (-(U.U m.val + γ) / ε) := by
    have hp (x : Point d) (hx : x ∈ K) :
        e x ≤ (1 + B ^ 2) * Real.exp (-(U.U m.val + γ) / ε) := by
      by_cases hi : x ∈ Metric.ball m.val r
      · obtain ⟨hb1, hg0⟩ := hzero x hi
        simp only [e, hb1, hg0, one_pow, sub_self, norm_zero,
          zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul]
        positivity
      · have hpot := hgap x ⟨hx, hi⟩
        have hw : ρ x ≤ Real.exp (-(U.U m.val + γ) / ε) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hpot) ε.property.1.le)
        have hsq := (sq_le_sq₀ (norm_nonneg _) hB.le).2 (hrange x).2
        exact (mul_le_mul_of_nonneg_right
          (by linarith only [hsq, sq_nonneg (b x)]) (gibbsDensity_pos U.U ε x).le).trans
          (mul_le_mul_of_nonneg_left hw (by positivity))
    calc
      _ ≤ ∫ _ in K, (1 + B ^ 2) * Real.exp (-(U.U m.val + γ) / ε) :=
        setIntegral_mono_on hei (integrableOn_const hKfin.ne) hKmeas hp
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; dsimp only [M]; ring
  have hlower : v * Real.exp (-(U.U m.val + γ / 2) / ε) ≤ minimumBallMass A m ε := by
    calc
      _ ≤ ∫ x in D, ρ x := by
        rw [mul_comm]
        exact setIntegral_ge_of_const_le_real measurableSet_closedBall
          measure_closedBall_lt_top.ne (fun x hx =>
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hDU x hx))
              ε.property.1.le)) (hρK.mono_set hDK)
      _ ≤ ∫ x in K, ρ x := setIntegral_mono_set hρK
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)
        (Filter.Eventually.of_forall hDK)
      _ = _ := rfl
  rw [heq]
  calc
    _ ≤ M * Real.exp (-(U.U m.val + γ) / ε) := hupper
    _ = (M / v) * Real.exp (-(γ / 2) / ε) *
        (v * Real.exp (-(U.U m.val + γ / 2) / ε)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 1
      · field_simp
      · congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

private theorem minimum_lift_plateau_window {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (r : Minimum U → ℝ)
    (hr : ∀ m, 0 < r m) (hrr : ∀ m, r m < A.radius m) (L : ℝ) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ m : Minimum U,
      closure (minimumCube m L hL ε).set ⊆ Metric.ball m.val (r m) := by
  have hballs (m : Minimum U) :
      Metric.closedBall m.val (r m) ⊆ Metric.closedBall m.val (A.radius m) :=
    Metric.closedBall_subset_closedBall (hrr m).le
  let Ar : MinimumBallFamily U :=
    { radius := r
      radius_pos := hr
      disjoint := fun m n hmn => (A.disjoint hmn).mono (hballs m) (hballs n)
      convex := fun m => by
        obtain ⟨c, hc, hbound⟩ := A.convex m
        exact ⟨c, hc, fun x hx => hbound x (hballs m hx)⟩
      below := fun z hz m hm => (hballs m).trans (A.below z hz m hm)
      above := fun z hz m hm => (hballs m).trans (A.above z hz m hm)
      at_height := fun z hz m hm => by
        apply subset_antisymm
        · intro x hx
          exact (A.at_height z hz m hm).subset ⟨hballs m hx.1, hx.2⟩
        · rintro x (rfl : x = m.val)
          exact ⟨Metric.mem_closedBall_self (hr m).le, hm.le⟩ }
  exact minimum_cubes_fit Ar L hL

/-- A fixed compact plateau lift has the exact prescribed shrinking-cube averages and
exponentially small mass defect and energy, relative to the original ball masses. -/
theorem minimum_average_mass_lift {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (L : ℝ) (hL : 0 < L) :
    ∃ ξ : Minimum U → Point d → ℝ,
      (∀ m, ContDiff ℝ (⊤ : ℕ∞) (ξ m) ∧ HasCompactSupport (ξ m) ∧
        tsupport (ξ m) ⊆ Metric.ball m.val (A.radius m) ∧
        (∀ x, ξ m x ∈ Icc 0 1) ∧
        ∃ V, IsOpen V ∧ m.val ∈ V ∧ EqOn (ξ m) 1 V) ∧
      ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
        ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ a : Minimum U → ℝ,
          let J : Point d → ℝ := fun x => ∑ m, a m * ξ m x
          minimumAverages (U := U) L hL ε J = a ∧
            MemWeightedH1 U.U ε J (gradient J) ∧
            |(∫ x, (J x) ^ 2 ∂gibbs U.U ε) - leafMassPair A ε a a| +
                gibbsEnergy U.U ε (gradient J) (gradient J) ≤
              C * Real.exp (-c / ε) * leafMassPair A ε a a := by
  classical
  obtain ⟨r, γ, ξ, B, hB, hξ⟩ := minimum_lift_geometry A
  have hr (m) := (hξ m).1
  have hrr (m) := (hξ m).2.1
  have hsm (m) := (hξ m).2.2.2.1
  have hc (m) := (hξ m).2.2.2.2.1
  have hsup (m) := (hξ m).2.2.2.2.2.1
  have hb (m) := (hξ m).2.2.2.2.2.2.1
  have hplateau (m) := (hξ m).2.2.2.2.2.2.2.1
  have hest (m : Minimum U) := minimum_lift_ball_estimate A m (r m) (γ m) B
    (hξ m).2.2.1 hB (ξ m) (hsm m) (hsup m) (hb m) (hplateau m)
    (hξ m).2.2.2.2.2.2.2.2
  choose Cm cm hCm hcm hest using hest
  obtain ⟨δ, hδ, hδone, hfit⟩ := minimum_lift_plateau_window A r hr hrr L hL
  let C := 1 + ∑ m, Cm m
  let c := (Finset.univ.image cm ∪ {1}).min' (by simp)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun m _ => (hCm m).le)
  have hCmC (m) : Cm m ≤ C :=
    (Finset.single_le_sum (fun n _ => (hCm n).le) (Finset.mem_univ m)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hcc (m) : c ≤ cm m := Finset.min'_le _ _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩))
  have hcp : 0 < c := (Finset.lt_min'_iff _ _).mpr (by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact hcm m
    · obtain rfl := Finset.mem_singleton.mp hv
      exact zero_lt_one)
  refine ⟨ξ, ?_, C, c, δ, hC, hcp, hδ, hδone, ?_⟩
  · intro m
    obtain ⟨V, hV, hmV, hone⟩ := hplateau m
    exact ⟨hsm m, hc m, hsup m, fun x => (hb m x).1,
      V, hV, hmV (Metric.mem_closedBall_self (hr m).le), hone⟩
  intro ε hε a
  dsimp only
  let J : Point d → ℝ := fun x => ∑ m, a m * ξ m x
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hout (m : Minimum U) (x : Point d)
      (hx : x ∉ Metric.closedBall m.val (A.radius m)) :
      ξ m x = 0 ∧ gradient (ξ m) x = 0 :=
    TauCeti.eq_zero_and_gradient_eq_zero_of_notMem_tsupport
      (fun h => hx (Metric.ball_subset_closedBall (hsup m h)))
  have hoff (m n : Minimum U) (hne : n ≠ m) (x : Point d)
      (hx : x ∈ Metric.closedBall m.val (A.radius m)) :
      ξ n x = 0 ∧ gradient (ξ n) x = 0 :=
    hout n x (fun hn => Set.disjoint_left.mp (A.disjoint hne) hn hx)
  have hJs : ContDiff ℝ (⊤ : ℕ∞) J :=
    ContDiff.sum fun m _ => contDiff_const.mul (hsm m)
  have hJc : HasCompactSupport J := by
    have h := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun m x => a m * ξ m x) (fun m _ => (hc m).mul_left)
    convert h using 1
    ext x
    simp only [J, Finset.sum_apply]
  have hgrad (x : Point d) : gradient J x = ∑ m, a m • gradient (ξ m) x := by
    have hd (m) : DifferentiableAt ℝ (ξ m) x :=
      ((hsm m).differentiable (by simp)).differentiableAt
    change gradient (fun x => ∑ m, a m * ξ m x) x = _
    rw [gradient, fderiv_fun_sum (fun m _ => (hd m).const_mul (a m)), map_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [fderiv_const_mul (hd m), map_smul, gradient]
  have hmJ : MemWeightedH1 U.U ε J (gradient J) :=
    ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        (hJs.of_le (by simp) : ContDiff ℝ 1 J).contDiffOn),
      hJs.continuous.memLp_of_hasCompactSupport hJc,
      hJc.memLp_gradient (hJs.of_le (by simp))⟩
  refine ⟨?_, hmJ, ?_⟩
  · funext m
    have hQ (x : Point d) (hx : x ∈ (minimumCube m L hL ε).set) : J x = a m := by
      have hxsmall := hfit ε hε m (subset_closure hx)
      have hxball : x ∈ Metric.closedBall m.val (A.radius m) :=
        Metric.ball_subset_closedBall ((Metric.ball_subset_ball (hrr m).le) hxsmall)
      obtain ⟨V, _, hV, hone⟩ := hplateau m
      have hxm : ξ m x = 1 := hone (hV (Metric.ball_subset_closedBall hxsmall))
      change (∑ n, a n * ξ n x) = a m
      rw [Finset.sum_eq_single m, hxm, mul_one]
      · intro n _ hnm
        rw [(hoff m n hnm x hxball).1, mul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    let Q := minimumCube m L hL ε
    have hQpos : volume Q.set ≠ 0 := ne_of_gt
      ((Metric.measure_ball_pos volume Q.center Q.radius_pos).trans_le
        (measure_mono (Poisson.ball_subset_cube Q)))
    have hQfin : volume Q.set ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (Poisson.cube_subset_closedBall Q))
        measure_closedBall_lt_top).ne
    change Multiwell.Comparison.referenceMean Q.set J = a m
    rw [Multiwell.Comparison.referenceMean, ← measureReal_def, ← smul_eq_mul, ← setAverage_eq]
    exact (setAverage_congr_fun (Poisson.cube_isOpen Q).measurableSet
      (g := fun _ => a m) (ae_of_all _ hQ)).trans (setAverage_const hQpos hQfin (a m))
  let M := fun m => ∫ x, (ξ m x) ^ 2 ∂gibbs U.U ε
  let E := fun m => ∫ x, ‖gradient (ξ m) x‖ ^ 2 ∂gibbs U.U ε
  have hdiag {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (v : Minimum U → Point d → F)
      (hv : ∀ m x, x ∉ Metric.closedBall m.val (A.radius m) → v m x = 0)
      (hvLp : ∀ m, MemLp (v m) 2 (gibbs U.U ε)) :
      (∫ x, ‖∑ m, a m • v m x‖ ^ 2 ∂gibbs U.U ε) =
        ∑ m, a m ^ 2 * ∫ x, ‖v m x‖ ^ 2 ∂gibbs U.U ε := by
    have hlp (m : Minimum U) :
        MemLp (fun x => a m • v m x) 2 (gibbs U.U ε) := (hvLp m).const_smul (a m)
    have hsum := TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
      (μ := gibbs U.U ε) (s := Finset.univ) (X := fun m x => a m • v m x)
      (fun m _ n _ => (hlp m).integrable_inner (hlp n)) (by
        intro m _ n _ hmn
        rw [← integral_zero (α := Point d) (μ := gibbs U.U ε) (G := ℝ)]
        apply integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Metric.closedBall m.val (A.radius m)
        · rw [hv n x (Set.disjoint_left.mp (A.disjoint hmn) hx), smul_zero, inner_zero_right]
        · rw [hv m x hx, smul_zero, inner_zero_left])
    refine hsum.trans (Finset.sum_congr rfl fun m _ => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  have hmass : (∫ x, (J x) ^ 2 ∂gibbs U.U ε) = ∑ m, a m ^ 2 * M m := by
    simpa only [J, M, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
      hdiag ξ (fun m x hx => (hout m x hx).1)
        (fun m => (hsm m).continuous.memLp_of_hasCompactSupport (hc m))
  have henergy : (∫ x, ‖gradient J x‖ ^ 2 ∂gibbs U.U ε) = ∑ m, a m ^ 2 * E m := by
    simp_rw [hgrad]
    exact hdiag (fun m => gradient (ξ m)) (fun m x hx => (hout m x hx).2)
      (fun m => (hc m).memLp_gradient ((hsm m).of_le (by simp)))
  have hleaf : leafMassPair A ε a a = ∑ m, a m ^ 2 * minimumBallMass A m ε := by
    unfold leafMassPair
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hdef (m) : 0 ≤ minimumBallMass A m ε - M m := (hest m ε).1
  have hmassle : (∫ x, (J x) ^ 2 ∂gibbs U.U ε) ≤ leafMassPair A ε a a := by
    rw [hmass, hleaf]
    exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (hdef m)) (sq_nonneg _)
  have hEnon : 0 ≤ ∫ x, ‖gradient J x‖ ^ 2 ∂gibbs U.U ε :=
    integral_nonneg fun x => sq_nonneg _
  calc
    _ = leafMassPair A ε a a - (∫ x, (J x) ^ 2 ∂gibbs U.U ε) +
        (ε : ℝ) * (∫ x, ‖gradient J x‖ ^ 2 ∂gibbs U.U ε) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hmassle), neg_sub]
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
      rfl
    _ ≤ leafMassPair A ε a a - (∫ x, (J x) ^ 2 ∂gibbs U.U ε) +
        (∫ x, ‖gradient J x‖ ^ 2 ∂gibbs U.U ε) :=
      add_le_add le_rfl (mul_le_of_le_one_left hEnon ε.property.2)
    _ = ∑ m, a m ^ 2 * (minimumBallMass A m ε - M m + E m) := by
      rw [hleaf, hmass, henergy, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ m, a m ^ 2 * (C * Real.exp (-c / ε) * minimumBallMass A m ε) := by
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (hest m ε).2.trans ?_
      have hrates : Real.exp (-cm m / ε) ≤ Real.exp (-c / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hcc m)) ε.property.1.le)
      have hmassnon : 0 ≤ minimumBallMass A m ε := by
        obtain ⟨_, _, _, _, _, _, _, _, hmassEq, _⟩ := minimum_ball_weighted_mass A m ε
        rw [hmassEq]
        exact ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCmC m) hrates (Real.exp_pos _).le hC.le) hmassnon
    _ = C * Real.exp (-c / ε) * leafMassPair A ε a a := by
      rw [hleaf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring

/-- On an exponentially low energy cone, the exact leaf masses of the minimum averages
determine the full Gibbs mass up to an exponentially small relative error. -/
theorem low_energy_minimum_average_mass {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    ∃ L₀ > (0 : ℝ), ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
      ∀ A₀ α : ℝ, 0 < A₀ → 0 < α →
        ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∀ ε : Noise, (ε : ℝ) ≤ δ →
            ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
              gibbsEnergy U.U ε g g ≤
                A₀ * Real.exp (-α / ε) * (∫ x, (f x) ^ 2 ∂gibbs U.U ε) →
              |(∫ x, (f x) ^ 2 ∂gibbs U.U ε) -
                leafMassPair A ε (minimumAverages (U := U) L hL ε f)
                  (minimumAverages (U := U) L hL ε f)| ≤
                C * Real.exp (-c / ε) *
                  leafMassPair A ε (minimumAverages (U := U) L hL ε f)
                    (minimumAverages (U := U) L hL ε f) := by
  obtain ⟨L₀, hL₀, hgap⟩ := zero_minimum_averages_gap A
  refine ⟨L₀, hL₀, fun L hL hlarge A₀ α hA₀ hα => ?_⟩
  obtain ⟨Cg, δg, hCg, hδg, hδg₁, hgap⟩ := hgap L hL hlarge
  obtain ⟨ξ, _, Cj, cj, δj, hCj, hcj, hδj, _, hlift⟩ := minimum_average_mass_lift A L hL
  obtain ⟨δa, hδa, _, havg⟩ := exists_minimum_average_linearMap A L hL
  let c := min α cj / 2
  have hc : 0 < c := half_pos (lt_min hα hcj)
  let K := 2 * Cg * max A₀ Cj
  have hK : 0 < K := by dsimp only [K]; positivity
  let B := Real.sqrt K + Real.sqrt Cj
  have hB : 0 < B := add_pos (Real.sqrt_pos.2 hK) (Real.sqrt_pos.2 hCj)
  let δ₁ := min δg (min δj δa)
  let δ₂ := c / (2 * B)
  refine ⟨16 * B, c, min δ₁ δ₂, by positivity, hc,
    lt_min (lt_min hδg (lt_min hδj hδa)) (div_pos hc (by positivity)),
    (min_le_left δ₁ δ₂).trans ((min_le_left δg _).trans hδg₁), ?_⟩
  intro ε hε f g hf hcone
  have hε₁ : (ε : ℝ) ≤ δ₁ := hε.trans (min_le_left _ _)
  have hεja : (ε : ℝ) ≤ min δj δa := hε₁.trans (min_le_right _ _)
  let t := Real.exp (-c / ε)
  have ht : 0 < t := Real.exp_pos _
  have hrate (r : ℝ) (hr : min α cj ≤ r) : Real.exp (-r / ε) ≤ t ^ 2 := by
    rw [show t ^ 2 = Real.exp (-(min α cj) / ε) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      dsimp only [c]
      ring]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) ε.property.1.le)
  have hsmall : B * t ≤ 1 / 2 := by
    have hquot : 2 * B ≤ c / (ε : ℝ) := (le_div_iff₀ ε.property.1).2 (by
      have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).1
        (show (ε : ℝ) ≤ c / (2 * B) from hε.trans (min_le_right _ _))
      rwa [mul_comm] at h)
    dsimp only [t]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2
      (by linarith only [hquot, Real.add_one_le_exp (c / ε)])
  let a := minimumAverages (U := U) L hL ε f
  let J : Point d → ℝ := fun x => ∑ m, a m * ξ m x
  let M := leafMassPair A ε a a
  obtain ⟨hJavg, hJ, hJest⟩ := hlift ε (hεja.trans (min_le_left _ _)) a
  change minimumAverages (U := U) L hL ε J = a at hJavg
  change MemWeightedH1 U.U ε J (gradient J) at hJ
  change |(∫ x, (J x) ^ 2 ∂gibbs U.U ε) - M| +
    gibbsEnergy U.U ε (gradient J) (gradient J) ≤ Cj * Real.exp (-cj / ε) * M at hJest
  have hM : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro m _
    rw [mul_assoc, ← sq, minimumBallMass_eq_integral]
    exact mul_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) (sq_nonneg _)
  have hJerr := (le_add_of_nonneg_right
    (Spectral.gibbsEnergy_self_nonneg U ε (gradient J))).trans hJest
  have hJenergy := (le_add_of_nonneg_left (abs_nonneg _)).trans hJest
  have hres : MemWeightedH1 U.U ε (f - J) (g - gradient J) :=
    ⟨hf.1.sub hJ.1, hf.2.1.sub hJ.2.1, hf.2.2.sub hJ.2.2⟩
  obtain ⟨T, hT, _⟩ := havg ε (hεja.trans (min_le_right _ _))
  obtain ⟨hae, _, hrep⟩ := weighted_ae_and_pinned_representatives U ε ∅
  let bundle (u : Point d → ℝ) (v : Point d → Point d) (hu : MemWeightedH1 U.U ε u v) :
      pinnedFormDomain U ε ∅ :=
    ⟨hu.2.1.toLp u, _, hrep u v ⟨hu, ae_of_all _ fun _ hx => hx.elim⟩⟩
  have hTrep (u : Point d → ℝ) (v : Point d → Point d) (hu : MemWeightedH1 U.U ε u v) :
      T (bundle u v hu) = minimumAverages (U := U) L hL ε u := by
    rw [hT]
    funext m
    simp only [minimumAverages, Multiwell.Comparison.referenceMean]
    exact congrArg (_ * ·) (integral_congr_ae (ae_restrict_of_ae
      ((hae _).mp hu.2.1.coeFn_toLp)))
  have hzero : minimumAverages (U := U) L hL ε (f - J) = 0 := by
    have hsub : bundle (f - J) (g - gradient J) hres = bundle f g hf - bundle J (gradient J) hJ :=
      Subtype.ext (MemLp.toLp_sub hf.2.1 hJ.2.1)
    rw [← hTrep _ _ hres, hsub, map_sub, hTrep f g hf, hTrep J (gradient J) hJ, hJavg]
    exact sub_self a
  -- The gap controls the residual by the energies of the function and its lift.
  have hsubEnergy : gibbsEnergy U.U ε (g - gradient J) (g - gradient J) ≤
      2 * (gibbsEnergy U.U ε g g + gibbsEnergy U.U ε (gradient J) (gradient J)) := by
    have hg := hf.2.2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hj := hJ.2.2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
    rw [← mul_add, mul_left_comm, ← integral_add hg hj, ← integral_const_mul 2]
    refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun x => ?_) ε.property.1.le
    · exact hres.2.2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    · exact (hg.add hj).const_mul 2
    · exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2
        (norm_sub_le (g x) (gradient J x))).trans add_sq_le
  let fL2 := hf.2.1.toLp f
  let liftL2 := hJ.2.1.toLp J
  let x := ‖fL2‖
  let y := Real.sqrt M
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxSq : x ^ 2 = ∫ z, (f z) ^ 2 ∂gibbs U.U ε :=
    L2.norm_sq_eq_integral_sq_of_ae_eq hf.2.1.coeFn_toLp
  have hySq : y ^ 2 = M := Real.sq_sqrt hM
  have hliftSq : ‖liftL2‖ ^ 2 = ∫ z, (J z) ^ 2 ∂gibbs U.U ε :=
    L2.norm_sq_eq_integral_sq_of_ae_eq hJ.2.1.coeFn_toLp
  have hresSq : ‖fL2 - liftL2‖ ^ 2 = ∫ z, ((f - J) z) ^ 2 ∂gibbs U.U ε := by
    rw [← MemLp.toLp_sub hf.2.1 hJ.2.1]
    exact L2.norm_sq_eq_integral_sq_of_ae_eq (hf.2.1.sub hJ.2.1).coeFn_toLp
  have hcone' : gibbsEnergy U.U ε g g ≤ max A₀ Cj * t ^ 2 * x ^ 2 := by
    rw [hxSq]
    exact hcone.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (hrate α (min_le_left _ _)) (Real.exp_nonneg _)
        (hA₀.le.trans (le_max_left _ _))) (integral_nonneg fun _ => sq_nonneg _))
  have hjerr' : Cj * Real.exp (-cj / ε) * M ≤ Cj * t ^ 2 * y ^ 2 := by
    rw [hySq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrate cj (min_le_right _ _)) hCj.le) hM
  have hjenergy' : gibbsEnergy U.U ε (gradient J) (gradient J) ≤ max A₀ Cj * t ^ 2 * y ^ 2 :=
    (hJenergy.trans hjerr').trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _))
  have hresNorm : ‖fL2 - liftL2‖ ≤ Real.sqrt K * t * (x + y) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ = ∫ z, ((f - J) z) ^ 2 ∂gibbs U.U ε := hresSq
      _ ≤ Cg * gibbsEnergy U.U ε (g - gradient J) (g - gradient J) :=
        hgap ε (hε₁.trans (min_le_left _ _)) _ _ hres hzero
      _ ≤ Cg * (2 * (max A₀ Cj * t ^ 2 * x ^ 2 + max A₀ Cj * t ^ 2 * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsubEnergy.trans
          (mul_le_mul_of_nonneg_left (add_le_add hcone' hjenergy') (by norm_num))) hCg.le
      _ = (K * t ^ 2) * (x ^ 2 + y ^ 2) := by dsimp only [K]; ring
      _ ≤ (K * t ^ 2) * (x + y) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hx hy]) (by positivity)
      _ = (Real.sqrt K * t * (x + y)) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hK.le]
  have hJnorm : |‖liftL2‖ - y| ≤ Real.sqrt Cj * t * y := by
    calc
      _ = |Real.sqrt (‖liftL2‖ ^ 2) - Real.sqrt M| := by rw [Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt |‖liftL2‖ ^ 2 - M| := Real.abs_sqrt_sub_sqrt_le _ _
      _ ≤ Real.sqrt (Cj * t ^ 2 * y ^ 2) := by
        rw [hliftSq]
        exact Real.sqrt_le_sqrt (hJerr.trans hjerr')
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCj.le,
        Real.sqrt_sq ht.le, Real.sqrt_sq hy]
  have hnorm : |x - y| ≤ B * t * (x + y) := calc
    _ ≤ |x - ‖liftL2‖| + |‖liftL2‖ - y| := abs_sub_le _ _ _
    _ ≤ Real.sqrt K * t * (x + y) + Real.sqrt Cj * t * y :=
      add_le_add ((abs_norm_sub_norm_le fL2 liftL2).trans hresNorm) hJnorm
    _ ≤ Real.sqrt K * t * (x + y) + Real.sqrt Cj * t * (x + y) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (by positivity))
    _ = _ := by dsimp only [B]; ring
  -- Absorb the relative norm error before squaring, including when the leaf mass is zero.
  have hsum : x + y ≤ 4 * y := by
    have h := (le_abs_self (x - y)).trans (hnorm.trans
      (mul_le_mul_of_nonneg_right hsmall (add_nonneg hx hy)))
    linarith only [h]
  change |(∫ z, (f z) ^ 2 ∂gibbs U.U ε) - M| ≤ 16 * B * t * M
  rw [← hxSq, ← hySq, show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  calc
    _ ≤ (B * t * (x + y)) * (x + y) :=
      mul_le_mul_of_nonneg_right hnorm (add_nonneg hx hy)
    _ = B * t * (x + y) ^ 2 := by ring
    _ ≤ B * t * (4 * y) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).2 hsum)
        (by positivity)
    _ = _ := by ring

/-- One cube width gives both the uniform zero-average gap and exponentially accurate
mass comparison on every exponentially low energy cone. -/
theorem minimum_average_gap_and_mass {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) :
    ∃ L : ℝ, ∃ hL : 0 < L,
      (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
        ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
          (minimumAverages (U := U) L hL ε f) = 0 →
          (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤ C * gibbsEnergy U.U ε g g) ∧
      ∀ A₀ α : ℝ, 0 < A₀ → 0 < α →
        ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∀ ε : Noise, (ε : ℝ) ≤ δ →
            ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
              gibbsEnergy U.U ε g g ≤
                A₀ * Real.exp (-α / ε) * (∫ x, (f x) ^ 2 ∂gibbs U.U ε) →
              |(∫ x, (f x) ^ 2 ∂gibbs U.U ε) -
                (leafMassPair A ε (minimumAverages (U := U) L hL ε f)
                  (minimumAverages (U := U) L hL ε f))| ≤
                C * Real.exp (-c / ε) *
                  (leafMassPair A ε (minimumAverages (U := U) L hL ε f)
                    (minimumAverages (U := U) L hL ε f)) := by
  obtain ⟨Lg, hLg, gap⟩ := zero_minimum_averages_gap A
  obtain ⟨Lm, _, mass⟩ := low_energy_minimum_average_mass A
  let L := max Lg Lm
  have hL : 0 < L := hLg.trans_le (le_max_left Lg Lm)
  obtain ⟨Cg, δg, hCg, hδg, hδg₁, hgap⟩ := gap L hL (le_max_left Lg Lm)
  refine ⟨L, hL, ⟨Cg, δg, hCg, hδg, hδg₁, hgap⟩, ?_⟩
  intro A₀ α hA₀ hα
  obtain ⟨C, c, δm, hC, hc, hδm, hδm₁, hmass⟩ :=
    mass L hL (le_max_right Lg Lm) A₀ α hA₀ hα
  refine ⟨C, c, min δg δm, hC, hc, lt_min hδg hδm, (min_le_right δg δm).trans hδm₁, ?_⟩
  intro ε hε
  exact hmass ε (hε.trans (min_le_right δg δm))

end EyringKramer.Multiwell.Hierarchy
