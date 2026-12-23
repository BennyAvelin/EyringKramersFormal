/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.SaddleSideIncidence
import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Lib.Calculus.FiniteTaylor
import EyringKramer.Multiwell.Hierarchy.Geometry.CriticalPassage
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Passage.Profile
import Mathlib.Order.Filter.Finite
import TauCeti.Analysis.InnerProductSpace.HalfSpace

/-! # Closed saddle box estimates -/

public section

open Matrix Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Filter Topology in
/-- A level below a separating height bounds all lower critical values and minimum balls. -/
theorem exists_inner_saddle_level {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    ∃ t : ℝ, t < H.val ∧
      (∀ x, fderiv ℝ U.U x = 0 → U.U x < H.val → U.U x < t) ∧
      ∀ m : Minimum U, U.U m.val < H.val →
        Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < t} := by
  have hcritical : ∀ᶠ t in 𝓝[<] H.val,
      ∀ x, fderiv ℝ U.U x = 0 → U.U x < H.val → U.U x < t := by
    have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x < H.val}.Finite :=
      (Geometry.finite_critical_sublevel U H.val).subset fun _ hx => ⟨hx.1, hx.2.le⟩
    have hevent : ∀ᶠ t in 𝓝[<] H.val,
        ∀ x ∈ {x | fderiv ℝ U.U x = 0 ∧ U.U x < H.val}, U.U x < t := by
      apply hfinite.eventually_all.mpr
      intro x hx
      filter_upwards [Ioo_mem_nhdsLT hx.2] with t ht using ht.1
    exact hevent.mono fun _ ht x hx hxH => ht x ⟨hx, hxH⟩
  obtain ⟨z, hz, hzH⟩ := H.property
  have hballs : ∀ᶠ t in 𝓝[<] H.val,
      ∀ m : Minimum U, U.U m.val < H.val →
        Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < t} := by
    apply eventually_all.mpr
    intro m
    by_cases hm : U.U m.val < H.val
    · have hcompact : IsCompact (Metric.closedBall m.val (A.radius m)) :=
        isCompact_closedBall _ _
      have hnonempty : (Metric.closedBall m.val (A.radius m)).Nonempty :=
        ⟨m.val, Metric.mem_closedBall_self (A.radius_pos m).le⟩
      obtain ⟨x, hx, hmax⟩ :=
        hcompact.exists_isMaxOn hnonempty U.smooth.continuous.continuousOn
      have hxH : U.U x < H.val := by
        rw [← hzH] at hm ⊢
        exact A.below z hz m hm hx
      filter_upwards [Ioo_mem_nhdsLT hxH] with t ht _ y hy
      exact (hmax hy).trans_lt ht.1
    · exact Eventually.of_forall fun _ h => (hm h).elim
  have hheight : ∀ᶠ t in 𝓝[<] H.val, t ∈ Ioo (H.val - 1) H.val :=
    Ioo_mem_nhdsLT (sub_one_lt H.val)
  obtain ⟨t, ht, htCritical, htBalls⟩ := (hheight.and (hcritical.and hballs)).exists
  exact ⟨t, ht.2, htCritical, htBalls⟩

/-- Above the lower critical values, a strict sublevel cut of a saddle cluster is connected. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.isConnected_truncated_saddle_cluster
    {d : ℕ} {U : MorsePotential d}
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) (t₀ : ℝ) (ht₀ : t₀ < H.val)
    (hcrit : ∀ x, fderiv ℝ U.U x = 0 → U.U x < H.val → U.U x < t₀)
    (x : Spectral.Point d) (hx : U.U x < H.val) (t : ℝ) (ht₁ : t₀ < t) (ht₂ : t < H.val) :
    IsConnected (connectedComponentIn {y | U.U y < H.val} x ∩ {y | U.U y < t}) := by
  classical
  let V (s : ℝ) : Set (Spectral.Point d) := {y | U.U y < s}
  let C := connectedComponentIn (V H.val) x
  obtain ⟨m, hm, _⟩ := ((strict_sublevel_components U H.val).1 x hx).2.2.2
  have hmLocal : IsLocalMin U.U m.val := by
    simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.val_mem_minima
  have hm₀ : U.U m.val < t₀ :=
    hcrit _ hmLocal.fderiv_eq_zero (connectedComponentIn_subset _ _ hm)
  have hcomponent {y : Spectral.Point d} (hy : y ∈ C) : connectedComponentIn (V t) y ⊆ C := by
    change connectedComponentIn (V t) y ⊆ connectedComponentIn (V H.val) x
    rw [connectedComponentIn_eq hy]
    exact connectedComponentIn_mono y (fun _ hz => lt_trans hz ht₂)
  have hcut : C ∩ V t = connectedComponentIn (V t) m.val := by
    refine subset_antisymm ?_ (subset_inter (hcomponent hm) (connectedComponentIn_subset _ _))
    intro y hy
    obtain ⟨n, hn, _⟩ := ((strict_sublevel_components U t).1 y hy.2).2.2.2
    have hnm : n.val ∈ connectedComponentIn (V t) m.val := by
      by_cases hmn : m = n
      · rw [← hmn]
        exact mem_connectedComponentIn (hm₀.trans ht₁)
      · obtain ⟨_, _, _, _, hthreshold⟩ := communication_height_strict_threshold m n hmn
        have hnH : n.val ∈ connectedComponentIn (V H.val) m.val := by
          rw [← connectedComponentIn_eq hm]
          exact hcomponent hy.1 hn
        have hTH := (hthreshold H.val).mp ⟨hm₀.trans ht₀, hnH⟩
        -- The communication height below H is the value of a critical point.
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlevel⟩ :=
          communicationHeight_joins_at_closedLevel m n hmn
        have hT₀ : communicationHeight m n hmn < t₀ := by
          rcases hlevel with htop | ⟨z, hz, hzT⟩
          · exact (WithTop.coe_ne_top htop).elim
          · obtain ⟨_, _, a, rfl, _⟩ := hz
            have heq := WithTop.coe_inj.mp hzT
            rw [heq] at hTH ⊢
            exact hcrit _ a.property.1 hTH
        exact ((hthreshold t).mpr (hT₀.trans ht₁)).2
    rw [connectedComponentIn_eq hnm, ← connectedComponentIn_eq hn]
    exact mem_connectedComponentIn hy.2
  change IsConnected (C ∩ V t)
  rw [hcut]
  exact isConnected_connectedComponentIn_iff.mpr (hm₀.trans ht₁)

/-- One sufficiently small physical box controls the potential remainder and the signed
axial derivative, both on the outer strip and on the descending quadratic cone.

The Taylor argument adapts `Geometry.exists_box_taylor_radius` and its coercivity
argument from `EyringKramer/Multiwell/Geometry/BoxGeometry.lean` (Apache 2.0).
-/
theorem exists_small_box_quadratic_control {d : ℕ} {U : MorsePotential d}
    (z : IndexOnePoint U) : ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
    ∀ x ∈ {x | (localSaddleQuadratics z x).1 ≤ 4 * r ∧
      (localSaddleQuadratics z x).2 ≤ r},
    let g := saddleGeometry z
    let gj := localSaddleQuadratics z x
    let u : ℝ := ⟪x - z.val, g.1⟫
    (|U.U x - (U.U z.val - gj.1 + gj.2)| ≤ (gj.1 + gj.2) / 8) ∧
      (r / 256 ≤ gj.1 →
        SignType.sign u * fderiv ℝ U.U x g.1 ≤ -(7 / 8) * g.2.1 * |u|) ∧
      (gj.2 ≤ 9 * gj.1 / 7 → u ≠ 0 →
        SignType.sign u * fderiv ℝ U.U x g.1 ≤ -(7 / 8) * g.2.1 * |u|) := by
  let e := (saddleGeometry z).1
  let lam := (saddleGeometry z).2.1
  let B := (saddleGeometry z).2.2
  obtain ⟨hunit, hlam, heig, hBeig, _, hpos, _⟩ := saddle_geometry_spec z
  have hcrit : fderiv ℝ U.U z.val = 0 := z.property.1
  have hdot (v : EuclideanSpace ℝ (Fin d)) :
      WithLp.ofLp v ⬝ᵥ WithLp.ofLp e = ⟪v, e⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hee : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    rw [hdot, real_inner_self_eq_norm_sq, hunit, one_pow]
  have hsplit (x : EuclideanSpace ℝ (Fin d)) :
      quadraticPhase B (x - z.val) =
        (localSaddleQuadratics z x).1 + (localSaddleQuadratics z x).2 := by
    let v := WithLp.ofLp (x - z.val)
    let a := WithLp.ofLp e
    let u : ℝ := ⟪x - z.val, e⟫
    have hve : v ⬝ᵥ B *ᵥ a = lam * u := by
      rw [hBeig, dotProduct_smul, smul_eq_mul, hdot]
    have hev : a ⬝ᵥ B *ᵥ v = lam * u := by
      have h := hpos.isHermitian.star_dotProduct_mulVec_comm a v
      change a ⬝ᵥ B *ᵥ v = v ⬝ᵥ B *ᵥ a at h
      exact h.trans hve
    have hea : a ⬝ᵥ B *ᵥ a = lam := by
      rw [hBeig, dotProduct_smul, smul_eq_mul, hee, mul_one]
    rw [quadraticPhase_eq_dotProduct]
    change (v ⬝ᵥ B *ᵥ v) / 2 = lam * u ^ 2 / 2 +
      (WithLp.ofLp (x - z.val - u • e) ⬝ᵥ
        B *ᵥ WithLp.ofLp (x - z.val - u • e)) / 2
    rw [WithLp.ofLp_sub, WithLp.ofLp_smul]
    change _ = _ + ((v - u • a) ⬝ᵥ B *ᵥ (v - u • a)) / 2
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hve, hev, hea]
    ring
  have hgdef (x : EuclideanSpace ℝ (Fin d)) :
      (localSaddleQuadratics z x).1 = lam * (⟪x - z.val, e⟫ : ℝ) ^ 2 / 2 := rfl
  have hquad (x : EuclideanSpace ℝ (Fin d)) :
      LocalSaddle.quadraticTerm U.U z.val (x - z.val) =
        -(localSaddleQuadratics z x).1 + (localSaddleQuadratics z x).2 := by
    have hB : B = hessianMatrix U.U U.smooth z.val +
        (2 * lam) • vecMulVec (WithLp.ofLp e) (WithLp.ofLp e) := rfl
    have hphase : quadraticPhase B (x - z.val) =
        LocalSaddle.quadraticTerm U.U z.val (x - z.val) +
          lam * (⟪x - z.val, e⟫ : ℝ) ^ 2 := by
      rw [quadraticPhase_eq_dotProduct, LocalSaddle.quadraticTerm,
        iteratedFDeriv_two_apply,
        fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth, hB]
      simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add,
        dotProduct_smul, IsCentralScalar.op_smul_eq_smul, smul_eq_mul,
        dotProduct_comm (WithLp.ofLp e) (WithLp.ofLp (x - z.val)), hdot]
      ring
    rw [hsplit] at hphase
    linarith only [hphase, hgdef x]
  obtain ⟨c, hc, hcoercive⟩ := exists_pos_mul_norm_sq_le_quadraticPhase B hpos
  have hcoerciveBox (x : EuclideanSpace ℝ (Fin d)) :
      c * ‖x - z.val‖ ^ 2 ≤
        (localSaddleQuadratics z x).1 + (localSaddleQuadratics z x).2 := by
    rw [← hsplit]
    exact hcoercive _
  -- Taylor bounds at the saddle for the potential and the fixed axial derivative.
  obtain ⟨C, hC, hUrest⟩ := finite_taylor_bound_and_lagrange.1 U.U 2 univ isOpen_univ
    (U.smooth.of_le (by simp)).contDiffOn z.val (Metric.closedBall z.val 1)
    (mem_univ _) (isCompact_closedBall _ _) (subset_univ _)
  let axial : EuclideanSpace ℝ (Fin d) → ℝ := fun x => fderiv ℝ U.U x e
  have hdiff : ContDiff ℝ 2 (fderiv ℝ U.U) := U.smooth.fderiv_right (by simp)
  have haxial : ContDiff ℝ 2 axial :=
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp hdiff
  obtain ⟨D, hD, hDrest⟩ := finite_taylor_bound_and_lagrange.1 axial 1 univ isOpen_univ
    haxial.contDiffOn z.val (Metric.closedBall z.val 1)
    (mem_univ _) (isCompact_closedBall _ _) (subset_univ _)
  have htaylor (x : EuclideanSpace ℝ (Fin d)) :
      taylorValue U.U z.val 2 (x - z.val) =
        U.U z.val - (localSaddleQuadratics z x).1 + (localSaddleQuadratics z x).2 := by
    have h := hquad x
    unfold LocalSaddle.quadraticTerm at h
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hcrit, zero_apply]
    norm_num [Nat.factorial]
    linarith only [h]
  have hlinear (v : EuclideanSpace ℝ (Fin d)) :
      taylorValue axial z.val 1 v = -lam * ⟪v, e⟫ := by
    have hzero : axial z.val = 0 := by
      change fderiv ℝ U.U z.val e = 0
      rw [hcrit, zero_apply]
    have hd := (ContinuousLinearMap.apply ℝ ℝ e).fderiv_comp_left
      (hdiff.differentiable (by decide) z.val)
    change fderiv ℝ axial z.val = _ at hd
    have hB : fderiv ℝ (fderiv ℝ U.U) z.val v e = -lam * ⟪v, e⟫ := by
      rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth, heig,
        dotProduct_smul, smul_eq_mul, hdot]
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hzero, hd, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, zero_add]
    exact hB
  let ρ := min 1 (min (c / 8 / C) (c / 5120 / D))
  have hρ : 0 < ρ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hρC : C * ρ ≤ c / 8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hρD : D * ρ ≤ c / 5120 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_right _ _))
  let r₀ := c * ρ ^ 2 / 5
  refine ⟨r₀, by positivity, fun r hr => ?_⟩
  have hnear (x : EuclideanSpace ℝ (Fin d)) (hg : (localSaddleQuadratics z x).1 ≤ 4 * r)
      (hj : (localSaddleQuadratics z x).2 ≤ r) :
      c * ‖x - z.val‖ ^ 2 ≤ 5 * r ∧ ‖x - z.val‖ ≤ ρ ∧ x ∈ Metric.closedBall z.val 1 := by
    have hbox := (hcoerciveBox x).trans (show _ ≤ 5 * r by linarith only [hg, hj])
    have hscale : 5 * r ≤ c * ρ ^ 2 := by
      have h := hr.2.le
      dsimp only [r₀] at h
      linarith only [h]
    have hdist : ‖x - z.val‖ ≤ ρ :=
      (sq_le_sq₀ (norm_nonneg _) hρ.le).mp
        ((mul_le_mul_iff_right₀ hc).mp (hbox.trans hscale))
    exact ⟨hbox, hdist, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hdist.trans (min_le_left _ _)⟩
  intro x hxbox
  obtain ⟨hg, hj⟩ := hxbox
  obtain ⟨hbox, hxρ, hx⟩ := hnear x hg hj
  let s : ℝ := ⟪x - z.val, e⟫
  have hsρ : |s| ≤ ρ := by
    have h := abs_real_inner_le_norm (x - z.val) e
    rw [hunit, mul_one] at h
    exact h.trans hxρ
  -- Both regions give the displacement bound below. The strip gives the larger
  -- coefficient 640 from 5r ≤ 5 · 256g, while the cone gives g + j ≤ 16g/7.
  have hsigned (hdist : c * ‖x - z.val‖ ^ 2 ≤ 640 * lam * |s| ^ 2) :
      (SignType.sign s : ℝ) * axial x ≤ -(7 / 8) * lam * |s| := by
    have hDsmall : 640 * D * |s| ≤ c / 8 := by
      have h := (mul_le_mul_of_nonneg_left hsρ hD.le).trans hρD
      linarith only [h]
    have herr : D * ‖x - z.val‖ ^ 2 ≤ lam * |s| / 8 := by
      apply (mul_le_mul_iff_right₀ hc).mp
      calc
        c * (D * ‖x - z.val‖ ^ 2) = D * (c * ‖x - z.val‖ ^ 2) := mul_left_comm _ _ _
        _ ≤ D * (640 * lam * |s| ^ 2) := mul_le_mul_of_nonneg_left hdist hD.le
        _ = (640 * D * |s|) * (lam * |s|) := by ring
        _ ≤ (c / 8) * (lam * |s|) :=
          mul_le_mul_of_nonneg_right hDsmall (mul_nonneg hlam.le (abs_nonneg _))
        _ = c * (lam * |s| / 8) := by ring
    have hbound : |axial x + lam * s| ≤ lam * |s| / 8 := by
      have h := hDrest x hx
      rw [hlinear, neg_mul, sub_neg_eq_add] at h
      exact h.trans herr
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have h := (abs_le.mp hbound).1
      rw [sign_neg hs, abs_of_neg hs]
      rw [abs_of_neg hs] at h
      change (-1 : ℝ) * axial x ≤ _
      linarith only [h]
    · simp only [hs, sign_zero, SignType.coe_zero, abs_zero, zero_mul, mul_zero, le_refl]
    · have h := (abs_le.mp hbound).2
      rw [sign_pos hs, abs_of_pos hs]
      rw [abs_of_pos hs] at h
      change (1 : ℝ) * axial x ≤ _
      linarith only [h]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ C * ‖x - z.val‖ ^ 3 := by simpa only [htaylor x] using hUrest x hx
      _ = (C * ‖x - z.val‖) * ‖x - z.val‖ ^ 2 := by ring
      _ ≤ (c / 8) * ‖x - z.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hxρ hC.le).trans hρC)
          (sq_nonneg _)
      _ = (c * ‖x - z.val‖ ^ 2) / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hcoerciveBox x) (by norm_num)
  · intro hgmin
    apply hsigned
    rw [hgdef x] at hgmin
    rw [sq_abs]
    linarith only [hbox, hgmin]
  · intro hcone _
    apply hsigned
    have h := hcoerciveBox x
    rw [hgdef x] at hcone h
    rw [sq_abs]
    linarith only [hcone, h, mul_nonneg hlam.le (sq_nonneg s)]

/-- The quadratic remainder and the outer axial derivative bounds hold on the closed box. -/
theorem local_box_quadratic_remainder_and_outer_derivative {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z) : ∀ x ∈ closure N.domain,
    let g := saddleGeometry z
    let gj := localSaddleQuadratics z x
    let u : ℝ := ⟪x - z.val, g.1⟫
    (|U.U x - (U.U z.val - gj.1 + gj.2)| ≤ (gj.1 + gj.2) / 8) ∧
      (N.r / 256 ≤ gj.1 → SignType.sign u * fderiv ℝ U.U x g.1 ≤ -(7 / 8) * g.2.1 * |u|) := by
  let e := (saddleGeometry z).1
  let B := (saddleGeometry z).2.2
  have hg : Continuous fun x => (localSaddleQuadratics z x).1 := by
    change Continuous fun x => (saddleGeometry z).2.1 * (⟪x - z.val, e⟫ : ℝ) ^ 2 / 2
    fun_prop
  have hj : Continuous fun x => (localSaddleQuadratics z x).2 := by
    let y := fun x => x - z.val - (⟪x - z.val, e⟫ : ℝ) • e
    change Continuous fun x => dotProduct (WithLp.ofLp (y x)) (B *ᵥ WithLp.ofLp (y x)) / 2
    simp_rw [← quadraticPhase_eq_dotProduct]
    refine (continuous_quadraticPhase B).comp ?_
    dsimp only [y]
    fun_prop
  let closedBox := {x | (localSaddleQuadratics z x).1 ≤ 4 * N.r ∧
    (localSaddleQuadratics z x).2 ≤ N.r}
  have hclosed : IsClosed closedBox :=
    (isClosed_le hg continuous_const).inter (isClosed_le hj continuous_const)
  have hsub : N.domain ⊆ closedBox := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  intro x hx
  obtain ⟨hgx, hjx⟩ := closure_minimal hsub hclosed hx
  exact ⟨N.taylor x hgx hjx, fun hmin => N.derivative x hmin hgx hjx⟩

-- The transverse quadratic is named alongside the axial one for the box coordinates.
set_option linter.unusedVariables false in
/-- The two outward segments stay strictly below the saddle after departure, and
identify the incident side of each nonsaddle point in the closed box sublevel.

The path argument adapts `Spectral.box_chain_outward_segment` and the connected-set
argument in `Multiwell/Comparison/CollarIncidence.lean` (Apache 2.0).
-/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_outward_segments
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (s : SeparatingSaddle U) (tail head : Set (Spectral.Point d))
    (hs : SeparatingEdge U s.val tail head) (x : Spectral.Point d)
    (hx : x ∈ closure (B.boxes s).domain) (hne : x ≠ s.val) (hsub : U.U x ≤ U.U s.val) :
    let z := separatingSaddlePoint s
    let N := B.boxes s
    let g := saddleGeometry z
    let gj := localSaddleQuadratics z x
    let u : ℝ := ⟪x - z.val, g.1⟫
    let a := Real.sqrt (8 * N.r / g.2.1)
    let f := (if u < 0 then -a else a)
    let y := x - s.val - u • g.1
    let side := if u < 0 then tail else head
    u ≠ 0 ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, U.U (s.val + ((1 - θ) * u + θ * f) • g.1 + y) < U.U s.val) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, U.U (s.val + f • g.1 + (1 - θ) • y) < U.U s.val) ∧
      (U.U x < U.U s.val → x ∈ side) ∧ x ∈ closure side := by
  intro z N g gj u a f y side
  obtain ⟨he, hlam, _, _, _, hpos, _⟩ := saddle_geometry_spec z
  change ‖g.1‖ = 1 at he
  change 0 < g.2.1 at hlam
  change g.2.2.PosDef at hpos
  have hr := N.radius_pos
  have hclosed := (local_saddle_box_product_domain N).2.2.2.2.2.1
  change closure N.domain = {q | (localSaddleQuadratics z q).1 ≤ 4 * N.r ∧
    (localSaddleQuadratics z q).2 ≤ N.r} at hclosed
  let G (t : ℝ) := g.2.1 * t ^ 2 / 2
  let j := quadraticPhase g.2.2 y
  have hgj : gj = (G |u|, j) := by
    change (g.2.1 * u ^ 2 / 2, (WithLp.ofLp y ⬝ᵥ g.2.2 *ᵥ WithLp.ofLp y) / 2) =
      (g.2.1 * |u| ^ 2 / 2, j)
    rw [sq_abs, ← quadraticPhase_eq_dotProduct]
  have hx' : gj.1 ≤ 4 * N.r ∧ gj.2 ≤ N.r := by
    rw [hclosed] at hx
    exact hx
  rw [hgj] at hx'
  obtain ⟨hGx, hjx⟩ := hx'
  have hcone : j ≤ 9 * G |u| / 7 := by
    have hrem := (local_box_quadratic_remainder_and_outer_derivative N x hx).1
    change |U.U x - (U.U s.val - gj.1 + gj.2)| ≤ (gj.1 + gj.2) / 8 at hrem
    rw [hgj] at hrem
    linarith only [(abs_le.mp hrem).1, hsub]
  have hu : u ≠ 0 := by
    intro hu
    have hzero : y = x - s.val := by simp only [y, hu, zero_smul, sub_zero]
    have hj : 0 < j := quadraticPhase_pos _ hpos (hzero ▸ sub_ne_zero.mpr hne)
    simp only [hu, abs_zero, G, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at hcone
    exact hj.not_ge hcone
  let m := |u|
  let σ : ℝ := if u < 0 then -1 else 1
  have hσ : σ = -1 ∨ σ = 1 := by
    by_cases h : u < 0
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hm : 0 < m := abs_pos.mpr hu
  have hσm : σ * m = u := by
    by_cases h : u < 0
    · simp only [σ, ite_eq_left h, m, abs_of_neg h, neg_one_mul, neg_neg]
    · simp only [σ, ite_eq_right h, m, abs_of_nonneg (le_of_not_gt h), one_mul]
  have hσa : σ * a = f := by
    by_cases h : u < 0
    · simp only [σ, f, ite_eq_left h, neg_one_mul]
    · simp only [σ, f, ite_eq_right h, one_mul]
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hGa : G a = 4 * N.r := by
    change g.2.1 * (Real.sqrt (8 * N.r / g.2.1)) ^ 2 / 2 = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hlam.ne']
    norm_num
  have hma : m ≤ a := by
    apply (sq_le_sq₀ hm.le ha.le).mp
    apply (mul_le_mul_iff_right₀ hlam).mp
    change G m ≤ 4 * N.r at hGx
    dsimp only [G] at hGx hGa
    linarith only [hGx, hGa]
  have hGmono : MonotoneOn G (Ici 0) := fun _ h₁ _ h₂ hle =>
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₁ h₂).mpr hle) hlam.le) (by norm_num)
  have hy : (⟪y, g.1⟫ : ℝ) = 0 := by
    change (⟪x - z.val - u • g.1, g.1⟫ : ℝ) = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one, sub_self]
  let p (t v : ℝ) := s.val + (σ * t) • g.1 + v • y
  have hpx : p m 1 = x := by
    simp only [p, hσm, one_smul, y]
    abel
  have hpcoord (t v : ℝ) : (⟪p t v - z.val, g.1⟫ : ℝ) = σ * t := by
    change (⟪z.val + (σ * t) • g.1 + v • y - z.val, g.1⟫ : ℝ) = _
    rw [add_assoc, add_sub_cancel_left, add_comm ((σ * t) • g.1),
      TauCeti.real_inner_add_smul_self_of_norm_eq_one he, real_inner_smul_left, hy,
      mul_zero, zero_add]
  have hpq (t v : ℝ) : localSaddleQuadratics z (p t v) = (G t, v ^ 2 * j) := by
    have htr : p t v - z.val - (σ * t) • g.1 = v • y := by
      change z.val + (σ * t) • g.1 + v • y - z.val - (σ * t) • g.1 = _
      abel
    let w := p t v - z.val - (⟪p t v - z.val, g.1⟫ : ℝ) • g.1
    change (g.2.1 * (⟪p t v - z.val, g.1⟫ : ℝ) ^ 2 / 2,
      (WithLp.ofLp w ⬝ᵥ g.2.2 *ᵥ WithLp.ofLp w) / 2) = _
    rw [← quadraticPhase_eq_dotProduct]
    dsimp only [w]
    simp only [hpcoord, htr, quadraticPhase_smul, G, mul_pow, hσsq, one_mul, j]
  have hupper (t v : ℝ) (ht : G t ≤ 4 * N.r) (hv : v ^ 2 * j ≤ N.r) :
      U.U (p t v) ≤ U.U s.val - G t + v ^ 2 * j + (G t + v ^ 2 * j) / 8 := by
    have h := (abs_le.mp (N.taylor (p t v) (by rw [hpq]; exact ht)
      (by rw [hpq]; exact hv))).2
    rw [hpq] at h
    change U.U (p t v) - (U.U s.val - G t + v ^ 2 * j) ≤ (G t + v ^ 2 * j) / 8 at h
    linarith only [h]
  -- The whole closed face, and the nonzero ray leading to its centre, lie below the saddle.
  have hface (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : U.U (p a v) < U.U s.val := by
    have hv₂ : v ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hv.1 zero_le_one).mpr hv.2
    have hjv := (mul_le_mul_of_nonneg_left hjx (sq_nonneg v)).trans
      (mul_le_of_le_one_left hr.le hv₂)
    have h := hupper a v hGa.le hjv
    linarith only [h, hGa, hjv, hr]
  have hray (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) a) : U.U (p t 0) < U.U s.val := by
    have hgt := (hGmono ht.1.le ha.le ht.2).trans hGa.le
    have h := hupper t 0 hgt (by simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using hr.le)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at h
    have hGt : 0 < G t := div_pos (mul_pos hlam (sq_pos_of_pos ht.1)) (by norm_num)
    linarith only [h, hGt]
  have hanti : StrictAntiOn (fun t => U.U (p t 1)) (Icc m a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc m a)
      (U.smooth.continuous.comp (by dsimp only [p]; fun_prop)).continuousOn
    intro t ht
    have ht' : t ∈ Icc m a := interior_subset ht
    have htp : 0 < t := hm.trans_le ht'.1
    have hgt := (hGmono htp.le ha.le ht'.2).trans hGa.le
    have hjt : j ≤ 9 * G t / 7 := by
      have h := hGmono hm.le htp.le ht'.1
      linarith only [hcone, h]
    have htbox : p t 1 ∈ closure N.domain := by
      rw [hclosed]
      change (localSaddleQuadratics z (p t 1)).1 ≤ _ ∧
        (localSaddleQuadratics z (p t 1)).2 ≤ _
      rw [hpq, one_pow, one_mul]
      exact ⟨hgt, hjx⟩
    have hσ₀ : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hd := B.outward s (p t 1) htbox
    change (localSaddleQuadratics z (p t 1)).2 ≤ 9 * (localSaddleQuadratics z (p t 1)).1 / 7 →
      (⟪p t 1 - z.val, g.1⟫ : ℝ) ≠ 0 →
      (SignType.sign (⟪p t 1 - z.val, g.1⟫ : ℝ) : ℝ) * fderiv ℝ U.U (p t 1) g.1 ≤
        -(7 / 8) * g.2.1 * |(⟪p t 1 - z.val, g.1⟫ : ℝ)| at hd
    rw [hpq, one_pow, one_mul, hpcoord] at hd
    have hsign : (SignType.sign (σ * t) : ℝ) = σ := by
      rcases hσ with h | h
      · simp only [h, neg_one_mul, sign_neg (neg_lt_zero.mpr htp), SignType.coe_neg,
          SignType.coe_one]
      · simp only [h, one_mul, sign_pos htp, SignType.coe_one]
    have hdec := hd hjt (mul_ne_zero hσ₀ htp.ne')
    rw [hsign] at hdec
    have hpath : HasDerivAt (fun t => p t 1) (σ • g.1) t := by
      simpa only [p, one_smul, mul_one] using
        (((hasDerivAt_id' t).const_mul σ).smul_const g.1 |>.const_add s.val |>.add_const y)
    have hdiff := (U.smooth.differentiable (by simp) (p t 1)).hasFDerivAt
    rw [(hdiff.comp_hasDerivAt t hpath).deriv, map_smul, smul_eq_mul]
    exact hdec.trans_lt (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) hlam) (abs_pos.mpr (mul_ne_zero hσ₀ htp.ne')))
  let F (θ : ℝ) := s.val + ((1 - θ) * u + θ * f) • g.1 + y
  have hF (θ : ℝ) : F θ = p ((1 - θ) * m + θ * a) 1 := by
    simp only [F, p, one_smul, mul_add, mul_left_comm σ, hσa, hσm]
  have hFbelow (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1) : U.U (F θ) < U.U s.val := by
    rw [hF]
    rcases hma.lt_or_eq with hlt | heq
    · have hθm : m < (1 - θ) * m + θ * a := by
        linarith only [mul_pos hθ.1 (sub_pos.mpr hlt)]
      have hθa : (1 - θ) * m + θ * a ≤ a := by
        linarith only [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hma)]
      have h := hanti ⟨le_rfl, hma⟩ ⟨hθm.le, hθa⟩ hθm
      change U.U (p _ 1) < U.U (p m 1) at h
      rw [hpx] at h
      exact h.trans_le hsub
    · rw [heq, show (1 - θ) * a + θ * a = a by ring]
      exact hface 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hu, hFbelow, ?_, ?_⟩
  · intro θ hθ
    simpa only [p, hσa] using hface (1 - θ)
      ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩
  -- Connect the interpolated points to a point on the correct germ of the canonical axis.
  let V := {q | U.U q < U.U s.val}
  let S := (F '' Ioc (0 : ℝ) 1 ∪ (fun v => p a v) '' Icc (0 : ℝ) 1) ∪
    (fun t => p t 0) '' Ioc (0 : ℝ) a
  have hFc : Continuous F := by dsimp only [F]; fun_prop
  have hF₁ : F 1 = p a 1 := by rw [hF]; simp only [sub_self, zero_mul, one_mul, zero_add]
  have hSc : IsPreconnected S := by
    apply IsPreconnected.union (p a 0)
    · exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨a, ⟨ha, le_rfl⟩, rfl⟩
    · apply IsPreconnected.union (p a 1)
      · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, hF₁⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · exact isPreconnected_Ioc.image F hFc.continuousOn
      · exact isPreconnected_Icc.image _ (by dsimp only [p]; fun_prop)
    · exact isPreconnected_Ioc.image _ (by dsimp only [p]; fun_prop)
  have hSV : S ⊆ V := union_subset
    (union_subset (image_subset_iff.mpr hFbelow) (image_subset_iff.mpr hface))
    (image_subset_iff.mpr hray)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hedge⟩ :=
    saddleSideIncidence U z
  obtain ⟨_, htail, hhead, δ, hδ, haxis⟩ := (hedge tail head).mp hs
  obtain ⟨t, ht, htmin⟩ := exists_between (lt_min ha hδ)
  have htS : p t 0 ∈ S := Or.inr ⟨t, ⟨ht, htmin.le.trans (min_le_left _ _)⟩, rfl⟩
  have htside : p t 0 ∈ side := by
    have h := haxis t ⟨ht, htmin.trans_le (min_le_right _ _)⟩
    change s.val - t • g.1 ∈ tail ∧ s.val + t • g.1 ∈ head at h
    by_cases hn : u < 0
    · simpa only [side, σ, p, ite_eq_left hn, neg_one_mul, neg_smul, zero_smul, add_zero,
        ← sub_eq_add_neg] using h.1
    · simpa only [side, σ, p, ite_eq_right hn, one_mul, zero_smul, add_zero] using h.2
  have hside : ∃ c ∈ V, side = connectedComponentIn V c := by
    change (∃ c ∈ V, tail = connectedComponentIn V c) at htail
    change (∃ c ∈ V, head = connectedComponentIn V c) at hhead
    by_cases hn : u < 0
    · simpa only [side, ite_eq_left hn] using htail
    · simpa only [side, ite_eq_right hn] using hhead
  obtain ⟨c, _, hc⟩ := hside
  have hcomp : side = connectedComponentIn V (p t 0) :=
    hc.trans (connectedComponentIn_eq (hc ▸ htside))
  have hF₀ : F 0 = x := by rw [hF, sub_zero, one_mul, zero_mul, add_zero, hpx]
  have hxS : x ∈ closure S := by
    rw [← hF₀]
    apply map_mem_closure hFc (s := Ioc (0 : ℝ) 1)
    · rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    · exact fun θ hθ => Or.inl (Or.inl ⟨θ, hθ, rfl⟩)
  have hSside : S ⊆ side := by
    rw [hcomp]
    exact hSc.subset_connectedComponentIn htS hSV
  refine ⟨fun hxlt => ?_, closure_mono hSside hxS⟩
  rw [hcomp]
  have hTc := hSc.subset_closure (subset_insert x S) (insert_subset hxS subset_closure)
  exact hTc.subset_connectedComponentIn (mem_insert_of_mem x htS)
    (insert_subset (show x ∈ V from hxlt) hSV) (mem_insert x S)

open Topology in
/-- Both components of the displacement shrink with the closed quadratic box. -/
private theorem exists_closed_box_radius_subset_nhds {d : ℕ} {U : MorsePotential d}
    (z : IndexOnePoint U) {W : Set (Spectral.Point d)} (hW : W ∈ 𝓝 z.val) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
      {x | (localSaddleQuadratics z x).1 ≤ 4 * r ∧
        (localSaddleQuadratics z x).2 ≤ r} ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨he, hlam, _, _, _, hpos, _⟩ := saddle_geometry_spec z
  let e := (saddleGeometry z).1
  let lam := (saddleGeometry z).2.1
  let B := (saddleGeometry z).2.2
  change ‖e‖ = 1 at he
  change 0 < lam at hlam
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticPhase B hpos
  let R := min (lam * (ε / 2) ^ 2 / 8) (c * (ε / 2) ^ 2)
  refine ⟨R, lt_min (by positivity) (by positivity), fun r hr x hx => hεW ?_⟩
  obtain ⟨hg, hj⟩ := hx
  let u : ℝ := ⟪x - z.val, e⟫
  let y := x - z.val - u • e
  change lam * u ^ 2 / 2 ≤ 4 * r at hg
  change (WithLp.ofLp y ⬝ᵥ B *ᵥ WithLp.ofLp y) / 2 ≤ r at hj
  rw [← quadraticPhase_eq_dotProduct] at hj
  have hrAxial := hr.2.trans_le (min_le_left (lam * (ε / 2) ^ 2 / 8) (c * (ε / 2) ^ 2))
  have hrTrans := hr.2.trans_le (min_le_right (lam * (ε / 2) ^ 2 / 8) (c * (ε / 2) ^ 2))
  have hu : |u| < ε / 2 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (half_pos hε).le).mp
    rw [sq_abs, ← mul_lt_mul_iff_right₀ hlam]
    linarith only [hg, hrAxial]
  have hy : ‖y‖ < ε / 2 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp
    exact (mul_lt_mul_iff_right₀ hc).mp (((hcoerc y).trans hj).trans_lt hrTrans)
  rw [Metric.mem_ball, dist_eq_norm, ← sub_add_cancel (x - z.val) (u • e)]
  calc
    ‖y + u • e‖ ≤ ‖y‖ + ‖u • e‖ := norm_add_le _ _
    _ = ‖y‖ + |u| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    _ < ε := by linarith only [hu, hy]

open Filter Topology in
/-- Closed saddle boxes can shrink independently while preserving separation,
critical-point isolation, and the strict lower level at each height.

The neighborhood argument generalizes `Geometry.exists_saddle_neighborhoods`
from `EyringKramer/Multiwell/Geometry/Neighborhoods.lean` (Apache 2.0).
-/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_simultaneous_box_radius_bounds
    {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (t : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H} → ℝ)
    (ht : ∀ H, t H < H.val) :
    ∃ R : SeparatingSaddle U → ℝ, (∀ z, 0 < R z) ∧
      ∀ r : SeparatingSaddle U → ℝ, (∀ z, r z ∈ Ioo (0 : ℝ) (R z)) →
        let closedBox := fun z : SeparatingSaddle U =>
          {x | (localSaddleQuadratics (separatingSaddlePoint z) x).1 ≤ 4 * (r z) ∧
            (localSaddleQuadratics (separatingSaddlePoint z) x).2 ≤ (r z)};
        (Pairwise fun z w => Disjoint (closedBox z) (closedBox w)) ∧
          (∀ z (m : Minimum U), Disjoint (closedBox z) (Metric.closedBall m.val (A.radius m))) ∧
          (∀ z x, x ∈ closedBox z → fderiv ℝ U.U x = 0 → x = z.val) ∧
          ∀ H z, U.U z.val = H.val → closedBox z ⊆ {x | t H < U.U x} := by
  classical
  obtain ⟨_, hsmooth, _⟩ := standing_potential_and_noise U
  have hcritical (z : SeparatingSaddle U) :
      ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball z.val δ, fderiv ℝ U.U x = 0 → x = z.val := by
    let b := U.U z.val + 1
    let C := {x | fderiv ℝ U.U x = 0 ∧ U.U x ≤ b} \ {z.val}
    have hC : IsClosed C :=
      ((Geometry.finite_critical_sublevel U b).subset (sdiff_subset (t := {z.val}))).isClosed
    have hnear : {x | U.U x < b} ∩ Cᶜ ∈ 𝓝 z.val :=
      ((isOpen_lt hsmooth.continuous continuous_const).sdiff hC).mem_nhds
        ⟨lt_add_one _, fun hz => hz.2 (mem_singleton _)⟩
    obtain ⟨δ, hδ, hδnear⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ, hδ, fun x hx hcrit => ?_⟩
    have hxnear := hδnear hx
    by_contra hne
    exact hxnear.2 ⟨⟨hcrit, hxnear.1.le⟩, hne⟩
  choose δ hδ hδcrit using hcritical
  -- Each of the two isolation radii is bounded by the distance between the saddles.
  have hsep {z w : SeparatingSaddle U} (hne : z ≠ w) : δ z ≤ dist z.val w.val := by
    by_contra! hdist
    have hw : w.val ∈ Metric.ball z.val (δ z) := by
      rw [Metric.mem_ball, dist_comm]
      exact hdist
    exact hne (Subtype.ext (hδcrit z w.val hw (separatingSaddlePoint w).property.1).symm)
  let V (z : SeparatingSaddle U) := Metric.ball z.val (δ z / 2)
  have hdisj : Pairwise fun z w => Disjoint (V z) (V w) := by
    intro z w hzw
    have hwz := hsep hzw.symm
    rw [dist_comm] at hwz
    exact Metric.ball_disjoint_ball (by linarith only [hsep hzw, hwz])
  let balls := ⋃ m : Minimum U, Metric.closedBall m.val (A.radius m)
  have hballs : IsClosed balls := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have hsaddle (z : SeparatingSaddle U) : z.val ∉ balls := by
    intro hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    obtain ⟨c, hc, hconvex⟩ := A.convex m
    let e := (saddleGeometry (separatingSaddlePoint z)).1
    let lam := (saddleGeometry (separatingSaddlePoint z)).2.1
    obtain ⟨he, hlam, heig, _⟩ := saddle_geometry_spec (separatingSaddlePoint z)
    change ‖e‖ = 1 at he
    change 0 < lam at hlam
    change hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e at heig
    have hee : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he, one_pow]
        using real_inner_self_eq_norm_sq e
    have h := hconvex z.val hm (WithLp.ofLp e)
    rw [heig, dotProduct_smul, smul_eq_mul, hee, mul_one, mul_one] at h
    exact (not_le_of_gt (neg_lt_zero.mpr hlam)) (hc.le.trans h)
  let height (z : SeparatingSaddle U) : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H} :=
    ⟨U.U z.val, z.val, z.property, rfl⟩
  let W (z : SeparatingSaddle U) :=
    V z ∩ (ballsᶜ ∩ {x | t (height z) < U.U x})
  have hW (z : SeparatingSaddle U) : W z ∈ 𝓝 z.val :=
    inter_mem (Metric.ball_mem_nhds _ (half_pos (hδ z)))
      (inter_mem (hballs.isOpen_compl.mem_nhds (hsaddle z))
        ((isOpen_lt continuous_const hsmooth.continuous).mem_nhds (ht (height z))))
  choose R hR hsub using
    fun z : SeparatingSaddle U => exists_closed_box_radius_subset_nhds (separatingSaddlePoint z)
      (hW z)
  refine ⟨R, hR, fun r hr => ?_⟩
  intro closedBox
  have hbox (z : SeparatingSaddle U) : closedBox z ⊆ W z := hsub z (r z) (hr z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w hzw
    exact (hdisj hzw).mono (fun _ hx => (hbox z hx).1) (fun _ hx => (hbox w hx).1)
  · intro z m
    exact disjoint_left.mpr fun x hx hm => (hbox z hx).2.1 (mem_iUnion.mpr ⟨m, hm⟩)
  · intro z x hx hcrit
    exact hδcrit z x (Metric.ball_subset_ball (half_le_self (hδ z).le) (hbox z hx).1) hcrit
  · intro H z hH x hx
    have heq : height z = H := Subtype.ext hH
    simpa only [← heq] using (hbox z hx).2.2

/-- A smooth increasing saddle profile with its plateaus at the quadratic threshold. -/
theorem exists_smooth_saddle_profile (r lam : ℝ) (hr : 0 < r) (hl : 0 < lam) :
    let a := Real.sqrt (2 * (r / 256) / lam)
    ∃ p : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) p ∧ Monotone p ∧
      (∀ u, p u ∈ Icc (0 : ℝ) 1) ∧ (∀ u ≤ -a, p u = 0) ∧
      (∀ u ≥ a, p u = 1) ∧
      ∀ u, r / 256 ≤ lam * u ^ 2 / 2 → p u = if 0 < u then 1 else 0 := by
  dsimp only
  let a := Real.sqrt (2 * (r / 256) / lam)
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num)
    (div_pos hr (by norm_num))) hl)
  obtain ⟨q, hq⟩ := EyringKramer.exists_isNeckProfile ha
  refine ⟨fun u => 1 - q u, contDiff_const.sub hq.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact sub_le_sub_left (hq.2.1 huv) 1
  · intro u
    exact ⟨sub_nonneg.mpr (hq.2.2.1 u).2, sub_le_self _ (hq.2.2.1 u).1⟩
  · intro u hu
    change 1 - q u = 0
    rw [hq.2.2.2.1 u hu, sub_self]
  · intro u hu
    change 1 - q u = 1
    rw [hq.2.2.2.2.1 u hu, sub_zero]
  · intro u hu
    change 1 - q u = if 0 < u then 1 else 0
    have hsq : 2 * (r / 256) / lam ≤ u ^ 2 := by
      apply (div_le_iff₀ hl).2
      nlinarith only [hu]
    by_cases hpos : 0 < u
    · have hau : a ≤ u := Real.sqrt_le_iff.2 ⟨hpos.le, hsq⟩
      rw [hq.2.2.2.2.1 u hau, sub_zero, ite_eq_left hpos]
    · have hua : u ≤ -a := by
        have hau : a ≤ -u := Real.sqrt_le_iff.2
          ⟨neg_nonneg.mpr (le_of_not_gt hpos), by simpa only [neg_sq] using hsq⟩
        linarith only [hau]
      rw [hq.2.2.2.1 u hua, sub_self, ite_eq_right hpos]

/-- Choose fixed saddle boxes and smooth profiles at all separating heights. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_saddleBoxFamily
    {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) : Nonempty (SaddleBoxFamily A) := by
  classical
  choose t ht hcritical hballs using exists_inner_saddle_level A
  obtain ⟨R, hR, hseparation⟩ := exists_simultaneous_box_radius_bounds A t ht
  choose S hS hcontrol using fun z : SeparatingSaddle U =>
    exists_small_box_quadratic_control (separatingSaddlePoint z)
  -- The same radius must satisfy the geometric and Taylor bounds at each saddle.
  let r (z : SeparatingSaddle U) := min (R z) (S z) / 2
  have hr (z : SeparatingSaddle U) : 0 < r z := half_pos (lt_min (hR z) (hS z))
  have hrlt (z : SeparatingSaddle U) : r z < min (R z) (S z) :=
    half_lt_self (lt_min (hR z) (hS z))
  obtain ⟨hdisjoint, havoidBalls, havoidCritical, habove⟩ :=
    hseparation r (fun z => ⟨hr z, (lt_min_iff.mp (hrlt z)).1⟩)
  choose p hsmooth hmono hrange _ _ hstep using fun z : SeparatingSaddle U =>
    exists_smooth_saddle_profile (r z) (saddleGeometry (separatingSaddlePoint z)).2.1
      (hr z) (saddle_geometry_spec (separatingSaddlePoint z)).2.1
  have hquad (z : SeparatingSaddle U) :=
    hcontrol z (r z) ⟨hr z, (lt_min_iff.mp (hrlt z)).2⟩
  let boxes (z : SeparatingSaddle U) : LocalSaddleBox (separatingSaddlePoint z) :=
    { r := r z
      radius_pos := hr z
      p := p z
      smooth := hsmooth z
      monotone := hmono z
      bounds := hrange z
      step := hstep z
      taylor := fun x hg hj => (hquad z x ⟨hg, hj⟩).1
      derivative := fun x hstrip hg hj => (hquad z x ⟨hg, hj⟩).2.1 hstrip }
  have hclosed (z : SeparatingSaddle U) : closure (boxes z).domain =
      {x | (localSaddleQuadratics (separatingSaddlePoint z) x).1 ≤ 4 * (r z) ∧
        (localSaddleQuadratics (separatingSaddlePoint z) x).2 ≤ (r z)} :=
    (local_saddle_box_product_domain (boxes z)).2.2.2.2.2.1
  refine ⟨{ boxes := boxes
            t := t
            below_height := ht
            above_critical := hcritical
            above_balls := hballs
            above_level := by simpa only [hclosed] using habove
            disjoint := by simpa only [hclosed] using hdisjoint
            avoids_balls := by simpa only [hclosed] using havoidBalls
            avoids_critical := by simpa only [hclosed] using havoidCritical
            outward := ?_ }⟩
  intro z x hx
  exact (hquad z x (hclosed z ▸ hx)).2.2

end EyringKramer.Multiwell.Hierarchy

end
