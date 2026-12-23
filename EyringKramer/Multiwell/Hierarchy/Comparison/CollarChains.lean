/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Analytic.MinimumAverages
public import EyringKramer.Multiwell.Hierarchy.Comparison.Cutoffs
public import EyringKramer.Poisson.Objects
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleBoxes
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
import EyringKramer.Multiwell.Spectral.Local.CubeChains
import Mathlib.Data.Finset.DenselyOrdered
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.UnitInterval

/-! # Signed exits from the cutoff strips

The axial calculation adapts `Spectral.box_chain_outward_segment` in
`EyringKramer/Multiwell/Spectral/Local/BoxChains.lean` (Apache 2.0).
The uniform tube estimates follow `Spectral.path_chain_at` in
`EyringKramer/Multiwell/Spectral/Local/PathChains.lean` (Apache 2.0).
The compact subcover follows `Spectral.box_half_anchor_bound` in
`EyringKramer/Multiwell/Spectral/Local/BoxChains.lean` (Apache 2.0).
The integration over the finite cover also follows that proof.
-/

set_option autoImplicit false

public noncomputable section

open Matrix Set MeasureTheory Metric Topology
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point)

/-- The outward axial exit from either closed half-strip has the prescribed climb
and belongs to the corresponding original strict sublevel component. -/
theorem cutoff_strip_signed_box_exit {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes z) χ)
    (vneg vpos : Set (Point d)) (he : SeparatingEdge U z.val vneg vpos) (s : Bool) :
    let a := separatingSaddlePoint z
    let N := B.boxes z
    let sgn : ℝ := if s then 1 else -1
    let Zs := cutoffStrip χ ∩ {x | 0 ≤ sgn * boxAxisCoordinate a x}
    let v := if s then vpos else vneg
    ∀ x ∈ Zs, ∃ b : ℝ, 0 ≤ b ∧
      let route : ℝ → Point d := fun t => x + (sgn * t) • (saddleGeometry a).1
      let y := route b
      let Q := localSaddleQuadratics a
      (Q y).1 = 4 * N.r ∧ (Q y).2 = (Q x).2 ∧
      (∀ t ∈ Icc 0 b, route t ∈ closure N.domain ∧
        U.U (route t) ≤ U.U x + 193 * N.r / 1024) ∧
      AntitoneOn (fun t => U.U (route t))
        ({t | N.r / 256 ≤ (Q (route t)).1} ∩ Icc 0 b) ∧
      y ∈ v ∧
      (∃ h : {H : ℝ // ∃ y, IsSeparatingSaddle U y ∧ U.U y = H},
        h.val = U.U z.val ∧ B.t h < U.U y) ∧
      U.U y ≤ U.U z.val - 2 * N.r := by
  intro a N σ Zs v x hx
  obtain ⟨hnorm, hlam, _⟩ := saddle_geometry_spec a
  let e := (saddleGeometry a).1
  let lam := (saddleGeometry a).2.1
  change ‖e‖ = 1 at hnorm
  change 0 < lam at hlam
  let u := boxAxisCoordinate a x
  -- The initial magnitude m can vanish. The chosen half determines σ even then.
  let m := σ * u
  let w := x - a.val - u • e
  let R := Real.sqrt (8 * N.r / lam)
  let G (t : ℝ) := lam * t ^ 2 / 2
  let j := (localSaddleQuadratics a x).2
  let p (t : ℝ) := a.val + (σ * t) • e + w
  have hr := N.radius_pos
  have hσ : σ = 1 ∨ σ = -1 := by
    cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hm : 0 ≤ m := hx.2
  have hσm : σ * m = u := by
    dsimp only [m]
    rw [← mul_assoc, ← sq, hσsq, one_mul]
  have hpx : p m = x := by simp only [p, hσm, w]; abel
  have hw : (⟪w, e⟫ : ℝ) = 0 := by
    change (⟪x - a.val - u • e, e⟫ : ℝ) = 0
    rw [sub_eq_add_neg, ← neg_smul, TauCeti.real_inner_add_smul_self_of_norm_eq_one hnorm]
    exact add_neg_cancel u
  have hcoord (t : ℝ) : boxAxisCoordinate a (p t) = σ * t := by
    change (⟪a.val + (σ * t) • e + w - a.val, e⟫ : ℝ) = _
    rw [show a.val + (σ * t) • e + w - a.val = w + (σ * t) • e by abel,
      TauCeti.real_inner_add_smul_self_of_norm_eq_one hnorm, hw, zero_add]
  have hquad (t : ℝ) : localSaddleQuadratics a (p t) = (G t, j) := by
    have htr : p t - a.val - (σ * t) • e = w := by dsimp only [p]; abel
    change (lam * boxAxisCoordinate a (p t) ^ 2 / 2,
      (WithLp.ofLp (p t - a.val - boxAxisCoordinate a (p t) • e) ⬝ᵥ
        (saddleGeometry a).2.2 *ᵥ
          WithLp.ofLp (p t - a.val - boxAxisCoordinate a (p t) • e)) / 2) = _
    rw [hcoord, htr, mul_pow, hσsq, one_mul]
    rfl
  have hqx : localSaddleQuadratics a x = (G m, j) := hpx ▸ hquad m
  have hbounds : G m ≤ 3 * N.r ∧ j ≤ 3 * N.r / 4 := by
    have h := (hierarchy_cutoff_transition_strips B z χ hχ).2.2.2 x hx.1
    rw [hqx] at h
    exact h.1.elim (fun h => ⟨h.2.1, h.2.2⟩) (fun h => ⟨h.1, h.2.2⟩)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hGR : G R = 4 * N.r := by
    dsimp only [G, R]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hmono : MonotoneOn G (Ici 0) := fun _ h₁ _ h₂ hle =>
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₁ h₂).mpr hle) hlam.le) (by norm_num)
  have hmR : m < R := by
    by_contra! h
    have hle := hmono hR.le hm h
    rw [hGR] at hle
    linarith only [hle, hbounds.1, hr]
  have hclosed := (local_saddle_box_product_domain N).2.2.2.2.2.1
  have hpclosed (t : ℝ) (ht : t ∈ Icc m R) : p t ∈ closure N.domain := by
    rw [hclosed, mem_ofPred_eq, hquad]
    exact ⟨(hmono (hm.trans ht.1) hR.le ht.2).trans hGR.le,
      by linarith only [hbounds.2, hr]⟩
  have hlocal (t : ℝ) (ht : t ∈ Icc m R) :=
    local_box_quadratic_remainder_and_outer_derivative N (p t) (hpclosed t ht)
  have hderiv (t : ℝ) : HasDerivAt (fun q => U.U (p q))
      (σ * fderiv ℝ U.U (p t) e) t := by
    have hp : HasDerivAt p (σ • e) t := by
      simpa only [p, mul_one] using
        (((hasDerivAt_id' t).const_mul σ).smul_const e
          |>.const_add a.val |>.add_const w)
    have hdiff : HasFDerivAt U.U (fderiv ℝ U.U (p t)) (p t) :=
      (U.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact (hdiff.comp_hasDerivAt t hp).congr_deriv (by rw [map_smul, smul_eq_mul])
  have hanti (c : ℝ) (hc : c ∈ Icc m R) (hGc : N.r / 256 ≤ G c) :
      AntitoneOn (fun t => U.U (p t)) (Icc c R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc c R)
      (U.smooth.continuous.comp (by dsimp only [p]; fun_prop)).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have htbox : t ∈ Icc m R := ⟨hc.1.trans ht.1.le, ht.2.le⟩
    have htp : 0 < t := (hm.trans hc.1).trans_lt ht.1
    have hgt := hGc.trans (hmono (hm.trans hc.1) htp.le ht.1.le)
    have hsign : (SignType.sign (boxAxisCoordinate a (p t)) : ℝ) = σ := by
      rw [hcoord]
      rcases hσ with h | h
      · simp only [h, one_mul, sign_pos htp, SignType.coe_one]
      · simp only [h, neg_one_mul, sign_neg (neg_lt_zero.mpr htp), SignType.coe_neg,
          SignType.coe_one]
    have hd := (hlocal t htbox).2 (by rw [hquad]; exact hgt)
    change (SignType.sign (boxAxisCoordinate a (p t)) : ℝ) *
      fderiv ℝ U.U (p t) e ≤ -(7 / 8) * lam * |boxAxisCoordinate a (p t)| at hd
    rw [hsign] at hd
    change deriv (fun q => U.U (p q)) t ≤ 0
    rw [(hderiv t).deriv]
    exact hd.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hlam.le) (abs_nonneg _))
  have hclimb (t : ℝ) (ht : t ∈ Icc m R) :
      U.U (p t) ≤ U.U x + 193 * N.r / 1024 := by
    by_cases hsmall : G m ≤ N.r / 256
    · -- Subtract both Taylor estimates, retaining the drop in the axial quadratic.
      have hstart := (abs_le.mp (hlocal m ⟨le_rfl, hmR.le⟩).1).1
      have hend := (abs_le.mp (hlocal t ht).1).2
      rw [hquad, hpx] at hstart
      rw [hquad] at hend
      have hgt := hmono hm (hm.trans ht.1) ht.1
      dsimp only [Prod.fst, Prod.snd] at hstart hend
      linarith only [hstart, hend, hgt, hsmall, hbounds.2]
    · have hle : U.U (p t) ≤ U.U (p m) :=
        hanti m ⟨le_rfl, hmR.le⟩ (le_of_not_ge hsmall) ⟨le_rfl, hmR.le⟩ ht ht.1
      rw [hpx] at hle
      exact hle.trans (le_add_of_nonneg_right (by positivity))
  have hexit : U.U (p R) ≤ U.U z.val - 2 * N.r := by
    have h := (abs_le.mp (hlocal R ⟨hmR.le, le_rfl⟩).1).2
    rw [hquad, hGR] at h
    change U.U (p R) - (U.U z.val - 4 * N.r + j) ≤ (4 * N.r + j) / 8 at h
    linarith only [h, hbounds.2, hr]
  have hbelow : U.U (p R) < U.U z.val := by linarith only [hexit, hr]
  have hside := (local_box_outward_segments B z vneg vpos he (p R)
    (hpclosed R ⟨hmR.le, le_rfl⟩) (ne_of_apply_ne U.U hbelow.ne) hbelow.le).2.2.2.1 hbelow
  have hside' : p R ∈ v := by
    change p R ∈ (if boxAxisCoordinate a (p R) < 0 then vneg else vpos) at hside
    rw [hcoord] at hside
    cases s with
    | false =>
      change p R ∈ vneg
      change p R ∈ (if (-1 : ℝ) * R < 0 then vneg else vpos) at hside
      simpa only [neg_one_mul, ite_eq_left (neg_lt_zero.mpr hR)] using hside
    | true =>
      change p R ∈ vpos
      change p R ∈ (if (1 : ℝ) * R < 0 then vneg else vpos) at hside
      simpa only [one_mul, ite_eq_right (not_lt_of_ge hR.le)] using hside
  let H : {H : ℝ // ∃ y, IsSeparatingSaddle U y ∧ U.U y = H} :=
    ⟨U.U z.val, z.val, z.property, rfl⟩
  have hroute (t : ℝ) : x + (σ * t) • (saddleGeometry a).1 = p (m + t) := by
    change x + (σ * t) • e = _
    rw [← hpx]
    dsimp only [p]
    module
  refine ⟨R - m, sub_nonneg.mpr hmR.le, ?_⟩
  dsimp only
  simp only [hroute, add_sub_cancel, hquad]
  refine ⟨hGR, rfl, ?_, ?_, hside', ⟨H, rfl, ?_⟩, hexit⟩
  · intro t ht
    have ht' : m + t ∈ Icc m R := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    exact ⟨hpclosed _ ht', hclimb _ ht'⟩
  · intro t ht q hq htq
    have ht' : m + t ∈ Icc m R :=
      ⟨by linarith only [ht.2.1], by linarith only [ht.2.2]⟩
    have hq' : m + q ∈ Icc (m + t) R :=
      ⟨by linarith only [htq], by linarith only [hq.2.2]⟩
    exact hanti _ ht' ht.1 ⟨le_rfl, ht'.2⟩ hq' (by linarith only [htq])
  · exact B.above_level H z rfl (hpclosed R ⟨hmR.le, le_rfl⟩)

-- The displacement witness is nonnegative. The path data depend on its value.
set_option linter.unusedVariables false in
/-- Continue each signed box exit to the supplied minimum within its strict cluster,
with arbitrarily small extra height above the exit. -/
theorem signed_box_exit_continue {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes z) χ)
    (vneg vpos : Set (Point d)) (he : SeparatingEdge U z.val vneg vpos) (s : Bool)
    (m : Minimum U) (hm : m.val ∈ if s then vpos else vneg)
    (η : ℝ) (hη : 0 < η) :
    let a := separatingSaddlePoint z
    let N := B.boxes z
    let sgn : ℝ := if s then 1 else -1
    let Zs := cutoffStrip χ ∩ {x | 0 ≤ sgn * boxAxisCoordinate a x}
    let v := if s then vpos else vneg
    ∀ x ∈ Zs, ∃ (b t : ℝ) (hb : 0 ≤ b),
      let y := x + (sgn * b) • (saddleGeometry a).1
      (localSaddleQuadratics a y).1 = 4 * N.r ∧ U.U y < t ∧
        t < min (U.U z.val) (U.U y + η / 8) ∧
        ∃ (γ : Path y m.val) (γ₀ : Path x y),
          (∀ u, γ₀ u = x + (sgn * (u : ℝ) * b) • (saddleGeometry a).1) ∧
          MapsTo γ univ (v ∩ {w | U.U w < t}) ∧
          ∀ u, U.U ((γ₀.trans γ) u) ≤ U.U x + 193 * N.r / 1024 + η / 8 := by
  intro a N σ Zs v x hx
  obtain ⟨b, hb, hquad, _, hsegment, _, hyv, ⟨H, hHz, hlevel⟩, hexit⟩ :=
    cutoff_strip_signed_box_exit B z χ hχ vneg vpos he s x hx
  let y := x + (σ * b) • (saddleGeometry a).1
  have hyH : U.U y < U.U z.val := by
    linarith only [hexit, N.radius_pos]
  have hη8 : 0 < η / 8 := div_pos hη (by norm_num)
  obtain ⟨t, hyt, ht⟩ := exists_between
    (lt_min hyH (lt_add_of_pos_right (U.U y) hη8))
  have htH := (lt_min_iff.mp ht).1
  have htη := (lt_min_iff.mp ht).2
  have hlevelt : B.t H < t := hlevel.trans hyt
  have hvcomp : ∃ q ∈ {w | U.U w < U.U z.val},
      v = connectedComponentIn {w | U.U w < U.U z.val} q := by
    obtain ⟨_, _, _, hneg, hpos, _⟩ := he
    cases s
    · exact hneg
    · exact hpos
  obtain ⟨q, hq, hv⟩ := hvcomp
  have hvopen : IsOpen v := hv ▸
    (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  have hmH : U.U m.val < H.val := by
    rw [hHz]
    exact connectedComponentIn_subset _ _ (hv ▸ (show m.val ∈ v from hm))
  have hmt : U.U m.val < t :=
    (B.above_balls H m hmH (Metric.mem_closedBall_self (A.radius_pos m).le)).trans hlevelt
  have hconnected : IsConnected (v ∩ {w | U.U w < t}) := by
    rw [hv]
    simpa only [hHz] using
      isConnected_truncated_saddle_cluster H (B.t H) (B.below_height H)
        (B.above_critical H) q (by rw [hHz]; exact hq) t hlevelt
        (by rw [hHz]; exact htH)
  have hcutopen : IsOpen (v ∩ {w | U.U w < t}) :=
    hvopen.inter (isOpen_lt U.smooth.continuous continuous_const)
  have hpath := hcutopen.isConnected_iff_isPathConnected.mp hconnected
  obtain ⟨γ, hγ⟩ := hpath.joinedIn y ⟨hyv, hyt⟩ m.val ⟨hm, hmt⟩
  let γ₀ : Path x y := Path.segment x y
  have hparam (u : unitInterval) :
      γ₀ u = x + (σ * (u : ℝ) * b) • (saddleGeometry a).1 := by
    change Path.segment x (x + (σ * b) • (saddleGeometry a).1) u = _
    rw [Path.segment_apply, AffineMap.lineMap_apply_module', add_sub_cancel_left,
      smul_smul, add_comm, mul_left_comm (u : ℝ) σ b, ← mul_assoc]
  have hγ₀ : ∀ u, U.U (γ₀ u) ≤ U.U x + 193 * N.r / 1024 := by
    intro u
    have hu : (u : ℝ) * b ∈ Icc 0 b :=
      ⟨mul_nonneg u.property.1 hb, mul_le_of_le_one_left hb u.property.2⟩
    rw [hparam u]
    simpa only [mul_assoc] using (hsegment ((u : ℝ) * b) hu).2
  have hyclimb : U.U y ≤ U.U x + 193 * N.r / 1024 :=
    (hsegment b ⟨hb, le_rfl⟩).2
  refine ⟨b, t, hb, hquad, hyt, ht, γ, γ₀, hparam, fun u _ => hγ u, ?_⟩
  intro u
  have hu : (γ₀.trans γ) u ∈ range γ₀ ∪ range γ := by
    rw [← Path.trans_range]
    exact mem_range_self u
  rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩
  · rw [← hw]
    exact (hγ₀ w).trans (le_add_of_nonneg_right hη8.le)
  · rw [← hw]
    exact ((hγ w).2.trans htη).le.trans (add_le_add hyclimb le_rfl)

/-- A fixed uniform mesh about a signed path retains strict potential margins and
has successive centers within half the common radius in every coordinate. -/
theorem cube_mesh_for_signed_path {d : ℕ} (U : MorsePotential d) (x y : Point d)
    (r η : ℝ) (hη : 0 < η) (γ : Path x y)
    (hpath : ∀ t, U.U (γ t) ≤ U.U x + 193 * r / 1024 + η / 8) :
    ∃ (Q : Poisson.CubeChain d) (a : ℝ), 0 < a ∧
      (Q.cube 0).center = x ∧ (Q.cube (Fin.last Q.length)).center = y ∧
      (∀ i, (Q.cube i).radius = a) ∧
      (∀ i : Fin Q.length, ∀ j : Fin d,
        |(Q.cube i.castSucc).center j - (Q.cube i.succ).center j| ≤ a / 2) ∧
      U.U x - η / 2 < sInf (U.U '' (Q.cube 0).set) ∧
      sSup (U.U '' Q.set) < U.U x + 193 * r / 1024 + η / 2 := by
  let O := {z : Point d | U.U z < U.U x + 193 * r / 1024 + η / 4}
  have hO : IsOpen O := isOpen_lt U.smooth.continuous continuous_const
  have hγ : range γ ⊆ O := by
    rintro z ⟨t, rfl⟩
    exact lt_of_le_of_lt (hpath t) (by linarith only [hη])
  obtain ⟨δ, hδ, htube⟩ :=
    (isCompact_range γ.continuous).exists_cthickening_subset_open hO hγ
  have hlow : {z | U.U x - η / 4 < U.U z} ∈ nhds x :=
    (isOpen_lt continuous_const U.smooth.continuous).mem_nhds (by
      change U.U x - η / 4 < U.U x
      linarith only [hη])
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlow
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  let a := ρ / ((d : ℝ) + 1)
  have ha : 0 < a := by positivity
  have hda : ((d : ℝ) + 1) * a = ρ := by
    dsimp only [a]
    field_simp
  have hsmall (c : Point d) :
      (⟨c, a, ha⟩ : Poisson.Cube d).set ⊆ closedBall c ρ := by
    simpa only [hda] using Poisson.cube_subset_closedBall (⟨c, a, ha⟩ : Poisson.Cube d)
  -- Uniform continuity fixes the finite subdivision before any noise is chosen.
  obtain ⟨τ, hτ, hmesh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (a / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hτ
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  let t (i : Fin (N + 1)) : unitInterval := unitInterval.arcPoint N i.val 0
  let c (i : Fin (N + 1)) : Poisson.Cube d := ⟨γ (t i), a, ha⟩
  have hfirst : (c 0).center = x := by
    simpa only [c, t, Fin.val_zero, unitInterval.arcPoint_zero_zero] using γ.source
  have hlast : (c (Fin.last N)).center = y := by
    simpa only [c, t, Fin.val_last, unitInterval.arcPoint_self_zero hN] using γ.target
  have hstep (i : Fin N) : dist (c i.castSucc).center (c i.succ).center < a / 2 := by
    apply hmesh
    change dist (unitInterval.arcPoint N i.val 0)
      (unitInterval.arcPoint N (i.val + 1) 0) < τ
    rw [← unitInterval.arcPoint_one N i.val, Subtype.dist_eq, Real.dist_eq,
      unitInterval.coe_arcPoint i.isLt, unitInterval.coe_arcPoint i.isLt,
      Set.Icc.coe_zero, Set.Icc.coe_one, add_zero, ← sub_div]
    rw [show (i.val : ℝ) - (i.val + 1) = -1 by ring, neg_div, abs_neg,
      abs_of_pos (by positivity)]
    simpa only [N, Nat.cast_add, Nat.cast_one] using hn
  have hoverlap (i : Fin N) :
      0 < volume ((c i.castSucc).set ∩ (c i.succ).set) := by
    apply ((Poisson.cube_isOpen _).inter (Poisson.cube_isOpen _)).measure_pos volume
    refine ⟨(c i.succ).center, Poisson.ball_subset_cube _ ?_,
      Poisson.ball_subset_cube _ (mem_ball_self ha)⟩
    apply mem_ball.mpr
    rw [dist_comm]
    exact (hstep i).trans (by linarith only [ha])
  let Q : Poisson.CubeChain d := ⟨N, c, hoverlap⟩
  have hx : x ∈ (Q.cube 0).set := by
    rw [← hfirst]
    exact Poisson.ball_subset_cube _ (mem_ball_self ha)
  refine ⟨Q, a, ha, hfirst, hlast, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i j
    have hj := PiLp.norm_apply_le ((c i.castSucc).center - (c i.succ).center) j
    have hd := hstep i
    rw [dist_eq_norm] at hd
    have hj' : |(c i.castSucc).center j - (c i.succ).center j| ≤
        ‖(c i.castSucc).center - (c i.succ).center‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using hj
    exact hj'.trans hd.le
  · have hinf : U.U x - η / 4 ≤ sInf (U.U '' (Q.cube 0).set) := by
      refine le_csInf ⟨U.U x, x, hx, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hsmall (c 0).center hz
      rw [hfirst] at hz'
      exact (hball (closedBall_subset_closedBall (min_le_right δ ε) hz')).le
    exact lt_of_lt_of_le (by linarith only [hη]) hinf
  · have hsup : sSup (U.U '' Q.set) ≤ U.U x + 193 * r / 1024 + η / 4 := by
      refine csSup_le ⟨U.U x, x, mem_iUnion.mpr ⟨0, hx⟩, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      have hz' := hsmall (γ (t i)) hi
      exact (htube ((closedBall_subset_cthickening (mem_range_self (t i)) δ)
        (closedBall_subset_closedBall (min_le_left δ ε) hz'))).le
    exact lt_of_le_of_lt hsup (by linarith only [hη])

-- The conclusion only uses the signed cluster through the choice of terminal minimum.
set_option linter.unusedVariables false in
/-- Each signed half of the cutoff strip has a finite cover by first cubes of
fixed chains ending at the chosen minimum, with uniform chain bounds. -/
theorem finite_signed_strip_mesh_cover {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes z) χ)
    (vneg vpos : Set (Point d)) (he : SeparatingEdge U z.val vneg vpos) (s : Bool)
    (m : Minimum U) (hm : m.val ∈ if s then vpos else vneg)
    (η : ℝ) (hη : 0 < η) :
    let a := separatingSaddlePoint z
    let N := B.boxes z
    let sgn : ℝ := if s then 1 else -1
    let Zs := cutoffStrip χ ∩ {x | 0 ≤ sgn * boxAxisCoordinate a x}
    let v := if s then vpos else vneg
    ∃ (n : ℕ) (Q : Fin n → Poisson.CubeChain d) (x : Fin n → Point d) (ℓ ω : ℝ) (J : ℕ),
      0 < ℓ ∧ 0 < ω ∧ Zs ⊆ ⋃ i, ((Q i).cube 0).set ∧
      ∀ i, x i ∈ Zs ∧ ((Q i).cube 0).center = x i ∧
        ((Q i).cube (Fin.last (Q i).length)).center = m.val ∧
        U.U (x i) - η / 2 < sInf (U.U '' ((Q i).cube 0).set) ∧
        sSup (U.U '' (Q i).set) < U.U (x i) + 193 * N.r / 1024 + η / 2 ∧
        (Q i).length ≤ J ∧ (∀ j, 2 * ((Q i).cube j).radius ≤ ℓ) ∧
        ∀ j : Fin (Q i).length,
          ω ≤ (volume (((Q i).cube j.castSucc).set ∩ ((Q i).cube j.succ).set)).toReal := by
  classical
  intro a N sgn Zs v
  have haxis : Continuous (boxAxisCoordinate a) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hcompact : IsCompact Zs :=
    (hierarchy_cutoff_transition_strips B z χ hχ).1.inter_right
      (isClosed_le continuous_const (haxis.const_mul sgn))
  have hm' : m.val ∈ v := hm
  have hpath (p : Zs) : ∃ γ : Path (p : Point d) m.val,
      ∀ t, U.U (γ t) ≤ U.U p + 193 * N.r / 1024 + η / 8 := by
    obtain ⟨_, _, _, _, _, _, γ, γ₀, _, _, hγ⟩ :=
      signed_box_exit_continue B z χ hχ vneg vpos he s m hm' η hη p p.property
    exact ⟨γ₀.trans γ, hγ⟩
  choose γ hγ using hpath
  choose chain radius _ hfirst hlast hradius _ hinf hsup using
    fun p : Zs => cube_mesh_for_signed_path U p m.val N.r η hη (γ p) (hγ p)
  let firstCube (p : Zs) := ((chain p).cube 0).set
  obtain ⟨cover, hcover⟩ := hcompact.elim_finite_subcover firstCube
    (fun p => Poisson.cube_isOpen ((chain p).cube 0)) (fun p hp => by
      let c := (chain ⟨p, hp⟩).cube 0
      refine mem_iUnion.mpr ⟨⟨p, hp⟩, Poisson.ball_subset_cube c ?_⟩
      have hc : c.center = p := hfirst ⟨p, hp⟩
      rw [← hc]
      exact mem_ball_self c.radius_pos)
  let index (i : Fin cover.card) : Zs := (cover.equivFin.symm i).val
  let Q (i : Fin cover.card) := chain (index i)
  obtain ⟨J, hJ⟩ := Finite.exists_le (fun i => (Q i).length)
  obtain ⟨ℓ₀, hℓ₀⟩ := Finite.exists_le (fun i => 2 * radius (index i))
  let overlapVolume (k : Σ i : Fin cover.card, Fin (Q i).length) : ℝ :=
    (volume (((Q k.1).cube k.2.castSucc).set ∩ ((Q k.1).cube k.2.succ).set)).toReal
  have hoverlap (k) : 0 < overlapVolume k := by
    apply ENNReal.toReal_pos ((Q k.1).overlap k.2).ne'
    exact ((measure_mono inter_subset_left).trans_lt
      ((isCompact_closedBall _ _).isBounded.subset
        (Poisson.cube_subset_closedBall _)).measure_lt_top).ne
  obtain ⟨ω, hω, hωle⟩ := (Set.finite_singleton (0 : ℝ)).exists_between'
    (Set.finite_range overlapVolume) (by
      rintro _ rfl _ ⟨k, rfl⟩
      exact hoverlap k)
  refine ⟨cover.card, Q, fun i => (index i).val, max 1 ℓ₀, ω, J,
    zero_lt_one.trans_le (le_max_left _ _), hω 0 rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hcover hp)
    let i := cover.equivFin ⟨q, hq⟩
    have hi : index i = q := congrArg Subtype.val (cover.equivFin.symm_apply_apply ⟨q, hq⟩)
    exact mem_iUnion.mpr ⟨i, show p ∈ firstCube (index i) by rwa [hi]⟩
  · intro i
    refine ⟨(index i).property, hfirst _, hlast _, hinf _, hsup _, hJ i, ?_, ?_⟩
    · intro j
      change 2 * ((chain (index i)).cube j).radius ≤ max 1 ℓ₀
      rw [hradius]
      exact (hℓ₀ i).trans (le_max_right _ _)
    · intro j
      exact (hωle _ (mem_range_self (⟨i, j⟩ : Σ i, Fin (Q i).length))).le

/-- Appending the shrinking minimum cube gives the sharp small-noise chain bound
with the Lebesgue average on that cube as reference. -/
theorem append_shrinking_cube_estimate {d : ℕ} {U : MorsePotential d}
    (m : Minimum U) (Q : Poisson.CubeChain d)
    (ht : (Q.cube (Fin.last Q.length)).center = m.val) (ulo uhi : ℝ)
    (hlo : ∀ x ∈ (Q.cube 0).set, ulo ≤ U.U x)
    (hhi : ∀ x ∈ Q.set, U.U x ≤ uhi) (L : ℝ) (hL : 0 < L) :
    ∃ C ω ℓ δ : ℝ, 0 < C ∧ 0 < ω ∧ 0 < ℓ ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∃ R : Poisson.CubeChain d,
        ∃ hlen : R.length = Q.length + 1,
          (∀ j : Fin (Q.length + 1), R.cube ⟨j.val, by omega⟩ = Q.cube j) ∧
          R.cube (Fin.last R.length) = minimumCube m L hL ε ∧
          (minimumCube m L hL ε).set ⊆ (Q.cube (Fin.last Q.length)).set ∧
          (volume ((minimumCube m L hL ε).set ∩ (Q.cube (Fin.last Q.length)).set)).toReal =
            (2 * L * Real.sqrt (ε : ℝ)) ^ d ∧
          (∀ j, 2 * (R.cube j).radius ≤ ℓ) ∧
          (∀ j : Fin R.length, ω * (ε : ℝ) ^ ((d : ℝ) / 2) ≤
            (volume ((R.cube j.castSucc).set ∩ (R.cube j.succ).set)).toReal) ∧
          ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
            (∫ x in (Q.cube 0).set, (f x - minimumAverages (U := U) L hL ε f m) ^ 2
              ∂gibbs U.U ε) ≤ C * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) *
                Real.exp ((uhi - ulo) / ε) * gibbsEnergyOn U.U ε R.set g g := by
  let T := Q.cube (Fin.last Q.length)
  let t := T.radius / L
  have htpos : 0 < t := div_pos T.radius_pos hL
  let overlapVolume (j : Fin Q.length) :=
    (volume ((Q.cube j.castSucc).set ∩ (Q.cube j.succ).set)).toReal
  have hoverlap (j : Fin Q.length) : 0 < overlapVolume j := by
    apply ENNReal.toReal_pos (Q.overlap j).ne'
    exact ((measure_mono inter_subset_left).trans_lt
      (isBounded_closedBall.subset (Poisson.cube_subset_closedBall _)).measure_lt_top).ne
  obtain ⟨ω₀, hω₀, hω₀le⟩ := (Set.finite_singleton (0 : ℝ)).exists_between'
    (Set.finite_range overlapVolume) (by
      rintro _ rfl _ ⟨j, rfl⟩
      exact hoverlap j)
  let ω := min ω₀ ((2 * L) ^ d)
  have hω : 0 < ω := lt_min (hω₀ 0 rfl) (by positivity)
  obtain ⟨ℓ₀, hℓ₀⟩ := Finite.exists_le (fun j => 2 * (Q.cube j).radius)
  let ℓ := max 1 ℓ₀
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (le_max_left _ _)
  let n : ℝ := ((Q.length + 1 : ℕ) : ℝ)
  let A := (n + 1) * ((d : ℝ) * ℓ ^ 2)
  let B := 4 * n * ℓ ^ d
  let C := A * (1 + B / ω)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr U.dim_pos
  have hA : 0 < A := by dsimp only [A, n]; positivity
  have hB : 0 ≤ B := by dsimp only [B, n]; positivity
  refine ⟨C, ω, ℓ, min 1 (t ^ 2), mul_pos hA (by positivity), hω, hℓ,
    lt_min zero_lt_one (sq_pos_of_pos htpos), min_le_left _ _, ?_⟩
  intro ε hε
  have hεpos := ε.property.1
  let c := minimumCube m L hL ε
  have hrad : c.radius ≤ T.radius := by
    have hsqrt := Real.sqrt_le_iff.mpr ⟨htpos.le, hε.trans (min_le_right _ _)⟩
    change L * Real.sqrt (ε : ℝ) ≤ T.radius
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp hsqrt
  have hc : c.set ⊆ T.set := by
    intro x hx i
    have hcenter : T.center = c.center := ht
    rw [hcenter]
    exact (hx i).trans_le hrad
  have hvol : (volume c.set).toReal = (2 * L * Real.sqrt (ε : ℝ)) ^ d := by
    have hball : c.set = WithLp.ofLp ⁻¹' ball (WithLp.ofLp c.center) c.radius := by
      ext x
      simp only [Poisson.Cube.set, mem_ofPred_eq, mem_preimage, mem_ball,
        dist_pi_lt_iff c.radius_pos, Real.dist_eq]
    rw [hball, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      measurableSet_ball.nullMeasurableSet,
      Real.volume_pi_ball _ c.radius_pos, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg two_pos.le c.radius_pos.le) d)]
    change (2 * (L * Real.sqrt (ε : ℝ))) ^ d = _
    rw [← mul_assoc]
  let p := (ε : ℝ) ^ ((d : ℝ) / 2)
  have hp : 0 < p := Real.rpow_pos_of_pos hεpos _
  have hp₁ : p ≤ 1 := Real.rpow_le_one hεpos.le ε.property.2 (by positivity)
  have hvolScale : (volume c.set).toReal = (2 * L) ^ d * p := by
    rw [hvol, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((ε : ℝ) ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul hεpos.le, show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
  -- Append the shrinking cube to the fixed chain, keeping its length in the index type.
  let cubes : Fin (Q.length + 1 + 1) → Poisson.Cube d :=
    Fin.snoc (α := fun _ => Poisson.Cube d) Q.cube c
  have hover (j : Fin (Q.length + 1)) :
      ω * p ≤ (volume ((cubes j.castSucc).set ∩ (cubes j.succ).set)).toReal := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [cubes, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      change ω * p ≤ (volume (T.set ∩ c.set)).toReal
      rw [inter_eq_right.mpr hc, hvolScale]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
    · simpa only [cubes, Fin.snoc_castSucc, ← Fin.castSucc_succ] using
        calc
          ω * p ≤ ω := mul_le_of_le_one_right hω.le hp₁
          _ ≤ ω₀ := min_le_left _ _
          _ ≤ overlapVolume i := (hω₀le _ (mem_range_self i)).le
  let R : Poisson.CubeChain d := ⟨Q.length + 1, cubes, fun j =>
    (ENNReal.toReal_pos_iff.mp ((mul_pos hω hp).trans_le (hover j))).1⟩
  have hprefix (j : Fin (Q.length + 1)) : R.cube j.castSucc = Q.cube j :=
    Fin.snoc_castSucc (α := fun _ => Poisson.Cube d) c Q.cube j
  have hfirst : R.cube 0 = Q.cube 0 := hprefix 0
  have hlast : R.cube (Fin.last R.length) = c :=
    Fin.snoc_last (α := fun _ => Poisson.Cube d) c Q.cube
  have hside (j : Fin R.length.succ) : 2 * (R.cube j).radius ≤ ℓ := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast]
      exact (mul_le_mul_of_nonneg_left hrad two_pos.le).trans
        ((hℓ₀ (Fin.last Q.length)).trans (le_max_right _ _))
    · rw [hprefix]
      exact (hℓ₀ i).trans (le_max_right _ _)
  have hset : R.set ⊆ Q.set := by
    apply iUnion_subset
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast]
      exact hc.trans (subset_iUnion (fun i => (Q.cube i).set) (Fin.last Q.length))
    · rw [hprefix]
      exact subset_iUnion (fun i => (Q.cube i).set) i
  refine ⟨R, rfl, hprefix, hlast, hc, ?_, hside, hover, ?_⟩
  · rw [inter_eq_left.mpr hc]
    exact hvol
  intro f g hf
  have hfirstNonempty : (R.cube 0).set.Nonempty :=
    ⟨_, Poisson.ball_subset_cube _ (mem_ball_self (R.cube 0).radius_pos)⟩
  have hlow : ulo ≤ sInf (U.U '' (R.cube 0).set) :=
    le_csInf (hfirstNonempty.image _) (by rwa [hfirst, forall_mem_image])
  have hhigh : sSup (U.U '' R.set) ≤ uhi :=
    csSup_le ((hfirstNonempty.mono (subset_iUnion (fun i => (R.cube i).set) 0)).image _)
      (forall_mem_image.mpr fun x hx => hhi x (hset hx))
  have hexp : Real.exp ((sSup (U.U '' R.set) - sInf (U.U '' (R.cube 0).set)) / ε) ≤
      Real.exp ((uhi - ulo) / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub hhigh hlow) hεpos.le)
  have henergy : 0 ≤ gibbsEnergyOn U.U ε R.set g g := by
    simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
    exact mul_nonneg hεpos.le (integral_nonneg fun _ => sq_nonneg _)
  have hfactor : 1 + B / (ω * p) ≤ (1 + B / ω) * p⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (B / ω), add_mul, one_mul]
    exact add_le_add ((one_le_inv₀ hp).mpr hp₁) le_rfl
  have hconstant : A * (1 + B / (ω * p)) * (ε : ℝ)⁻¹ ≤
      C * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) := by
    calc
      _ ≤ A * ((1 + B / ω) * p⁻¹) * (ε : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hA.le) (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hεpos, Real.rpow_neg_one, Real.rpow_neg hεpos.le]
        change A * ((1 + B / ω) * p⁻¹) * (ε : ℝ)⁻¹ = C * ((ε : ℝ)⁻¹ * p⁻¹)
        dsimp only [C]
        ring
  have hsharp := Spectral.weighted_cube_chain_sharp U.dim_pos R ℓ (ω * p) hside
    (mul_pos hω hp) hover U.U U.smooth.continuous f g
    (weightedPair_volumeLocalH1 U ε f g hf).2 ε hεpos
  dsimp only at hsharp
  rw [hfirst, hlast] at hsharp
  have hbound :
      (∫ x in (Q.cube 0).set,
        (f x - minimumAverages (U := U) L hL ε f m) ^ 2 ∂gibbs U.U ε) ≤
      A * (1 + B / (ω * p)) * (ε : ℝ)⁻¹ *
        Real.exp ((sSup (U.U '' R.set) - sInf (U.U '' (R.cube 0).set)) / ε) *
          gibbsEnergyOn U.U ε R.set g g := by
    have hgeom : (n + 1) * ((1 + B / (ω * p)) * (d : ℝ) * ℓ ^ 2) =
        A * (1 + B / (ω * p)) := by
      dsimp only [A]
      ring
    rw [hfirst, ← hgeom]
    simpa only [minimumAverages, gibbsEnergyOn, real_inner_self_eq_norm_sq, gibbs, gibbsDensity]
      using hsharp
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ henergy)
  exact mul_le_mul hconstant hexp (Real.exp_pos _).le (by positivity)

/-- The two finite chain covers control the squared deviation from the signed minimum
averages on the cutoff strip. The dividing plane is Gibbs-null. -/
theorem integrate_signed_strip_halves {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes z) χ)
    (vneg vpos : Set (Point d)) (he : SeparatingEdge U z.val vneg vpos)
    (mneg mpos : Minimum U) (hmneg : mneg.val ∈ vneg) (hmpos : mpos.val ∈ vpos)
    (L : ℝ) (hL : 0 < L) (η : ℝ) (hη : 0 < η) :
    let a := separatingSaddlePoint z
    let N := B.boxes z
    let Z := cutoffStrip χ
    let side := fun x => if 0 < boxAxisCoordinate a x then mpos else mneg
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      (∀ᵐ x ∂gibbs U.U ε, boxAxisCoordinate a x ≠ 0) ∧
      ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
        (∫ x in Z, (f x - minimumAverages (U := U) L hL ε f (side x)) ^ 2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) * Real.exp ((193 * N.r / 1024 + η) / ε) *
            gibbsEnergy U.U ε g g := by
  classical
  intro a N Z side
  let F (ε : Noise) (f : Point d → ℝ) (m : Minimum U) (x : Point d) :=
    (f x - minimumAverages (U := U) L hL ε f m) ^ 2
  let K (ε : Noise) (g : Point d → Point d) :=
    (ε : ℝ) ^ (-1 - (d : ℝ) / 2) * Real.exp ((193 * N.r / 1024 + η) / ε) *
      gibbsEnergy U.U ε g g
  have hF (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d)
      (hf : MemWeightedH1 U.U ε f g) (m : Minimum U) : Integrable (F ε f m) (gibbs U.U ε) := by
    let : IsFiniteMeasure (gibbs U.U ε) := Analytic.isFiniteMeasure_gibbs U ε
    exact (hf.2.1.sub (memLp_const _)).integrable_sq
  have hhalf (s : Bool) (m : Minimum U) (hm : m.val ∈ if s then vpos else vneg) :
      ∃ C δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (ε : Noise), (ε : ℝ) ≤ δ →
        ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
          ∀ P ⊆ Z ∩ {x | 0 ≤ (if s then 1 else -1) * boxAxisCoordinate a x},
            (∫ x in P, F ε f m x ∂gibbs U.U ε) ≤ C * K ε g := by
    obtain ⟨n, Q, x, _, _, _, _, _, hcover, hQ⟩ :=
      finite_signed_strip_mesh_cover B z χ hχ vneg vpos he s m hm η hη
    have hchain (i : Fin n) : ∃ C δ : ℝ, 0 < δ ∧
        ∀ (ε : Noise), (ε : ℝ) ≤ δ →
          ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
            (∫ y in ((Q i).cube 0).set, F ε f m y ∂gibbs U.U ε) ≤ C * K ε g := by
      let D := 193 * N.r / 1024
      let lo := U.U (x i) - η / 2
      let hi := U.U (x i) + D + η / 2
      let enclosingBall (j : Fin ((Q i).length + 1)) :=
        closedBall ((Q i).cube j).center (((d : ℝ) + 1) * ((Q i).cube j).radius)
      have hsub (j) : ((Q i).cube j).set ⊆ enclosingBall j := Poisson.cube_subset_closedBall _
      have hcompact (j) : IsCompact (enclosingBall j) := isCompact_closedBall _ _
      have hlo : ∀ y ∈ ((Q i).cube 0).set, lo ≤ U.U y := by
        intro y hy
        exact (hQ i).2.2.2.1.le.trans (csInf_le
          (((hcompact 0).image U.smooth.continuous).bddBelow.mono (image_mono (hsub 0)))
          (mem_image_of_mem _ hy))
      have hhi : ∀ y ∈ (Q i).set, U.U y ≤ hi := by
        intro y hy
        have hb := ((isCompact_iUnion hcompact).image U.smooth.continuous).bddAbove.mono
          (image_mono (iUnion_mono hsub))
        exact (le_csSup hb (mem_image_of_mem _ hy)).trans (hQ i).2.2.2.2.1.le
      obtain ⟨C, _, _, δ, hC, _, _, hδ, _, hR⟩ :=
        append_shrinking_cube_estimate m (Q i) (hQ i).2.2.1 lo hi hlo hhi L hL
      refine ⟨C, δ, hδ, fun ε hε f g hf => ?_⟩
      obtain ⟨R, _, _, _, _, _, _, _, hbound⟩ := hR ε hε
      have henergy : gibbsEnergyOn U.U ε R.set g g ≤ gibbsEnergy U.U ε g g := by
        simp only [gibbsEnergyOn, gibbsEnergy, real_inner_self_eq_norm_sq]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf.2.2.norm.integrable_sq
          (ae_of_all _ fun _ => sq_nonneg _)) ε.property.1.le
      have hosc : hi - lo = D + η := by dsimp only [hi, lo]; ring
      have hb := hbound f g hf
      rw [hosc] at hb
      refine hb.trans ?_
      simp only [K, D, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left henergy
        (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ε.property.1.le _)) (Real.exp_nonneg _))
    choose C δ hδ hbound using hchain
    obtain ⟨t, ht, htδ⟩ := (Set.finite_singleton (0 : ℝ)).exists_between'
      (Set.finite_range δ) (by rintro _ rfl _ ⟨i, rfl⟩; exact hδ i)
    -- Include `1` in the noise window even when the half-strip is empty.
    refine ⟨∑ i, C i, min 1 t, lt_min one_pos (ht 0 rfl), min_le_left _ _, ?_⟩
    intro ε hε f g hf P hP
    let μ := gibbs U.U ε
    let O (i : Fin n) := ((Q i).cube 0).set
    have hmeasure : μ.restrict P ≤ ∑ i, μ.restrict (O i) := by
      rw [← Measure.sum_fintype]
      exact (Measure.restrict_mono (hP.trans hcover) le_rfl).trans Measure.restrict_iUnion_le
    have hFO : ∀ i ∈ Finset.univ, Integrable (F ε f m) (μ.restrict (O i)) :=
      fun _ _ => (hF ε f g hf m).integrableOn
    calc
      _ ≤ ∫ y, F ε f m y ∂(∑ i, μ.restrict (O i)) :=
        integral_mono_measure hmeasure (ae_of_all _ fun _ => sq_nonneg _)
          (integrable_finsetSum_measure.mpr hFO)
      _ = ∑ i, ∫ y in O i, F ε f m y ∂μ := integral_finsetSum_measure hFO
      _ ≤ ∑ i, C i * K ε g := Finset.sum_le_sum fun i _ =>
        hbound i ε ((hε.trans (min_le_right _ _)).trans (htδ _ (mem_range_self i)).le) f g hf
      _ = _ := Finset.sum_mul .. |>.symm
  -- The open positive half and its complement choose the two averages pointwise.
  have hpos : mpos.val ∈ if true then vpos else vneg := hmpos
  have hneg : mneg.val ∈ if false then vpos else vneg := hmneg
  obtain ⟨Cp, δp, hδp, hδp₁, hp⟩ := hhalf true mpos hpos
  obtain ⟨Cm, δm, hδm, _, hm⟩ := hhalf false mneg hneg
  refine ⟨max 1 (Cp + Cm), min δp δm, zero_lt_one.trans_le (le_max_left _ _),
    lt_min hδp hδm, (min_le_left _ _).trans hδp₁, fun ε hε => ⟨?_, ?_⟩⟩
  · apply ((weighted_ae_and_pinned_representatives U ε Z).1 _).2
    have haxis := norm_ne_zero_iff.mp ((saddle_geometry_spec a).1.trans_ne one_ne_zero)
    rw [ae_iff]
    simpa only [not_not, boxAxisCoordinate, inner_sub_left, sub_eq_zero] using
      Measure.addHaar_setOf_inner_eq volume haxis ⟪a.val, (saddleGeometry a).1⟫
  · intro f g hf
    let μ := gibbs U.U ε
    let P := {x | 0 < boxAxisCoordinate a x}
    have hP : MeasurableSet P := (isOpen_lt continuous_const
      ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
    have hsplit : (fun x => (f x - minimumAverages (U := U) L hL ε f (side x)) ^ 2) =
        P.piecewise (F ε f mpos) (F ε f mneg) := by
      funext x
      by_cases hx : 0 < boxAxisCoordinate a x
      · simp only [P, F, side, Set.piecewise, mem_ofPred_eq, ite_eq_left hx]
      · simp only [P, F, side, Set.piecewise, mem_ofPred_eq, ite_eq_right hx]
    have hbp := hp ε (hε.trans (min_le_left _ _)) f g hf (P ∩ Z) (by
      rintro x ⟨hx, hxZ⟩
      change 0 < boxAxisCoordinate a x at hx
      refine ⟨hxZ, ?_⟩
      change 0 ≤ 1 * boxAxisCoordinate a x
      simpa only [one_mul] using hx.le)
    have hbm := hm ε (hε.trans (min_le_right _ _)) f g hf (Pᶜ ∩ Z) (by
      rintro x ⟨hx, hxZ⟩
      change ¬0 < boxAxisCoordinate a x at hx
      refine ⟨hxZ, ?_⟩
      change 0 ≤ (-1) * boxAxisCoordinate a x
      simpa only [neg_one_mul, neg_nonneg] using le_of_not_gt hx)
    have hK : 0 ≤ K ε g :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _))
        (Spectral.gibbsEnergy_self_nonneg U ε g)
    change (∫ x in Z, (fun x => (f x - minimumAverages (U := U) L hL ε f (side x)) ^ 2) x
      ∂μ) ≤ _
    rw [hsplit, integral_piecewise hP ((hF ε f g hf mpos).mono_measure
      Measure.restrict_le_self).integrableOn ((hF ε f g hf mneg).mono_measure
      Measure.restrict_le_self).integrableOn, Measure.restrict_restrict hP,
      Measure.restrict_restrict hP.compl]
    rw [show max 1 (Cp + Cm) * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) *
        Real.exp ((193 * N.r / 1024 + η) / ε) * gibbsEnergy U.U ε g g =
        max 1 (Cp + Cm) * K ε g by simp only [K, mul_assoc]]
    exact (add_le_add hbp hbm).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hK)

/-- The cutoff strip is controlled by the original signed minimum averages, with
the prescribed box climb and any fixed positive slack. -/
theorem box_strip_chain_estimate {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes z) χ)
    (vneg vpos : Set (Point d)) (he : SeparatingEdge U z.val vneg vpos)
    (mneg mpos : Minimum U) (hmneg : mneg.val ∈ vneg) (hmpos : mpos.val ∈ vpos)
    (L : ℝ) (hL : 0 < L) (η : ℝ) (hη : 0 < η) :
    let a := separatingSaddlePoint z
    let N := B.boxes z
    let Z := cutoffStrip χ
    let side := fun x => if 0 < boxAxisCoordinate a x then mpos else mneg
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
        (∫ x in Z, (f x - minimumAverages (U := U) L hL ε f (side x)) ^ 2 ∂gibbs U.U ε) ≤
          C * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) * Real.exp ((193 * N.r / 1024 + η) / ε) *
            gibbsEnergy U.U ε g g := by
  intro a N Z side
  obtain ⟨C, δ, hC, hδ, hδ₁, hbound⟩ :=
    integrate_signed_strip_halves B z χ hχ vneg vpos he mneg mpos hmneg hmpos L hL η hη
  exact ⟨C, δ, hC, hδ, hδ₁, fun ε hε => (hbound ε hε).2⟩

end EyringKramer.Multiwell.Hierarchy
