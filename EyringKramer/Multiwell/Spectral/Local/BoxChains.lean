/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Interfaces.Anchors
public import EyringKramer.Multiwell.Spectral.Local.Objects
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Local.CollarRates
import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Comparison.CollarIncidence
import EyringKramer.Multiwell.Geometry.BoxGeometry
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import EyringKramer.Multiwell.Spectral.Local.CubeChainEnergy
import EyringKramer.Multiwell.Spectral.Local.PathChains
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Subpath
import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Box climb and side anchor -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
variable {A : MinimumBalls L} {h : ℝ}

open Classical in
/-- The bound `193 * B.r / 1024` on the potential climb from a point on the topological
support of the cutoff gradient to its signed incident face. The sign is `±1` and its
product with the point's oriented coordinate is nonnegative. -/
def boxClimb {z : HeightSaddle L} (B : SaddleBox z) : ℝ := 193 * B.r / 1024

open Classical in
/-- The anchor value on the oriented side; its value on the null middle plane is immaterial. -/
def sideAnchor (G : ClusterGraph L)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    {η : ℝ} (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val η)
    (e : ↥G.E) (f : Point d → ℝ) (x : Point d) : ℝ :=
  if 0 < orientedCoordinate G e.val x then
    EyringKramer.Multiwell.Comparison.referenceMean
      (Q ⟨G.head e.val, (G.endpoints_mem e.val e.property).2⟩).cube.set f
  else EyringKramer.Multiwell.Comparison.referenceMean
    (Q ⟨G.tail e.val, (G.endpoints_mem e.val e.property).1⟩).cube.set f

/-- The box climb, its collar gap, and the oriented side-anchor conventions. -/
theorem box_chain_data_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (χ : Point d → ℝ) (e : ↥G.E) (f : Point d → ℝ) :
    boxClimb (N.box e.val) = 193 * (N.box e.val).r / 1024 ∧
      collarRate (N.box e.val) - boxClimb (N.box e.val) =
        53 * (N.box e.val).r / 2048 ∧
      volume {x : Point d | orientedCoordinate G e.val x = 0} = 0 ∧
      (∀ x, sideAnchor G ref Q e f x =
        if 0 < orientedCoordinate G e.val x then
          EyringKramer.Multiwell.Comparison.referenceMean
            (Q ⟨G.head e.val, (G.endpoints_mem e.val e.property).2⟩).cube.set f
        else EyringKramer.Multiwell.Comparison.referenceMean
          (Q ⟨G.tail e.val, (G.endpoints_mem e.val e.property).1⟩).cube.set f) ∧
      tsupport (gradient χ) = closure (Function.support (gradient χ)) := by
  refine ⟨rfl, ?_, ?_, fun _ => rfl, rfl⟩
  · rw [(collar_rates_spec N).1 e.val |>.1]
    unfold boxClimb
    ring
  · have ho : (G.orientation e.val).val ≠ 0 := by
      rcases (G.orientation e.val).property with h | h <;> rw [h] <;> norm_num
    have haxis : e.val.axis ≠ 0 := norm_ne_zero_iff.mp (by
      rw [e.val.axis_spec.2.1]
      norm_num)
    have hplane : {x : Point d | orientedCoordinate G e.val x = 0} =
        {x : Point d | ⟪x, e.val.axis⟫ = ⟪e.val.val, e.val.axis⟫} := by
      ext x
      simp only [mem_ofPred_eq, orientedCoordinate, mul_eq_zero, ho, false_or,
        inner_sub_left, sub_eq_zero]
    rw [hplane]
    exact Measure.addHaar_setOf_inner_eq volume haxis _

/-- The derivative support lies in the two closed transition strips and has the slab gap. -/
theorem box_chain_support {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∀ e : ↥G.E, let z := e.val; let B := N.box z; let S := tsupport (gradient (χ z));
      IsCompact S ∧ S ⊆ B.domain ∧
      S ⊆ ({x | 2 * B.r ≤ (saddleQuadratics z x).1 ∧
        (saddleQuadratics z x).1 ≤ 3 * B.r ∧ (saddleQuadratics z x).2 ≤ 3 * B.r / 4} ∪
        {x | (saddleQuadratics z x).1 ≤ 3 * B.r ∧ B.r / 2 ≤ (saddleQuadratics z x).2 ∧
          (saddleQuadratics z x).2 ≤ 3 * B.r / 4}) ∧
      S ⊆ LocalSaddle.innerCollar B ∧ LocalSaddle.innerCollar B ⊆ LocalSaddle.collar B ∧
      (∀ x ∈ S, (saddleQuadratics z x).1 < B.r / 256 →
        L.H + 887 * B.r / 2048 ≤ U.U x) := by
  intro e
  let z := e.val
  let B := N.box z
  have hχ := _hχ z
  have hr := B.radius_pos
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  have hgrad : tsupport (gradient (χ z)) ⊆ tsupport (χ z) := by
    simpa only [TauCeti.iteratedGradientChain_zero] using
      TauCeti.tsupport_iteratedGradientChain_subset (χ z) 0
  have hupper : tsupport (χ z) ⊆ {x | (saddleQuadratics z x).1 ≤ 3 * B.r ∧
      (saddleQuadratics z x).2 ≤ 3 * B.r / 4} := by
    apply closure_minimal ?_ ((isClosed_le hQ.fst continuous_const).inter
      (isClosed_le hQ.snd continuous_const))
    intro x hx
    exact ⟨le_of_not_gt fun hg => hx (hχ.2.2.2.2.2.1 x (Or.inl hg.le)),
      le_of_not_gt fun hj => hx (hχ.2.2.2.2.2.1 x (Or.inr hj.le))⟩
  have hinner := EyringKramer.Multiwell.Comparison.cutoff_gradient_support B (χ z) hχ
  have hdomain : tsupport (gradient (χ z)) ⊆ B.domain :=
    hinner.trans inter_subset_left
  refine ⟨hχ.2.2.2.1.gradient, hdomain, ?_, hinner, ?_, ?_⟩
  · intro x hx
    obtain ⟨hg, hj⟩ := hupper (hgrad hx)
    rcases (hinner hx).2 with hg' | hj'
    · exact Or.inl ⟨hg', hg, hj⟩
    · exact Or.inr ⟨hg, hj', hj⟩
  · rw [(collars_eq B).1, (collars_eq B).2]
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with hg | hj
    · exact Or.inl (by linarith only [hg, hr])
    · exact Or.inr (by linarith only [hj, hr])
  · intro x hx hg
    have hlower := potential_lower_on_closed_box B x (subset_closure (hdomain hx))
    rcases (hinner hx).2 with hg' | hj
    · exfalso
      linarith only [hg, hg', hr]
    · linarith only [hlower, hg, hj]

/-- The outward segment from the derivative support reaches its incident cluster. -/
theorem box_chain_outward_segment {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) :
    ∀ (e : ↥G.E) (x : Point d), x ∈ tsupport (gradient (χ e.val)) →
      ∀ sign : ℝ, (sign = 1 ∨ sign = -1) → 0 ≤ sign * orientedCoordinate G e.val x →
      let face := boxFacePoint (N.box e.val) G sign x;
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • face ∈ closure (N.box e.val).domain ∧
        U.U ((1 - t) • x + t • face) ≤ U.U x + boxClimb (N.box e.val)) ∧
      N.s < U.U face ∧ U.U face ≤ L.H - 2 * (N.box e.val).r ∧
      face ∈ (if sign = 1 then G.head e.val else G.tail e.val) := by
  intro e x hx sign hsign hside
  let z := e.val
  let B := N.box z
  let o := (G.orientation z).val
  let σ := sign * o
  let s : ℝ := ⟪x - z.val, z.axis⟫
  let y := x - z.val - s • z.axis
  let a := σ * s
  let b := Real.sqrt (8 * B.r / z.lam)
  let p := fun u v : ℝ => z.val + u • (σ • z.axis) + v • y
  let g := fun u : ℝ => z.lam * u ^ 2 / 2
  let j := (saddleQuadratics z x).2
  have hr := B.radius_pos
  obtain ⟨hlam, hnorm, _⟩ := z.axis_spec
  have ho : o = 1 ∨ o = -1 := (G.orientation z).property
  have ho_sq : o ^ 2 = 1 := by rcases ho with h | h <;> rw [h] <;> norm_num
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hsign with h | h <;> rcases ho with h' | h' <;> norm_num [σ, h, h']
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have ha : 0 ≤ a := by
    simpa only [a, σ, mul_assoc, o, s, orientedCoordinate] using hside
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hgb : g b = 4 * B.r := by
    change z.lam * (Real.sqrt (8 * B.r / z.lam)) ^ 2 / 2 = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hlam.ne']; ring
  have hsa : a * σ = s := by
    dsimp only [a]
    rw [mul_right_comm, ← sq, hσ_sq, one_mul]
  have hpx : p a 1 = x := by
    simp only [p, one_smul, smul_smul, hsa, y]
    abel
  have hself : (⟪z.axis, z.axis⟫ : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hy : (⟪y, z.axis⟫ : ℝ) = 0 := by
    rw [show y = x - z.val - s • z.axis from rfl, inner_sub_left,
      real_inner_smul_left, hself, mul_one, sub_self]
  have hpcoord (u v : ℝ) : (⟪p u v - z.val, z.axis⟫ : ℝ) = u * σ := by
    rw [show p u v - z.val = (u * σ) • z.axis + v • y by
      simp only [p, smul_smul]; abel]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hself, hy,
      mul_one, mul_zero, add_zero]
  have hpquad (u v : ℝ) : saddleQuadratics z (p u v) = (g u, v ^ 2 * j) := by
    have htrans : p u v - z.val - (u * σ) • z.axis = v • y := by
      simp only [p, smul_smul]
      abel
    change saddleQuadratics z (p u v) =
      (g u, v ^ 2 * (dotProduct (WithLp.ofLp y) (z.precision *ᵥ WithLp.ofLp y) / 2))
    simp only [saddleQuadratics, hpcoord, htrans, g, mul_pow, hσ_sq, mul_one,
      WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have hqax (u : ℝ) : saddleQuadratics z (p u 1) = (g u, j) := by
    rw [hpquad, one_pow, one_mul]
  have hqx : saddleQuadratics z x = (g a, j) := hpx ▸ hqax a
  have hbounds : g a ≤ 3 * B.r ∧ j ≤ 3 * B.r / 4 := by
    have hsupp := (box_chain_support G N χ _hχ e).2.2.1 hx
    change _ ∨ _ at hsupp
    simp only [mem_ofPred_eq] at hsupp
    change (g a, j).1 ≤ 3 * B.r ∧ (g a, j).2 ≤ 3 * B.r / 4
    rw [← hqx]
    exact hsupp.elim (fun h => h.2) (fun h => ⟨h.1, h.2.2⟩)
  have hgmono : StrictMonoOn g (Ici 0) := by
    intro u hu v hv huv
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hu hv).mpr huv) hlam) (by norm_num)
  have hab : a < b := by
    by_contra! h
    have hle := hgmono.monotoneOn hb.le ha h
    rw [hgb] at hle
    linarith only [hle, hbounds.1, hr]
  have hjr : j < B.r := by linarith only [hbounds.2, hr]
  have hpclosed (u : ℝ) (hu : u ∈ Icc a b) : p u 1 ∈ closure B.domain := by
    have hc : Continuous (fun t => p t 1) := by dsimp only [p]; fun_prop
    have hui : u ∈ closure (Ico a b) := by rwa [closure_Ico hab.ne]
    have hsub : (fun t => p t 1) '' Ico a b ⊆ B.domain := by
      rintro _ ⟨t, ht, rfl⟩
      change (saddleQuadratics z (p t 1)).1 < 4 * B.r ∧
        (saddleQuadratics z (p t 1)).2 < B.r
      rw [hqax, ← hgb]
      exact ⟨hgmono (ha.trans ht.1) hb.le ht.2, hjr⟩
    exact closure_mono hsub (mem_closure_image hc.continuousAt hui)
  have hface : boxFacePoint B G sign x = p b 1 := by
    have hscalar : (sign * b - o * s) * o = b * σ - a * σ := by
      rw [hsa, sub_mul, mul_right_comm o s o, ← sq, ho_sq, one_mul, ← mul_assoc, mul_comm b sign]
    change x + (sign * b - o * s) • (o • z.axis) = p b 1
    rw [smul_smul, hscalar, sub_smul, ← hpx]
    simp only [p, smul_smul]
    abel
  have hlocal := ((saddle_neighborhoods_spec N).2.2 z).2
  have hclimb (u : ℝ) (hu : u ∈ Icc a b) : U.U (p u 1) ≤ U.U x + boxClimb B := by
    have hgu := hgmono.monotoneOn ha (ha.trans hu.1) hu.1
    by_cases hsmall : g a ≤ B.r / 256
    · -- Subtract the Taylor bounds, keeping the nonpositive quadratic drop.
      have hstart := (abs_le.mp (hlocal (p a 1) (hpclosed a ⟨le_rfl, hab.le⟩)).1).1
      have hend := (abs_le.mp (hlocal (p u 1) (hpclosed u hu)).1).2
      rw [hqax, hpx] at hstart
      rw [hqax] at hend
      dsimp only [Prod.fst, Prod.snd] at hstart hend
      unfold boxClimb
      linarith only [hgu, hstart, hend, hsmall, hbounds.2]
    · have hcont : Continuous fun t => U.U (p t 1) := by
        dsimp only [p]
        exact U.smooth.continuous.comp (by fun_prop)
      have hderiv (t : ℝ) : HasDerivAt (fun v => U.U (p v 1))
          (σ * fderiv ℝ U.U (p t 1) z.axis) t := by
        have hpath : HasDerivAt (fun v => p v 1) (σ • z.axis) t := by
          simpa only [p, one_smul] using ((hasDerivAt_id' t).smul_const (σ • z.axis)
            |>.const_add z.val |>.add_const y)
        have hdiff : HasFDerivAt U.U (fderiv ℝ U.U (p t 1)) (p t 1) :=
          (U.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact (hdiff.comp_hasDerivAt t hpath).congr_deriv (by rw [map_smul, smul_eq_mul])
      have hanti : AntitoneOn (fun t => U.U (p t 1)) (Icc a b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont.continuousOn
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        intro t ht
        have ht' : t ∈ Icc a b := interior_subset ht
        have hgt := (lt_of_not_ge hsmall).le.trans
          (hgmono.monotoneOn ha (ha.trans ht'.1) ht'.1)
        have htp : 0 < t := by
          by_contra! ht0
          have he : t = 0 := le_antisymm ht0 (ha.trans ht'.1)
          rw [he, show g 0 = 0 by norm_num [g]] at hgt
          linarith only [hgt, hr]
        have hsign' : (SignType.sign (⟪p t 1 - z.val, z.axis⟫ : ℝ) : ℝ) = σ := by
          rw [hpcoord]
          rcases hσ with h | h
          · simp only [h, mul_one, sign_pos htp, SignType.coe_one]
          · simp only [h, mul_neg_one, sign_neg (neg_lt_zero.mpr htp), SignType.coe_neg,
              SignType.coe_one]
        have hdec := (hlocal (p t 1) (hpclosed t ht')).2 (by rw [hqax]; exact hgt)
        rw [hsign'] at hdec
        rw [(hderiv t).deriv]
        exact hdec.trans (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hlam.le) (abs_nonneg _))
      have hle : U.U (p u 1) ≤ U.U (p a 1) := hanti ⟨le_rfl, hab.le⟩ hu hu.1
      rw [hpx] at hle
      exact hle.trans (le_add_of_nonneg_right (by unfold boxClimb; positivity))
  dsimp only
  change _ ∧ N.s < U.U (boxFacePoint B G sign x) ∧ _
  rw [hface]
  have hbc := hpclosed b ⟨hab.le, le_rfl⟩
  refine ⟨?_, N.above_level z hbc, ?_, ?_⟩
  · intro t ht
    let u := (1 - t) * a + t * b
    have hu : u ∈ Icc a b := by
      constructor
      · dsimp only [u]
        linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hab.le)]
      · dsimp only [u]
        linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab.le)]
    have heq : (1 - t) • x + t • p b 1 = p u 1 := by
      rw [← hpx]
      dsimp only [p, u]
      module
    rw [heq]
    exact ⟨hpclosed u hu, hclimb u hu⟩
  · have hupper := (abs_le.mp (hlocal (p b 1) hbc).1).2
    rw [hqax, hgb] at hupper
    dsimp only [Prod.fst, Prod.snd] at hupper
    linarith only [hupper, hbounds.2, hr]
  · -- Move across the face and then down the nonzero axial ray toward its germ.
    let F := (fun v => p b v) '' Icc (0 : ℝ) 1
    let R := (fun u => p u 0) '' Ioc (0 : ℝ) b
    have hpF (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : U.U (p b v) < L.H := by
      have hv2 : v ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hv.1 zero_le_one).mpr hv.2
      apply (Geometry.box_face_and_cone B).1
      · rw [hpquad, hgb]
      · rw [hpquad]
        calc
          v ^ 2 * j ≤ v ^ 2 * (3 * B.r / 4) :=
            mul_le_mul_of_nonneg_left hbounds.2 (sq_nonneg v)
          _ ≤ 3 * B.r / 4 := mul_le_of_le_one_left (by positivity) hv2
          _ ≤ B.r := by linarith only [hr]
    have hpR (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) b) : U.U (p u 0) < L.H := by
      have hgu : g u ≤ 4 * B.r := hgb ▸ hgmono.monotoneOn hu.1.le hb.le hu.2
      have hgpos : 0 < g u :=
        div_pos (mul_pos hlam (sq_pos_of_pos hu.1)) (by norm_num)
      have hq : saddleQuadratics z (p u 0) = (g u, 0) := by
        rw [hpquad]
        norm_num
      have hupper := (abs_le.mp (B.taylor (p u 0) (by rw [hq]; exact hgu)
        (by rw [hq]; exact hr.le))).2
      rw [hq] at hupper
      dsimp only [Prod.fst, Prod.snd] at hupper
      linarith only [hupper, hgpos]
    have hFR : IsPreconnected (F ∪ R) :=
      (isPreconnected_Icc.image _ (by dsimp only [p]; fun_prop)).union (p b 0)
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨b, ⟨hb, le_rfl⟩, rfl⟩
        (isPreconnected_Ioc.image _ (by dsimp only [p]; fun_prop))
    have hsub : F ∪ R ⊆ {q | U.U q < L.H} :=
      union_subset (image_subset_iff.mpr hpF) (image_subset_iff.mpr hpR)
    obtain ⟨δ, hδ, hgerm⟩ := G.sides z
    let u := min b δ / 2
    have hmin : 0 < min b δ := lt_min hb hδ
    have hu : 0 < u := half_pos hmin
    have hu' : u < min b δ := half_lt_self hmin
    let v := if sign = 1 then G.head z else G.tail z
    have hvg : p u 0 ∈ v := by
      have hh := hgerm u ⟨hu, hu'.trans_le (min_le_right _ _)⟩
      rcases hsign with h | h
      · rw [show v = G.head z from ite_eq_left h]
        simpa only [p, σ, h, one_mul, zero_smul, add_zero, o] using hh.2
      · have hn : (-1 : ℝ) ≠ 1 := by norm_num
        rw [show v = G.tail z from ite_eq_right (h ▸ hn)]
        simpa only [p, σ, h, neg_one_mul, zero_smul, add_zero,
          neg_smul, smul_neg, sub_eq_add_neg, o] using hh.1
    have hv : IsCluster L v := by
      by_cases h : sign = 1
      · simpa only [v, ite_eq_left h] using G.head_cluster z
      · simpa only [v, ite_eq_right h] using G.tail_cluster z
    obtain ⟨c, _, hc⟩ := hv
    change p b 1 ∈ v
    rw [hc, connectedComponentIn_eq (hc ▸ hvg)]
    apply hFR.subset_connectedComponentIn (x := p u 0) ?_ hsub
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨hu, hu'.le.trans (min_le_left _ _)⟩, rfl⟩

/-- Each starting point in a closed half of the support admits a controlled chain
ending at the prescribed reference cube of that side. -/
private theorem box_anchor_chain_at (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (e : ↥G.E) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (v : ↥G.V) (hv : v.val = if sign = 1 then G.head e.val else G.tail e.val)
    (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    {ηa : ℝ} (Q : EyringKramer.Multiwell.Comparison.ReferenceCube m.val ηa)
    (η : ℝ) (hη : 0 < η) (x : Point d) (hx : x ∈ tsupport (gradient (χ e.val)))
    (hside : 0 ≤ sign * orientedCoordinate G e.val x) :
    ∃ S : Poisson.CubeChain d, x ∈ (S.cube 0).set ∧
      S.cube (Fin.last S.length) = Q.cube ∧
      sSup (U.U '' S.set) - sInf (U.U '' (S.cube 0).set) ≤ boxClimb (N.box e.val) + η := by
  let B := N.box e.val
  let y := boxFacePoint B G sign x
  let T := U.U x + boxClimb B + η / 4
  let t := min (L.H - B.r) T
  let O : Set (Point d) := {w | U.U w < T}
  obtain ⟨hseg, hsy, hyH, hyv⟩ := box_chain_outward_segment G N χ hχ e x hx sign hsign hside
  have hyv' : y ∈ v.val := hv.symm ▸ hyv
  have hyclimb : U.U y ≤ U.U x + boxClimb B := by
    simpa only [sub_self, zero_smul, one_smul, zero_add] using
      (hseg 1 ⟨zero_le_one, le_rfl⟩).2
  have hyt : U.U y < t := lt_min (by linarith only [hyH, B.radius_pos])
    (lt_of_le_of_lt hyclimb (lt_add_of_pos_right _ (by positivity)))
  have htH : t < L.H := (min_le_left _ _).trans_lt (sub_lt_self _ B.radius_pos)
  obtain ⟨a, _, ha⟩ := G.vertex_cluster v.val v.property
  have hvopen : IsOpen v.val :=
    ha ▸ (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  have hvsub : v.val ⊆ {w | U.U w < L.H} := by
    rw [ha]
    exact connectedComponentIn_subset _ _
  have hmH : U.U m.val.val < L.H := hvsub m.property
  have hcut := connecting_level_spec G N
  have hball : ∀ w ∈ A.ball m.val, U.U w < N.s := by
    have hK := isCompact_closedBall m.val.val (A.radius m.val)
    exact (hK.sSup_lt_iff_of_continuous
      ⟨m.val.val, Metric.mem_closedBall_self (A.radius_pos m.val).le⟩
      U.smooth.continuous.continuousOn N.s).mp (hcut.2 m.val hmH)
  have hst : N.s < t := hsy.trans hyt
  let W : Set (Point d) := v.val ∩ {w | U.U w < t}
  obtain ⟨n, w, hw₀, hwₙ, hw, hwseg⟩ :=
    Interfaces.open_connected_polygonally_joined W
      (hvopen.inter (isOpen_lt U.smooth.continuous continuous_const))
      (hcut.1 v t hst.le htH) y m.val.val ⟨hyv', hyt⟩
      ⟨m.property, (hball _ (Metric.mem_closedBall_self (A.radius_pos m.val).le)).trans hst⟩
  let piece (i : Fin n) := Path.segment (w i.castSucc) (w i.succ)
  have hpiece (i : Fin n) : range (piece i) ⊆ W := by
    rintro _ ⟨u, rfl⟩
    simpa only [piece, Path.segment_apply, AffineMap.lineMap_apply_module] using
      hwseg i u u.property
  have hwstart : w 0 ∈ W := by rw [hw₀]; exact hw
  have hconcat (k : ℕ) : ∀ (u : Fin (k + 1) → Point d), u 0 ∈ W →
      (∀ i : Fin k, range (Path.segment (u i.castSucc) (u i.succ)) ⊆ W) →
      range (Path.concat u (fun i => Path.segment (u i.castSucc) (u i.succ))) ⊆ W := by
    induction k with
    | zero =>
      intro u hu _
      simpa only [Path.concat_zero, Path.refl_range, singleton_subset_iff] using hu
    | succ k ih =>
      intro u hu hstep
      rw [Path.concat_succ]
      exact (Path.trans_range _ _).trans_subset
        (union_subset (ih (u ∘ Fin.castSucc) hu (fun i => hstep i.castSucc))
          (hstep (Fin.last k)))
  have hjoined := hconcat n w hwstart hpiece
  let p := (Path.concat w piece).cast hw₀.symm hwₙ.symm
  let γ := (Path.segment x y).trans p
  have hγ : range γ ⊆ O := by
    rw [show γ = (Path.segment x y).trans p from rfl, Path.trans_range]
    refine union_subset ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      exact (hseg u u.property).2.trans_lt (lt_add_of_pos_right _ (by positivity))
    · rintro _ ⟨u, rfl⟩
      have hu : U.U (p u) < t := (hjoined (mem_range_self u)).2
      exact hu.trans_le (min_le_right _ _)
  have hbelow : BddBelow (U.U '' closure B.domain) := by
    obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
    refine ⟨-b, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    simpa only [zero_sub] using
      (sub_le_sub_right (mul_nonneg ha.le (sq_nonneg ‖w‖)) b).trans (hb w)
  have hsx : N.s < U.U x := ((saddle_neighborhoods_spec N).2.2 e.val).1.trans_le
    (csInf_le hbelow (mem_image_of_mem U.U
      (subset_closure ((box_chain_support G N χ hχ e).2.1 hx))))
  have hclimb : 0 ≤ boxClimb B := by
    unfold boxClimb
    exact div_nonneg (mul_nonneg (by norm_num) B.radius_pos.le) (by norm_num)
  have hQ : closure Q.cube.set ⊆ O := fun a ha =>
    (hball a (Q.inside_ball ha)).trans (hsx.trans (by
      change U.U x < T
      dsimp only [T]
      linarith only [hη, hclimb]))
  obtain ⟨S, hfirst, hlast, hS, hlow⟩ :=
    (cube_chain_along_path U x m.val.val γ O
      (isOpen_lt U.smooth.continuous continuous_const) hγ Q.cube Q.center hQ η hη).1
  have hxS : x ∈ (S.cube 0).set := by
    rw [← hfirst]
    exact Poisson.ball_subset_cube _ (Metric.mem_ball_self (S.cube 0).radius_pos)
  refine ⟨S, hxS, hlast, ?_⟩
  have hsup : sSup (U.U '' S.set) ≤ T :=
    csSup_le ⟨_, mem_image_of_mem U.U (mem_iUnion.mpr ⟨0, hxS⟩)⟩
      (by rintro _ ⟨a, ha, rfl⟩; exact (show U.U a < T from hS (subset_closure ha)).le)
  dsimp only [T] at hsup
  linarith only [hsup, hlow, hη]

/-- Cover a closed half of the derivative support by the initial cubes of a finite
family of chains. The same constant controls every subset of that half. -/
private theorem box_half_anchor_bound (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (e : ↥G.E) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (v : ↥G.V) (hv : v.val = if sign = 1 then G.head e.val else G.tail e.val)
    (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    {ηa : ℝ} (Q : EyringKramer.Multiwell.Comparison.ReferenceCube m.val ηa)
    (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d),
      MemWeightedH1 U.U ε f g →
      ∀ P ⊆ tsupport (gradient (χ e.val)) ∩ {x | 0 ≤ sign * orientedCoordinate G e.val x},
      let F := fun x => (f x - EyringKramer.Multiwell.Comparison.referenceMean Q.cube.set f) ^ 2
      IntegrableOn F P (gibbs U.U ε) ∧ (∫ x in P, F x ∂gibbs U.U ε) ≤
        C * (ε : ℝ)⁻¹ * Real.exp ((boxClimb (N.box e.val) + η) / ε) *
          gibbsEnergy U.U ε g g := by
  classical
  let K := tsupport (gradient (χ e.val)) ∩ {x | 0 ≤ sign * orientedCoordinate G e.val x}
  have hK : IsCompact K := (box_chain_support G N χ hχ e).1.inter_right
    (isClosed_le continuous_const (by unfold orientedCoordinate; fun_prop))
  choose S hfirst hlast hosc using fun x : K =>
    box_anchor_chain_at G N χ hχ e sign hsign v hv m Q η hη x x.property.1 x.property.2
  let O (x : K) := ((S x).cube 0).set
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun x => Poisson.cube_isOpen _)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hfirst ⟨x, hx⟩⟩)
  let J := boxClimb (N.box e.val) + η
  choose C hC hbound using fun x => cube_chain_total_energy_bound U (S x) J (hosc x)
  refine ⟨∑ x ∈ s, C x, Finset.sum_nonneg (fun x _ => hC x), ?_⟩
  intro ε f g hf P hP F
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  have hF : Integrable F μ := (hf.2.1.sub (memLp_const _)).integrable_sq
  have hmeasure : μ.restrict P ≤ ∑ x ∈ s, μ.restrict (O x) := by
    rw [← Measure.sum_coe_finset]
    exact (Measure.restrict_mono (hP.trans hs) le_rfl).trans
      (Measure.restrict_biUnion_le s.finite_toSet.countable)
  have hFO : ∀ x ∈ s, Integrable F (μ.restrict (O x)) := fun _ _ => hF.integrableOn
  refine ⟨hF.integrableOn, ?_⟩
  calc
    (∫ x in P, F x ∂μ) ≤ ∫ x, F x ∂(∑ y ∈ s, μ.restrict (O y)) :=
      integral_mono_measure hmeasure (ae_of_all _ fun _ => sq_nonneg _)
        (integrable_finsetSum_measure.mpr hFO)
    _ = ∑ y ∈ s, ∫ x in O y, F x ∂μ := integral_finsetSum_measure hFO
    _ ≤ ∑ y ∈ s, C y * (ε : ℝ)⁻¹ * Real.exp (J / ε) * gibbsEnergy U.U ε g g :=
      Finset.sum_le_sum fun y _ => by simpa only [hlast y] using hbound y ε f g hf
    _ = _ := by simp only [Finset.sum_mul, J]

/-- The box-chain anchor bound for any prescribed minimum in each side cluster. -/
theorem box_chain_anchor_estimate_of_cluster_minimum
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa) :
    ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, ∀ (e : ↥G.E) (ε : Noise) (f : Point d → ℝ)
      (g : Point d → Point d), MemWeightedH1 U.U ε f g →
      (∫ x in tsupport (gradient (χ e.val)), (f x - sideAnchor G ref Q e f x) ^ 2
        ∂gibbs U.U ε) ≤
        Cη * (ε : ℝ)⁻¹ * Real.exp ((boxClimb (N.box e.val) + η) / ε) *
          gibbsEnergy U.U ε g g := by
  classical
  intro η hη
  have hedge (e : ↥G.E) :
      ∃ C ≥ 0, ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d),
        MemWeightedH1 U.U ε f g →
        (∫ x in tsupport (gradient (χ e.val)), (f x - sideAnchor G ref Q e f x) ^ 2
          ∂gibbs U.U ε) ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((boxClimb (N.box e.val) + η) / ε) *
            gibbsEnergy U.U ε g g := by
    let vh : ↥G.V := ⟨G.head e.val, (G.endpoints_mem e.val e.property).2⟩
    let vt : ↥G.V := ⟨G.tail e.val, (G.endpoints_mem e.val e.property).1⟩
    obtain ⟨Cp, hCp, hp⟩ := box_half_anchor_bound G N χ _hχ e 1 (Or.inl rfl)
      vh (by simp only [vh, ite_true]) (ref vh) (Q vh) η hη
    obtain ⟨Cm, hCm, hm⟩ := box_half_anchor_bound G N χ _hχ e (-1) (Or.inr rfl)
      vt (by simp only [vt, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]) (ref vt) (Q vt) η hη
    refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
    intro ε f g hf
    let S := tsupport (gradient (χ e.val))
    let Spos := S ∩ {x | 0 < orientedCoordinate G e.val x}
    let Sneg := S ∩ {x | orientedCoordinate G e.val x ≤ 0}
    have hc : Continuous (orientedCoordinate G e.val) := by unfold orientedCoordinate; fun_prop
    have hmeasPos : MeasurableSet Spos :=
      isClosed_closure.measurableSet.inter (isOpen_lt continuous_const hc).measurableSet
    have hmeasNeg : MeasurableSet Sneg :=
      isClosed_closure.measurableSet.inter (isClosed_le hc continuous_const).measurableSet
    have hdisj : Disjoint Spos Sneg := by
      refine Set.disjoint_left.mpr fun x hp hm => ?_
      exact (show 0 < orientedCoordinate G e.val x from hp.2).not_ge hm.2
    have hcover : Spos ∪ Sneg = S := by
      ext x
      exact ⟨fun h => h.elim And.left And.left,
        fun h => (lt_or_ge 0 (orientedCoordinate G e.val x)).imp (And.intro h) (And.intro h)⟩
    obtain ⟨hip, hbp⟩ := hp ε f g hf Spos (fun x hx => ⟨hx.1, by
      change 0 ≤ 1 * orientedCoordinate G e.val x
      rw [one_mul]
      exact (show 0 < orientedCoordinate G e.val x from hx.2).le⟩)
    obtain ⟨him, hbm⟩ := hm ε f g hf Sneg (fun x hx => ⟨hx.1, by
      simpa only [neg_one_mul, neg_nonneg] using hx.2⟩)
    let F : Point d → ℝ := fun x => (f x - sideAnchor G ref Q e f x) ^ 2
    have heqPos : EqOn F (fun x => (f x -
        EyringKramer.Multiwell.Comparison.referenceMean (Q vh).cube.set f) ^ 2) Spos := by
      intro x hx
      have hside : 0 < orientedCoordinate G e.val x := hx.2
      simp only [F, sideAnchor, ite_eq_left hside, vh]
    have heqNeg : EqOn F (fun x => (f x -
        EyringKramer.Multiwell.Comparison.referenceMean (Q vt).cube.set f) ^ 2) Sneg := by
      intro x hx
      have hside : orientedCoordinate G e.val x ≤ 0 := hx.2
      simp only [F, sideAnchor, ite_eq_right (not_lt.mpr hside), vt]
    change (∫ x in S, F x ∂gibbs U.U ε) ≤ _
    rw [← hcover, setIntegral_union hdisj hmeasNeg
      (hip.congr_fun heqPos.symm hmeasPos) (him.congr_fun heqNeg.symm hmeasNeg),
      setIntegral_congr_fun hmeasPos heqPos, setIntegral_congr_fun hmeasNeg heqNeg]
    simpa only [add_mul] using add_le_add hbp hbm
  choose C hC hbound using hedge
  refine ⟨∑ e : ↥G.E, C e, fun e ε f g hf => (hbound e ε f g hf).trans ?_⟩
  have henergy := gibbsEnergy_self_nonneg U ε g
  have hsum : C e ≤ ∑ j : ↥G.E, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ e)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr ε.property.1.le))
    (Real.exp_nonneg _)) henergy

/-- On the derivative support, the deviation from the oriented side anchor is
controlled by the total Gibbs energy with the box climb and an arbitrary slack. -/
theorem box_chain_anchor_estimate {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa) :
    ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, ∀ (e : ↥G.E) (ε : Noise) (f : Point d → ℝ)
      (g : Point d → Point d), MemWeightedH1 U.U ε f g →
      (∫ x in tsupport (gradient (χ e.val)), (f x - sideAnchor G ref Q e f x) ^ 2
        ∂gibbs U.U ε) ≤
        Cη * (ε : ℝ)⁻¹ * Real.exp ((boxClimb (N.box e.val) + η) / ε) *
          gibbsEnergy U.U ε g g := by
  exact box_chain_anchor_estimate_of_cluster_minimum G N χ _hχ ref ηa _hηa Q

/-- The oriented minimizer approaches its side indicator on the cutoff derivative support
at the sharp collar rate. -/
theorem box_chain_profile_side {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
        gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let _qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    ∃ C : ℝ, ∀ (ε : Noise) (e : ↥G.E),
      (∫ x in tsupport (gradient (χ e.val)),
        (EyringKramer.Multiwell.Comparison.orientProfile G e.val (q ε e x) -
          (if 0 < orientedCoordinate G e.val x then 1 else 0)) ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (-(L.H + collarRate (N.box e.val)) / ε) := by
  classical
  dsimp only
  refine ⟨∑ e : ↥G.E, volume.real (tsupport (gradient (χ e.val))), fun ε e => ?_⟩
  let B := N.box e.val
  let S := tsupport (gradient (χ e.val))
  let F := fun x =>
    (EyringKramer.Multiwell.Comparison.orientProfile G e.val
      (LocalSaddle.lifting B x + w ε e x) -
      (if 0 < orientedCoordinate G e.val x then 1 else 0)) ^ 2
  let E := Real.exp (-(L.H + collarRate B) / ε)
  obtain ⟨hcompact, hSB, _, hinner, hcollar, hslab⟩ := box_chain_support G N χ _hχ e
  have hSC : S ⊆ LocalSaddle.collar B := hinner.trans hcollar
  have hS : MeasurableSet S := hcompact.isClosed.measurableSet
  have hgap := (collar_density_gap_sharp B ε (w ε e) (wg ε e) (_hw ε e) (_hmin ε e)).1
  have hlarge := off_slab_weighted_density B ε (w ε e) (wg ε e) (_hw ε e) (_hmin ε e)
  have hq := (local_minimizer_range_stationary B ε (w ε e) (wg ε e)
    (_hw ε e) (_hmin ε e)).1
  have hpe := (oriented_profile_spec B ε (w ε e) (wg ε e)
    (_hw ε e) (_hmin ε e) G).2.2.2.2.1
  have hbound : ∀ᵐ x ∂volume.restrict S, F x * gibbsDensity U.U ε x ≤ E := by
    filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hlarge),
      ae_restrict_of_ae_restrict_of_subset hSB hq, ae_restrict_mem hS]
      with x hx hqx hxS
    by_cases ha : B.r / 256 < (saddleQuadratics e.val x).1
    · have heq : F x = (w ε e x) ^ 2 := by
        dsimp only [F]
        rw [← hpe x ha.le]
        unfold EyringKramer.Multiwell.Comparison.orientProfile
        split <;> ring
      rw [heq]
      have hb := hx ⟨hSB hxS, ha⟩
      simp only [add_sub_cancel_left] at hb
      refine hb.trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hg := (hgap x (hSC hxS)).1 ha
      rw [← add_div]
      apply (div_le_div_iff_of_pos_right ε.property.1).2
      linarith only [hg]
    · have hqr : EyringKramer.Multiwell.Comparison.orientProfile G e.val
          (LocalSaddle.lifting B x + w ε e x) ∈ Icc (0 : ℝ) 1 := by
        unfold EyringKramer.Multiwell.Comparison.orientProfile
        split
        · exact hqx
        · constructor <;> linarith only [hqx.1, hqx.2]
      have hone : F x ≤ 1 := by
        apply (sq_le_one_iff_abs_le_one _).mpr
        apply abs_le.mpr
        split <;> constructor <;> linarith only [hqr.1, hqr.2]
      have hU : L.H + collarRate B ≤ U.U x := by
        by_cases hs : (saddleQuadratics e.val x).1 < B.r / 256
        · have hlower := hslab x hxS hs
          change L.H + 439 * B.r / 2048 ≤ U.U x
          linarith only [hlower, B.radius_pos]
        · exact (hgap x (hSC hxS)).2 (le_of_not_gt ha)
      calc
        F x * gibbsDensity U.U ε x ≤ 1 * gibbsDensity U.U ε x :=
          mul_le_mul_of_nonneg_right hone (gibbsDensity_pos U.U ε x).le
        _ ≤ E := by
          rw [one_mul]
          exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right ε.property.1).2
            (neg_le_neg hU))
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hcompact.measure_lt_top.ne
  change (∫ x in S, F x ∂gibbs U.U ε) ≤ _
  rw [gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hS]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
  calc
    (∫ x in S, gibbsDensity U.U ε x * F x) ≤ ∫ _ in S, E :=
      integral_mono_of_nonneg (ae_of_all _ fun x =>
        mul_nonneg (gibbsDensity_pos U.U ε x).le (sq_nonneg _))
        (integrable_const _) (by
          filter_upwards [hbound] with x hx
          rwa [mul_comm])
    _ = volume.real S * E := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (∑ j : ↥G.E, volume.real (tsupport (gradient (χ j.val)))) * E :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum
          (f := fun j : ↥G.E => volume.real (tsupport (gradient (χ j.val))))
          (fun _ _ => measureReal_nonneg) (Finset.mem_univ e)) (Real.exp_pos _).le

/-- The four box-chain properties: derivative support, outward segments, side anchors,
and the oriented profile estimate. -/
theorem box_chain_properties {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
        gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
          gibbsEnergyOn U.U ε (N.box e.val).domain
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
            (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let _qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    (∀ e : ↥G.E, let z := e.val; let B := N.box z; let S := tsupport (gradient (χ z));
      IsCompact S ∧ S ⊆ B.domain ∧
      S ⊆ ({x | 2 * B.r ≤ (saddleQuadratics z x).1 ∧
        (saddleQuadratics z x).1 ≤ 3 * B.r ∧ (saddleQuadratics z x).2 ≤ 3 * B.r / 4} ∪
        {x | (saddleQuadratics z x).1 ≤ 3 * B.r ∧ B.r / 2 ≤ (saddleQuadratics z x).2 ∧
          (saddleQuadratics z x).2 ≤ 3 * B.r / 4}) ∧
      S ⊆ LocalSaddle.innerCollar B ∧ LocalSaddle.innerCollar B ⊆ LocalSaddle.collar B ∧
      (∀ x ∈ S, (saddleQuadratics z x).1 < B.r / 256 →
        L.H + 887 * B.r / 2048 ≤ U.U x)) ∧
    (∀ (e : ↥G.E) (x : Point d), x ∈ tsupport (gradient (χ e.val)) →
      ∀ sign : ℝ, (sign = 1 ∨ sign = -1) → 0 ≤ sign * orientedCoordinate G e.val x →
      let face := boxFacePoint (N.box e.val) G sign x;
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • face ∈ closure (N.box e.val).domain ∧
        U.U ((1 - t) • x + t • face) ≤ U.U x + boxClimb (N.box e.val)) ∧
      N.s < U.U face ∧ U.U face ≤ L.H - 2 * (N.box e.val).r ∧
      face ∈ (if sign = 1 then G.head e.val else G.tail e.val)) ∧
    (∀ η : ℝ, 0 < η → ∃ Cη : ℝ, ∀ (e : ↥G.E) (ε : Noise) (f : Point d → ℝ)
      (g : Point d → Point d), MemWeightedH1 U.U ε f g →
      (∫ x in tsupport (gradient (χ e.val)), (f x - sideAnchor G ref Q e f x) ^ 2
        ∂gibbs U.U ε) ≤
        Cη * (ε : ℝ)⁻¹ * Real.exp ((boxClimb (N.box e.val) + η) / ε) *
          gibbsEnergy U.U ε g g) ∧
    (∃ C : ℝ, ∀ (ε : Noise) (e : ↥G.E),
      (∫ x in tsupport (gradient (χ e.val)),
        (EyringKramer.Multiwell.Comparison.orientProfile G e.val (q ε e x) -
          (if 0 < orientedCoordinate G e.val x then 1 else 0)) ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (-(L.H + collarRate (N.box e.val)) / ε)) := by
  exact ⟨box_chain_support G N χ _hχ,
    box_chain_outward_segment G N χ _hχ,
    box_chain_anchor_estimate G N χ _hχ ref _href ηa _hηa Q,
    box_chain_profile_side G N χ _hχ w wg _hw _hmin⟩

end EyringKramer.Multiwell.Spectral

end
