/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Multiwell.LocalSaddle.Collar
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Spectral.Local.Cutoffs
import EyringKramer.Multiwell.Comparison.TrialEstimates
import TauCeti.Analysis.InnerProductSpace.Young
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Explicit collar rates -/

@[expose] public noncomputable section

open InnerProductSpace MeasureTheory Set
open scoped BigOperators InnerProductSpace Laplacian RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
variable {A : MinimumBalls L} {h : ℝ}

open Classical in
/-- The collar decay rate `439 * B.r / 2048` for the saddle box. -/
def collarRate {z : HeightSaddle L} (B : SaddleBox z) : ℝ := 439 * B.r / 2048

open Classical in
/-- The least collar decay rate over all height saddles, with value one for an empty family. -/
def minCollarRate (N : SaddleNeighborhoods A h) : ℝ :=
  if Nonempty (HeightSaddle L) then
    sInf (Set.range fun z : HeightSaddle L => collarRate (N.box z))
  else 1

-- The quotient refines LocalSaddle.box_axial_barrier using scalar composition rules.
private theorem barrier_generator_eq {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise)
    (x : Point d) :
    let a := -(3 * z.lam / (4 * (ε : ℝ)))
    let s : ℝ := ⟪x - z.val, z.axis⟫
    gibbsGenerator U.U ε (LocalSaddle.barrier B ε) x /
        LocalSaddle.barrier B ε x =
      (ε : ℝ) * (a + (a * s) ^ 2) - a * s * fderiv ℝ U.U x z.axis := by
  let s : Point d → ℝ := fun y => ⟪z.axis, y - z.val⟫
  let a := -(3 * z.lam / (4 * (ε : ℝ)))
  let c := 3 * (B.r / 256) / (4 * (ε : ℝ))
  let F : ℝ → ℝ := fun t => Real.exp (a / 2 * t ^ 2 + c)
  have he : LocalSaddle.barrier B ε = F ∘ s := by
    funext y
    change Real.exp (-3 * (z.lam * ⟪y - z.val, z.axis⟫_ℝ ^ 2 / 2 - B.r / 256) /
      (4 * (ε : ℝ))) = Real.exp (a / 2 * s y ^ 2 + c)
    congr 1
    dsimp [s, a, c]
    rw [real_inner_comm (y - z.val)]
    ring
  have hs : ContDiff ℝ 2 s := (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
  have hsgrad : HasGradientAt s z.axis x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ z.axis).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z.val)
  have hslap : Δ s x = 0 := by
    change Δ (fun y : Point d => innerSL ℝ z.axis (y - z.val)) x = 0
    simpa only [← sub_eq_add_neg, Pi.zero_apply] using
      congrFun (TauCeti.laplacian_comp_add_right
        (innerSL ℝ z.axis : Point d → ℝ) (-z.val)) x |>.trans
          (congrFun (innerSL ℝ z.axis).laplacian (x - z.val))
  have hF : ContDiff ℝ 2 F := ((contDiff_const.mul (contDiff_id.pow 2)).add
    contDiff_const).exp
  have hF' (t : ℝ) : HasDerivAt F (a * t * F t) t := by
    convert ((((hasDerivAt_id t).pow 2).const_mul (a / 2)).add_const c).exp using 1
    · rfl
    · change a * t * F t = F t * (a / 2 * ((2 : ℝ) * t ^ 1 * 1))
      ring
  have hF'' : deriv (deriv F) (s x) = (a + (a * s x) ^ 2) * F (s x) := by
    rw [show deriv F = fun t => a * t * F t from funext fun t => (hF' t).deriv]
    change deriv ((fun t => a * id t) * F) (s x) = _
    rw [(((hasDerivAt_id (s x)).const_mul a).mul (hF' (s x))).deriv]
    change a * 1 * F (s x) + a * s x * (a * s x * F (s x)) = _
    ring
  have hlap : Δ (LocalSaddle.barrier B ε) x =
      (a + (a * s x) ^ 2) * LocalSaddle.barrier B ε x := by
    rw [he, hF.contDiffAt.laplacian_comp hs.contDiffAt, hF'', hsgrad.gradient,
      z.axis_spec.2.1, one_pow, mul_one, hslap, mul_zero, add_zero]
    rfl
  have hgrad : gradient (LocalSaddle.barrier B ε) x =
      (a * s x * LocalSaddle.barrier B ε x) • z.axis := by
    rw [he]
    exact ((hF' (s x)).comp_hasGradientAt hsgrad).gradient
  change gibbsGenerator U.U ε (LocalSaddle.barrier B ε) x /
    LocalSaddle.barrier B ε x = _
  rw [gibbsGenerator, hlap, hgrad, real_inner_smul_right, inner_gradient_left]
  rw [show ⟪x - z.val, z.axis⟫_ℝ = s x from real_inner_comm _ _]
  rw [show (ε : ℝ) * ((a + (a * s x) ^ 2) * LocalSaddle.barrier B ε x) -
    a * s x * LocalSaddle.barrier B ε x * fderiv ℝ U.U x z.axis =
      ((ε : ℝ) * (a + (a * s x) ^ 2) - a * s x * fderiv ℝ U.U x z.axis) *
        LocalSaddle.barrier B ε x by ring]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

/-- The axial barrier has the sharp negative generator quotient and equals one at the cut. -/
theorem barrier_generator_sharp {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) :
    let α := 3 * z.lam / 8
    (∀ x ∈ B.domain, B.r / 256 < (saddleQuadratics z x).1 →
      gibbsGenerator U.U ε (LocalSaddle.barrier B ε) x / LocalSaddle.barrier B ε x ≤
        -α * z.lam * (⟪x - z.val, z.axis⟫ : ℝ) ^ 2 / (4 * ε) - 2 * α ∧
      -α * z.lam * (⟪x - z.val, z.axis⟫ : ℝ) ^ 2 / (4 * ε) - 2 * α < 0) ∧
    ∀ x, (saddleQuadratics z x).1 = B.r / 256 → LocalSaddle.barrier B ε x = 1 := by
  let α := 3 * z.lam / 8
  have hα : 0 < α := div_pos (mul_pos (by norm_num) z.axis_spec.1) (by norm_num)
  have hε := ε.property.1
  constructor
  · intro x hx hcut
    let s : ℝ := ⟪x - z.val, z.axis⟫
    let D := fderiv ℝ U.U x z.axis
    have hd := B.derivative x hcut.le hx.1.le hx.2.le
    change (SignType.sign s : ℝ) * D ≤ -(7 / 8) * z.lam * |s| at hd
    have hprod : s * D ≤ -(7 / 8) * z.lam * s ^ 2 := by
      calc
        s * D = |s| * ((SignType.sign s : ℝ) * D) := by
          rw [← mul_assoc, abs_mul_sign]
        _ ≤ |s| * (-(7 / 8) * z.lam * |s|) :=
          mul_le_mul_of_nonneg_left hd (abs_nonneg s)
        _ = -(7 / 8) * z.lam * s ^ 2 := by rw [← sq_abs s]; ring
    constructor
    · rw [barrier_generator_eq]
      have hh := mul_le_mul_of_nonneg_left hprod
        (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα.le) hε.le)
      have he :
          (ε : ℝ) * (-(3 * z.lam / (4 * (ε : ℝ))) +
            (-(3 * z.lam / (4 * (ε : ℝ))) * s) ^ 2) -
            -(3 * z.lam / (4 * (ε : ℝ))) * s * D -
            (-α * z.lam * s ^ 2 / (4 * (ε : ℝ)) - 2 * α) =
          (2 * α / (ε : ℝ)) * (s * D - -(7 / 8) * z.lam * s ^ 2) := by
        dsimp [α]
        field_simp [hε.ne']
        ring
      change (ε : ℝ) * (-(3 * z.lam / (4 * (ε : ℝ))) +
        (-(3 * z.lam / (4 * (ε : ℝ))) * s) ^ 2) -
        -(3 * z.lam / (4 * (ε : ℝ))) * s * D ≤
          -α * z.lam * s ^ 2 / (4 * (ε : ℝ)) - 2 * α
      rw [mul_sub] at he
      exact sub_nonpos.mp (he.trans_le (sub_nonpos.mpr hh))
    · have hnonneg : 0 ≤ α * z.lam * s ^ 2 / (4 * (ε : ℝ)) :=
        div_nonneg (mul_nonneg (mul_nonneg hα.le z.axis_spec.1.le) (sq_nonneg s))
          (mul_nonneg (by norm_num) hε.le)
      change -α * z.lam * s ^ 2 / (4 * (ε : ℝ)) - 2 * α < 0
      calc
        -α * z.lam * s ^ 2 / (4 * (ε : ℝ)) - 2 * α =
            -(α * z.lam * s ^ 2 / (4 * (ε : ℝ))) - 2 * α := by ring
        _ < 0 := sub_neg.mpr ((neg_nonpos.mpr hnonneg).trans_lt
          (mul_pos (by norm_num) hα))
  · intro x hx
    simp only [LocalSaddle.barrier, hx, sub_self, mul_zero, zero_div, Real.exp_zero]

/-- The positive barrier excess on either cut half-box has zero Sobolev boundary values. -/
theorem half_box_positive_test_admissible {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise)
    (w : Point d → ℝ) (wg : Point d → Point d) (_hw : LocalSaddle.MemVariation B w wg)
    (_hmin : ∀ (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation B v vg →
        gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
          gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
            (fun x => gradient (LocalSaddle.lifting B) x + vg x))
    (sign : ℝ) (_hsign : sign = 1 ∨ sign = -1) :
    let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
    let _qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
    ∃ hO : IsOpen (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
        0 < sign * ⟪x - z.val, z.axis⟫}),
      ∃ v : TauCeti.W1p volume ⟨B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
          0 < sign * ⟪x - z.val, z.axis⟫}, hO⟩ 2,
        v ∈ TauCeti.w1p0Submodule volume
            ⟨B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
              0 < sign * ⟪x - z.val, z.axis⟫}, hO⟩ 2 ∧
          TauCeti.W1p.value v =ᵐ[volume.restrict
            (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
              0 < sign * ⟪x - z.val, z.axis⟫})]
            (fun x => max ((if sign = 1 then 1 - q x else q x) -
              LocalSaddle.barrier B ε x) 0) := by
  dsimp only
  obtain ⟨hB, _⟩ := LocalSaddle.affine_trace_class B
  have hg : Continuous (fun x => (saddleQuadratics z x).1) := by
    change Continuous (fun x : Point d => z.lam * ⟪x - z.val, z.axis⟫_ℝ ^ 2 / 2)
    fun_prop
  have hs : Continuous (fun x : Point d => sign * ⟪x - z.val, z.axis⟫_ℝ) := by
    fun_prop
  have hO : IsOpen (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
      0 < sign * ⟪x - z.val, z.axis⟫}) :=
    hB.inter ((isOpen_lt continuous_const hg).inter (isOpen_lt continuous_const hs))
  refine ⟨hO, 0, (TauCeti.w1p0Submodule volume _ 2).zero_mem, ?_⟩
  -- The existing whole-box comparison makes this positive part the zero class.
  -- In particular, its zero trace includes the new internal face of the half-box.
  have hcompare := (LocalSaddle.box_axial_barrier B ε w wg _hw _hmin).2
  have hrestrict : volume.restrict (B.domain ∩
      {x | B.r / 256 < (saddleQuadratics z x).1 ∧ 0 < sign * ⟪x - z.val, z.axis⟫}) ≤
      volume.restrict B.domain := Measure.restrict_mono inter_subset_left le_rfl
  rw [TauCeti.W1p.value_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict _), ae_mono hrestrict hcompare,
    ae_restrict_mem hO.measurableSet] with x hx0 hx hxO
  rw [hx0]
  have hbound := hx hxO.2.1
  have hside := hxO.2.2
  have hle : (if sign = 1 then 1 - (LocalSaddle.lifting B x + w x)
      else LocalSaddle.lifting B x + w x) ≤ LocalSaddle.barrier B ε x := by
    rcases _hsign with rfl | rfl
    · have hnot : ¬ ⟪x - z.val, z.axis⟫_ℝ < 0 :=
        not_lt_of_ge (by simpa only [one_mul] using hside.le)
      simpa only [ite_true, ite_eq_right hnot] using hbound
    · have hneg : ⟪x - z.val, z.axis⟫_ℝ < 0 := by
        simpa only [neg_one_mul, neg_pos] using hside
      simpa only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false, ite_eq_left hneg] using hbound
  exact (max_eq_right (sub_nonpos.mpr hle)).symm


/-- The signed minimizer is bounded by the axial barrier on either cut half-box. -/
theorem half_box_barrier_comparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise)
    (w : Point d → ℝ) (wg : Point d → Point d) (_hw : LocalSaddle.MemVariation B w wg)
    (_hmin : ∀ (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation B v vg →
        gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
          gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
            (fun x => gradient (LocalSaddle.lifting B) x + vg x))
    (sign : ℝ) (_hsign : sign = 1 ∨ sign = -1) :
    let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
    let _qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
    ∀ᵐ x ∂volume.restrict (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
        0 < sign * ⟪x - z.val, z.axis⟫}),
      (if sign = 1 then 1 - q x else q x) ≤ LocalSaddle.barrier B ε x := by
  dsimp only
  have hcompare := (LocalSaddle.box_axial_barrier B ε w wg _hw _hmin).2
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  have hs : Continuous (fun x : Point d => sign * ⟪x - z.val, z.axis⟫_ℝ) := by
    fun_prop
  have hO : IsOpen (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1 ∧
      0 < sign * ⟪x - z.val, z.axis⟫}) := (LocalSaddle.affine_trace_class B).1.inter
    ((isOpen_lt continuous_const hQ.fst).inter (isOpen_lt continuous_const hs))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hcompare,
    ae_restrict_mem hO.measurableSet] with x hx hxO
  have hbound := hx hxO.2.1
  rcases _hsign with rfl | rfl
  · have hnot : ¬ ⟪x - z.val, z.axis⟫_ℝ < 0 :=
      not_lt_of_ge (by simpa only [one_mul] using hxO.2.2.le)
    simpa only [ite_true, ite_eq_right hnot] using hbound
  · have hneg : ⟪x - z.val, z.axis⟫_ℝ < 0 := by
      simpa only [neg_one_mul, neg_pos] using hxO.2.2
    simpa only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false, ite_eq_left hneg] using hbound

/-- The off-slab squared difference has the exact weighted supersolution bound. -/
theorem off_slab_weighted_density {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) (w : Point d → ℝ)
    (wg : Point d → Point d) (_hw : LocalSaddle.MemVariation B w wg)
    (_hmin : ∀ (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation B v vg →
        gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
          gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
            (fun x => gradient (LocalSaddle.lifting B) x + vg x)) :
    let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
    let _qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
    ∀ᵐ x ∂volume.restrict (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1}),
      (q x - LocalSaddle.lifting B x) ^ 2 * Real.exp (-U.U x / ε) ≤
        Real.exp (-L.H / ε) * Real.exp (-((3 / 8) * (saddleQuadratics z x).1 +
          (7 / 8) * (saddleQuadratics z x).2 - (3 / 2) * (B.r / 256)) / ε) := by
  dsimp only
  have hB := (LocalSaddle.affine_trace_class B).1
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  have hO : IsOpen (B.domain ∩ {x | B.r / 256 < (saddleQuadratics z x).1}) :=
    hB.inter (isOpen_lt continuous_const hQ.fst)
  have hq := LocalSaddle.box_minimizer_mem_Icc B ε w wg _hw _hmin
  have hneg := half_box_barrier_comparison B ε w wg _hw _hmin (-1) (Or.inr rfl)
  have hpos := half_box_barrier_comparison B ε w wg _hw _hmin 1 (Or.inl rfl)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hq,
    ae_restrict_of_ae (ae_imp_of_ae_restrict hneg),
    ae_restrict_of_ae (ae_imp_of_ae_restrict hpos),
    ae_restrict_mem hO.measurableSet] with x hx hxneg hxpos hxO
  have ha := hxO.2
  have hstep : LocalSaddle.lifting B x =
      if 0 < (⟪x - z.val, z.axis⟫ : ℝ) then 1 else 0 :=
    B.step ⟪x - z.val, z.axis⟫ ha.le
  have hgpos : 0 < (saddleQuadratics z x).1 :=
    (div_pos B.radius_pos (by norm_num)).trans ha
  have hsides : (⟪x - z.val, z.axis⟫ : ℝ) < 0 ∨ 0 < ⟪x - z.val, z.axis⟫_ℝ :=
    lt_or_gt_of_ne (sq_pos_iff.mp ((mul_pos_iff_of_pos_left z.axis_spec.1).mp
      ((div_pos_iff_of_pos_right (by norm_num)).mp hgpos)))
  have hwabs : |w x| ≤ LocalSaddle.barrier B ε x := by
    rcases hsides with hs | hs
    · have hp : LocalSaddle.lifting B x = 0 :=
        hstep.trans (ite_eq_right (not_lt_of_gt hs))
      have hb := hxneg ⟨hxO.1, ha, by simpa only [neg_one_mul, neg_pos] using hs⟩
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false, hp, zero_add] at hb
      rw [hp, zero_add] at hx
      rwa [abs_of_nonneg hx.1]
    · have hp : LocalSaddle.lifting B x = 1 := hstep.trans (ite_eq_left hs)
      have hb := hxpos ⟨hxO.1, ha, by simpa only [one_mul] using hs⟩
      simp only [ite_true, hp] at hb
      rw [hp] at hx
      rw [abs_of_nonpos (by linarith only [hx.2] : w x ≤ 0)]
      linarith only [hb]
  have ht := potential_lower_on_closed_box B x (subset_closure hxO.1)
  rw [add_sub_cancel_left, ← sq_abs (w x)]
  calc
    |w x| ^ 2 * Real.exp (-U.U x / ε) ≤
        LocalSaddle.barrier B ε x ^ 2 * Real.exp (-U.U x / ε) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hwabs 2)
        (Real.exp_pos _).le
    _ = Real.exp ((-3 * ((saddleQuadratics z x).1 - B.r / 256) / 2 - U.U x) / ε) := by
      rw [LocalSaddle.barrier, pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((-L.H - ((3 / 8) * (saddleQuadratics z x).1 +
        (7 / 8) * (saddleQuadratics z x).2 - (3 / 2) * (B.r / 256))) / ε) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff_of_pos_right ε.property.1).2
      linarith only [ht]
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The collar has the sharp density gap, including the inner axial slab. -/
theorem collar_density_gap_sharp {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) (w : Point d → ℝ)
    (wg : Point d → Point d) (_hw : LocalSaddle.MemVariation B w wg)
    (_hmin : ∀ (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation B v vg →
        gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
          gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
            (fun x => gradient (LocalSaddle.lifting B) x + vg x)) :
    let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
    let _qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
    (∀ x ∈ LocalSaddle.collar B,
      (B.r / 256 < (saddleQuadratics z x).1 →
        collarRate B ≤ (3 / 8) * (saddleQuadratics z x).1 +
          (7 / 8) * (saddleQuadratics z x).2 - (3 / 2) * (B.r / 256)) ∧
      ((saddleQuadratics z x).1 ≤ B.r / 256 → L.H + collarRate B ≤ U.U x)) ∧
    (∫ x in LocalSaddle.collar B, (q x - LocalSaddle.lifting B x) ^ 2 ∂gibbs U.U ε) ≤
      volume.real B.domain * Real.exp (-(L.H + collarRate B) / ε) := by
  dsimp only
  have hB := (LocalSaddle.affine_trace_class B).1
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  have hC : MeasurableSet (LocalSaddle.collar B) := by
    rw [(collars_eq B).1]
    exact hB.measurableSet.inter
      ((isClosed_le continuous_const hQ.fst).measurableSet.union
        (isClosed_le continuous_const hQ.snd).measurableSet)
  have hgap (x : Point d) (hx : x ∈ LocalSaddle.collar B) :
      (B.r / 256 < (saddleQuadratics z x).1 →
        collarRate B ≤ (3 / 8) * (saddleQuadratics z x).1 +
          (7 / 8) * (saddleQuadratics z x).2 - (3 / 2) * (B.r / 256)) ∧
      ((saddleQuadratics z x).1 ≤ B.r / 256 → L.H + collarRate B ≤ U.U x) := by
    rw [(collars_eq B).1] at hx
    constructor
    · intro ha
      have hj0 : 0 ≤ (saddleQuadratics z x).2 := by
        apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [star_trivial] using
          z.axis_spec.2.2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      change 439 * B.r / 2048 ≤ _
      rcases hx.2 with hg | hj
      · linarith only [hg, hj0, B.radius_pos]
      · linarith only [ha, hj]
    · intro ha
      have ht := potential_lower_on_closed_box B x (subset_closure hx.1)
      change L.H + 439 * B.r / 2048 ≤ U.U x
      rcases hx.2 with hg | hj
      · linarith only [hg, ha, B.radius_pos]
      · linarith only [ht, ha, hj]
  refine ⟨hgap, ?_⟩
  have hq := (local_minimizer_range_stationary B ε w wg _hw _hmin).1
  have hone : ∀ᵐ x ∂volume.restrict B.domain, |w x| ≤ 1 := by
    filter_upwards [hq] with x hx
    have hp := B.bounds ⟪x - z.val, z.axis⟫
    change 0 ≤ LocalSaddle.lifting B x ∧ LocalSaddle.lifting B x ≤ 1 at hp
    exact abs_le.mpr ⟨by linarith only [hx.1, hp.2], by linarith only [hx.2, hp.1]⟩
  have hlarge := off_slab_weighted_density B ε w wg _hw _hmin
  have hbound : ∀ᵐ x ∂volume.restrict (LocalSaddle.collar B),
      (LocalSaddle.lifting B x + w x - LocalSaddle.lifting B x) ^ 2 *
        Real.exp (-U.U x / ε) ≤ Real.exp (-(L.H + collarRate B) / ε) := by
    filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hlarge),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hone,
      ae_restrict_mem hC] with x hx hxo hxC
    by_cases ha : B.r / 256 < (saddleQuadratics z x).1
    · refine (hx ⟨hxC.1, ha⟩).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he : -L.H / (ε : ℝ) +
          -((3 / 8) * (saddleQuadratics z x).1 +
            (7 / 8) * (saddleQuadratics z x).2 - (3 / 2) * (B.r / 256)) / ε =
          -(L.H + ((3 / 8) * (saddleQuadratics z x).1 +
            (7 / 8) * (saddleQuadratics z x).2 - (3 / 2) * (B.r / 256))) / ε := by ring
      rw [he]
      exact (div_le_div_iff_of_pos_right ε.property.1).2
        (neg_le_neg (add_le_add (le_refl L.H) ((hgap x hxC).1 ha)))
    · rw [add_sub_cancel_left, ← sq_abs (w x)]
      calc
        |w x| ^ 2 * Real.exp (-U.U x / ε) ≤
            1 ^ 2 * Real.exp (-U.U x / ε) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxo 2)
            (Real.exp_pos _).le
        _ = Real.exp (-U.U x / ε) := by rw [one_pow, one_mul]
        _ ≤ _ := Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right ε.property.1).2
          (neg_le_neg ((hgap x hxC).2 (le_of_not_gt ha))))
  have hK := Geometry.isCompact_sublevel U (L.H + 2 * B.r)
  have hBfin : volume B.domain < ⊤ :=
    measure_lt_top_of_subset (LocalSaddle.box_subset_potential_sublevel B) hK.measure_lt_top.ne
  have hCfin : volume (LocalSaddle.collar B) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hBfin
  let : IsFiniteMeasure (volume.restrict (LocalSaddle.collar B)) :=
    isFiniteMeasure_restrict.mpr hCfin.ne
  rw [gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hC]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
  calc
    (∫ x in LocalSaddle.collar B, gibbsDensity U.U ε x *
        (LocalSaddle.lifting B x + w x - LocalSaddle.lifting B x) ^ 2) ≤
        ∫ _ in LocalSaddle.collar B, Real.exp (-(L.H + collarRate B) / ε) :=
      integral_mono_of_nonneg (ae_of_all _ fun x =>
        mul_nonneg (gibbsDensity_pos U.U ε x).le (sq_nonneg _))
        (integrable_const _) (by
          filter_upwards [hbound] with x hx
          change gibbsDensity U.U ε x * _ ≤ _
          rwa [mul_comm])
    _ = volume.real (LocalSaddle.collar B) * Real.exp (-(L.H + collarRate B) / ε) := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left hBfin.ne)
      (Real.exp_pos _).le

/-- The inner collar energy is controlled by the two cutoff errors at the sharp rate. -/
theorem collar_energy_sharp {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) :
    ∃ θ : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ x ∈ B.domain, θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ LocalSaddle.innerCollar B, θ x = 1) ∧
      (∀ x ∈ B.domain, x ∉ LocalSaddle.collar B → θ x = 0) ∧
      ∃ C : ℝ, ∀ (ε : Noise) (w : Point d → ℝ) (wg : Point d → Point d),
        LocalSaddle.MemVariation B w wg →
        (∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
          gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
              (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
            gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
              (fun x => gradient (LocalSaddle.lifting B) x + vg x)) →
        let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
        let qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) qg qg ≤
          2 * (ε : ℝ) * (∫ x in B.domain, (θ x) ^ 2 *
            ‖gradient (LocalSaddle.lifting B) x‖ ^ 2 ∂gibbs U.U ε) +
          8 * (ε : ℝ) * (∫ x in B.domain, ‖gradient θ x‖ ^ 2 *
            (q x - LocalSaddle.lifting B x) ^ 2 ∂gibbs U.U ε) ∧
        2 * (ε : ℝ) * (∫ x in B.domain, (θ x) ^ 2 *
            ‖gradient (LocalSaddle.lifting B) x‖ ^ 2 ∂gibbs U.U ε) +
          8 * (ε : ℝ) * (∫ x in B.domain, ‖gradient θ x‖ ^ 2 *
            (q x - LocalSaddle.lifting B x) ^ 2 ∂gibbs U.U ε) ≤
          C * Real.exp (-(L.H + collarRate B) / ε) := by
  let K := {x | U.U x ≤ L.H + 2 * B.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hBK : B.domain ⊆ K := LocalSaddle.box_subset_potential_sublevel B
  obtain ⟨hB, hclass, hrepresentative, _⟩ := LocalSaddle.affine_trace_class B
  let O : TopologicalSpace.Opens (Point d) := ⟨B.domain, hB⟩
  have hr := B.radius_pos
  obtain ⟨a₁, ha₁, haRange, haOne, haZero, _⟩ :=
    smooth_interval_cutoff (5 * B.r / 4) (7 * B.r / 4) (by linarith only [hr])
  obtain ⟨b₁, hb₁, hbRange, hbOne, hbZero, _⟩ :=
    smooth_interval_cutoff (5 * B.r / 16) (7 * B.r / 16) (by linarith only [hr])
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (saddleQuadratics z) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Point d => ⟪x - z.val, z.axis⟫_ℝ) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  let θ (x : Point d) := 1 - a₁ (saddleQuadratics z x).1 * b₁ (saddleQuadratics z x).2
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ :=
    contDiff_const.sub ((ha₁.comp hQ.fst).mul (hb₁.comp hQ.snd))
  have hθrange (x : Point d) : θ x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ha₀, ha⟩ := haRange (saddleQuadratics z x).1
    obtain ⟨hb₀, hb⟩ := hbRange (saddleQuadratics z x).2
    have hab := mul_le_mul_of_nonneg_right ha hb₀
    rw [one_mul] at hab
    exact ⟨sub_nonneg.mpr (hab.trans hb), sub_le_self _ (mul_nonneg ha₀ hb₀)⟩
  have hθone (x : Point d) (hx : x ∈ LocalSaddle.innerCollar B) : θ x = 1 := by
    rcases ((collars_eq B).2 ▸ hx).2 with hg | hj
    · have hzero := haZero (saddleQuadratics z x).1 (by linarith only [hg, hr])
      simp only [θ, hzero, zero_mul, sub_zero]
    · have hzero := hbZero (saddleQuadratics z x).2 (by linarith only [hj, hr])
      simp only [θ, hzero, mul_zero, sub_zero]
  have hθzero (x : Point d) (hx : x ∈ B.domain) (hxc : x ∉ LocalSaddle.collar B) :
      θ x = 0 ∧ gradient θ x = 0 := by
    have hg : (saddleQuadratics z x).1 < 5 * B.r / 4 :=
      (lt_of_not_ge fun h => hxc ⟨hx, Or.inl h⟩).trans (by linarith only [hr])
    have hj : (saddleQuadratics z x).2 < 5 * B.r / 16 :=
      (lt_of_not_ge fun h => hxc ⟨hx, Or.inr h⟩).trans (by linarith only [hr])
    have he : θ =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt hQ.fst.continuous continuous_const).mem_nhds hg,
        (isOpen_lt hQ.snd.continuous continuous_const).mem_nhds hj] with y hy hy'
      simp only [θ, haOne _ hy.le, hbOne _ hy'.le, mul_one, sub_self]
    exact ⟨he.eq_of_nhds, he.gradient_eq.trans (gradient_const x 0)⟩
  have hgradθ := hθ.continuous_gradient (by simp)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hgradθ.continuousOn
  let M := max M₀ 1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_right _ _)
  have hθabs (x : Point d) : |θ x| ≤ M := by
    rw [abs_of_nonneg (hθrange x).1]
    exact (hθrange x).2.trans (le_max_right _ _)
  have hMbound (x : Point d) (hx : x ∈ B.domain) : ‖gradient θ x‖ ≤ M :=
    (hM₀ x (hBK hx)).trans (le_max_left _ _)
  let p := gradient (LocalSaddle.lifting B)
  have hp : Continuous p := (LocalSaddle.lifting_contDiff_one B).continuous_gradient one_ne_zero
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨θ, hθ, fun x _ => hθrange x, hθone, fun x hx hxc => (hθzero x hx hxc).1,
    (2 * P ^ 2 + 8 * M ^ 2) * volume.real B.domain, ?_⟩
  intro ε w wg hw hmin
  let μ := gibbs U.U ε
  let ν := μ.restrict B.domain
  let Q : Point d → Point d := fun x => p x + wg x
  let a : Point d → Point d := fun x => θ x • Q x
  let b : Point d → Point d := fun x => θ x • p x
  let c : Point d → Point d := fun x => w x • gradient θ x
  let f : Point d → ℝ := fun x => θ x ^ 2 * ‖p x‖ ^ 2
  let j : Point d → ℝ := fun x => ‖gradient θ x‖ ^ 2 * (w x) ^ 2
  -- Apply the zero-trace multiplier twice to obtain the test θ²w.
  obtain ⟨u, ⟨hu, hgu⟩, _⟩ := (hclass w wg).mp hw
  let mulθ := TauCeti.W1p.contDiffSMul (mu := volume) (Omega := O) (p := 2)
    θ hθ hM (fun x _ => hθabs x) hMbound
  have hmul {v : TauCeti.W1p volume O 2} (hv : v ∈ TauCeti.w1p0Submodule volume O 2) :
      mulθ v ∈ TauCeti.w1p0Submodule volume O 2 :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule hθ hM (fun x _ => hθabs x) hMbound hv
  obtain ⟨v, vg, hv, _, hvg⟩ := hrepresentative ⟨mulθ (mulθ u), hmul (hmul u.property)⟩
  have hgradient (v : TauCeti.W1p volume O 2) :=
    TauCeti.W1p.gradient_contDiffSMul_ae hθ hM (fun x _ => hθabs x) hMbound v
  have hvalue :=
    TauCeti.W1p.value_contDiffSMul_ae hθ hM (fun x _ => hθabs x) hMbound
      (u : TauCeti.W1p volume O 2)
  have htest : ∀ᵐ x ∂ν, vg x = θ x • (a x - b x + (2 : ℝ) • c x) := by
    apply (gibbs_absolutelyContinuous U.U ε).restrict B.domain
    change ∀ᵐ x ∂volume.restrict B.domain, _
    filter_upwards [hvg, hgradient (mulθ u), hgradient u, hvalue,
      ae_restrict_of_ae hu, ae_restrict_of_ae hgu, ae_restrict_mem hB.measurableSet]
      with x hx hx₁ hx₂ hx₃ hux hgux hxB
    rw [indicator_of_mem hxB] at hux hgux
    change vg x = TauCeti.W1p.gradient (mulθ (mulθ u)) x at hx
    change TauCeti.W1p.gradient (mulθ (mulθ u)) x = _ at hx₁
    change TauCeti.W1p.gradient (mulθ u) x = _ at hx₂
    change TauCeti.W1p.value (mulθ u) x = _ at hx₃
    rw [hx, hx₁, hx₂, hx₃, ← hux, ← hgux]
    dsimp only [a, b, c, Q]
    simp only [smul_add, add_sub_cancel_left, smul_smul]
    module
  have hstat := (local_minimizer_range_stationary B ε w wg hw hmin).2 v vg hv
  have hQvg0 : (∫ x, ⟪Q x, vg x⟫_ℝ ∂ν) = 0 :=
    (mul_eq_zero.mp hstat).resolve_left ε.property.1.ne'
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hpLp : MemLp p 2 ν :=
    hp.continuousOn.memLp_restrict_of_subset_isCompact hK hB.measurableSet hBK 2
  have htransfer {F : Type} [NormedAddCommGroup F] {g : Point d → F}
      (hg : MemLp g 2 volume) : MemLp g 2 ν :=
    (EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume (U := U) ε hg).restrict _
  have hQLp : MemLp Q 2 ν := hpLp.add (htransfer hw.2.2.1)
  have hwLp := htransfer hw.2.1
  have hθLp : MemLp θ ⊤ ν := memLp_top_of_bound hθ.continuous.aestronglyMeasurable M
    (ae_of_all _ fun x => hθabs x)
  have hgradθLp : MemLp (gradient θ) ⊤ ν :=
    memLp_top_of_bound hgradθ.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hB.measurableSet hMbound)
  have haLp : MemLp a 2 ν := hθLp.smul hQLp
  have hbLp : MemLp b 2 ν := hθLp.smul hpLp
  have hcLp : MemLp c 2 ν := hwLp.smul hgradθLp
  have hf : Integrable f ν := by
    simpa only [b, f, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      hbLp.norm.integrable_sq
  have hj : Integrable j ν := by
    simpa only [c, j, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm] using
      hcLp.norm.integrable_sq
  have hQvg := hQLp.integrable_inner (𝕜 := ℝ) (htransfer hv.2.2.1)
  have henergy : (∫ x, ‖a x‖ ^ 2 ∂ν) ≤
      2 * (∫ x, f x ∂ν) + 8 * (∫ x, j x ∂ν) := by
    have hi := integral_mono_ae haLp.norm.integrable_sq
      (((hf.const_mul 2).add (hj.const_mul 8)).add (hQvg.const_mul 2)) (by
        filter_upwards [htest] with x hx
        have hinner : ⟪Q x, vg x⟫_ℝ = ⟪a x, a x - b x + (2 : ℝ) • c x⟫_ℝ := by
          rw [hx, real_inner_smul_right]
          exact (real_inner_smul_left _ _ _).symm
        have hb : ‖b x‖ ^ 2 = f x := by
          simp only [b, f, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have hc : ‖c x‖ ^ 2 = j x := by
          simp only [c, j, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
        have hY₁ := TauCeti.two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ)
          (ε := 1 / 2) (a x) (b x) (by norm_num)
        have hY₂ := TauCeti.two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ)
          (ε := 1 / 4) (a x) (-c x) (by norm_num)
        simp only [RCLike.re_to_real, hb, hc, inner_neg_right, norm_neg] at hY₁ hY₂
        norm_num at hY₁ hY₂
        simp only [Pi.add_apply, hinner, inner_add_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith only [hY₁, hY₂])
    simp only [Pi.add_apply] at hi
    have hfj : Integrable (fun x => 2 * f x + 8 * j x) ν :=
      (hf.const_mul 2).add (hj.const_mul 8)
    rwa [integral_add hfj (hQvg.const_mul 2),
      integral_add (hf.const_mul 2) (hj.const_mul 8), integral_const_mul,
      integral_const_mul, integral_const_mul, hQvg0, mul_zero, add_zero] at hi
  have hInnerMeas : MeasurableSet (LocalSaddle.innerCollar B) := by
    rw [(collars_eq B).2]
    exact hB.measurableSet.inter
      ((isClosed_le continuous_const hQ.fst.continuous).measurableSet.union
        (isClosed_le continuous_const hQ.snd.continuous).measurableSet)
  have hInner : (∫ x in LocalSaddle.innerCollar B, ⟪Q x, Q x⟫_ℝ ∂μ) ≤
      ∫ x, ‖a x‖ ^ 2 ∂ν := by
    calc
      _ = ∫ x in LocalSaddle.innerCollar B, ‖a x‖ ^ 2 ∂μ :=
        setIntegral_congr_fun hInnerMeas fun x hx => by
          simp only [a, hθone x hx, one_smul, real_inner_self_eq_norm_sq]
      _ ≤ _ := setIntegral_mono_set haLp.norm.integrable_sq
        (ae_of_all _ fun x => sq_nonneg ‖a x‖) (ae_of_all _ inter_subset_left)
  obtain ⟨hgap, hdecay⟩ := collar_density_gap_sharp B ε w wg hw hmin
  let E := Real.exp (-(L.H + collarRate B) / ε)
  -- The lifting gradient can only contribute on the small-axial slab of the collar.
  have hfBound : (∫ x, f x ∂ν) ≤ P ^ 2 * volume.real B.domain * E := by
    have hBfin := measure_lt_top_of_subset hBK hK.measure_lt_top.ne (μ := volume)
    let : IsFiniteMeasure (volume.restrict B.domain) := isFiniteMeasure_restrict.mpr hBfin.ne
    dsimp only [ν, μ]
    rw [gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hB.measurableSet]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
    calc
      _ ≤ ∫ _ in B.domain, P ^ 2 * E :=
        integral_mono_of_nonneg (ae_of_all _ fun x =>
          mul_nonneg (gibbsDensity_pos U.U ε x).le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (integrable_const _) <|
          (ae_restrict_mem hB.measurableSet).mono fun x hx => by
            by_cases hxc : x ∈ LocalSaddle.collar B
            · by_cases hxp : B.r / 256 < (saddleQuadratics z x).1
              · simp only [p, LocalSaddle.lifting_gradient_eq_zero B hxp, norm_zero,
                  zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
                exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
              · have hU := (hgap x hxc).2 (le_of_not_gt hxp)
                have hρE : gibbsDensity U.U ε x ≤ E := Real.exp_le_exp.mpr
                  ((div_le_div_iff_of_pos_right ε.property.1).2 (neg_le_neg hU))
                have hfP : f x ≤ P ^ 2 := by
                  calc
                    _ ≤ 1 ^ 2 * P ^ 2 := mul_le_mul
                      (pow_le_pow_left₀ (hθrange x).1 (hθrange x).2 2)
                      (pow_le_pow_left₀ (norm_nonneg _) (hP x (hBK hx)) 2)
                      (sq_nonneg _) (sq_nonneg _)
                    _ = _ := by rw [one_pow, one_mul]
                exact mul_le_mul hρE hfP (by dsimp only [f]; positivity) (Real.exp_pos _).le
                  |>.trans_eq (mul_comm E _)
            · simp only [(hθzero x hx hxc).1, zero_pow (by decide : (2 : ℕ) ≠ 0),
                zero_mul, mul_zero]
              exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring
  have hjBound : (∫ x, j x ∂ν) ≤ M ^ 2 * volume.real B.domain * E := by
    have hsub : LocalSaddle.collar B ⊆ B.domain := inter_subset_left
    have hjc : (∫ x, j x ∂ν) = ∫ x in LocalSaddle.collar B, j x ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB.measurableSet hsub
      intro x hx
      simp only [j, (hθzero x hx.1 hx.2).2, norm_zero, pow_two, zero_mul]
    have hrestrict := Measure.restrict_mono (μ := μ) hsub le_rfl
    rw [hjc]
    calc
      _ ≤ ∫ x in LocalSaddle.collar B, M ^ 2 * (w x) ^ 2 ∂μ :=
        integral_mono_ae (hj.mono_measure hrestrict)
          (((hwLp.mono_measure hrestrict).integrable_sq).const_mul _) (by
            filter_upwards [ae_mono hrestrict (ae_restrict_mem hB.measurableSet)] with x hx
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hMbound x hx) 2) (sq_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        simp only [add_sub_cancel_left] at hdecay
        exact mul_le_mul_of_nonneg_left hdecay (sq_nonneg _)
  dsimp only
  simp only [add_sub_cancel_left]
  change gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) Q Q ≤
      2 * (ε : ℝ) * (∫ x, f x ∂ν) + 8 * (ε : ℝ) * (∫ x, j x ∂ν) ∧
    2 * (ε : ℝ) * (∫ x, f x ∂ν) + 8 * (ε : ℝ) * (∫ x, j x ∂ν) ≤
      (2 * P ^ 2 + 8 * M ^ 2) * volume.real B.domain * E
  constructor
  · calc
      _ ≤ (ε : ℝ) * (2 * (∫ x, f x ∂ν) + 8 * (∫ x, j x ∂ν)) :=
        mul_le_mul_of_nonneg_left (hInner.trans henergy) ε.property.1.le
      _ = _ := by ring
  · have hsum : 0 ≤ 2 * (∫ x, f x ∂ν) + 8 * (∫ x, j x ∂ν) := by
      apply add_nonneg
      · exact mul_nonneg (by norm_num) (integral_nonneg fun x => mul_nonneg (sq_nonneg _)
          (sq_nonneg _))
      · exact mul_nonneg (by norm_num) (integral_nonneg fun x => mul_nonneg (sq_nonneg _)
          (sq_nonneg _))
    calc
      _ = (ε : ℝ) * (2 * (∫ x, f x ∂ν) + 8 * (∫ x, j x ∂ν)) := by ring
      _ ≤ 2 * (∫ x, f x ∂ν) + 8 * (∫ x, j x ∂ν) :=
        mul_le_of_le_one_left hsum ε.property.2
      _ ≤ 2 * (P ^ 2 * volume.real B.domain * E) + 8 * (M ^ 2 * volume.real B.domain * E) :=
        add_le_add (mul_le_mul_of_nonneg_left hfBound (by norm_num))
          (mul_le_mul_of_nonneg_left hjBound (by norm_num))
      _ = _ := by ring

/-- The outer collar mass of the variation and the inner collar energy have a common bound
at the sharp rate, uniformly over height saddles and noise. -/
theorem collar_estimate_sharp {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (N : SaddleNeighborhoods A 0) :
    ∃ Ccol : ℝ, ∀ (z : HeightSaddle L) (ε : Noise) (w : Point d → ℝ)
      (wg : Point d → Point d),
      LocalSaddle.MemVariation (N.box z) w wg →
      (∀ (v : Point d → ℝ) (vg : Point d → Point d),
        LocalSaddle.MemVariation (N.box z) v vg →
          gibbsEnergyOn U.U ε (N.box z).domain
              (fun x => gradient (LocalSaddle.lifting (N.box z)) x + wg x)
              (fun x => gradient (LocalSaddle.lifting (N.box z)) x + wg x) ≤
            gibbsEnergyOn U.U ε (N.box z).domain
              (fun x => gradient (LocalSaddle.lifting (N.box z)) x + vg x)
              (fun x => gradient (LocalSaddle.lifting (N.box z)) x + vg x)) →
      (∫ x in LocalSaddle.collar (N.box z), w x ^ 2 ∂gibbs U.U ε) +
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box z))
          (fun x => gradient (LocalSaddle.lifting (N.box z)) x + wg x)
          (fun x => gradient (LocalSaddle.lifting (N.box z)) x + wg x) ≤
        Ccol * Real.exp (-(L.H + collarRate (N.box z)) / ε) := by
  choose θ _hθ _hrange _hone _hzero C henergy using fun z : HeightSaddle L =>
    collar_energy_sharp (N.box z)
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Finite (HeightSaddle L) := hfinite
  obtain ⟨Ccol, hCcol⟩ := Finite.exists_le fun z => volume.real (N.box z).domain + C z
  refine ⟨Ccol, fun z ε w wg hw hmin => ?_⟩
  have hdifference := (collar_density_gap_sharp (N.box z) ε w wg hw hmin).2
  simp only [add_sub_cancel_left] at hdifference
  obtain ⟨hinner, hdecay⟩ := henergy z ε w wg hw hmin
  have hsum := add_le_add hdifference (hinner.trans hdecay)
  rw [← add_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (hCcol z) (Real.exp_pos _).le)

/-- The exact collar rates and their finite minimum are positive, with default one
when there are no height saddles. -/
theorem collar_rates_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (N : SaddleNeighborhoods A 0) :
    (∀ z : HeightSaddle L, collarRate (N.box z) = 439 * (N.box z).r / 2048 ∧
      0 < collarRate (N.box z)) ∧
    0 < minCollarRate N ∧ (∀ z, minCollarRate N ≤ collarRate (N.box z)) ∧
    (¬ Nonempty (HeightSaddle L) → minCollarRate N = 1) := by
  classical
  have hrate (z : HeightSaddle L) : 0 < collarRate (N.box z) :=
    div_pos (mul_pos (by norm_num) (N.box z).radius_pos) (by norm_num)
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Finite (HeightSaddle L) := hfinite
  refine ⟨fun z => ⟨rfl, hrate z⟩, ?_, ?_, ?_⟩
  · by_cases hne : Nonempty (HeightSaddle L)
    · rw [minCollarRate, ite_eq_left hne]
      let := hne
      obtain ⟨z, hz⟩ := (Set.range_nonempty fun z : HeightSaddle L =>
        collarRate (N.box z)).csInf_mem (Set.finite_range _)
      rw [← hz]
      exact hrate z
    · rw [minCollarRate, ite_eq_right hne]
      norm_num
  · intro z
    rw [minCollarRate, ite_eq_left (show Nonempty (HeightSaddle L) from ⟨z⟩)]
    exact csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self z)
  · intro hne
    exact ite_eq_right hne

end EyringKramer.Multiwell.Spectral

end
