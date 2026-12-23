module

public import EyringKramer.Multiwell.Hierarchy.Comparison.CompactLabels
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs

import EyringKramer.Multiwell.Comparison.CollarIncidence
import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ModifiedPotential
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Transport
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Hierarchy.Comparison.CutoffSupport

/-! # Product cutoffs on saddle boxes

The axial and transverse quadratic coordinates determine the cutoffs, collars and
gradient support. A cutoff in a realized box gives a cutoff in the original coordinates. -/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise ScalarL2 VectorL2)

open Classical in
/-- A product of smooth `[0, 1]`-valued factors in the saddle quadratic coordinates. The axial
factor is one up to `2r` and zero from `3r` onward. The transverse factor is one up to `r/2`
and zero from `3r/4` onward, and the transverse factor is omitted in dimension one. -/
def IsHierarchyBoxCutoff {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (χ : Point d → ℝ) : Prop :=
  ∃ χ₁ χ₂ : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) χ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) χ₂ ∧
    (∀ s, χ₁ s ∈ Icc 0 1 ∧ χ₂ s ∈ Icc 0 1) ∧
    (∀ s ≤ 2 * N.r, χ₁ s = 1) ∧ (∀ s, 3 * N.r ≤ s → χ₁ s = 0) ∧
    (∀ s ≤ N.r / 2, χ₂ s = 1) ∧ (∀ s, 3 * N.r / 4 ≤ s → χ₂ s = 0) ∧
    ∀ x, χ x = χ₁ (localSaddleQuadratics z x).1 *
      (if d = 1 then 1 else χ₂ (localSaddleQuadratics z x).2)

private theorem contDiff_cutoff_max_zero {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hone : ∀ t ∈ Icc 0 c, f t = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => f (max 0 t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t c with ht | ht
  · refine (contDiff_const (c := (1 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds ht] with s hs
    exact hone _ ⟨le_max_left _ _, max_le hc.le hs⟩
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_nhds (hc.trans_le ht)] with s hs
    rw [max_eq_right hs]

/-- A cutoff of the realized box has the prescribed factors in the original coordinates. -/
theorem exists_hierarchy_box_cutoff {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) {V : MorsePotential d} {L : CommonHeight V} (a : HeightSaddle L)
    (N' : SaddleBox a) (hr : N'.r = N.r) (hd : N'.domain = N.domain)
    (hQ : ∀ x, saddleQuadratics a x = localSaddleQuadratics z x) :
    ∃ χ : Point d → ℝ, IsHierarchyBoxCutoff N χ ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ N.domain ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      Multiwell.LocalSaddle.IsBoxCutoff N' χ := by
  obtain ⟨χ, hχ, α, β, hα, hβ, hrange, hαone, hαzero, hβone, hβzero, hprod⟩ :=
    Spectral.box_cutoff_exists N'
  obtain ⟨hsmooth, hbounds, hsupp, hcompact, _⟩ :=
    (realized_box_isCutoff_iff N N' hr hd hQ χ).mp hχ
  have hr' := N'.radius_pos
  have haxial : 0 < 2 * N'.r := by positivity
  have htransverse : 0 < N'.r / 2 := by positivity
  refine ⟨χ, ?_, hsmooth, hcompact, hsupp, hbounds, hχ⟩
  refine ⟨(fun t => α (max 0 t)), (fun t => β (max 0 t)),
    contDiff_cutoff_max_zero haxial hα hαone, contDiff_cutoff_max_zero htransverse hβ hβone,
    fun t => hrange (max 0 t), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [← hr] at ht
    exact hαone _ ⟨le_max_left _ _, max_le haxial.le ht⟩
  · intro t ht
    rw [← hr] at ht
    exact hαzero _ (ht.trans (le_max_right _ _))
  · intro t ht
    rw [← hr] at ht
    exact hβone _ ⟨le_max_left _ _, max_le htransverse.le ht⟩
  · intro t ht
    rw [← hr] at ht
    exact hβzero _ (ht.trans (le_max_right _ _))
  · intro x
    obtain ⟨hlam, _, _, _, _, _, hprecision, _⟩ := a.axis_spec
    have hg : 0 ≤ (saddleQuadratics a x).1 := by
      unfold saddleQuadratics
      exact div_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (by norm_num)
    have hj : 0 ≤ (saddleQuadratics a x).2 := by
      apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [star_trivial] using hprecision.posSemidef.dotProduct_mulVec_nonneg _
    rw [hprod x, ← hQ x]
    dsimp only
    rw [max_eq_right hg]
    by_cases hdim : d = 1
    · rw [ite_eq_left hdim, (Spectral.saddle_box_spec N').2.2 hdim x,
        hβone 0 ⟨le_rfl, htransverse.le⟩]
    · rw [ite_eq_right hdim, max_eq_right hj]

/-- The axial coordinate measured in the canonical orientation of the saddle. -/
def boxAxisCoordinate {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U)
    (x : Point d) : ℝ :=
  ⟪x - z.val, (saddleGeometry z).1⟫

/-- The original physical lifting of the scalar profile on the box. -/
def boxProfile {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (x : Point d) : ℝ :=
  N.p (boxAxisCoordinate z x)

/-- A box cutoff's closed gradient support. -/
def cutoffStrip {d : ℕ} (χ : Point d → ℝ) : Set (Point d) := tsupport (gradient χ)

/-- The outer collar in the sharp density estimate. -/
def outerBoxCollar {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) : Set (Point d) :=
  N.domain ∩ {x | N.r ≤ (localSaddleQuadratics z x).1 ∨
    N.r / 4 ≤ (localSaddleQuadratics z x).2}

/-- The inner collar in the sharp energy estimate. -/
def innerBoxCollar {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) : Set (Point d) :=
  N.domain ∩ {x | 2 * N.r ≤ (localSaddleQuadratics z x).1 ∨
    N.r / 2 ≤ (localSaddleQuadratics z x).2}

/-- The closed cutoff gradient support lies in the transition strips and has a
potential gap in the axial slab. -/
theorem hierarchy_cutoff_transition_strips {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes z) χ) :
    let N := B.boxes z
    let Z := cutoffStrip χ
    let Q := localSaddleQuadratics (separatingSaddlePoint z)
    IsCompact Z ∧ Z ⊆ innerBoxCollar N ∧ Disjoint Z (removedLabelBoxes B (U.U z.val)) ∧
      (∀ x ∈ Z, ((2 * N.r ≤ (Q x).1 ∧ (Q x).1 ≤ 3 * N.r ∧ (Q x).2 ≤ 3 * N.r / 4) ∨
        ((Q x).1 ≤ 3 * N.r ∧ N.r / 2 ≤ (Q x).2 ∧ (Q x).2 ≤ 3 * N.r / 4)) ∧
        x ≠ z.val ∧ ((Q x).1 < N.r / 256 → 887 * N.r / 2048 ≤ U.U x - U.U z.val)) := by
  intro N Z Q
  let H : {h : ℝ // ∃ w, IsSeparatingSaddle U w ∧ U.U w = h} :=
    ⟨U.U z.val, z.val, z.property, rfl⟩
  obtain ⟨V, L, hH, hboxes⟩ := realized_local_box_coordinates B H
  obtain ⟨a, N', ha, _, _, ⟨hr, hQ, hd, hU⟩, hcutoff⟩ := hboxes z rfl
  obtain ⟨α, β, hα, hβ, hrange, hαone, hαzero, hβone, hβzero, hprod⟩ := hχ
  have hQeq : saddleQuadratics a = Q := funext hQ
  let β' : ℝ → ℝ := if d = 1 then 1 else β
  have hβ'smooth : ContDiff ℝ (⊤ : ℕ∞) β' := by
    by_cases hdim : d = 1
    · rw [show β' = 1 from ite_eq_left hdim, Pi.one_def]
      exact contDiff_const
    · rw [show β' = β from ite_eq_right hdim]
      exact hβ
  have hfactor (x : Point d) : χ x = α (Q x).1 * β' (Q x).2 := by
    by_cases hdim : d = 1
    · simpa only [β', ite_eq_left hdim, Pi.one_apply] using hprod x
    · simpa only [β', ite_eq_right hdim] using hprod x
  have hβ'eval (x : Point d) : β' (Q x).2 = β (Q x).2 := by
    by_cases hdim : d = 1
    · have hj0 : (Q x).2 = 0 := by rw [← hQeq, (Spectral.saddle_box_spec N').2.2 hdim x]
      rw [show β' = 1 from ite_eq_left hdim, Pi.one_apply, hj0,
        hβone 0 (half_pos N.radius_pos).le]
    · rw [show β' = β from ite_eq_right hdim]
  have hzero (x : Point d) (hx : 3 * N.r ≤ (Q x).1 ∨ 3 * N.r / 4 ≤ (Q x).2) :
      χ x = 0 := by
    rw [hfactor, hβ'eval]
    rcases hx with hg | hj
    · rw [hαzero _ hg, zero_mul]
    · rw [hβzero _ hj, mul_zero]
  obtain ⟨hsmooth, hcompact, hsub, hrect⟩ :=
    hierarchy_box_cutoff_support N χ hα hβ hαzero
      (hβone 0 (half_pos N.radius_pos).le) hβzero hprod
  have hχ' : Multiwell.LocalSaddle.IsBoxCutoff N' χ := by
    apply (hcutoff χ).mpr
    refine ⟨hsmooth, ?_, hsub, hcompact, ?_, hzero, α, β', hα, hβ'smooth, ?_, hfactor⟩
    · intro x
      rw [hfactor, hβ'eval]
      obtain ⟨hg0, hg1⟩ := (hrange (Q x).1).1
      obtain ⟨hj0, hj1⟩ := (hrange (Q x).2).2
      exact ⟨mul_nonneg hg0 hj0, (mul_le_of_le_one_left hj0 hg1).trans hj1⟩
    · intro x hg hj
      rw [hfactor, hβ'eval, hαone _ hg, hβone _ hj, mul_one]
    · exact fun hdim => ite_eq_left hdim
  have hcollar : Z ⊆ innerBoxCollar N := by
    change tsupport (gradient χ) ⊆ innerBoxCollar (B.boxes z)
    simpa only [Multiwell.LocalSaddle.innerCollar, innerBoxCollar, hr, hQ, hd] using
      (Multiwell.Comparison.cutoff_gradient_support N' χ hχ')
  have hdisjoint : Disjoint Z (removedLabelBoxes B (U.U z.val)) := by
    refine Set.disjoint_left.mpr fun x hx hxremoved => ?_
    obtain ⟨w, hw⟩ := mem_iUnion.mp hxremoved
    obtain ⟨_, hw⟩ := mem_iUnion.mp hw
    by_cases heq : w = z
    · subst w
      change (Q x).1 < N.r ∧ (Q x).2 < N.r / 4 at hw
      rcases (hcollar hx).2 with h | h <;> linarith only [h, hw.1, hw.2, N.radius_pos]
    · have hwbox : x ∈ (B.boxes w).domain := by
        exact ⟨by linarith only [hw.1, (B.boxes w).radius_pos],
          by linarith only [hw.2, (B.boxes w).radius_pos]⟩
      exact Set.disjoint_left.mp (B.disjoint (Ne.symm heq))
        (subset_closure (hcollar hx).1) (subset_closure hwbox)
  have hgrad : Z ⊆ tsupport χ := closure_minimal
    (fun _ hx => by_contra fun hn => hx (TauCeti.gradient_of_notMem_tsupport hn)) isClosed_closure
  refine ⟨hcompact.gradient, hcollar, hdisjoint, fun x hx => ?_⟩
  obtain ⟨hg, hj⟩ := hrect (hgrad hx)
  have hplateau : 2 * N.r ≤ (Q x).1 ∨ N.r / 2 ≤ (Q x).2 := (hcollar hx).2
  refine ⟨hplateau.elim (fun h => Or.inl ⟨h, hg, hj⟩)
    (fun h => Or.inr ⟨hg, h, hj⟩), ?_, ?_⟩
  · intro heq
    have hcenter : Q z.val = (0, 0) := by
      rw [← hQeq, ← ha]
      simp only [saddleQuadratics, sub_self, inner_zero_left, zero_pow two_ne_zero,
        mul_zero, zero_div, zero_smul, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero]
    rw [heq, hcenter] at hplateau
    rcases hplateau with h | h <;> linarith only [h, N.radius_pos]
  · intro hgsmall
    have hjlarge : N.r / 2 ≤ (Q x).2 := hplateau.resolve_left (by
      intro h
      linarith only [h, hgsmall, N.radius_pos])
    have hxbox : x ∈ closure N.domain := subset_closure (hcollar hx).1
    have hlower := Spectral.potential_lower_on_closed_box N' x (hd ▸ hxbox)
    rw [hH, hQ, hU hxbox] at hlower
    change U.U z.val - (9 / 8) * (Q x).1 + (7 / 8) * (Q x).2 ≤ U.U x at hlower
    linarith only [hlower, hgsmall, hjlarge]

end EyringKramer.Multiwell.Hierarchy

end
