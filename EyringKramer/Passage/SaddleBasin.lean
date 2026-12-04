/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.DescendingField
public import EyringKramer.Passage.NeckScale
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.SublevelConnected
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# The saddle disk and the two passage basins

The longitudinal component of a convergent trajectory vanishes once the trajectory
enters the linear neighborhood. The potential at the transverse rim then prevents
the trajectory from having entered the disk at a positive time.

The two sides of the neck have constant basin labels by transverse convexity.
Connectedness of the sublevel forces these labels to be distinct.
-/

public noncomputable section

open Filter Set Topology Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The saddle coordinates of `V.z + s • saddleAxis V + y` are `s` and `y`
when `y` is orthogonal to the saddle axis. -/
theorem saddle_coords_add_axis_transverse (V : EKPotential d) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ) :
    saddleS V (V.z + s • saddleAxis V + y) = s ∧
      saddleY V (V.z + s • saddleAxis V + y) = y := by
  have he : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (saddleAxis_spec V).2.1, one_pow]
  have hy' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  have hsub : V.z + s • saddleAxis V + y - V.z = s • saddleAxis V + y := by
    rw [add_assoc, add_sub_cancel_left]
  have hs : saddleS V (V.z + s • saddleAxis V + y) = s := by
    rw [saddleS, hsub, inner_add_right, inner_smul_right, he, mul_one, hy', add_zero]
  exact ⟨hs, by rw [saddleY, hs, hsub, add_sub_cancel_left]⟩

private theorem saddle_coords_add_transverse (V : EKPotential d) {y : Ambient d}
    (hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ) :
    saddleS V (V.z + y) = 0 ∧ saddleY V (V.z + y) = y := by
  simpa only [zero_smul, add_zero] using saddle_coords_add_axis_transverse V 0 hy

private theorem saddleDisk_subset_flowBasin {V : EKPotential d} {r h : ℝ} (hr : 0 < r)
    {X : Ambient d → Ambient d} (hX : IsDescendingField V r X) :
    saddleDisk V r h ⊆ flowBasin X V.z := by
  intro x hx
  obtain ⟨hs, hq, _⟩ := hx
  let y := saddleY V x
  let γ := fun t : ℝ => V.z + Real.exp (-t) • y
  have hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ :=
    saddleY_mem_orthogonal V (saddleAxis_spec V).2.1 x
  have hγ₀ : γ 0 = x := by
    have hsplit := eq_add_saddleS_smul_add_saddleY V x
    rw [hs, zero_smul, add_zero] at hsplit
    simpa only [γ, neg_zero, Real.exp_zero, one_smul, y] using hsplit.symm
  have hγ' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt γ (X (γ t)) t := by
    obtain ⟨hsγ, hyγ⟩ := saddle_coords_add_transverse V
      ((ℝ ∙ saddleAxis V)ᗮ.smul_mem (Real.exp (-t)) hy)
    change saddleS V (γ t) = 0 at hsγ
    change saddleY V (γ t) = Real.exp (-t) • y at hyγ
    have ha : Real.exp (-t) ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have hqγ : saddleTransQuad V (saddleY V (γ t)) ≤ r := by
      rw [hyγ, saddleTransQuad_smul]
      calc
        Real.exp (-t) ^ 2 * saddleTransQuad V y ≤ Real.exp (-t) ^ 2 * r :=
          mul_le_mul_of_nonneg_left hq.le (sq_nonneg _)
        _ ≤ r := mul_le_of_le_one_left hr.le ha
    rw [hX.eq_linear.self_of_nhdsSet (γ t) ⟨hsγ, hqγ⟩, hsγ, zero_smul, zero_sub, hyγ]
    simpa only [γ, mul_neg_one, neg_smul] using
      (((hasDerivAt_id' t).fun_neg.exp).smul_const y).const_add V.z
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hγlim : Tendsto γ atTop (𝓝 V.z) := by
    simpa only [γ, zero_smul, add_zero] using
      (tendsto_const_nhds (x := V.z)).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.smul (tendsto_const_nhds (x := y)))
  apply hγlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hlip.eqOn_forwardSemiflow (b := t + 1) (by linarith only [ht]) hγ₀ (mapsTo_univ _ _)
    (fun s hs => (hγ' s hs.1).hasDerivWithinAt) ⟨ht, lt_add_one t⟩

/-- On any convex time interval in the linear neighborhood, the integrating
factor for the longitudinal coordinate is constant. -/
private theorem saddle_exp_mul_saddleS_eq {V : EKPotential d}
    {X : Ambient d → Ambient d} {u : ℝ → Ambient d} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (X (u t)) I t)
    (hlin : ∀ t ∈ I, X (u t) = saddleS V (u t) • saddleAxis V - saddleY V (u t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    Real.exp (-s) * saddleS V (u s) = Real.exp (-t) * saddleS V (u t) := by
  have he := (saddleAxis_spec V).2.1
  have hee : ⟪saddleAxis V, saddleAxis V⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hderiv (q : ℝ) (hq : q ∈ I) :
      HasDerivWithinAt (fun q => saddleS V (u q)) (saddleS V (u q)) I q := by
    have hinner : ⟪saddleAxis V, saddleY V (u q)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (saddleY_mem_orthogonal V he _)
    have h := (innerSL ℝ (saddleAxis V)).hasFDerivAt.comp_hasDerivWithinAt q
      ((hu q hq).sub_const V.z)
    simpa only [Function.comp_def, innerSL_apply_apply, saddleS, hlin q hq, inner_sub_right,
      inner_smul_right, hee, mul_one, hinner, sub_zero] using h
  have hsub : uIcc s t ⊆ I := hI.ordConnected.uIcc_subset hs ht
  have hsol := TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul
    (v := fun q => saddleS V (u q)) (c := 1) (s := s) (t := t)
    (fun q hq => by simpa only [one_smul] using (hderiv q (hsub hq)).mono hsub)
  have hexp : -(t : ℝ) + (t - s) = -s := by ring
  rw [hsol, one_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add, hexp]

private theorem saddleS_eq_zero_of_tendsto_of_linear {V : EKPotential d}
    {X : Ambient d → Ambient d} {u : ℝ → Ambient d} {a : ℝ}
    (hu : ∀ t ∈ Ici a, HasDerivWithinAt u (X (u t)) (Ici a) t)
    (hlin : ∀ t ∈ Ici a, X (u t) = saddleS V (u t) • saddleAxis V - saddleY V (u t))
    (hlim : Tendsto u atTop (𝓝 V.z)) : saddleS V (u a) = 0 := by
  have hscont := continuous_saddleS V
  have hsz : saddleS V V.z = 0 := by rw [saddleS, sub_self, inner_zero_right]
  have hslim : Tendsto (fun t => saddleS V (u t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hsz] using hscont.continuousAt.tendsto.comp hlim
  have hweightlim : Tendsto (fun t => Real.exp (-t) * saddleS V (u t)) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul hslim
  have hzero : Real.exp (-a) * saddleS V (u a) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hweightlim
      ((eventually_ge_atTop a).mono fun _ ht =>
        saddle_exp_mul_saddleS_eq (convex_Ici a) hu hlin le_rfl ht)
  exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne'

private theorem mem_saddleDisk_of_mem_flowBasin {V : EKPotential d} {r h : ℝ}
    (hr : 0 < r) {X : Ambient d → Ambient d} (hX : IsDescendingField V r X)
    (hrim : ∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ, saddleTransQuad V y = r → h < V.U (V.z + y))
    {x : Ambient d} (hx : V.U x ≤ h) (hlim : x ∈ flowBasin X V.z) :
    x ∈ saddleDisk V r h := by
  let u := fun t : ℝ => TauCeti.forwardSemiflow X univ t x
  change Tendsto u atTop (𝓝 V.z) at hlim
  obtain ⟨hglobal, htrap, _⟩ := hX.tendsto_criticalPoint x
  have hlip : LocallyLipschitzOn univ X :=
    (hX.contDiff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hu (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt u (X (u t)) (Ici 0) t := by
    rw [← hglobal] at ht ⊢
    exact hlip.hasDerivWithinAt_forwardSemiflow ht
  have hcont : ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousWithinAt
  have hscont := continuous_saddleS V
  have hqcont := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
  have hsz : saddleS V V.z = 0 := by rw [saddleS, sub_self, inner_zero_right]
  have hqz : saddleTransQuad V (saddleY V V.z) = 0 := by
    simp only [saddleY, hsz, zero_smul, sub_self, saddleTransQuad, WithLp.ofLp_zero,
      mulVec_zero, dotProduct_zero, mul_zero]
  obtain ⟨W, hWopen, hWdisk, hWlin⟩ := eventually_nhdsSet_iff_exists.mp hX.eq_linear
  have hzW : V.z ∈ W := hWdisk (a := V.z) ⟨hsz, hqz ▸ hr.le⟩
  have hzq : saddleTransQuad V (saddleY V V.z) < r := hqz ▸ hr
  have hqtail : ∀ᶠ t in atTop, saddleTransQuad V (saddleY V (u t)) < r :=
    hlim.eventually ((isOpen_lt hqcont continuous_const).mem_nhds hzq)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hlim.eventually (hWopen.mem_nhds hzW)).and hqtail)
  let a := max T 0
  have ha : 0 ≤ a := le_max_right _ _
  have hTa : T ≤ a := le_max_left _ _
  have haS : saddleS V (u a) = 0 :=
    saddleS_eq_zero_of_tendsto_of_linear
      (fun q hq => (hu q (ha.trans hq)).mono (Ici_subset_Ici.mpr ha))
      (fun q hq => hWlin _ (hT q (hTa.trans hq)).1) hlim
  -- All times on the central disk form a relatively closed and open set. The rim
  -- estimate makes the transverse inequality strict even at a limit time.
  let A : Set (Ici (0 : ℝ)) :=
    {t | saddleS V (u t) = 0 ∧ saddleTransQuad V (saddleY V (u t)) ≤ r}
  have hstrict {t : Ici (0 : ℝ)} (ht : t ∈ A) :
      saddleTransQuad V (saddleY V (u t)) < r := by
    refine lt_of_le_of_ne ht.2 (fun heq => ?_)
    have hsplit := eq_add_saddleS_smul_add_saddleY V (u t)
    rw [ht.1, zero_smul, add_zero] at hsplit
    have hlt := hrim _ (saddleY_mem_orthogonal V (saddleAxis_spec V).2.1 _) heq
    rw [← hsplit] at hlt
    exact hlt.not_ge ((htrap t t.property).trans hx)
  have hc : Continuous (fun t : Ici (0 : ℝ) => u t) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have hqtime := hqcont.comp hc
  have hclosed : IsClosed A :=
    (isClosed_eq (hscont.comp hc) continuous_const).inter (isClosed_le hqtime continuous_const)
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have huW : u t ∈ W := hWdisk ht
    have hnear := (hcont t t.property).preimage_mem_nhdsWithin (hWopen.mem_nhds huW)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    have hball : t ∈ Subtype.val ⁻¹' Metric.ball (t : ℝ) ε := Metric.mem_ball_self hε
    have hnb := (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds hball
    have hnq := (isOpen_lt hqtime continuous_const).mem_nhds (hstrict ht)
    refine Filter.mem_of_superset (inter_mem hnb hnq) ?_
    rintro q ⟨hq, hq'⟩
    have hfac := saddle_exp_mul_saddleS_eq ((convex_ball (t : ℝ) ε).inter (convex_Ici 0))
      (fun s hs => (hu s hs.2).mono inter_subset_right)
      (fun s hs => hWlin _ (hεW hs))
      (s := (q : ℝ)) (t := (t : ℝ)) ⟨hq, q.property⟩ ⟨hball, t.property⟩
    rw [ht.1, mul_zero] at hfac
    exact ⟨(mul_eq_zero.mp hfac).resolve_left (Real.exp_pos _).ne', hq'.le⟩
  have hA : A.Nonempty := ⟨⟨a, ha⟩, haS, (hT a hTa).2.le⟩
  have : ConnectedSpace (Ici (0 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Ici
  let t₀ : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have ht₀ : t₀ ∈ A := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ hA]
    exact mem_univ _
  have hux : u 0 = x := TauCeti.forwardSemiflow_zero X univ x
  have hs₀ : saddleS V (u 0) = 0 := ht₀.1
  have hq₀ : saddleTransQuad V (saddleY V (u 0)) < r := hstrict (t := t₀) ht₀
  rw [hux] at hs₀ hq₀
  exact ⟨hs₀, hq₀, hx⟩

/-- For levels just above the saddle, the transverse rim lies above the level and the saddle's
attraction basin in the sublevel is exactly the central disk. -/
theorem IsDescendingField.sublevel_inter_flowBasin_saddle {d : ℕ} {V : EKPotential d} {r : ℝ}
    (hr : IsNeckScale V r) :
    ∃ h₀ > V.U V.z,
      ∀ {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        IsDescendingField V r X → ∀ h ∈ Ioc (V.U V.z) h₀,
          (∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ, saddleTransQuad V y = r → h < V.U (V.z + y)) ∧
            {x | V.U x ≤ h} ∩ flowBasin X V.z = saddleDisk V r h := by
  obtain ⟨r', hrr', hbounds⟩ := hr.potential_bounds
  have hr₀ := hr.pos
  refine ⟨V.U V.z + r / 2, by linarith only [hr₀], ?_⟩
  intro X hX h hh
  have hrim (y : Ambient d) (hy : y ∈ (ℝ ∙ saddleAxis V)ᗮ)
      (hq : saddleTransQuad V y = r) : h < V.U (V.z + y) := by
    obtain ⟨hs, hy'⟩ := saddle_coords_add_transverse V hy
    have hg : saddleLongQuad V (saddleS V (V.z + y)) = 0 := by
      simp only [hs, saddleLongQuad, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    have hbox : V.z + y ∈ neckBox V r' := by
      change saddleLongQuad V (saddleS V (V.z + y)) < 5 * r' ∧
        saddleTransQuad V (saddleY V (V.z + y)) < 2 * r'
      rw [hg, hy', hq]
      constructor <;> linarith only [hr₀, hrr']
    have hU := (hbounds _ hbox).1
    rw [hg, hy', hq] at hU
    exact lt_of_le_of_lt hh.2 (by linarith only [hr₀, hU])
  refine ⟨hrim, subset_antisymm ?_ ?_⟩
  · rintro x ⟨hx, hlim⟩
    exact mem_saddleDisk_of_mem_flowBasin hr₀ hX hrim hx hlim
  · intro x hx
    exact ⟨hx.2.2, saddleDisk_subset_flowBasin hr₀ hX hx⟩

private theorem saddle_axis_coords (V : EKPotential d) (s : ℝ) :
    saddleS V (V.z + s • saddleAxis V) = s ∧
      saddleTransQuad V (saddleY V (V.z + s • saddleAxis V)) = 0 := by
  obtain ⟨hs, hy⟩ := saddle_coords_add_axis_transverse V s
    ((ℝ ∙ saddleAxis V)ᗮ.zero_mem)
  rw [add_zero] at hs hy
  exact ⟨hs, by rw [hy, saddleTransQuad, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
    mul_zero]⟩

private theorem saddle_axis_energy_le {V : EKPotential d} {r : ℝ} (hr : IsNeckScale V r)
    {s : ℝ} (hs : saddleLongQuad V s ≤ 4 * r) :
    V.U (V.z + s • saddleAxis V) ≤ V.U V.z := by
  obtain ⟨r', hrr', hbounds⟩ := hr.potential_bounds
  obtain ⟨hs', hy⟩ := saddle_axis_coords V s
  have hr₀ := hr.pos
  have hbox : V.z + s • saddleAxis V ∈ neckBox V r' := by
    change saddleLongQuad V (saddleS V (V.z + s • saddleAxis V)) < 5 * r' ∧
      saddleTransQuad V (saddleY V (V.z + s • saddleAxis V)) < 2 * r'
    rw [hs', hy]
    exact ⟨by linarith only [hs, hr₀, hrr'], by linarith only [hr₀, hrr']⟩
  have hU := (hbounds _ hbox).2
  rw [hs', hy, mul_zero, zero_sub] at hU
  have hg : 0 ≤ saddleLongQuad V s := by
    unfold saddleLongQuad
    exact mul_nonneg (div_nonneg (saddleAxis_spec V).1.le (by norm_num)) (sq_nonneg _)
  linarith only [hU, hg]

/-- In the larger transverse box, each sublevel side is joined through its half-axis. -/
private theorem exists_isPreconnected_neckSide {V : EKPotential d} {r : ℝ}
    (hr : IsNeckScale V r) :
    ∃ r' > r, ∀ h ≥ V.U V.z, ∀ σ : ℝ, IsPreconnected
      {x | saddleLongQuad V (saddleS V x) ≤ 4 * r ∧
        saddleTransQuad V (saddleY V x) < 2 * r' ∧ V.U x ≤ h ∧ 0 < σ * saddleS V x} := by
  obtain ⟨r', hrr', _, hconv⟩ := hr.exists_box
  have hr₀ := hr.pos
  have hwidth : 0 < 2 * r' := by linarith only [hr₀, hrr']
  refine ⟨r', hrr', fun h hh σ => ?_⟩
  let axis := fun s : ℝ => V.z + s • saddleAxis V
  let N := {x | saddleLongQuad V (saddleS V x) ≤ 4 * r ∧
    saddleTransQuad V (saddleY V x) < 2 * r' ∧ V.U x ≤ h ∧ 0 < σ * saddleS V x}
  let J := {s : ℝ | saddleLongQuad V s ≤ 4 * r ∧ 0 < σ * s}
  have haxis : MapsTo axis J N := by
    intro s hs
    obtain ⟨hs', hy⟩ := saddle_axis_coords V s
    change saddleLongQuad V (saddleS V (axis s)) ≤ 4 * r ∧
      saddleTransQuad V (saddleY V (axis s)) < 2 * r' ∧
      V.U (axis s) ≤ h ∧ 0 < σ * saddleS V (axis s)
    rw [show saddleS V (axis s) = s from hs',
      show saddleTransQuad V (saddleY V (axis s)) = 0 from hy]
    exact ⟨hs.1, hwidth, (saddle_axis_energy_le hr hs.1).trans hh, hs.2⟩
  have hJ : Convex ℝ J := by
    have hg : ConvexOn ℝ univ (saddleLongQuad V) :=
      (Even.convexOn_pow (𝕜 := ℝ) (even_two (α := ℕ))).smul
        (div_nonneg (saddleAxis_spec V).1.le (by norm_num))
    have hlong : Convex ℝ {s : ℝ | saddleLongQuad V s ≤ 4 * r} := by
      simpa only [mem_univ, true_and] using hg.convex_le (4 * r)
    exact hlong.inter ((convex_Ioi (0 : ℝ)).smul_preimage σ)
  have htrans (x : Ambient d) (hx : x ∈ N) : JoinedIn N x (axis (saddleS V x)) := by
    let s := saddleS V x
    let y := saddleY V x
    let f := fun w : Ambient d => axis s + w
    let T := {w : Ambient d | w ∈ (ℝ ∙ saddleAxis V)ᗮ ∧ saddleTransQuad V w < 2 * r'}
    have hT : ConvexOn ℝ T (V.U ∘ f) :=
      (hconv s (by linarith only [show saddleLongQuad V s ≤ 4 * r from hx.1,
        hr₀, hrr'])).convexOn
    have hy : y ∈ T := ⟨saddleY_mem_orthogonal V (saddleAxis_spec V).2.1 x, hx.2.1⟩
    have hzero : (0 : Ambient d) ∈ T := by
      refine ⟨Submodule.zero_mem _, ?_⟩
      simpa only [saddleTransQuad, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
        mul_zero] using hwidth
    have hfx : f y = x := (eq_add_saddleS_smul_add_saddleY V x).symm
    have hf0 : f 0 = axis s := add_zero _
    have hseg : JoinedIn {w ∈ T | (V.U ∘ f) w ≤ h} y 0 :=
      .of_segment_subset ((hT.convex_le h).segment_subset
        ⟨hy, show V.U (f y) ≤ h from hfx ▸ hx.2.2.1⟩
        ⟨hzero, show V.U (f 0) ≤ h from hf0 ▸ (haxis ⟨hx.1, hx.2.2.2⟩).2.2.1⟩)
    have hj := hseg.map (f := f) (by unfold f; fun_prop)
    rw [hfx, hf0] at hj
    apply hj.mono
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hs, hy'⟩ := saddle_coords_add_axis_transverse V s hw.1.1
    change saddleLongQuad V (saddleS V (f w)) ≤ 4 * r ∧
      saddleTransQuad V (saddleY V (f w)) < 2 * r' ∧ V.U (f w) ≤ h ∧ 0 < σ * saddleS V (f w)
    rw [show saddleS V (f w) = s from hs, show saddleY V (f w) = w from hy']
    exact ⟨hx.1, hw.1.2, hw.2, hx.2.2.2⟩
  change IsPreconnected N
  apply isPreconnected_of_forall_pair
  intro x hx x' hx'
  have hj : JoinedIn J (saddleS V x) (saddleS V x') :=
    .of_segment_subset (hJ.segment_subset ⟨hx.1, hx.2.2.2⟩ ⟨hx'.1, hx'.2.2.2⟩)
  have hj' := (hj.map (f := axis) (by unfold axis; fun_prop)).mono haxis.image_subset
  obtain ⟨p, hp⟩ := ((htrans x hx).trans hj').trans (htrans x' hx').symm
  exact ⟨range p, range_subset_iff.mpr hp, ⟨0, p.source⟩, ⟨1, p.target⟩,
    isPreconnected_range p.continuous⟩

/-- The two sides of the closed neck in a low sublevel lead to different minima. -/
theorem IsDescendingField.exists_isFlowOrientation {d : ℕ} {V : EKPotential d} {r : ℝ}
    (hr : IsNeckScale V r)
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsDescendingField V r X) :
    ∃ h₀ > V.U V.z, ∀ h ∈ Ioc (V.U V.z) h₀,
      (∀ x ∈ {x | V.U x ≤ h} \ saddleDisk V r h,
        (x ∈ flowBasin X V.mA ∨ x ∈ flowBasin X V.mB) ∧
          ∀ᶠ y in 𝓝[{x | V.U x ≤ h} \ saddleDisk V r h] x,
            (y ∈ flowBasin X V.mA ↔ x ∈ flowBasin X V.mA)) ∧
      ∃ ς, IsFlowOrientation V X ς ∧ ∀ x,
        saddleLongQuad V (saddleS V x) ≤ 4 * r → saddleTransQuad V (saddleY V x) ≤ r →
        V.U x ≤ h → (ς * saddleS V x < 0 → x ∈ flowBasin X V.mA) ∧
          (0 < ς * saddleS V x → x ∈ flowBasin X V.mB) := by
  obtain ⟨h₀, hh₀, hbasin⟩ := IsDescendingField.sublevel_inter_flowBasin_saddle hr
  obtain ⟨r', hrr', hpre⟩ := exists_isPreconnected_neckSide hr
  have hr₀ := hr.pos
  have hrwidth : r < 2 * r' := by linarith only [hr₀, hrr']
  refine ⟨h₀, hh₀, fun h hh => ?_⟩
  let K := {x | V.U x ≤ h}
  let D := saddleDisk V r h
  let C := K \ D
  let A := flowBasin X V.mA
  let B := flowBasin X V.mB
  let S := fun σ : ℝ => {x | saddleLongQuad V (saddleS V x) ≤ 4 * r ∧
    saddleTransQuad V (saddleY V x) < 2 * r' ∧ V.U x ≤ h ∧ 0 < σ * saddleS V x}
  obtain ⟨hrim, hD⟩ := hbasin hX h hh
  change K ∩ flowBasin X V.z = D at hD
  have hK : IsPathConnected K := (isCompact_isPathConnected_sublevel V hh.1 hrim).2
  have hA := hX.minimum_invariant_nhds_isOpen_flowBasin (Or.inl rfl : V.mA = V.mA ∨ V.mA = V.mB)
  have hB := hX.minimum_invariant_nhds_isOpen_flowBasin (Or.inr rfl : V.mB = V.mA ∨ V.mB = V.mB)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr
    (fun _ hxA hxB => V.isEKPotential.mA_ne_mB (tendsto_nhds_unique hxA hxB))
  have hDdisj {m : Ambient d} (hm : m ≠ V.z) : Disjoint D (flowBasin X m) := by
    rw [← hD, Set.disjoint_left]
    intro x hx hx'
    exact hm (tendsto_nhds_unique hx' hx.2)
  have hcover : C ⊆ A ∪ B := by
    intro x hx
    obtain ⟨_, _, m, hm, hlim⟩ := hX.tendsto_criticalPoint x
    rcases hm with rfl | rfl | rfl
    · exact Or.inl hlim
    · exact Or.inr hlim
    · exact (hx.2 (hD ▸ (show x ∈ K ∩ flowBasin X V.z from ⟨hx.1, hlim⟩))).elim
  refine ⟨?_, ?_⟩
  · intro x hx
    refine ⟨hcover hx, ?_⟩
    rcases hcover hx with hxA | hxB
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.2.mem_nhds hxA)] with y hy
      exact iff_of_true hy hxA
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.2.mem_nhds hxB)] with y hy
      exact iff_of_false (fun hyA => Set.disjoint_left.mp hdisj hyA hy)
        (fun hxA => Set.disjoint_left.mp hdisj hxA hxB)
  have hside (σ : ℝ) : S σ ⊆ A ∨ S σ ⊆ B := by
    apply (hpre h hh.1.le σ).subset_or_subset hA.2 hB.2 hdisj
    intro x hx
    exact hcover ⟨hx.2.2.1, fun hxd => by
      have hs := hx.2.2.2
      rw [hxd.1, mul_zero] at hs
      exact (lt_irrefl 0) hs⟩
  -- The open neck contains the disk. Its remaining points on the sublevel
  -- are on the two signed sides.
  have hNopen := isOpen_neck V r
  have hDN : D ⊆ neck V r := by
    intro x hx
    refine ⟨?_, hx.2.1⟩
    change saddleLongQuad V (saddleS V x) < 4 * r
    rw [hx.1]
    simpa only [saddleLongQuad, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      mul_pos (by norm_num : (0 : ℝ) < 4) hr₀
  have hNside : C ∩ neck V r ⊆ S (-1) ∪ S 1 := by
    intro x hx
    have hs : saddleS V x ≠ 0 := fun heq => hx.1.2 ⟨heq, hx.2.2, hx.1.1⟩
    rcases lt_or_gt_of_ne hs with hs | hs
    · exact Or.inl ⟨hx.2.1.le, hx.2.2.trans hrwidth, hx.1.1,
        by simpa only [neg_one_mul, neg_pos] using hs⟩
    · exact Or.inr ⟨hx.2.1.le, hx.2.2.trans hrwidth, hx.1.1,
        by simpa only [one_mul] using hs⟩
  have hmin {m : Ambient d} (hm : m = V.mA ∨ m = V.mB) : m ∈ K ∩ flowBasin X m := by
    obtain ⟨c, hmc, _, _, hconv⟩ :=
      (hX.minimum_invariant_nhds_isOpen_flowBasin hm).1 1 zero_lt_one
    refine ⟨?_, hconv m (mem_connectedComponentIn hmc)⟩
    have hhV := V.isEKPotential.height
    rcases hm with rfl | rfl
    · exact ((le_max_left _ _).trans_lt hhV).le.trans hh.1.le
    · exact ((le_max_right _ _).trans_lt hhV).le.trans hh.1.le
  -- Assign the disk the common label if the two sides agree. This would give
  -- a separation of the sublevel by the minimum basins with the neck added to one.
  have hnotSame {P Q : Set (Ambient d)} (hP : IsOpen P) (hQ : IsOpen Q)
      (hPQ : Disjoint P Q) (hDQ : Disjoint D Q) (hc : C ⊆ P ∪ Q) (hp : (K ∩ P).Nonempty)
      (hq : (K ∩ Q).Nonempty) (hneg : S (-1) ⊆ P) (hpos : S 1 ⊆ P) : False := by
    have hne : C ∩ neck V r ⊆ P := fun _ hx => (hNside hx).elim (hneg ·) (hpos ·)
    have hcov : K ⊆ (P ∪ neck V r) ∪ Q := by
      intro x hx
      by_cases hxd : x ∈ D
      · exact Or.inl (Or.inr (hDN hxd))
      · exact (hc ⟨hx, hxd⟩).imp Or.inl id
    have hsep : K ∩ ((P ∪ neck V r) ∩ Q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxP | hxN, hxQ⟩
      · exact Set.disjoint_left.mp hPQ hxP hxQ
      · have hxD : x ∉ D := fun hxd => Set.disjoint_left.mp hDQ hxd hxQ
        exact Set.disjoint_left.mp hPQ (hne ⟨⟨hx, hxD⟩, hxN⟩) hxQ
    rcases (isPreconnected_iff_subset_of_disjoint.mp hK.isConnected.isPreconnected)
      _ _ (hP.union hNopen) hQ hcov hsep with hsub | hsub
    · obtain ⟨q, hqK, hqQ⟩ := hq
      have : q ∈ K ∩ ((P ∪ neck V r) ∩ Q) := ⟨hqK, hsub hqK, hqQ⟩
      exact notMem_empty q (hsep ▸ this)
    · obtain ⟨p, hpK, hpP⟩ := hp
      exact Set.disjoint_left.mp hPQ hpP (hsub hpK)
  have hmA := hmin (Or.inl rfl : V.mA = V.mA ∨ V.mA = V.mB)
  have hmB := hmin (Or.inr rfl : V.mB = V.mA ∨ V.mB = V.mB)
  have hfinish (ς : ℝ) (hς : ς = 1 ∨ ς = -1) (hneg : S (-ς) ⊆ A) (hpos : S ς ⊆ B) :
      IsFlowOrientation V X ς ∧ ∀ x, saddleLongQuad V (saddleS V x) ≤ 4 * r →
        saddleTransQuad V (saddleY V x) ≤ r → V.U x ≤ h →
        (ς * saddleS V x < 0 → x ∈ A) ∧ (0 < ς * saddleS V x → x ∈ B) := by
    refine ⟨⟨hς, ?_⟩, ?_⟩
    · have hlam := (saddleAxis_spec V).1
      have hL : 0 < neckL V r := Real.sqrt_pos.mpr (by positivity)
      refine ⟨neckL V r, hL, fun t ht => ?_⟩
      have haxis (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
          V.z + (t * ε) • saddleAxis V ∈ S ε := by
        have hs : t * ε ∈ neckI V r := by
          rw [neckI_eq_Ioo V hlam]
          rcases hε with rfl | rfl
          · rw [mul_one]
            exact ⟨(neg_neg_of_pos hL).trans ht.1, ht.2⟩
          · rw [mul_neg_one]
            exact ⟨neg_lt_neg ht.2, (neg_neg_of_pos ht.1).trans hL⟩
        have hsl : saddleLongQuad V (t * ε) ≤ 4 * r :=
          (show saddleLongQuad V (t * ε) < 4 * r from hs).le
        obtain ⟨hS, hY⟩ := saddle_axis_coords V (t * ε)
        change saddleLongQuad V (saddleS V _) ≤ 4 * r ∧
          saddleTransQuad V (saddleY V _) < 2 * r' ∧ V.U _ ≤ h ∧ 0 < ε * saddleS V _
        rw [hS, hY]
        refine ⟨hsl, hr₀.trans hrwidth, (saddle_axis_energy_le hr hsl).trans hh.1.le, ?_⟩
        rcases hε with rfl | rfl
        · simpa only [mul_one, one_mul] using ht.1
        · simpa only [mul_neg_one, neg_one_mul, neg_neg] using ht.1
      have hnegς : -ς = 1 ∨ -ς = -1 := by
        rcases hς with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg 1)
      refine ⟨?_, hpos (haxis ς hς)⟩
      simpa only [mul_neg, neg_smul, ← sub_eq_add_neg] using hneg (haxis (-ς) hnegς)
    · intro x hlong htrans hU
      exact ⟨fun hs => hneg ⟨hlong, htrans.trans_lt hrwidth, hU,
        by simpa only [neg_mul, neg_pos] using hs⟩,
        fun hs => hpos ⟨hlong, htrans.trans_lt hrwidth, hU, hs⟩⟩
  rcases hside (-1) with hn | hn <;> rcases hside 1 with hp | hp
  · exact (hnotSame hA.2 hB.2 hdisj (hDdisj V.isEKPotential.mB_ne_z)
      hcover ⟨_, hmA⟩ ⟨_, hmB⟩ hn hp).elim
  · exact ⟨1, hfinish 1 (Or.inl rfl) hn hp⟩
  · exact ⟨-1, hfinish (-1) (Or.inr rfl) (by simpa only [neg_neg] using hp) hn⟩
  · exact (hnotSame hB.2 hA.2 hdisj.symm (hDdisj V.isEKPotential.mA_ne_z)
      (union_comm A B ▸ hcover) ⟨_, hmB⟩ ⟨_, hmA⟩ hn hp).elim

end EyringKramer

end
