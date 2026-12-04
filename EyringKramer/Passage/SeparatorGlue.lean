/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.GluedSeparator
public import EyringKramer.Passage.NeckScale
public import EyringKramer.Passage.DescendingField
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Calculus.SmoothCutoff
import EyringKramer.Passage.FlowConvergence
import EyringKramer.Passage.SaddleBasin
import EyringKramer.Passage.Wells
import EyringKramer.Setting.Assumptions

/-!
# Gluing the neck profile and the basin constants

The two-sided classification of the closed neck supplies the open gluing patches.
A cutoff preserves the prescriptions near the closed neck and the low sublevel.
-/

public noncomputable section

open Filter Set Topology Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

/-- At a neck scale disjoint from the terminals, a descending field with compatible
orientation gives a `GluedSeparator` for every neck profile. In `neckBox V r`,
the region `|saddleS V x| ≤ neckj V r` and `r / 2 < saddleTransQuad V (saddleY V x)`
has potential at least `47 * r / 128` above the saddle height. -/
theorem exists_gluedSeparator {d : ℕ} {V : EKPotential d} (Tm : Terminals V) {r : ℝ}
    (hr : IsNeckScale V r) (hNAB : Disjoint (closure (neck V r)) (Tm.A ∪ Tm.B))
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hX : IsDescendingField V r X)
    {ς : ℝ} (hς : IsFlowOrientation V X ς) {p : ℝ → ℝ}
    (hp : IsNeckProfile (neckj V r) p) :
    (∀ x ∈ neckBox V r, |saddleS V x| ≤ neckj V r →
      r / 2 < saddleTransQuad V (saddleY V x) → 47 * r / 128 ≤ V.U x - V.U V.z) ∧
      Nonempty (GluedSeparator V Tm r ς p) := by
  classical
  let H := V.U V.z
  let j := neckj V r
  let g := fun x => saddleLongQuad V (saddleS V x)
  let G := fun x => saddleTransQuad V (saddleY V x)
  let s := fun x => ς * saddleS V x
  let E := neckBox V r
  let N := neck V r
  let A := flowBasin X V.mA
  let B := flowBasin X V.mB
  have hr₀ := hr.pos
  have hlam := (saddleAxis_spec V).1
  have hV := potential_assumptions V
  have hUcont := hV.smooth.continuous
  have hgcont : Continuous g := (continuous_saddleLongQuad V).comp (continuous_saddleS V)
  have hGcont : Continuous G := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) s := by
    unfold s saddleS
    exact contDiff_const.mul
      ((innerSL ℝ (saddleAxis V)).contDiff.comp (contDiff_id.sub contDiff_const))
  have hj : 0 < j := Real.sqrt_pos.mpr (div_pos hr₀ (mul_pos (by norm_num) hlam))
  have hjsq : j ^ 2 = r / (8 * saddleLam V) :=
    Real.sq_sqrt (div_nonneg hr₀.le (mul_nonneg (by norm_num) hlam.le))
  have hgj : saddleLongQuad V j = r / 16 := by
    rw [saddleLongQuad, hjsq]
    field_simp
    norm_num
  have hgsmall {x} (hx : |saddleS V x| ≤ j) : g x ≤ r / 16 := by
    rw [← hgj]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_pos hj]))
      (div_nonneg hlam.le (by norm_num))
  have hg₀ (x) : 0 ≤ g x :=
    mul_nonneg (div_nonneg hlam.le (by norm_num)) (sq_nonneg _)
  have hsabs (x) : |s x| = |saddleS V x| := by
    rcases hς.1 with h | h <;> simp only [s, h, one_mul, neg_one_mul, abs_neg]
  obtain ⟨R, hR, hbounds⟩ := hr.potential_bounds
  have hboundsE (x) (hx : x ∈ E) := hbounds x
    (show x ∈ neckBox V R from ⟨lt_trans hx.1 (by linarith only [hR]),
      lt_trans hx.2 (by linarith only [hR])⟩)
  refine ⟨fun x hx hs hq => ?_, ?_⟩
  · linarith only [(hboundsE x hx).1, hgsmall hs, hq]
  have hEopen : IsOpen E :=
    (isOpen_lt hgcont continuous_const).inter (isOpen_lt hGcont continuous_const)
  have hclosedNeck : closure N ⊆ {x | g x ≤ 4 * r ∧ G x ≤ r} :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le hgcont continuous_const).inter (isClosed_le hGcont continuous_const))
  have hNE : closure N ⊆ E := by
    intro x hx
    obtain ⟨hg, hG⟩ := hclosedNeck hx
    exact ⟨by linarith only [hg, hr₀], by linarith only [hG, hr₀]⟩
  have hAopen : IsOpen A :=
    (hX.minimum_invariant_nhds_isOpen_flowBasin (Or.inl rfl)).2
  have hBopen : IsOpen B :=
    (hX.minimum_invariant_nhds_isOpen_flowBasin (Or.inr rfl)).2
  have hAB : Disjoint A B := Set.disjoint_left.mpr
    (fun _ hxA hxB => hV.mA_ne_mB (tendsto_nhds_unique hxA hxB))
  obtain ⟨h₀, hh₀, hclassify⟩ := hX.exists_isFlowOrientation hr
  let δ := min ((h₀ - H) / 4) (r / 16)
  have hδ : 0 < δ := lt_min (by linarith only [hh₀]) (by positivity)
  have hδr : δ ≤ r / 16 := min_le_right _ _
  let h := H + 2 * δ
  have hh : h ∈ Ioc H h₀ :=
    ⟨by dsimp only [h]; linarith only [hδ],
      by dsimp only [h]; linarith only [min_le_left ((h₀ - H) / 4) (r / 16), hh₀]⟩
  obtain ⟨hcover, σ, hσ, hside⟩ := hclassify h hh
  have hsign : σ = ς := by
    by_contra hne
    have hop : σ = -ς := by
      rcases hσ.1 with hσ₁ | hσ₁ <;> rcases hς.1 with hς₁ | hς₁
      · exact (hne (hσ₁.trans hς₁.symm)).elim
      · rw [hσ₁, hς₁, neg_neg]
      · rw [hσ₁, hς₁]
      · exact (hne (hσ₁.trans hς₁.symm)).elim
    obtain ⟨a, ha, haSide⟩ := hσ.2
    obtain ⟨b, hb, hbSide⟩ := hς.2
    let t := min a b / 2
    have ht : 0 < t := half_pos (lt_min ha hb)
    have hta : t < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
    have htb : t < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
    have hleft := (haSide t ⟨ht, hta⟩).1
    rw [hop, mul_neg, neg_smul, sub_neg_eq_add] at hleft
    exact Set.disjoint_left.mp hAB hleft (hbSide t ⟨ht, htb⟩).2
  subst σ
  -- The closed central rectangle contains the saddle disk at level h.
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | g x ≤ r / 4 ∧ G x ≤ r / 2}
  let Si : Set (EuclideanSpace ℝ (Fin d)) := {x | g x < r / 4 ∧ G x < r / 2}
  have hSclosed : IsClosed S :=
    (isClosed_le hgcont continuous_const).inter (isClosed_le hGcont continuous_const)
  have hSiopen : IsOpen Si :=
    (isOpen_lt hgcont continuous_const).inter (isOpen_lt hGcont continuous_const)
  have hSiS : Si ⊆ S := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hSN : S ⊆ N := fun _ hx =>
    ⟨by linarith only [hx.1, hr₀], by linarith only [hx.2, hr₀]⟩
  have hsmall {x} (hxE : x ∈ E) (hx : V.U x ≤ h) (hs : |s x| ≤ j) : x ∈ Si := by
    have hg := hgsmall ((hsabs x) ▸ hs)
    have hVx := (hboundsE x hxE).1
    change V.U x ≤ H + 2 * δ at hx
    exact ⟨by linarith only [hg, hr₀], by linarith only [hg, hVx, hx, hr₀, hδr]⟩
  have hDS : saddleDisk V r h ⊆ S := by
    intro x hx
    have hxE := hNE (subset_closure (s := N) ⟨by
      change g x < 4 * r
      dsimp only [g]
      rw [hx.1, saddleLongQuad, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      linarith only [hr₀], hx.2.1⟩)
    apply hSiS (hsmall hxE hx.2.2 ?_)
    simpa only [s, hx.1, mul_zero, abs_zero] using hj.le
  let L : Set (EuclideanSpace ℝ (Fin d)) := {x | V.U x < h} \ S
  let LA := L ∩ A
  let LB := L ∩ B
  have hLopen : IsOpen L := (isOpen_lt hUcont continuous_const).sdiff hSclosed
  have hLAopen : IsOpen LA := hLopen.inter hAopen
  have hLBopen : IsOpen LB := hLopen.inter hBopen
  have hLcover : L ⊆ LA ∪ LB := by
    intro x hx
    have hxU : V.U x < h := hx.1
    exact ((hcover x ⟨hxU.le, fun hd => hx.2 (hDS hd)⟩).1).imp
      (fun ha => ⟨hx, ha⟩) (fun hb => ⟨hx, hb⟩)
  -- The profile patch includes the central rectangle, the high region and
  -- the open parts of the two basin plateaus. Each lies inside the box E.
  let P := E ∩ (({x | h < V.U x} ∪ Si) ∪
    ((A ∩ {x | s x < -j}) ∪ (B ∩ {x | j < s x})))
  have hPopen : IsOpen P := hEopen.inter
    (((isOpen_lt continuous_const hUcont).union hSiopen).union
      ((hAopen.inter (isOpen_lt hsmooth.continuous continuous_const)).union
        (hBopen.inter (isOpen_lt continuous_const hsmooth.continuous))))
  have hNP : closure N ⊆ P := by
    intro x hx
    have hxE := hNE hx
    refine ⟨hxE, ?_⟩
    by_cases hhigh : h < V.U x
    · exact Or.inl (Or.inl hhigh)
    have hlow := le_of_not_gt hhigh
    by_cases hs : |s x| ≤ j
    · exact Or.inl (Or.inr (hsmall hxE hlow hs))
    have hlabels := hside x (hclosedNeck hx).1 (hclosedNeck hx).2 hlow
    rcases lt_or_gt_of_ne (show s x ≠ 0 by
      intro heq
      exact hs (by simpa only [heq, abs_zero] using hj.le)) with hneg | hpos
    · exact Or.inr (Or.inl ⟨hlabels.1 hneg, by
        change s x < -j
        rw [abs_of_neg hneg] at hs
        simpa only [neg_neg] using neg_lt_neg (lt_of_not_ge hs)⟩)
    · exact Or.inr (Or.inr ⟨hlabels.2 hpos,
        lt_of_not_ge (by rwa [abs_of_pos hpos] at hs)⟩)
  let f₀ := fun x => p (s x)
  have hf₀ : ContDiff ℝ (⊤ : ℕ∞) f₀ := hp.1.comp hsmooth
  have hPA {x} (hx : x ∈ P) (ha : x ∈ LA) : f₀ x = 1 := by
    rcases hx.2 with (hhx | hsi) | (hxa | hxb)
    · exact (lt_asymm (show h < V.U x from hhx) (show V.U x < h from ha.1.1)).elim
    · exact (ha.1.2 (hSiS hsi)).elim
    · exact hp.2.2.2.1 _ hxa.2.le
    · exact (Set.disjoint_left.mp hAB ha.2 hxb.1).elim
  have hPB {x} (hx : x ∈ P) (hb : x ∈ LB) : f₀ x = 0 := by
    rcases hx.2 with (hhx | hsi) | (hxa | hxb)
    · exact (lt_asymm (show h < V.U x from hhx) (show V.U x < h from hb.1.1)).elim
    · exact (hb.1.2 (hSiS hsi)).elim
    · exact (Set.disjoint_left.mp hAB hxa.1 hb.2).elim
    · exact hp.2.2.2.2.1 _ hxb.2.le
  let f := P.piecewise f₀ (A.indicator (fun _ => (1 : ℝ)))
  have hfP : EqOn f f₀ P := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hfA : EqOn f (fun _ => 1) LA := by
    intro x hx
    by_cases hxP : x ∈ P
    · exact (hfP hxP).trans (hPA hxP hx)
    · rw [show f x = A.indicator (fun _ => (1 : ℝ)) x from piecewise_eq_of_notMem _ _ _ hxP,
        indicator_of_mem hx.2]
  have hfB : EqOn f (fun _ => 0) LB := by
    intro x hx
    by_cases hxP : x ∈ P
    · exact (hfP hxP).trans (hPB hxP hx)
    · rw [show f x = A.indicator (fun _ => (1 : ℝ)) x from piecewise_eq_of_notMem _ _ _ hxP,
        indicator_of_notMem (fun hxA => Set.disjoint_left.mp hAB hxA hx.2)]
  have hfI (x) : f x ∈ Icc (0 : ℝ) 1 := by
    by_cases hxP : x ∈ P
    · rw [hfP hxP]
      exact hp.2.2.1 _
    · change P.piecewise f₀ (A.indicator (fun _ => (1 : ℝ))) x ∈ Icc (0 : ℝ) 1
      rw [piecewise_eq_of_notMem _ _ _ hxP]
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [indicator_of_notMem hxA]
        exact ⟨le_rfl, zero_le_one⟩
  -- The closed neck and the low sublevel lie in the domain of the glued function.
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | V.U x ≤ H + δ}
  let K := closure N ∪ K₀
  let O := P ∪ (LA ∪ LB)
  have hK₀h {x} (hx : x ∈ K₀) : V.U x < h := by
    change V.U x ≤ H + δ at hx
    dsimp only [h]
    linarith only [hx, hδ]
  have hKO : K ⊆ O := by
    rintro x (hxN | hxK)
    · exact Or.inl (hNP hxN)
    · by_cases hxS : x ∈ S
      · exact Or.inl (hNP (subset_closure (hSN hxS)))
      · exact Or.inr (hLcover ⟨hK₀h hxK, hxS⟩)
  have hKcompact : IsCompact K := by
    have hKclosed : IsClosed K := isClosed_closure.union (isClosed_le hUcont continuous_const)
    obtain ⟨c, hc, C, hC⟩ := hV.quadratic_lower
    let M := Real.sqrt (max 0 ((H + 9 * r / 8 + C) / c))
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) M).of_isClosed_subset hKclosed
    intro x hx
    have hUle : V.U x ≤ H + 9 * r / 8 := by
      rcases hx with hxN | hxK
      · have hb : V.U x - H ≤ 9 / 8 * G x - 7 / 8 * g x := (hboundsE x (hNE hxN)).2
        have hGle : G x ≤ r := (hclosedNeck hxN).2
        linarith only [hb, hGle, hg₀ x]
      · exact (show V.U x ≤ H + δ from hxK).trans (by linarith only [hδr, hr₀])
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [M]
    rw [Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
    exact le_max_of_le_right ((le_div_iff₀ hc).mpr (by linarith only [hUle, hC x]))
  have hOopen : IsOpen O := hPopen.union (hLAopen.union hLBopen)
  obtain ⟨χ, hχ, hχc, hχO, hχI, hχone⟩ :=
    (exists_smooth_partition_cutoff_bump.{0, 0} (E := EuclideanSpace ℝ (Fin d))).2.1
      K O hKcompact hOopen hKO
  let ζ := χ * f
  have hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · rcases hx with hxP | hxA | hxB
      · exact (hχ.mul hf₀).contDiffAt.congr_of_eventuallyEq
          ((hfP.eventuallyEq_of_mem (hPopen.mem_nhds hxP)).mono (fun y hy => by
            change χ y * f y = χ y * f₀ y
            rw [hy]))
      · exact hχ.contDiffAt.congr_of_eventuallyEq
          ((hfA.eventuallyEq_of_mem (hLAopen.mem_nhds hxA)).mono (fun y hy => by
            change χ y * f y = χ y
            rw [hy, mul_one]))
      · exact contDiff_const.contDiffAt.congr_of_eventuallyEq
          ((hfB.eventuallyEq_of_mem (hLBopen.mem_nhds hxB)).mono (fun y hy => by
            change χ y * f y = 0
            rw [hy, mul_zero]))
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp (fun hχx => hx (hχO hχx))).mono (fun y hy => by
          change χ y * f y = 0
          change χ y = 0 at hy
          rw [hy, zero_mul]))
  have hlocal {c : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      (hfD : EqOn f (fun _ => c) D) {x} (hxK : x ∈ K) (hxD : x ∈ D) :
      ζ =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp hχone x hxK,
      hfD.eventuallyEq_of_mem (hD.mem_nhds hxD)] with y hyχ hyf
    change χ y * f y = c
    rw [hyχ, hyf, one_mul]
  have houtside {x} (hx : x ∈ K₀) (hxN : x ∉ N) :
      (ζ =ᶠ[𝓝 x] fun _ => 0) ∨ (ζ =ᶠ[𝓝 x] fun _ => 1) := by
    rcases hLcover (show x ∈ L from ⟨hK₀h hx, fun hs => hxN (hSN hs)⟩) with ha | hb
    · exact Or.inr (hlocal hLAopen hfA (Or.inr hx) ha)
    · exact Or.inl (hlocal hLBopen hfB (Or.inr hx) hb)
  have hterminalL {x} (hx : x ∈ Tm.A ∪ Tm.B) (hxU : V.U x < H) : x ∈ L :=
    ⟨hxU.trans hh.1, fun hs => Set.disjoint_left.mp hNAB (subset_closure (hSN hs)) hx⟩
  obtain ⟨_, _, _, _, hTmA, _, hTmB, _⟩ := terminals_assumptions Tm
  obtain ⟨_, _, hwellA, hwellB, _, _⟩ := hX.wells_eq_flowBasins
  rw [hwellA] at hTmA
  rw [hwellB] at hTmB
  refine ⟨⟨ζ, δ, hζsmooth, hχc.mul_right, ?_, ?_, ?_, ?_, hδ, ?_, ?_⟩⟩
  · intro x
    refine ⟨mul_nonneg (hχI x).1 (hfI x).1, ?_⟩
    calc
      χ x * f x ≤ 1 * f x := mul_le_mul_of_nonneg_right (hχI x).2 (hfI x).1
      _ = f x := one_mul _
      _ ≤ 1 := (hfI x).2
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    obtain ⟨hxU, hxA⟩ := hTmA hx
    exact hlocal hLAopen hfA (Or.inr (hxU.le.trans (le_add_of_nonneg_right hδ.le)))
      ⟨hterminalL (Or.inl hx) hxU, hxA⟩
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    obtain ⟨hxU, hxB⟩ := hTmB hx
    exact hlocal hLBopen hfB (Or.inr (hxU.le.trans (le_add_of_nonneg_right hδ.le)))
      ⟨hterminalL (Or.inr hx) hxU, hxB⟩
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp hχone x (Or.inl hx),
      hfP.eventuallyEq_of_mem (hPopen.mem_nhds (hNP hx))] with y hyχ hyf
    change χ y * f y = f₀ y
    rw [hyχ, hyf, one_mul]
  · rintro x ⟨hx, hxN⟩
    change H + δ ≤ V.U x
    by_contra! hlt
    have hzero {c : ℝ} (heq : ζ =ᶠ[𝓝 x] fun _ => c) : x ∉ tsupport (fderiv ℝ ζ) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [heq.fderiv (𝕜 := ℝ)] with y hy
      exact hy.trans (fderiv_const_apply c)
    exact ((houtside hlt.le hxN).elim hzero hzero) hx
  · intro x hx hxN
    exact (houtside hx hxN).imp (fun h => h.self_of_nhds) (fun h => h.self_of_nhds)

end EyringKramer

end
