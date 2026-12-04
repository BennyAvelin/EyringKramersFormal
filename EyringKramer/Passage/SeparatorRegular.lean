/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Passage
public import EyringKramer.Passage.GluedSeparator
public import EyringKramer.Passage.NeckScale
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Lib.Calculus.SmoothCutoff
import EyringKramer.Lib.Calculus.RegularValue
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.MeasureTheory.Measure.LocallyNull
import Mathlib.MeasureTheory.Group.Measure

/-!
# Perturbations of the glued separator

The compact cutoff away from the closed neck gives a finite-dimensional family with surjective
joint derivative on the half level.
-/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem GluedSeparator.fderiv_ne_zero_on_neck_half_level
    {d : ℕ} {V : EKPotential d} {Tm : Terminals V} {r ς : ℝ} {p : ℝ → ℝ}
    (Z : GluedSeparator V Tm r ς p) (hr : IsNeckScale V r) (hς : ς = 1 ∨ ς = -1)
    (hp : IsNeckProfile (neckj V r) p) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (neck V r)) (hhalf : Z.ζ x = 1 / 2) : fderiv ℝ Z.ζ x ≠ 0 := by
  obtain ⟨hlam, he, -⟩ := saddleAxis_spec V
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr
    (div_pos hr.pos (mul_pos (by norm_num) hlam))
  obtain ⟨hpDiff, -, -, hpOne, hpZero, hpStrict, hpHalf, hpDeriv⟩ := hp
  let s := fun y => ς * saddleS V y
  have hprofile : Z.ζ =ᶠ[𝓝 x] fun y => p (s y) :=
    Z.eventually_eq_profile.filter_mono (nhds_le_nhdsSet hx)
  have hps : p (s x) = 1 / 2 := hprofile.eq_of_nhds.symm.trans hhalf
  have hs : s x ∈ Icc (-neckj V r) (neckj V r) := by
    constructor
    · by_contra! h
      have := hpOne _ h.le
      linarith only [this, hps]
    · by_contra! h
      have := hpZero _ h.le
      linarith only [this, hps]
  have hs0 : s x = 0 := hpStrict.injOn hs ⟨by linarith only [hj], hj.le⟩ (hps.trans hpHalf.symm)
  have hsDiff : HasFDerivAt s (ς • innerSL ℝ (saddleAxis V)) x :=
    (((innerSL ℝ (saddleAxis V)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const V.z)).const_mul ς).congr_fderiv (by simp)
  have hd := ((hpDiff.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt_of_eq x
    hsDiff hs0.symm).fderiv
  rw [hprofile.fderiv_eq]
  change fderiv ℝ (p ∘ s) x ≠ 0
  rw [hd]
  intro hz
  have hval := DFunLike.congr_fun hz (saddleAxis V)
  have hinner : ⟪saddleAxis V, saddleAxis V⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hinner, mul_one, zero_apply] at hval
  have hς₀ : ς ≠ 0 := by rcases hς with h | h <;> rw [h] <;> norm_num
  exact (mul_ne_zero hpDeriv.ne hς₀) hval

private theorem exists_finite_positive_bumps {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ k : ℕ, ∃ ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ U) ∧
      ∀ x ∈ K, ∃ i, 0 < ψ i x := by
  obtain ⟨χ, hχ, hc, hs, -, hone⟩ :=
    (exists_smooth_partition_cutoff_bump.{0, 0}
      (E := EuclideanSpace ℝ (Fin d))).2.1 K U hK hU hKU
  refine ⟨1, fun _ => χ, fun _ => ⟨hχ, hc, hs⟩, ?_⟩
  intro x hx
  refine ⟨0, ?_⟩
  change 0 < χ x
  rw [hone.self_of_nhdsSet x hx]
  norm_num

/-- Finite smooth perturbations of the glued separator with a submersive joint half level
and uniform preservation of the neck profile and the terminal values. -/
theorem GluedSeparator.exists_perturbation_family {d : ℕ} {V : EKPotential d}
    {Tm : Terminals V} {r ς : ℝ} {p : ℝ → ℝ} (hr : IsNeckScale V r)
    (hς : ς = 1 ∨ ς = -1) (hp : IsNeckProfile (neckj V r) p)
    (Z : GluedSeparator V Tm r ς p) :
    ∃ W₀ W₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen W₀ ∧ IsOpen W₁ ∧ Bornology.IsBounded W₁ ∧ closure (neck V r) ⊆ W₀ ∧
      closure W₀ ⊆ W₁ ∧ ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧
        {x | Z.ζ x = 1 / 2} ⊆ O ∧
        ∃ k : ℕ, ∃ ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ, ∃ η > 0,
          (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
            tsupport (ψ i) ⊆
              {x | 1 / 4 < Z.ζ x ∧ Z.ζ x < 3 / 4 ∧ V.U V.z + Z.δs / 2 < V.U x}
                \ closure W₀) ∧
          (∀ x, Z.ζ x = 1 / 2 → x ∉ W₁ → ∃ i, 0 < ψ i x) ∧
          ∀ α : Fin k → ℝ, ‖α‖ < η →
            {x | Z.ζ x + ∑ i, α i * ψ i x = 1 / 2} ⊆ O ∧
            (∀ x ∈ closure W₁, Z.ζ x + ∑ i, α i * ψ i x = 1 / 2 →
              fderiv ℝ (fun y => Z.ζ y + ∑ i, α i * ψ i y) x ≠ 0) ∧
            (∀ x, Z.ζ x + ∑ i, α i * ψ i x = 1 / 2 →
              Function.Surjective (fderiv ℝ
                (fun q : EuclideanSpace ℝ (Fin d) × (Fin k → ℝ) =>
                  Z.ζ q.1 + ∑ i, q.2 i * ψ i q.1) (x, α))) ∧
            ∃ Z' : GluedSeparator V Tm r ς p,
              Z'.ζ = fun x => Z.ζ x + ∑ i, α i * ψ i x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let N := closure (neck V r)
  let L : Set E := {x | Z.ζ x = 1 / 2}
  let R : Set E := Lᶜ ∪ {x | fderiv ℝ Z.ζ x ≠ 0}
  have hLClosed : IsClosed L := isClosed_singleton.preimage Z.contDiff.continuous
  have hR : IsOpen R := hLClosed.isOpen_compl.union
    (isClosed_singleton.preimage (Z.contDiff.continuous_fderiv (by simp))).isOpen_compl
  have hNR : N ⊆ R := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inr (Z.fderiv_ne_zero_on_neck_half_level hr hς hp hx h)
    · exact Or.inl h
  have hN : IsCompact N := hr.isCompact_closure_neck
  obtain ⟨W₁, hW₁, hNW₁, hW₁R, hW₁Compact⟩ :=
    exists_open_between_and_isCompact_closure hN hR hNR
  obtain ⟨W₀, hW₀, hNW₀, hW₀W₁, -⟩ :=
    exists_open_between_and_isCompact_closure hN hW₁ hNW₁
  have hLZ : L ⊆ tsupport Z.ζ := by
    intro x hx
    apply subset_tsupport
    change Z.ζ x = 1 / 2 at hx
    change Z.ζ x ≠ 0
    rw [hx]
    norm_num
  have hL : IsCompact L := Z.hasCompactSupport.of_isClosed_subset hLClosed hLZ
  let U : Set E :=
    {x | 1 / 4 < Z.ζ x ∧ Z.ζ x < 3 / 4 ∧ V.U V.z + Z.δs / 2 < V.U x} \ closure W₀
  let a := V.U V.z + Z.δs / 2
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const Z.contDiff.continuous).inter
      ((isOpen_lt Z.contDiff.continuous continuous_const).inter
        (isOpen_lt continuous_const V.isEKPotential.smooth.continuous))).sdiff isClosed_closure
  have hLU : L \ W₁ ⊆ U := by
    rintro x ⟨hx, hxW₁⟩
    change Z.ζ x = 1 / 2 at hx
    have hxN : x ∉ neck V r := fun h => hxW₁ (hNW₁ (subset_closure h))
    have hxEnergy : V.U V.z + Z.δs < V.U x := by
      by_contra! h
      rcases Z.eq_zero_or_eq_one x h hxN with h | h <;> linarith only [h, hx]
    exact ⟨⟨by linarith only [hx], by linarith only [hx],
      by linarith only [hxEnergy, Z.δs_pos]⟩, fun h => hxW₁ (hW₀W₁ h)⟩
  obtain ⟨k, ψ, hψ, hcover⟩ := exists_finite_positive_bumps (hL.diff hW₁) hU hLU
  let P := Fin k → ℝ
  let F : E × P → ℝ := fun q => Z.ζ q.1 + ∑ i, q.2 i * ψ i q.1
  let O : Set E := W₁ ∪ ⋃ i, {x | 0 < ψ i x}
  have hO : IsOpen O := hW₁.union
    (isOpen_iUnion fun i => isOpen_lt continuous_const (hψ i).1.continuous)
  have hLO : L ⊆ O := by
    intro x hx
    by_cases h : x ∈ W₁
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := hcover x ⟨hx, h⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  have hFDiff : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine (Z.contDiff.comp contDiff_fst).add (ContDiff.sum fun i _ => ?_)
    let e : P →L[ℝ] ℝ := ContinuousLinearMap.proj (φ := fun _ : Fin k => ℝ) i
    exact (e.contDiff.comp contDiff_snd).mul ((hψ i).1.comp contDiff_fst)
  have hFAt (q : E × P) : HasFDerivAt F (fderiv ℝ F q) q :=
    (hFDiff.differentiable (by simp) q).hasFDerivAt
  have hF0 (x : E) : F (x, 0) = Z.ζ x := by
    change Z.ζ x + ∑ i, (0 : Fin k → ℝ) i * ψ i x = Z.ζ x
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  let D : E × P → (E →L[ℝ] ℝ) :=
    fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ E P)
  have hDCont : Continuous D :=
    (hFDiff.continuous_fderiv (by simp)).clm_comp continuous_const
  have hD (x : E) (α : P) : fderiv ℝ (fun y => F (y, α)) x = D (x, α) := by
    change fderiv ℝ (F ∘ fun y => (y, α)) x = _
    exact ((hFAt (x, α)).comp x (hasFDerivAt_prodMk_left x α)).fderiv
  have hD0 (x : E) : D (x, 0) = fderiv ℝ Z.ζ x := by rw [← hD]; simp only [hF0]
  have hparam (x : E) (α : P) {i : Fin k} (hi : 0 < ψ i x) :
      fderiv ℝ F (x, α) ≠ 0 := by
    let B : P →L[ℝ] ℝ := ∑ j, ψ j x • ContinuousLinearMap.proj j
    have hB (β : P) : B β = ∑ j, β j * ψ j x := by
      simp only [B, sum_apply, smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [ContinuousLinearMap.proj_apply (R := ℝ) (φ := fun _ : Fin k => ℝ) j β, mul_comm]
    have hslice : HasFDerivAt (fun β => F (x, β)) B α := by
      simpa only [F, hB] using (B.hasFDerivAt (x := α)).const_add (Z.ζ x)
    have hcomp : (fderiv ℝ F (x, α)).comp (ContinuousLinearMap.inr ℝ E P) = B :=
      (((hFAt (x, α)).comp α (hasFDerivAt_prodMk_right x α)).unique hslice)
    intro hzero
    rw [hzero, ContinuousLinearMap.zero_comp] at hcomp
    have hz := DFunLike.congr_fun hcomp (Pi.single i (1 : ℝ) : P)
    rw [zero_apply, hB, Finset.sum_eq_single i] at hz
    · simp only [Pi.single_eq_same, one_mul] at hz
      exact hi.ne hz
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  let S : Set E := ⋃ i, tsupport (ψ i)
  have hSClosed : IsClosed S := isClosed_iUnion_of_finite fun _ => isClosed_tsupport _
  have hSU : S ⊆ U := iUnion_subset fun i => (hψ i).2.2
  have hSZ : S ⊆ tsupport Z.ζ := by
    intro x hx
    exact subset_tsupport _ (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans (hSU hx).1.1))
  have hFOff (α : P) {x : E} (hx : x ∉ S) : F (x, α) = Z.ζ x := by
    have hzero (i : Fin k) : ψ i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))
    simp only [F, hzero, mul_zero, Finset.sum_const_zero, add_zero]
  have hFLocal (α : P) {x : E} (hx : x ∉ S) :
      (fun y => F (y, α)) =ᶠ[𝓝 x] Z.ζ := by
    have hOff : ∀ᶠ y in 𝓝 x, y ∉ S := hSClosed.isOpen_compl.mem_nhds hx
    exact hOff.mono fun _ hy => hFOff α hy
  -- On the fixed compact support, the desired implications are open in space and parameter.
  let Good : Set (E × P) :=
    {q | |F q - Z.ζ q.1| < 1 / 4} ∩
      ({q | F q ≠ 1 / 2} ∪ ((Prod.fst ⁻¹' O) ∩
        ((Prod.fst ⁻¹' (closure W₁)ᶜ) ∪ {q | D q ≠ 0})))
  have hGood : IsOpen Good :=
    (isOpen_lt (hFDiff.continuous.sub (Z.contDiff.continuous.comp continuous_fst)).abs
      continuous_const).inter
      ((isClosed_singleton.preimage hFDiff.continuous).isOpen_compl.union
        ((hO.preimage continuous_fst).inter
          ((isClosed_closure.isOpen_compl.preimage continuous_fst).union
            (isClosed_singleton.preimage hDCont).isOpen_compl)))
  have hGood0 (x : E) : (x, (0 : P)) ∈ Good := by
    refine ⟨?_, ?_⟩
    · change |F (x, 0) - Z.ζ x| < 1 / 4
      rw [hF0, sub_self, abs_zero]
      norm_num
    · by_cases hx : x ∈ L
      · refine Or.inr ⟨hLO hx, ?_⟩
        by_cases hxW₁ : x ∈ closure W₁
        · refine Or.inr ?_
          change D (x, 0) ≠ 0
          rw [hD0]
          exact (hW₁R hxW₁).resolve_left (fun h => h hx)
        · exact Or.inl hxW₁
      · exact Or.inl (fun h => hx ((hF0 x).symm.trans h))
  have hUniform : ∀ᶠ α : P in 𝓝 0, ∀ x ∈ tsupport Z.ζ, (x, α) ∈ Good := by
    apply Z.hasCompactSupport.eventually_forall_of_forall_eventually
    intro x _
    exact (hGood.preimage continuous_swap).mem_nhds (hGood0 x)
  obtain ⟨η, hη, hηGood⟩ := Metric.eventually_nhds_iff.mp hUniform
  refine ⟨W₀, W₁, hW₀, hW₁, hW₁Compact.isBounded.subset subset_closure, hNW₀, hW₀W₁,
    O, hO, hLO, k, ψ, η, hη, hψ, fun x hx hxW₁ => hcover x ⟨hx, hxW₁⟩, ?_⟩
  intro α hα
  have hGoodα (x : E) (hx : x ∈ tsupport Z.ζ) : (x, α) ∈ Good :=
    hηGood (by rwa [dist_zero_right]) x hx
  have hlevel (x : E) (hx : F (x, α) = 1 / 2) :
      x ∈ O ∧ (x ∈ closure W₁ → D (x, α) ≠ 0) := by
    have hxZ : x ∈ tsupport Z.ζ := by
      by_contra h
      rw [hFOff α (fun hs => h (hSZ hs)), image_eq_zero_of_notMem_tsupport h] at hx
      norm_num at hx
    obtain h | ⟨ho, hreg⟩ := (hGoodα x hxZ).2
    · exact (h hx).elim
    · exact ⟨ho, fun hxW₁ => hreg.resolve_left (fun h => h hxW₁)⟩
  refine ⟨fun x hx => (hlevel x hx).1, ?_, ?_, ?_⟩
  · intro x hx hxhalf
    change fderiv ℝ (fun y => F (y, α)) x ≠ 0
    rw [hD]
    exact (hlevel x hxhalf).2 hx
  · intro x hx
    have hne : fderiv ℝ F (x, α) ≠ 0 := by
      by_cases hxW₁ : x ∈ closure W₁
      · intro hz
        exact (hlevel x hx).2 hxW₁ (by simp only [D, hz, ContinuousLinearMap.zero_comp])
      · have ho := (hlevel x hx).1
        obtain ⟨i, hi⟩ := mem_iUnion.mp (ho.resolve_left (fun h => hxW₁ (subset_closure h)))
        exact hparam x α hi
    exact LinearMap.surjective_iff_ne_zero.mpr (fun h =>
      hne (ContinuousLinearMap.coe_injective h))
  · have hζSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => F (y, α)) :=
      hFDiff.comp (contDiff_id.prodMk contDiff_const)
    have hζSupport : tsupport (fun y => F (y, α)) ⊆ tsupport Z.ζ := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      by_contra h
      exact hx ((hFOff α (fun hs => h (hSZ hs))).trans (image_eq_zero_of_notMem_tsupport h))
    have hplateau {x : E} (hx : Z.ζ x = 0 ∨ Z.ζ x = 1) : x ∉ S := by
      intro hxS
      have hrange := (hSU hxS).1
      rcases hx with hx | hx <;> linarith only [hx, hrange.1, hrange.2.1]
    refine ⟨{ ζ := fun y => F (y, α)
              δs := Z.δs / 2
              contDiff := hζSmooth
              hasCompactSupport := Z.hasCompactSupport.of_isClosed_subset
                (isClosed_tsupport _) hζSupport
              mem_Icc := ?_
              eventually_eq_one := ?_
              eventually_eq_zero := ?_
              eventually_eq_profile := ?_
              δs_pos := half_pos Z.δs_pos
              tsupport_fderiv_diff_subset := ?_
              eq_zero_or_eq_one := ?_ }, rfl⟩
    · intro x
      by_cases hx : x ∈ S
      · have hrange := (hSU hx).1
        have hclose : |F (x, α) - Z.ζ x| < 1 / 4 := (hGoodα x (hSZ hx)).1
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hclose
        exact ⟨by linarith only [hlo, hrange.1], by linarith only [hhi, hrange.2.1]⟩
      · rw [hFOff α hx]
        exact Z.mem_Icc x
    · filter_upwards [Z.eventually_eq_one] with x hx using
        (hFOff α (hplateau (Or.inr hx))).trans hx
    · filter_upwards [Z.eventually_eq_zero] with x hx using
        (hFOff α (hplateau (Or.inl hx))).trans hx
    · have hnear := hW₀.mem_nhdsSet.mpr hNW₀
      filter_upwards [Z.eventually_eq_profile, hnear] with x hx hxW₀
      exact (hFOff α (fun hs => (hSU hs).2 (subset_closure hxW₀))).trans hx
    · intro x hx
      change a ≤ V.U x
      by_contra! h
      have hxS : x ∉ S := fun hs => (not_lt_of_ge h.le) (hSU hs).1.2.2
      have hxD : x ∉ tsupport (fderiv ℝ Z.ζ) := by
        intro hd
        have := Z.tsupport_fderiv_diff_subset ⟨hd, hx.2⟩
        change V.U V.z + Z.δs ≤ V.U x at this
        dsimp only [a] at h
        linarith only [this, h, Z.δs_pos]
      exact notMem_tsupport_iff_eventuallyEq.mpr
        ((hFLocal α hxS).fderiv.trans (notMem_tsupport_iff_eventuallyEq.mp hxD)) hx.1
    · intro x hx hxN
      have hxS : x ∉ S := fun hs => (not_lt_of_ge hx) (hSU hs).1.2.2
      rw [hFOff α hxS]
      exact Z.eq_zero_or_eq_one x (hx.trans (by linarith only [Z.δs_pos])) hxN

/-- If the joint derivative is surjective along a level set for parameters of norm
less than `η`, then at any such parameter the kernel projection to parameter space
is surjective at every level point exactly when the fixed-parameter derivative is. -/
theorem surjective_snd_ker_iff_surjective_comp_inl {E Λ F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E × Λ → F} {c : F} {η : ℝ}
    (hsub : ∀ q : E × Λ, Φ q = c → ‖q.2‖ < η → Function.Surjective (fderiv ℝ Φ q))
    {α : Λ} (hα : ‖α‖ < η) :
    (∀ x, Φ (x, α) = c → Function.Surjective
      ((LinearMap.snd ℝ E Λ).comp
        (LinearMap.ker (fderiv ℝ Φ (x, α) : E × Λ →ₗ[ℝ] F)).subtype)) ↔
    ∀ x, Φ (x, α) = c → Function.Surjective
      ((fderiv ℝ Φ (x, α)).comp (ContinuousLinearMap.inl ℝ E Λ)) := by
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  let D := fderiv ℝ Φ (x, α)
  let A := D.comp (ContinuousLinearMap.inl ℝ E Λ)
  let B := D.comp (ContinuousLinearMap.inr ℝ E Λ)
  have hcop : A.coprod B = D := ContinuousLinearMap.coprod_comp_inl_inr D
  have hsurj : Function.Surjective (A.coprod B) := by
    rw [hcop]
    exact hsub (x, α) hx hα
  have hproj : ⇑(A.parameterProj B) =
      ⇑((LinearMap.snd ℝ E Λ).comp
        (LinearMap.ker (A.coprod B : E × Λ →ₗ[ℝ] F)).subtype) :=
    funext fun v => ContinuousLinearMap.parameterProj_apply A B v
  have h := ContinuousLinearMap.parameterProj_surjective_iff A B hsurj
  rw [hproj, hcop] at h
  exact h

/-- Arbitrarily small perturbations in a fixed smooth family give a separator with a compact
regular half level. -/
theorem GluedSeparator.exists_separator {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} {p : ℝ → ℝ} (hr : IsNeckScale V r) (hς : ς = 1 ∨ ς = -1)
    (hp : IsNeckProfile (neckj V r) p) (Z : GluedSeparator V Tm r ς p) :
    ∃ k : ℕ, ∃ ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i)) ∧ ∀ η > 0, ∃ α : Fin k → ℝ, ‖α‖ < η ∧
        ∃ S : Separator V Tm r ς p, S.ζ = fun x => Z.ζ x + ∑ i, α i * ψ i x := by
  obtain ⟨_, _, -, -, -, -, -, _, -, -, k, ψ, ε, hε, hψ, -, hfamily⟩ :=
    Z.exists_perturbation_family hr hς hp
  refine ⟨k, ψ, fun i => (hψ i).1, ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let P := Fin k → ℝ
  let Φ : E × P → ℝ := fun q => Z.ζ q.1 + ∑ i, q.2 i * ψ i q.1
  let U : Set (E × P) := {q | ‖q.2‖ < ε}
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    refine (Z.contDiff.comp contDiff_fst).add (ContDiff.sum fun i _ => ?_)
    let e : P →L[ℝ] ℝ := ContinuousLinearMap.proj (φ := fun _ : Fin k => ℝ) i
    exact (e.contDiff.comp contDiff_snd).mul ((hψ i).1.comp contDiff_fst)
  have hsub (q : E × P) (hq : Φ q = 1 / 2) (hεq : ‖q.2‖ < ε) :
      Function.Surjective (fderiv ℝ Φ q) :=
    (hfamily q.2 hεq).2.2.1 q.1 hq
  let π (q : E × P) := (LinearMap.snd ℝ E P).comp
    (LinearMap.ker (fderiv ℝ Φ q : E × P →ₗ[ℝ] ℝ)).subtype
  -- The exceptional parameters are projections of critical points of the joint half level.
  let B : Set (E × P) := {q | q ∈ U ∧ Φ q = 1 / 2 ∧ ¬ Function.Surjective (π q)}
  let ν : MeasureTheory.Measure P := MeasureTheory.Measure.addHaar
  have hnull : ν (Prod.snd '' B) = 0 := by
    refine TauCeti.measure_image_null_of_locally_null
      (HereditarilyLindelofSpace.isLindelof _) ?_
    intro q hq
    obtain ⟨e, hqe, he, -, heinv⟩ := exists_levelSet_chart (n := (⊤ : ℕ∞)) (by simp)
      ⟨univ, univ_mem, hΦ.contDiffOn⟩ (hsub q hq.2.1 hq.1)
    let K := LinearMap.ker (fderiv ℝ Φ q : E × P →ₗ[ℝ] ℝ)
    let H : K → E × P := fun v => e.symm (1 / 2, v)
    let g : K → P := fun v => (H v).2
    let V : Set K := {v | (1 / 2, v) ∈ e.target}
    have hV : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
    have hH (v : K) (hv : v ∈ V) : ContDiffAt ℝ (⊤ : ℕ∞) H v :=
      (heinv.contDiffAt (e.open_target.mem_nhds hv)).comp v
        (contDiffAt_const.prodMk contDiffAt_id)
    have hHlevel (v : K) (hv : v ∈ V) : Φ (H v) = 1 / 2 :=
      (he (H v) (e.map_target hv)).symm.trans (congrArg Prod.fst (e.right_inv hv))
    -- Sard applies to the parameter projection in this chart of the half level.
    have hSard : ν (g '' (V ∩ {v | ¬ Function.Surjective (fderiv ℝ g v)})) = 0 :=
      TauCeti.addHaar_image_criticalPoints_eq_zero ν
        (fun v hv => (hH v hv).snd) (by simp)
    refine ⟨e.source ∩ B,
      inter_mem (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hqe))
        self_mem_nhdsWithin, MeasureTheory.measure_mono_null ?_ hSard⟩
    rintro _ ⟨q', ⟨hq'e, hq'⟩, rfl⟩
    let v : K := (e q').2
    have hpair : (1 / 2, v) = e q' := by
      apply Prod.ext
      · exact hq'.2.1.symm.trans (he q' hq'e).symm
      · rfl
    have hv : v ∈ V := by
      change (1 / 2, v) ∈ e.target
      rw [hpair]
      exact e.map_source hq'e
    have hHv : H v = q' := by
      change e.symm (1 / 2, v) = q'
      rw [hpair, e.left_inv hq'e]
    refine ⟨v, ⟨hv, ?_⟩, congrArg Prod.snd hHv⟩
    intro hsurj
    have hHD : HasFDerivAt H (fderiv ℝ H v) v :=
      ((hH v hv).differentiableAt (by simp)).hasFDerivAt
    have hΦD : HasFDerivAt Φ (fderiv ℝ Φ (H v)) (H v) :=
      (hΦ.differentiable (by simp) (H v)).hasFDerivAt
    have hconstant : (Φ ∘ H) =ᶠ[𝓝 v] fun _ => (1 / 2 : ℝ) :=
      Filter.Eventually.mono (hV.mem_nhds hv) fun w hw => hHlevel w hw
    have hcomp : (fderiv ℝ Φ q').comp (fderiv ℝ H v) = 0 := by
      rw [← hHv]
      exact (hΦD.comp v hHD).unique
        (hconstant.hasFDerivAt_iff.mpr (hasFDerivAt_const (1 / 2) v))
    have hgD : fderiv ℝ g v =
        (ContinuousLinearMap.snd ℝ E P).comp (fderiv ℝ H v) := hHD.snd.fderiv
    -- A surjective chart projection would give a surjective projection of the tangent kernel.
    apply hq'.2.2
    intro b
    obtain ⟨w, hw⟩ := hsurj b
    refine ⟨⟨fderiv ℝ H v w, ?_⟩, ?_⟩
    · change fderiv ℝ Φ q' (fderiv ℝ H v w) = 0
      exact DFunLike.congr_fun hcomp w
    · change (fderiv ℝ H v w).2 = b
      rw [hgD] at hw
      exact hw
  have hae : ∀ᵐ α ∂ν, α ∉ Prod.snd '' B := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  have hregular : Dense {α | α ∉ Prod.snd '' B} :=
    MeasureTheory.Measure.dense_of_ae (μ := ν) hae
  intro η hη
  obtain ⟨α, hα, hball⟩ := hregular.exists_mem_open
    (U := Metric.ball (0 : P) (min η ε)) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (lt_min hη hε)⟩
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hball
  have hprojection : ∀ x, Φ (x, α) = 1 / 2 → Function.Surjective (π (x, α)) := by
    intro x hx
    by_contra hbad
    exact hα ⟨(x, α), ⟨hball.2, hx, hbad⟩, rfl⟩
  have hspatial := (surjective_snd_ker_iff_surjective_comp_inl hsub hball.2).mp hprojection
  obtain ⟨-, -, -, Z', hZ'⟩ := hfamily α hball.2
  have hlevel : IsCompact {x | Z'.ζ x = 1 / 2} := by
    refine Z'.hasCompactSupport.of_isClosed_subset
      (isClosed_singleton.preimage Z'.contDiff.continuous) ?_
    intro x hx
    apply subset_tsupport
    change Z'.ζ x = 1 / 2 at hx
    rw [Function.mem_support, hx]
    norm_num
  have hnonzero (x : E) (hx : Z'.ζ x = 1 / 2) : fderiv ℝ Z'.ζ x ≠ 0 := by
    rw [hZ'] at hx ⊢
    change fderiv ℝ (Φ ∘ fun y => (y, α)) x ≠ 0
    have hΦAt : HasFDerivAt Φ (fderiv ℝ Φ (x, α)) (x, α) :=
      (hΦ.differentiable (by simp) (x, α)).hasFDerivAt
    have hslice : fderiv ℝ (Φ ∘ fun y => (y, α)) x =
        (fderiv ℝ Φ (x, α)).comp (ContinuousLinearMap.inl ℝ E P) :=
      (hΦAt.comp x (hasFDerivAt_prodMk_left x α)).fderiv
    rw [hslice]
    have hsurj := hspatial x hx
    intro hzero
    exact LinearMap.surjective_iff_ne_zero.mp hsurj
      (congrArg ContinuousLinearMap.toLinearMap hzero)
  let S : Separator V Tm r ς p :=
    { ζ := Z'.ζ
      δs := Z'.δs
      contDiff := Z'.contDiff
      hasCompactSupport := Z'.hasCompactSupport
      mem_Icc := Z'.mem_Icc
      eventually_eq_one := Z'.eventually_eq_one
      eventually_eq_zero := Z'.eventually_eq_zero
      eq_profile := fun x hx =>
        Z'.eventually_eq_profile.self_of_nhdsSet x (subset_closure hx)
      δs_pos := Z'.δs_pos
      tsupport_fderiv_diff_subset := Z'.tsupport_fderiv_diff_subset
      eq_zero_or_eq_one := Z'.eq_zero_or_eq_one
      isCompact_halfLevel := hlevel
      fderiv_ne_zero_of_halfLevel := hnonzero }
  exact ⟨α, hball.1, S, hZ'⟩

end EyringKramer

end
