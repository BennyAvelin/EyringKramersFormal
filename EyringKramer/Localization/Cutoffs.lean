/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects

import EyringKramer.Localization.ScalarCutoff
import EyringKramer.Localization.Sublevels
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Topology.ConnectedComponents

/-! # Smooth localization cutoffs

The scalar zero plateau permits extension by zero across the boundary of the upper well.
On each component below the lower level the extension is constant.
-/

public section

open Filter Set Topology

namespace EyringKramer.Localization

/-- A compactly supported well cutoff equal to one on a sublevel makes its closure compact. -/
theorem isCompact_closure_wellSublevel {d : ℕ} (V : EKPotential d) {b c : ℝ} {θ : ℝ → ℝ}
    (hcompact : HasCompactSupport (wellCutoff V c θ))
    (hone : ∀ x ∈ wellSublevel V b, wellCutoff V c θ x = 1) :
    IsCompact (closure (wellSublevel V b)) :=
  hcompact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => subset_tsupport _ ((hone x hx).trans_ne one_ne_zero))
      (isClosed_tsupport _))

private theorem wellCutoff_smooth_and_tsupport_subset {d : ℕ} (V : EKPotential d)
    {a c : ℝ} {θ : ℝ → ℝ} (hac : a < c)
    (hθsmooth : ContDiff ℝ (⊤ : ℕ∞) θ) (hθzero : ∀ t, a ≤ t → θ t = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (wellCutoff V c θ) ∧
      tsupport (wellCutoff V c θ) ⊆ wellSublevel V c := by
  have hU := V.isEKPotential.smooth
  have hopen : IsOpen (wellSublevel V c) :=
    isOpen_wellSublevel V _
  let S := closure (wellSublevel V c) ∩ {x | V.U x ≤ a}
  have hSclosed : IsClosed S :=
    isClosed_closure.inter (isClosed_le hU.continuous continuous_const)
  have hSinside : S ⊆ wellSublevel V c := by
    intro x hx
    change x ∈ connectedComponentIn {y | V.U y < c} V.mA
    rw [← closure_connectedComponentIn_inter_self {y | V.U y < c} V.mA]
    exact ⟨hx.1, hx.2.trans_lt hac⟩
  have hsupport : wellSublevel V c ∩ Function.support (θ ∘ V.U) ⊆ S := by
    intro x hx
    exact ⟨subset_closure hx.1, le_of_not_gt fun hax => hx.2 (hθzero _ hax.le)⟩
  refine ⟨(hθsmooth.comp hU).contDiffOn.contDiff_indicator_of_isClosed
    hopen hSclosed hSinside hsupport, (closure_minimal ?_ hSclosed).trans hSinside⟩
  change Function.support ((wellSublevel V c).indicator (θ ∘ V.U)) ⊆ S
  rw [support_indicator]
  exact hsupport

/-- Every admissible scalar cutoff gives a smooth compactly supported well cutoff with the terminal
values and with all positive-order derivatives supported above the lower level. -/
theorem exists_localization_cutoff {d : ℕ} (V : EKPotential d) (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z) :
    (∃ θ : ℝ → ℝ, IsScalarCutoff b c θ) ∧
    ∀ θ : ℝ → ℝ, IsScalarCutoff b c θ →
      ContDiff ℝ (⊤ : ℕ∞) (wellCutoff V c θ) ∧ HasCompactSupport (wellCutoff V c θ) ∧
      (∀ x, wellCutoff V c θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Tm.A, wellCutoff V c θ x = 1) ∧ (∀ x ∈ Tm.B, wellCutoff V c θ x = 0) ∧
      ∀ n : ℕ, 0 < n → Function.support (iteratedFDeriv ℝ n (wellCutoff V c θ)) ⊆
        {x | b ≤ V.U x} := by
  have hbc := hlevels.2.1
  refine ⟨exists_scalar_cutoff b c hbc, ?_⟩
  intro θ hθ
  obtain ⟨hθsmooth, hθrange, hθone, a, hac, hθzero⟩ := hθ
  obtain ⟨⟨hbA, hbB, _, hbcover⟩, ⟨hcA, _, hcdisj, _⟩, _, hTmA, hTmB⟩ :=
    (exists_localization_levels V Tm).2 b c hlevels
  obtain ⟨hsmooth, _⟩ := wellCutoff_smooth_and_tsupport_subset V hac hθsmooth hθzero
  have hcompact : HasCompactSupport (wellCutoff V c θ) := by
    apply HasCompactSupport.of_support_subset_isCompact hcA.2.2.1.isCompact_closure
    intro x hx
    exact subset_closure (support_indicator_subset hx)
  have hsub : {x | V.U x < b} ⊆ {x | V.U x < c} := fun _ hx => hx.trans hbc
  have hone : ∀ x ∈ wellSublevel V b, wellCutoff V c θ x = 1 := by
    intro x hx
    have hxc : x ∈ wellSublevel V c := connectedComponentIn_mono V.mA hsub hx
    have hxb : V.U x < b := connectedComponentIn_subset _ _ hx
    exact (indicator_of_mem hxc _).trans (hθone _ hxb.le)
  have hzero : ∀ x ∈ connectedComponentIn {y | V.U y < b} V.mB, wellCutoff V c θ x = 0 := by
    intro x hx
    have hxc := connectedComponentIn_mono V.mB hsub hx
    exact indicator_of_notMem (hcdisj.notMem_of_mem_right hxc) _
  refine ⟨hsmooth, hcompact, ?_, fun x hx => hone x (hTmA hx),
    fun x hx => hzero x (hTmB hx), ?_⟩
  · intro x
    by_cases hx : x ∈ wellSublevel V c
    · rw [wellCutoff, indicator_of_mem hx]
      exact hθrange _
    · rw [wellCutoff, indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  · intro n hn x hx
    by_contra hxb
    have hxlow : x ∈ {y | V.U y < b} := show V.U x < b from lt_of_not_ge hxb
    rw [hbcover] at hxlow
    obtain ⟨k, hk⟩ : ∃ k : ℝ, wellCutoff V c θ =ᶠ[𝓝 x] fun _ => k := by
      rcases hxlow with hxA | hxB
      · exact ⟨1, mem_of_superset (hbA.1.mem_nhds hxA) hone⟩
      · exact ⟨0, mem_of_superset (hbB.1.mem_nhds hxB) hzero⟩
    apply hx
    simpa only [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hn), Pi.zero_apply] using
      (hk.iteratedFDeriv ℝ n).eq_of_nhds

/-- The flatness cutoff is smooth across the upper component boundary, separates the opposite
terminal, and has gradient supported above the lower cutoff level. -/
theorem exists_flatness_cutoff {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K : Set (EuclideanSpace ℝ (Fin d))) (_hK : IsCompact K) (_hKA : Tm.A ∪ {V.mA} ⊆ K)
    (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (_hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), V.U x = t → fderiv ℝ V.U x ≠ 0)
    (_hKQ : K ⊆ wellSublevel V h₀) :
    (∃ θ : ℝ → ℝ, IsScalarCutoff b₁ b₂ θ) ∧
    ∀ θ : ℝ → ℝ, IsScalarCutoff b₁ b₂ θ →
      ContDiff ℝ (⊤ : ℕ∞) (wellCutoff V b₃ θ) ∧
      HasCompactSupport (wellCutoff V b₃ θ) ∧
      Disjoint (tsupport (wellCutoff V b₃ θ)) Tm.B ∧
      (∀ x ∈ wellSublevel V h₀, wellCutoff V b₃ θ x = 1) ∧
      tsupport (gradient (wellCutoff V b₃ θ)) ⊆ {x | b₁ ≤ V.U x} := by
  obtain ⟨h₀₁, h₁₂, h₂₃, h₃H⟩ := hlevels
  refine ⟨exists_scalar_cutoff b₁ b₂ h₁₂, ?_⟩
  intro θ hθ
  obtain ⟨hθsmooth, _, hθone, a, ha₂, hθzero⟩ := hθ
  have hU := V.isEKPotential.smooth
  -- A higher localization level provides boundedness and separation from B.
  obtain ⟨⟨b, c, hMb, hbc, hcH⟩, hdomains⟩ := exists_localization_levels V Tm
  obtain ⟨q, hq, hqH⟩ := exists_between (max_lt (hbc.trans hcH) h₃H)
  obtain ⟨r, hqr, hrH⟩ := exists_between hqH
  have hbq : b < q := (le_max_left _ _).trans_lt hq
  have h₃q : b₃ < q := (le_max_right _ _).trans_lt hq
  obtain ⟨⟨hqA, _, hqdisj, _⟩, _, _, _, hBq⟩ :=
    hdomains q r ⟨hMb.trans hbq, hqr, hrH⟩
  have htoQ : wellSublevel V b₃ ⊆ wellSublevel V q :=
    connectedComponentIn_mono _ (fun _ hx => hx.trans h₃q)
  have hopen : IsOpen (wellSublevel V b₃) :=
    isOpen_wellSublevel V _
  obtain ⟨hsmooth, htsupport⟩ :=
    wellCutoff_smooth_and_tsupport_subset V (ha₂.trans h₂₃) hθsmooth hθzero
  have hcompact : HasCompactSupport (wellCutoff V b₃ θ) := by
    apply HasCompactSupport.of_support_subset_isCompact hqA.2.2.1.isCompact_closure
    intro x hx
    exact subset_closure (htoQ (htsupport (subset_tsupport _ hx)))
  have hdisjoint : Disjoint (tsupport (wellCutoff V b₃ θ)) Tm.B :=
    hqdisj.mono (htsupport.trans htoQ) hBq
  have hone : ∀ x ∈ wellSublevel V h₀, wellCutoff V b₃ θ x = 1 := by
    intro x hx
    have hx₃ : x ∈ wellSublevel V b₃ :=
      connectedComponentIn_mono V.mA
        (show {y | V.U y < h₀} ⊆ {y | V.U y < b₃} from
          fun _ hy => hy.trans (h₀₁.trans (h₁₂.trans h₂₃))) hx
    have hx₀ : V.U x < h₀ := connectedComponentIn_subset _ _ hx
    exact (indicator_of_mem hx₃ _).trans (hθone _ (hx₀.trans h₀₁).le)
  refine ⟨hsmooth, hcompact, hdisjoint, hone, ?_⟩
  apply closure_minimal _ (isClosed_le continuous_const hU.continuous)
  intro x hx
  by_contra hxb
  have hxlow : V.U x < b₁ := lt_of_not_ge hxb
  obtain ⟨k, hk⟩ : ∃ k : ℝ, wellCutoff V b₃ θ =ᶠ[𝓝 x] fun _ => k := by
    by_cases hx₃ : x ∈ wellSublevel V b₃
    · refine ⟨1, ?_⟩
      filter_upwards [hopen.mem_nhds hx₃,
        (isOpen_lt hU.continuous continuous_const).mem_nhds hxlow] with y hy₃ hylow
      exact (indicator_of_mem hy₃ _).trans (hθone _ hylow.le)
    · have hxcl : x ∉ closure (wellSublevel V b₃) := by
        intro hxcl
        apply hx₃
        change x ∈ connectedComponentIn {y | V.U y < b₃} V.mA
        rw [← closure_connectedComponentIn_inter_self {y | V.U y < b₃} V.mA]
        exact ⟨hxcl, hxlow.trans (h₁₂.trans h₂₃)⟩
      refine ⟨0, ?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
      exact indicator_of_notMem (fun hy₃ => hy (subset_closure hy₃)) _
  apply hx
  exact hk.gradient_eq.trans (gradient_fun_const _ _)

end EyringKramer.Localization

end
