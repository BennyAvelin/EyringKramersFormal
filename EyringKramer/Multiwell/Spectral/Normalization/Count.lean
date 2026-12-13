/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Spectral.Normalization.Analysis
public import EyringKramer.Multiwell.Spectral.Normalization.Barriers

/-! # Count and gap under a constant potential shift -/

public section

open Filter Set Topology

namespace EyringKramer.Multiwell.Spectral.Normalization

set_option linter.unusedVariables false in
/-- Shifting the reference level to zero preserves the bounds, log limit and threshold count. -/
theorem count_statement_shift_iff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h) (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤ U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val)
    {U' : MorsePotential d} {L' : CommonHeight U'} (G' : ClusterGraph L') (A' : MinimumBalls L')
    (hU' : U'.U = fun x => U.U x - h) (hH' : L'.H = L.H - h) (hV' : G'.V = G.V)
    (hmin' : A'.minima = A.minima)
    (hrad' : ∀ (m' : ↥A'.minima) (m : ↥A.minima), m'.val = m.val → A'.radius m' = A.radius m)
    (hD' : D ⊆ G'.V) (ref' : ∀ v : ↥G'.V, {m : ↥A'.minima // m.val ∈ v.val})
    (href' : ∀ v m, U'.U (ref' v).val.val ≤ U'.U (m : {m : ↥A'.minima // m.val ∈ v.val}).val.val)
    (hrefeq : ∀ (v' : ↥G'.V) (v : ↥G.V), v'.val = v.val → (ref' v').val.val = (ref v).val.val) :
    ((∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Noise,
        C⁻¹ * Real.exp (-(fastBarrier G A D hD hne h ref href + η) / ε) ≤
          minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ ∧
        minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩ ≤
          C * Real.exp (-(fastBarrier G A D hD hne h ref href - η) / ε)) ∧
      Tendsto (fun ε : Noise => (ε : ℝ) * Real.log
        (minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-fastBarrier G A D hD hne h ref href)) ∧
      (∀ δ ∈ Ioo (0 : ℝ) (L.H - h - fastBarrier G A D hD hne h ref href),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
          (∀ k : ℕ+, (k : ℕ) ≤ (slowVertices G A D h).card →
            minmaxValue A D ε k ≤ Real.exp (-(L.H - h - δ) / ε)) ∧
          Real.exp (-(L.H - h - δ) / ε) <
            minmaxValue A D ε ⟨(slowVertices G A D h).card + 1, Nat.succ_pos _⟩)) ↔
    ((∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Noise,
        C⁻¹ * Real.exp (-(fastBarrier G' A' D hD' hne 0 ref' href' + η) / ε) ≤
          minmaxValue A' D ε ⟨(slowVertices G' A' D 0).card + 1, Nat.succ_pos _⟩ ∧
        minmaxValue A' D ε ⟨(slowVertices G' A' D 0).card + 1, Nat.succ_pos _⟩ ≤
          C * Real.exp (-(fastBarrier G' A' D hD' hne 0 ref' href' - η) / ε)) ∧
      Tendsto (fun ε : Noise => (ε : ℝ) * Real.log
        (minmaxValue A' D ε ⟨(slowVertices G' A' D 0).card + 1, Nat.succ_pos _⟩))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
        (𝓝 (-fastBarrier G' A' D hD' hne 0 ref' href')) ∧
      (∀ δ ∈ Ioo (0 : ℝ) (L'.H - 0 - fastBarrier G' A' D hD' hne 0 ref' href'),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
          (∀ k : ℕ+, (k : ℕ) ≤ (slowVertices G' A' D 0).card →
            minmaxValue A' D ε k ≤ Real.exp (-(L'.H - 0 - δ) / ε)) ∧
          Real.exp (-(L'.H - 0 - δ) / ε) <
            minmaxValue A' D ε ⟨(slowVertices G' A' D 0).card + 1, Nat.succ_pos _⟩)) := by
  let em : ↥A.minima ≃ ↥A'.minima := Equiv.subtypeEquivRight fun m => by rw [hmin']
  have hm (m : ↥A.minima) : (em m).val = m.val := rfl
  have hr (m : ↥A.minima) : A'.radius (em m) = A.radius m := hrad' (em m) m (hm m)
  let ev : ↥G.V ≃ ↥G'.V := Equiv.subtypeEquivRight fun v => by rw [hV']
  let ef : FreeVertex G D ≃ FreeVertex G' D := ev.subtypeEquiv fun _ => Iff.rfl
  obtain ⟨_, _, hslow, _, _, hgap⟩ :=
    shifted_conditions h U' hU' L' hH' A A' em hm hr G G' hV' D hD hne hD' ef (fun _ => rfl)
  have hcard : (slowVertices G' A' D 0).card = (slowVertices G A D h).card :=
    (Finset.card_equiv ef (fun v => (hslow v).symm)).symm
  obtain ⟨_, _, _, _, hbarrier⟩ :=
    shifted_barriers h U' hU' L' hH' A A' em hm hr G G' hV' D hD hne hD' ev (fun _ => rfl)
      ref href ref' (fun v => hrefeq (ev v) v rfl)
  have hminmax : minmaxValue A' D = minmaxValue A D := by
    funext ε k
    obtain ⟨_, _, _, _, _, _, _, heq⟩ := shifted_minmax h U' hU' L' hH' A A' em hm hr D ε
    exact heq k
  rw [hminmax]
  simp only [hgap, hbarrier, hcard]

end EyringKramer.Multiwell.Spectral.Normalization
