/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Normalization.Barriers
public import EyringKramer.Multiwell.Spectral.Normalization.Pencil
public import EyringKramer.Multiwell.Spectral.Normalization.Analysis
import EyringKramer.Multiwell.Spectral.Normalization.Geometry
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique

/-! # Invariance of the full network comparison under a constant potential shift -/

public noncomputable section

open Set

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- Lift depth-zero neighborhoods using the same transport at the inverse shift. -/
private theorem comparison_unshifted_neighborhoods {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (h : ℝ) (Uhat : MorsePotential d)
    (hU : Uhat.U = fun x => U.U x - h) (Lhat : CommonHeight Uhat)
    (hL : Lhat.H = L.H - h) (A : MinimumBalls L) (Ahat : MinimumBalls Lhat)
    (em : ↥A.minima ≃ ↥Ahat.minima) (hmpt : ∀ m, (em m).val = m.val)
    (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (ez : HeightSaddle L ≃ HeightSaddle Lhat) (hz : ∀ z, (ez z).val = z.val)
    (Nhat : SaddleNeighborhoods Ahat 0) :
    ∃ N : SaddleNeighborhoods A h,
      ∀ z, (Nhat.box (ez z)).r = (N.box z).r ∧
        (Nhat.box (ez z)).p = (N.box z).p := by
  have hUr : U.U = fun x => Uhat.U x - (-h) := by
    funext x
    rw [hU]
    dsimp only
    ring
  have hLr : L.H = Lhat.H - (-h) := by rw [hL]; ring
  have hmptr (m : ↥Ahat.minima) : (em.symm m).val = m.val := by
    simpa only [Equiv.apply_symm_apply] using (hmpt (em.symm m)).symm
  have hrr (m : ↥Ahat.minima) : A.radius (em.symm m) = Ahat.radius m := by
    simpa only [Equiv.apply_symm_apply] using (hr (em.symm m)).symm
  have hzr (z : HeightSaddle Lhat) : (ez.symm z).val = z.val := by
    simpa only [Equiv.apply_symm_apply] using (hz (ez.symm z)).symm
  obtain ⟨N, _, hbox⟩ : ∃ N : SaddleNeighborhoods A h, N.s = Nhat.s - (-h) ∧
      ∀ z, (N.box (ez.symm z)).r = (Nhat.box z).r ∧
        (N.box (ez.symm z)).p = (Nhat.box z).p ∧
        (N.box (ez.symm z)).domain = (Nhat.box z).domain := by
    exact exists_shifted_neighborhoods_at_depth (-h) U hUr L hLr Ahat A em.symm
      hmptr hrr
      ez.symm hzr 0 h (by ring) Nhat
  refine ⟨N, fun z => ?_⟩
  have hzbox := hbox (ez z)
  rw [ez.symm_apply_apply] at hzbox
  exact ⟨hzbox.1.symm, hzbox.2.1.symm⟩

open Classical in
set_option linter.unusedVariables false in
/-- The complete comparison statement is equivalent before and after normalization. -/
theorem comparison_shift_iff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h)
    (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - h)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - h) (Ahat : MinimumBalls Lhat)
    (em : ↥A.minima ≃ ↥Ahat.minima) (hmpt : ∀ m, (em m).val = m.val)
    (hr : ∀ m, Ahat.radius (em m) = A.radius m) (Ghat : ClusterGraph Lhat)
    (hV : Ghat.V = G.V) (ez : HeightSaddle L ≃ HeightSaddle Lhat)
    (hz : ∀ z, (ez z).val = z.val) (hE : Ghat.E = G.E.image ez)
    (htail : ∀ z, Ghat.tail (ez z) = G.tail z)
    (hhead : ∀ z, Ghat.head (ez z) = G.head z)
    (horient : ∀ z, Ghat.orientation (ez z) = G.orientation z) :
    ∃ hDhat : D ⊆ Ghat.V,
      (DepthCondition Ghat Ahat D 0 ↔ DepthCondition G A D h) ∧
      (PathCondition Ghat Ahat D hDhat hne 0 ↔ PathCondition G A D hD hne h) ∧
      (
      (let I := {v : ↥G.V // v.val ∉ D};
       let Vh := slowVertices G A D h;
       Nonempty (SaddleNeighborhoods A h) ∧ ∀ N : SaddleNeighborhoods A h,
         ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
           (hm : ∀ ε : Ioc (0 : ℝ) 1, ∀ v : I,
             0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
           (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
           (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε))
             (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
               ).roots.card = Fintype.card I),
           (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
           ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
             ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ k : Fin Vh.card,
               let netValue := pencilEigenvalue (groundedLaplacian G D (κ ε))
                 (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
                 (hsym ε) (hm ε) (hroots ε) ⟨k.val, lt_of_lt_of_le k.isLt (by
                   simpa only [Finset.card_univ] using
                     (Finset.card_le_card (Finset.subset_univ Vh)))⟩;
               |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ / netValue - 1| ≤
                   C * Real.exp (-c / ε) ∧
                 C⁻¹ * Real.exp (-(L.H - h) / ε) ≤ netValue ∧
                 netValue ≤ C * Real.exp (-(L.H - h) / ε)) ↔
      (let I := {v : ↥Ghat.V // v.val ∉ D};
       let Vh := slowVertices Ghat Ahat D 0;
       Nonempty (SaddleNeighborhoods Ahat 0) ∧ ∀ N : SaddleNeighborhoods Ahat 0,
         ∃ (κ : Ioc (0 : ℝ) 1 → ↥Ghat.E → ℝ)
           (hm : ∀ ε : Ioc (0 : ℝ) 1, ∀ v : I,
             0 < clusterMass Ahat (Ghat.vertex_cluster v.val.val v.val.property) ε)
           (hsym : ∀ ε, (groundedLaplacian Ghat D (κ ε)).IsSymm)
           (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian Ghat D (κ ε))
             (fun v : I => clusterMass Ahat (Ghat.vertex_cluster v.val.val v.val.property) ε)
               ).roots.card = Fintype.card I),
           (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
           ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
             ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ k : Fin Vh.card,
               let netValue := pencilEigenvalue (groundedLaplacian Ghat D (κ ε))
                 (fun v : I => clusterMass Ahat (Ghat.vertex_cluster v.val.val v.val.property) ε)
                 (hsym ε) (hm ε) (hroots ε) ⟨k.val, lt_of_lt_of_le k.isLt (by
                   simpa only [Finset.card_univ] using
                     (Finset.card_le_card (Finset.subset_univ Vh)))⟩;
               |minmaxValue Ahat D ε ⟨k.val + 1, Nat.succ_pos _⟩ / netValue - 1| ≤
                   C * Real.exp (-c / ε) ∧
                 C⁻¹ * Real.exp (-(Lhat.H - 0) / ε) ≤ netValue ∧
                 netValue ≤ C * Real.exp (-(Lhat.H - 0) / ε))) := by
  classical
  let eV : ↥G.V ≃ ↥Ghat.V := Equiv.subtypeEquivRight fun v => by rw [hV]
  let eI : FreeVertex G D ≃ FreeVertex Ghat D := eV.subtypeEquiv fun _ => Iff.rfl
  have hI (v : FreeVertex G D) : (eI v).val.val = v.val.val := rfl
  let eE : ↥G.E ≃ ↥Ghat.E := ez.subtypeEquiv fun z => by
    rw [hE]
    simp only [Finset.mem_image, ez.injective.eq_iff, exists_eq_right]
  have hDhat : D ⊆ Ghat.V := by rw [hV]; exact hD
  have hc := shifted_conditions h Uhat hU Lhat hL A Ahat em hmpt hr G Ghat hV
    D hD hne hDhat eI hI
  have hcard : (slowVertices G A D h).card = (slowVertices Ghat Ahat D 0).card :=
    Finset.card_equiv eI (fun v => (hc.2.2.1 v).symm)
  have hbound : (slowVertices G A D h).card ≤ Fintype.card (FreeVertex G D) := by
    simpa only [Finset.card_univ] using
      Finset.card_le_card (Finset.subset_univ (slowVertices G A D h))
  have hmin (ε : Noise) (k : ℕ+) : minmaxValue Ahat D ε k = minmaxValue A D ε k := by
    obtain ⟨_, _, _, _, _, _, _, heq⟩ :=
      shifted_minmax h Uhat hU Lhat hL A Ahat em hmpt hr D ε
    exact heq k
  refine ⟨hDhat, hc.1, hc.2.1, ?_⟩
  constructor
  · rintro ⟨⟨N0⟩, hresult⟩
    obtain ⟨Nhat0, _⟩ :=
      exists_shifted_neighborhoods h Uhat hU Lhat hL A Ahat em hmpt hr ez hz N0
    refine ⟨⟨Nhat0⟩, ?_⟩
    intro Nhat
    obtain ⟨N, hbox⟩ :=
      comparison_unshifted_neighborhoods h Uhat hU Lhat hL A Ahat em hmpt hr ez hz Nhat
    obtain ⟨κ, hm, hs, hroots, hκ, c, C, ε₀, hcpos, hCpos, hεpos, hεle, hest⟩ := hresult N
    have hex (ε : Noise) (e : ↥Ghat.E) :
        ∃ κhat, IsSaddleConductance (Nhat.box e.val) ε κhat :=
      (saddleConductance_existsUnique (Nhat.box e.val) ε).1.exists
    choose κhat hκhat using hex
    have hp (ε : Noise) := shifted_pencil h Uhat hU Lhat hL G Ghat A Ahat em hmpt hr D
      eI hI eE (fun e => hz e.val) (fun e => htail e.val) (fun e => hhead e.val)
      (fun e => horient e.val) N Nhat (fun e => hbox e.val) ε (κ ε) (κhat ε) (hκ ε) (hκhat ε)
    have hcert (ε : Noise) := (hp ε).2.2.2.2.2.2.1 (hs ε) (hm ε) (hroots ε)
    choose hshat hmhat hrhat heig using hcert
    refine ⟨κhat, hmhat, hshat, hrhat, hκhat, c, C, ε₀,
      hcpos, hCpos, hεpos, hεle, ?_⟩
    intro ε hε k
    let j : Fin (slowVertices G A D h).card := ⟨k.val, by rw [hcard]; exact k.isLt⟩
    have he := hest ε hε j
    erw [heig ε ⟨k.val, lt_of_lt_of_le j.isLt hbound⟩ _ rfl, hmin, hc.2.2.2.2.2]
    exact he
  · rintro ⟨⟨Nhat0⟩, hresult⟩
    obtain ⟨N0, _⟩ :=
      comparison_unshifted_neighborhoods h Uhat hU Lhat hL A Ahat em hmpt hr ez hz Nhat0
    refine ⟨⟨N0⟩, ?_⟩
    intro N
    obtain ⟨Nhat, _, hbox⟩ :=
      exists_shifted_neighborhoods_at_depth h Uhat hU Lhat hL A Ahat em hmpt hr
        ez hz h 0 (sub_self h).symm N
    obtain ⟨κhat, hmhat, hshat, hrhat, hκhat, c, C, ε₀,
      hcpos, hCpos, hεpos, hεle, hest⟩ := hresult Nhat
    have hex (ε : Noise) (e : ↥G.E) : ∃ κ, IsSaddleConductance (N.box e.val) ε κ :=
      (saddleConductance_existsUnique (N.box e.val) ε).1.exists
    choose κ hκ using hex
    have hp (ε : Noise) := shifted_pencil h Uhat hU Lhat hL G Ghat A Ahat em hmpt hr D
      eI hI eE (fun e => hz e.val) (fun e => htail e.val) (fun e => hhead e.val)
      (fun e => horient e.val) N Nhat (fun e => ⟨(hbox e.val).1, (hbox e.val).2.1⟩)
      ε (κ ε) (κhat ε) (hκ ε) (hκhat ε)
    have hcert (ε : Noise) := (hp ε).2.2.2.2.2.2.2.1 (hshat ε) (hmhat ε) (hrhat ε)
    choose hs hm hroots heig using hcert
    refine ⟨κ, hm, hs, hroots, hκ, c, C, ε₀, hcpos, hCpos, hεpos, hεle, ?_⟩
    intro ε hε k
    let j : Fin (slowVertices Ghat Ahat D 0).card := ⟨k.val, by
      rw [← hcard]; exact k.isLt⟩
    have he := hest ε hε j
    erw [heig ε ⟨k.val, lt_of_lt_of_le k.isLt hbound⟩ _ rfl, hmin, hc.2.2.2.2.2] at he
    exact he

end EyringKramer.Multiwell.Spectral.Normalization

end
