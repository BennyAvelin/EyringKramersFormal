/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Realization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.SaddleBoxRealization

/-! # Transport of local saddle box coordinates -/

public noncomputable section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Express the cutoff predicate for a given realized box in the original coordinates. -/
theorem realized_box_isCutoff_iff {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} {L : CommonHeight V} {a : HeightSaddle L} (N' : SaddleBox a)
    (hr : N'.r = N.r) (hd : N'.domain = N.domain)
    (hQ : ∀ x, saddleQuadratics a x = localSaddleQuadratics z x)
    (χ : Spectral.Point d → ℝ) :
    EyringKramer.Multiwell.LocalSaddle.IsBoxCutoff N' χ ↔
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ N.domain ∧ HasCompactSupport χ ∧
      (∀ x, (localSaddleQuadratics z x).1 ≤ 2 * N.r →
        (localSaddleQuadratics z x).2 ≤ N.r / 2 → χ x = 1) ∧
      (∀ x, 3 * N.r ≤ (localSaddleQuadratics z x).1 ∨
        3 * N.r / 4 ≤ (localSaddleQuadratics z x).2 → χ x = 0) ∧
      ∃ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ ContDiff ℝ (⊤ : ℕ∞) β ∧
        (d = 1 → β = 1) ∧
        ∀ x, χ x = α (localSaddleQuadratics z x).1 * β (localSaddleQuadratics z x).2 := by
  simp only [EyringKramer.Multiwell.LocalSaddle.IsBoxCutoff, hr, hd, hQ]

/-- One realization at a separating height preserves each original box and its cutoff
predicate, including the trivial transverse factor in dimension one. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_local_box_coordinates
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    ∃ (V : MorsePotential d) (L : CommonHeight V), L.H = H.val ∧
      ∀ s : SeparatingSaddle U, U.U s.val = H.val →
        let z := separatingSaddlePoint s
        let N := B.boxes s
        ∃ (a : HeightSaddle L) (N' : SaddleBox a), a.val = s.val ∧ N'.p = N.p ∧
          EyringKramer.Multiwell.LocalSaddle.lifting N' =
            (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)) ∧
          (N'.r = N.r ∧ (∀ x, saddleQuadratics a x = localSaddleQuadratics z x) ∧
            N'.domain = N.domain ∧ EqOn V.U U.U (closure N.domain)) ∧
          ∀ χ : Spectral.Point d → ℝ,
            EyringKramer.Multiwell.LocalSaddle.IsBoxCutoff N' χ ↔
              ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
              tsupport χ ⊆ N.domain ∧ HasCompactSupport χ ∧
              (∀ x, (localSaddleQuadratics z x).1 ≤ 2 * N.r →
                (localSaddleQuadratics z x).2 ≤ N.r / 2 → χ x = 1) ∧
              (∀ x, 3 * N.r ≤ (localSaddleQuadratics z x).1 ∨
                3 * N.r / 4 ≤ (localSaddleQuadratics z x).2 → χ x = 0) ∧
              ∃ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ ContDiff ℝ (⊤ : ℕ∞) β ∧
                (d = 1 → β = 1) ∧
                ∀ x, χ x = α (localSaddleQuadratics z x).1 * β (localSaddleQuadratics z x).2 := by
  obtain ⟨V, L, _, _, _, hH, _, hagree, _, _, _, _, _, hboxes⟩ := saddleBoxRealization B H
  refine ⟨V, L, hH, ?_⟩
  intro s hs
  obtain ⟨hsub, _, a, N', _, hpos, _, _, _, _, hr, hp, hd, hQ, hlift, _, _⟩ :=
    hboxes s hs
  refine ⟨a, N', hpos, hp, ?_, ⟨hr, hQ, hd, hagree.mono hsub⟩, ?_⟩
  · funext x
    exact (EyringKramer.Multiwell.LocalSaddle.lifting_apply N' x).trans (hlift x)
  · intro χ
    exact realized_box_isCutoff_iff (B.boxes s) N' hr hd hQ χ

open MeasureTheory in
/-- The realized box admits a minimizing variation representing the original positive
conductance, with the original Sobolev representative and stationarity. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_realized_local_box_minimizer
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} {L : CommonHeight V} (a : HeightSaddle L) (N' : SaddleBox a)
    (hd : N'.domain = N.domain)
    (hp : EyringKramer.Multiwell.LocalSaddle.lifting N' =
      (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)))
    (hagree : EqOn V.U U.U (closure N.domain)) :
    ∀ ε : Spectral.Noise,
      let ell := EyringKramer.Multiwell.LocalSaddle.lifting N'
      let e' := fun g : Spectral.Point d → Spectral.Point d =>
        EyringKramer.Multiwell.gibbsEnergyOn V.U ε N'.domain
          (fun x => gradient ell x + g x) (fun x => gradient ell x + g x)
      ∃ (q : Spectral.Point d → ℝ) (κ : ℝ) (v : Spectral.Point d → ℝ)
          (g : Spectral.Point d → Spectral.Point d),
        EyringKramer.Multiwell.LocalSaddle.MemVariation N' v g ∧ κ = e' g ∧
        (∀ v' g', EyringKramer.Multiwell.LocalSaddle.MemVariation N' v' g' → κ ≤ e' g') ∧
        IsLocalSaddleConductance N ε q κ ∧ 0 < κ ∧
        (∀ᵐ x ∂(volume.restrict N.domain), q x ∈ Icc (0 : ℝ) 1) ∧
        ∃ hN : IsOpen N.domain,
          let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
          let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
          ∃ w : TauCeti.W1p0 volume Ω 2,
            q =ᵐ[volume.restrict N.domain]
              (fun x => lifting x + TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ∧
            v =ᵐ[volume.restrict N.domain] TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) ∧
            g =ᵐ[volume.restrict N.domain] TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) ∧
            (∀ v : TauCeti.W1p0 volume Ω 2, (∫ x in N.domain,
              ⟪gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
                TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫ *
                  Real.exp (-U.U x / ε)) = 0) := by
  intro ε
  dsimp only
  obtain ⟨q, κ, hκ, hpos, hrange, ⟨hN, w, hq, hstation⟩, _⟩ :=
    (localSaddleConductance_existsUnique N ε).2
  let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
  let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
  let E (u : TauCeti.W1p0 volume Ω 2) := (ε : ℝ) * ∫ x in N.domain,
    ‖gradient lifting x + TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
      Real.exp (-U.U x / ε)
  obtain ⟨_, u, hqu, hκu, hminu⟩ := hκ
  have huw : u = w := by
    apply Subtype.ext
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    filter_upwards [hq, hqu] with x hx hx'
    exact add_left_cancel (hx'.symm.trans hx)
  subst u
  change κ = E w at hκu
  change ∀ t, κ ≤ E t at hminu
  obtain ⟨hN', ⟨_, hrep⟩, htransport⟩ :=
    realized_saddle_box_variation_transport N a N' hd hp hagree
  dsimp only at htransport
  obtain ⟨v, g, hvg, hv, hg⟩ := hrep w
  have hv' := Filter.EventuallyEq.trans (ae_restrict_of_ae hv)
    (indicator_ae_eq_restrict hN'.measurableSet.nullMeasurableSet)
  have hg' := Filter.EventuallyEq.trans (ae_restrict_of_ae hg)
    (indicator_ae_eq_restrict hN'.measurableSet.nullMeasurableSet)
  obtain ⟨_, _, _, hclass⟩ := LocalSaddle.affine_trace_class N'
  obtain ⟨⟨v₀, g₀, hv₀g₀, hκ₀⟩, hκmin⟩ := (hclass ε κ).mp <|
    (realized_saddle_box_attainment_iff N a N' hd hp hagree ε κ).mp
      ⟨q, hN, w, hq, hκu, hminu⟩
  have hmin : ∀ v' g', LocalSaddle.MemVariation N' v' g' →
      gibbsEnergyOn V.U ε N'.domain
        (fun x => gradient (LocalSaddle.lifting N') x + g x)
        (fun x => gradient (LocalSaddle.lifting N') x + g x) ≤
      gibbsEnergyOn V.U ε N'.domain
        (fun x => gradient (LocalSaddle.lifting N') x + g' x)
        (fun x => gradient (LocalSaddle.lifting N') x + g' x) := by
    apply ((htransport ε).2.2 w v g hvg hv' hg').2.mp
    intro w'
    have hE (t : TauCeti.W1p0 volume Ω 2) :
        gibbsEnergyOn U.U ε N.domain
          (fun x => gradient lifting x + TauCeti.W1p.gradient (t : TauCeti.W1p volume Ω 2) x)
          (fun x => gradient lifting x + TauCeti.W1p.gradient (t : TauCeti.W1p volume Ω 2) x) =
        E t := by
      dsimp only [E, lifting]
      simp only [gibbsEnergyOn_eq_integral_density _ U.smooth.continuous ε
        hN.measurableSet, real_inner_self_eq_norm_sq, gibbsDensity]
    rw [hE, hE, ← hκu]
    exact hminu w'
  have hκg : κ = gibbsEnergyOn V.U ε N'.domain
      (fun x => gradient (LocalSaddle.lifting N') x + g x)
      (fun x => gradient (LocalSaddle.lifting N') x + g x) :=
    le_antisymm (hκmin v g hvg) ((hmin v₀ g₀ hv₀g₀).trans_eq hκ₀.symm)
  exact ⟨q, κ, v, g, hvg, hκg, hκmin, ⟨hN, w, hq, hκu, hminu⟩, hpos, hrange,
    hN, w, hq, hv', hg', hstation⟩

open MeasureTheory in
/-- At a separating height, one realization preserves the box geometry and Gibbs functional
and provides a minimizing variation with its original Sobolev representative. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_local_box_minimizer_and_functional
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) :
    ∃ (V : MorsePotential d) (L : CommonHeight V), L.H = H.val ∧
      ∀ s : SeparatingSaddle U, U.U s.val = H.val →
        let z := separatingSaddlePoint s
        let N := B.boxes s
        ∃ (a : HeightSaddle L) (N' : SaddleBox a), a.val = s.val ∧ N'.p = N.p ∧
          EyringKramer.Multiwell.LocalSaddle.lifting N' =
            (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)) ∧
          (N'.r = N.r ∧ (∀ x, saddleQuadratics a x = localSaddleQuadratics z x) ∧
            N'.domain = N.domain ∧ EqOn V.U U.U (closure N.domain)) ∧
          ∀ ε : Spectral.Noise,
            let ell := EyringKramer.Multiwell.LocalSaddle.lifting N'
            let e' := fun g : Spectral.Point d → Spectral.Point d =>
              EyringKramer.Multiwell.gibbsEnergyOn V.U ε N'.domain
                (fun x => gradient ell x + g x) (fun x => gradient ell x + g x)
            (EqOn (EyringKramer.Multiwell.gibbsDensity V.U ε)
              (EyringKramer.Multiwell.gibbsDensity U.U ε) (closure N.domain)) ∧
            (∀ f : Spectral.Point d → Spectral.Point d,
              e' f = EyringKramer.Multiwell.gibbsEnergyOn U.U ε N.domain
                (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x + f x)
                (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x + f x)) ∧
            ∃ (q : Spectral.Point d → ℝ) (κ : ℝ) (v : Spectral.Point d → ℝ)
                (g : Spectral.Point d → Spectral.Point d),
              EyringKramer.Multiwell.LocalSaddle.MemVariation N' v g ∧ κ = e' g ∧
              (∀ v' g', EyringKramer.Multiwell.LocalSaddle.MemVariation N' v' g' → κ ≤ e' g') ∧
              IsLocalSaddleConductance N ε q κ ∧ 0 < κ ∧
              (∀ᵐ x ∂(volume.restrict N.domain), q x ∈ Icc (0 : ℝ) 1) ∧
              ∃ hN : IsOpen N.domain,
                let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
                let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
                ∃ w : TauCeti.W1p0 volume Ω 2,
                  q =ᵐ[volume.restrict N.domain]
                    (fun x => lifting x + TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ∧
                  v =ᵐ[volume.restrict N.domain]
                    TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) ∧
                  g =ᵐ[volume.restrict N.domain]
                    TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) ∧
                  (∀ v : TauCeti.W1p0 volume Ω 2, (∫ x in N.domain,
                    ⟪gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
                      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫ *
                        Real.exp (-U.U x / ε)) = 0) := by
  obtain ⟨V, L, _, _, _, hH, _, hagree, _, _, _, _, _, hboxes⟩ := saddleBoxRealization B H
  refine ⟨V, L, hH, ?_⟩
  intro s hs
  obtain ⟨hsub, _, a, N', _, hpos, _, _, _, _, hr, hp, hd, hQ, hlift, _, _⟩ := hboxes s hs
  have hlifting : LocalSaddle.lifting N' =
      (fun x => (B.boxes s).p (⟪x - s.val, (saddleGeometry (separatingSaddlePoint s)).1⟫)) :=
    funext fun x => (LocalSaddle.lifting_apply N' x).trans (hlift x)
  have hagreeBox := hagree.mono hsub
  refine ⟨a, N', hpos, hp, hlifting, ⟨hr, hQ, hd, hagreeBox⟩, ?_⟩
  intro ε
  obtain ⟨hdensity, henergy, _⟩ :=
    realized_saddle_box_functional_eq (B.boxes s) a N' hd hlifting hagreeBox ε
  exact ⟨hdensity, henergy,
    exists_realized_local_box_minimizer (B.boxes s) a N' hd hlifting hagreeBox ε⟩

end EyringKramer.Multiwell.Hierarchy

end
