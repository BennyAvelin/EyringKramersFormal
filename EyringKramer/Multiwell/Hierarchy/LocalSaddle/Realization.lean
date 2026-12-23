/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Hierarchy.Geometry.MinimumFlow
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Setting.SaddleTaylor
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.DerivativeTest

/-! # Minimum balls and saddle boxes for the modified potential -/

public section

open Set Filter
open scoped Matrix RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Hierarchy

set_option linter.unusedVariables false in
/-- With the same minima for both potentials and no modified minimum at height `H`, smaller
positive radii give pairwise disjoint closed balls on the same strict side of `H` as their
centers for the modified potential, with a positive Hessian lower bound on each ball.
The proof chooses each new ball inside its corresponding original ball. The saddle-box
family's separation from the original balls gives disjointness from the closed boxes at
height `H`, leaving the pointwise avoidance hypothesis `havoid` unused. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_fresh_minimum_ball_radii
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) (V : MorsePotential d)
    (hmset : minima V = minima U) (hm : ∀ m : Minimum V, V.U m.val ≠ H.val)
    (havoid : ∀ m : Minimum V, m.val ∉ (⋃ s : {z : SeparatingSaddle U // U.U z.val = H.val},
      closure (B.boxes s.val).domain)) :
    ∃ r : Minimum V → ℝ, (∀ m, 0 < r m) ∧
      (Pairwise fun m n : Minimum V =>
        Disjoint (Metric.closedBall m.val (r m)) (Metric.closedBall n.val (r n))) ∧
      (∀ (z : {z : SeparatingSaddle U // U.U z.val = H.val}) m,
        Disjoint (closure (B.boxes z.val).domain) (Metric.closedBall m.val (r m))) ∧
      ∀ m : Minimum V,
        (V.U m.val < H.val → Metric.closedBall m.val (r m) ⊆ {x | V.U x < H.val}) ∧
        (H.val < V.U m.val → Metric.closedBall m.val (r m) ⊆ {x | H.val < V.U x}) ∧
        ∃ c > (0 : ℝ), ∀ x ∈ Metric.closedBall m.val (r m), ∀ v : Fin d → ℝ,
          c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix V.U V.smooth x *ᵥ v) := by
  let original (m : Minimum V) : Minimum U := ⟨m.val, hmset ▸ m.val_mem_minima⟩
  let side (m : Minimum V) := {x : Spectral.Point d |
    (V.U m.val < H.val → V.U x < H.val) ∧ (H.val < V.U m.val → H.val < V.U x)}
  have hside (m : Minimum V) : side m ∈ 𝓝 m.val := by
    rcases lt_or_gt_of_ne (hm m) with hlt | hgt
    · exact Filter.mem_of_superset ((isOpen_lt V.smooth.continuous continuous_const).mem_nhds hlt)
        (fun _ hx => ⟨fun _ => hx, fun h => (h.not_gt hlt).elim⟩)
    · exact Filter.mem_of_superset ((isOpen_lt continuous_const V.smooth.continuous).mem_nhds hgt)
        (fun _ hx => ⟨fun h => (h.not_gt hgt).elim, fun _ => hx⟩)
  have hballs (m : Minimum V) :
      ∃ r > 0, Metric.closedBall m.val r ⊆ Metric.closedBall m.val (A.radius (original m)) ∧
        Metric.closedBall m.val r ⊆ side m ∧
        ∃ c > (0 : ℝ), ∀ x ∈ Metric.closedBall m.val r, ∀ v : Fin d → ℝ,
          c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix V.U V.smooth x *ᵥ v) := by
    obtain ⟨_, c, hc, ρ, hρ, hcurv⟩ := minimum_curvature_and_local_bound m
    have hnear := Filter.inter_mem (hside m) (Filter.inter_mem
      (Metric.closedBall_mem_nhds m.val (A.radius_pos (original m)))
      (Metric.closedBall_mem_nhds m.val hρ))
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
    exact ⟨r, hr, fun _ hx => (hsub hx).2.1, fun _ hx => (hsub hx).1,
      c, hc, fun x hx => hcurv x (hsub hx).2.2⟩
  choose r hr horiginal hsub hcurv using hballs
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro m n hmn
    have hne : original m ≠ original n := fun h =>
      hmn (Subtype.ext (congrArg (fun p : Minimum U => p.val) h))
    exact (A.disjoint hne).mono (horiginal m) (horiginal n)
  · intro z m
    exact (B.avoids_balls z.val (original m)).mono_right (horiginal m)
  · intro m
    exact ⟨fun h _ hx => (hsub m hx).1 h, fun h _ hx => (hsub m hx).2 h, hcurv m⟩

/-- Fresh minimum balls for the modified potential stay on their respective sides of the
common height and avoid the original closed saddle boxes. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_fresh_minimum_balls_avoiding_boxes
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}) {V : MorsePotential d}
    (L : CommonHeight V) (hH : L.H = H.val)
    (hcrit : (∀ x, fderiv ℝ V.U x = 0 ↔ fderiv ℝ U.U x = 0))
    (hhess : (∀ x, fderiv ℝ U.U x = 0 →
      hessianMatrix V.U V.smooth x = hessianMatrix U.U U.smooth x)) :
    ∃ A' : MinimumBalls L, A'.minima = minima U ∧ (∀ m : ↥A'.minima, V.U m.val ≠ L.H) ∧
      ∀ (z : {z : SeparatingSaddle U // U.U z.val = H.val}) (m : ↥A'.minima),
        Disjoint (closure (B.boxes z.val).domain) (Metric.closedBall m.val (A'.radius m)) := by
  classical
  have hmem (W : MorsePotential d) (x : Spectral.Point d) : x ∈ minima W ↔ IsLocalMin W.U x := by
    simp only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hlocal (W : MorsePotential d) (x : Spectral.Point d) (hx : fderiv ℝ W.U x = 0)
      (hp : (hessianMatrix W.U W.smooth x).PosDef) : IsLocalMin W.U x := by
    have hpos (v : Spectral.Point d) (hv : v ≠ 0) :
        0 < fderiv ℝ (fderiv ℝ W.U) x v v := by
      rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix W.U W.smooth]
      exact hp.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hv)
    have hC2 : ContDiffAt ℝ 2 W.U x := (W.smooth.of_le (by norm_num)).contDiffAt
    change ∀ᶠ y in 𝓝 x, W.U x ≤ W.U y
    rw [← nhdsNE_sup_pure x, eventually_sup, eventually_pure]
    exact ⟨(hC2.eventually_lt_of_fderiv_eq_zero_of_fderiv_fderiv_pos hx hpos).mono
      (fun _ hy => hy.le), le_rfl⟩
  have hmset : minima V = minima U := by
    ext x
    rw [hmem V, hmem U]
    constructor
    · intro hx
      have hxU := (hcrit x).mp hx.fderiv_eq_zero
      exact hlocal U x hxU (hhess x hxU ▸ Geometry.hessian_posDef_of_isLocalMin V x hx)
    · intro hx
      have hxU := hx.fderiv_eq_zero
      exact hlocal V x ((hcrit x).mpr hxU)
        ((hhess x hxU).symm ▸ Geometry.hessian_posDef_of_isLocalMin U x hx)
  have hne (m : Minimum V) : V.U m.val ≠ L.H := by
    intro heq
    have hm := (hmem V m.val).mp m.property
    have hp := Geometry.hessian_posDef_of_isLocalMin V m.val hm
    have hindex := L.index_one m.val hm.fderiv_eq_zero heq
    have hzero : ((hessianMatrix V.U V.smooth m.val).charpoly.roots.filter (· < 0)) = 0 := by
      rw [hp.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.filter_eq_nil]
      intro a ha
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (hp.eigenvalues_pos i).not_gt
    rw [hzero, Multiset.card_zero] at hindex
    exact Nat.zero_ne_one hindex
  have havoid (m : Minimum V) : m.val ∉ (⋃ z : {z : SeparatingSaddle U // U.U z.val = H.val},
      closure (B.boxes z.val).domain) := by
    let mU : Minimum U := ⟨m.val, hmset ▸ m.property⟩
    intro hm
    obtain ⟨z, hz⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp (B.avoids_balls z.val mU) hz
      (Metric.mem_closedBall_self (A.radius_pos mU).le)
  obtain ⟨r, hr, hdisj, hboxes, hside⟩ :=
    exists_fresh_minimum_ball_radii B H V hmset (fun m => hH ▸ hne m) havoid
  rw [← hH] at hside
  let X := fun y => -gradient V.U y
  have hflow (m : Minimum V) (x : Spectral.Point d) (hx : x ∈ Metric.closedBall m.val (r m)) :
      (∀ t ≥ (0 : ℝ), TauCeti.forwardSemiflow X univ t x ∈ Metric.closedBall m.val (r m)) ∧
      Tendsto (fun t => TauCeti.forwardSemiflow X univ t x) atTop (𝓝 m.val) := by
    obtain ⟨c, hc, hbound⟩ := (hside m).2.2
    exact negative_gradient_traps_and_attracts V.U V.smooth m.val
      ((hmem V m.val).mp m.property) (r m) c (hr m) hc hbound x hx
  let A' : MinimumBalls L :=
    { minima := minima V
      mem_minima := hmem V
      radius := r
      radius_pos := hr
      disjoint := hdisj
      below := fun m hm => Metric.isPreconnected_closedBall.subset_connectedComponentIn
        (Metric.mem_closedBall_self (hr m).le) ((hside m).1 hm)
      above := fun m => (hside m).2.1
      invariant := fun m x hx => (hflow m x hx).1
      attracts := fun m x hx => (hflow m x hx).2 }
  exact ⟨A', hmset, hne, hboxes⟩

/-- Agreement on a neighborhood of the closed box transports its radius, profile and
coordinate bounds to the saddle at the common height. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_realized_saddle_box_same_coordinates
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} {L : CommonHeight V} (a : HeightSaddle L) (hpos : a.val = z.val)
    (he : a.axis = (saddleGeometry z).1) (hl : a.lam = (saddleGeometry z).2.1)
    (hS : a.precision = (saddleGeometry z).2.2) (hH : L.H = U.U z.val)
    (W : Set (Spectral.Point d)) (hW : IsOpen W) (hsub : closure N.domain ⊆ W)
    (hagree : EqOn V.U U.U W) :
    ∃ N' : SaddleBox a, N'.r = N.r ∧ N'.p = N.p ∧ N'.domain = N.domain ∧
      closure N'.domain = {x | (localSaddleQuadratics z x).1 ≤ 4 * N.r ∧
        (localSaddleQuadratics z x).2 ≤ N.r} ∧
      (∀ x, saddleQuadratics a x = localSaddleQuadratics z x) ∧
      (∀ x, EyringKramer.Multiwell.LocalSaddle.lifting N' x =
        N.p (⟪x - z.val, (saddleGeometry z).1⟫)) ∧
      EqOn V.U U.U (closure N.domain) ∧
      EqOn (fderiv ℝ V.U) (fderiv ℝ U.U) (closure N.domain) := by
  obtain ⟨_, _, _, _, _, hclosure, _⟩ := local_saddle_box_product_domain N
  have hquad (x : Spectral.Point d) : saddleQuadratics a x = localSaddleQuadratics z x := by
    simp only [saddleQuadratics, hpos, he, hl, hS, localSaddleQuadratics]
  have hvalue : EqOn V.U U.U (closure N.domain) := hagree.mono hsub
  have hderiv : EqOn (fderiv ℝ V.U) (fderiv ℝ U.U) (closure N.domain) := by
    intro x hx
    exact (hagree.eventuallyEq_of_mem (hW.mem_nhds (hsub hx))).fderiv_eq
  have hmem {x : Spectral.Point d} (h₁ : (localSaddleQuadratics z x).1 ≤ 4 * N.r)
      (h₂ : (localSaddleQuadratics z x).2 ≤ N.r) : x ∈ closure N.domain := by
    rw [hclosure]
    exact ⟨h₁, h₂⟩
  let N' : SaddleBox a :=
    { r := N.r
      radius_pos := N.radius_pos
      p := N.p
      smooth := N.smooth
      monotone := N.monotone
      bounds := N.bounds
      step := by simpa only [hl] using N.step
      taylor := by
        intro x h₁ h₂
        rw [hquad x] at h₁ h₂
        rw [hquad x, hH, hvalue (hmem h₁ h₂)]
        exact N.taylor x h₁ h₂
      derivative := by
        intro x hx h₁ h₂
        rw [hquad x] at hx h₁ h₂
        simpa only [hpos, he, hl, hderiv (hmem h₁ h₂)] using N.derivative x hx h₁ h₂ }
  have hr : N'.r = N.r := rfl
  have hdomain : N'.domain = N.domain := by
    ext x
    simp only [SaddleBox.domain, LocalSaddleBox.domain, hquad, hr]
  refine ⟨N', hr, rfl, hdomain, hdomain ▸ hclosure, hquad, ?_, hvalue, hderiv⟩
  intro x
  rw [EyringKramer.Multiwell.LocalSaddle.lifting_apply, hpos, he]

open MeasureTheory in
/-- Equal box domains, equal liftings and agreement of the potentials on the closed box
preserve the Gibbs density there at every allowed noise. They also preserve the affine
Gibbs energy with its noise prefactor and the weighted volume pairings on the open box. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_saddle_box_functional_eq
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
      (EqOn (EyringKramer.Multiwell.gibbsDensity V.U ε)
        (EyringKramer.Multiwell.gibbsDensity U.U ε) (closure N.domain)) ∧
      (∀ f : Spectral.Point d → Spectral.Point d,
        e' f = EyringKramer.Multiwell.gibbsEnergyOn U.U ε N.domain
          (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x + f x)
          (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x + f x)) ∧
      ∀ f g : Spectral.Point d → Spectral.Point d,
        (∫ x in N'.domain, ⟪f x, g x⟫ * Real.exp (-V.U x / ε)) =
          ∫ x in N.domain, ⟪f x, g x⟫ * Real.exp (-U.U x / ε) := by
  intro ε
  dsimp only
  have hdensity : EqOn (gibbsDensity V.U ε) (gibbsDensity U.U ε) (closure N.domain) := by
    intro x hx
    simp only [gibbsDensity, hagree hx]
  have hmeas : MeasurableSet N.domain := (local_saddle_box_product_domain N).2.1.measurableSet
  have hmeasure : (gibbs V.U ε).restrict N.domain = (gibbs U.U ε).restrict N.domain := by
    simp only [gibbs_eq_withDensity, restrict_withDensity hmeas]
    apply withDensity_congr_ae
    exact (ae_restrict_mem hmeas).mono fun _ hx =>
      congrArg ENNReal.ofReal (hdensity (subset_closure hx))
  refine ⟨hdensity, ?_, ?_⟩
  · intro f
    simp only [gibbsEnergyOn, hd, hp, hmeasure]
  · intro f g
    rw [hd]
    refine setIntegral_congr_fun hmeas fun x hx => ?_
    rw [hagree (subset_closure hx)]

open MeasureTheory in
/-- Realizing a saddle box preserves zero-trace variations, stationarity and minimality. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_saddle_box_variation_transport
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} {L : CommonHeight V} (a : HeightSaddle L) (N' : SaddleBox a)
    (hd : N'.domain = N.domain)
    (hp : EyringKramer.Multiwell.LocalSaddle.lifting N' =
      (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)))
    (hagree : EqOn V.U U.U (closure N.domain)) :
    ∃ hN : IsOpen N.domain,
      let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
      ((∀ (v : Spectral.Point d → ℝ) (g : Spectral.Point d → Spectral.Point d),
        EyringKramer.Multiwell.LocalSaddle.MemVariation N' v g ↔
          ∃! w : TauCeti.W1p0 volume Ω 2,
            v =ᵐ[volume] N.domain.indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) ∧
            g =ᵐ[volume] N.domain.indicator
              (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))) ∧
        ∀ w : TauCeti.W1p0 volume Ω 2,
          ∃ v g, EyringKramer.Multiwell.LocalSaddle.MemVariation N' v g ∧
            v =ᵐ[volume] N.domain.indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) ∧
            g =ᵐ[volume] N.domain.indicator
              (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))) ∧
      ∀ ε : Spectral.Noise,
        let ell := EyringKramer.Multiwell.LocalSaddle.lifting N'
        let e' := fun g : Spectral.Point d → Spectral.Point d =>
          EyringKramer.Multiwell.gibbsEnergyOn V.U ε N'.domain
            (fun x => gradient ell x + g x) (fun x => gradient ell x + g x)
        let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
        (∀ f : Spectral.Point d → Spectral.Point d,
          e' f = EyringKramer.Multiwell.gibbsEnergyOn U.U ε N.domain
            (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x + f x)
            (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x + f x)) ∧
        (∀ f g : Spectral.Point d → Spectral.Point d,
          (∫ x in N'.domain, ⟪f x, g x⟫ * Real.exp (-V.U x / ε)) =
            ∫ x in N.domain, ⟪f x, g x⟫ * Real.exp (-U.U x / ε)) ∧
        ∀ (w : TauCeti.W1p0 volume Ω 2) (v : Spectral.Point d → ℝ)
            (g : Spectral.Point d → Spectral.Point d),
          EyringKramer.Multiwell.LocalSaddle.MemVariation N' v g →
          v =ᵐ[volume.restrict N.domain] TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) →
          g =ᵐ[volume.restrict N.domain] TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) →
          ((∀ v : TauCeti.W1p0 volume Ω 2,
            (∫ x in N.domain,
              ⟪gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
                TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫ *
                  Real.exp (-U.U x / ε)) = 0) ↔
            ∀ v' g', EyringKramer.Multiwell.LocalSaddle.MemVariation N' v' g' →
              (∫ x in N'.domain, ⟪gradient ell x + g x, g' x⟫ * Real.exp (-V.U x / ε)) = 0) ∧
          ((∀ w' : TauCeti.W1p0 volume Ω 2,
            EyringKramer.Multiwell.gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x)
              (fun x => gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) ≤
            EyringKramer.Multiwell.gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) x)
              (fun x => gradient lifting x +
                TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) x)) ↔
            ∀ v' g', EyringKramer.Multiwell.LocalSaddle.MemVariation N' v' g' → e' g ≤ e' g') := by
  obtain ⟨hN, hclass, hrep⟩ := local_box_supported_h1_iff_zero_extension N
  refine ⟨hN, ?_, ?_⟩
  · simpa only [LocalSaddle.MemVariation, hd] using And.intro hclass hrep
  intro ε
  dsimp only
  obtain ⟨_, henergy, hpair⟩ := realized_saddle_box_functional_eq N a N' hd hp hagree ε
  dsimp only at henergy
  refine ⟨henergy, hpair, ?_⟩
  intro w v g _hvg _hv hg
  let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
  have hgrad (v' : Spectral.Point d → ℝ) (g' : Spectral.Point d → Spectral.Point d)
      (hvg' : LocalSaddle.MemVariation N' v' g') :
      ∃ w' : TauCeti.W1p0 volume Ω 2,
        g' =ᵐ[volume.restrict N.domain] TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) := by
    obtain ⟨w', ⟨_, hg'⟩, _⟩ := (hclass _ _).mp (by
      simpa only [LocalSaddle.MemVariation, hd] using hvg')
    exact ⟨w', Filter.EventuallyEq.trans (ae_restrict_of_ae hg')
      (indicator_ae_eq_restrict hN.measurableSet.nullMeasurableSet)⟩
  have hrepresentative (w' : TauCeti.W1p0 volume Ω 2) :
      ∃ v' g', LocalSaddle.MemVariation N' v' g' ∧
        g' =ᵐ[volume.restrict N.domain] TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) := by
    obtain ⟨v', g', hvg', _, hg'⟩ := hrep w'
    refine ⟨v', g', ?_, Filter.EventuallyEq.trans (ae_restrict_of_ae hg')
      (indicator_ae_eq_restrict hN.measurableSet.nullMeasurableSet)⟩
    simpa only [LocalSaddle.MemVariation, hd] using hvg'
  have hpairing (w' : TauCeti.W1p0 volume Ω 2)
      (g' : Spectral.Point d → Spectral.Point d)
      (hg' : g' =ᵐ[volume.restrict N.domain]
        TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2)) :
      (∫ x in N'.domain,
        ⟪gradient (LocalSaddle.lifting N') x + g x, g' x⟫ * Real.exp (-V.U x / ε)) =
      ∫ x in N.domain,
        ⟪gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x +
          TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) x⟫ *
            Real.exp (-U.U x / ε) := by
    rw [hpair, hp]
    apply integral_congr_ae
    filter_upwards [hg, hg'] with x hx hx'
    rw [hx, hx']
  have henergy_rep (w' : TauCeti.W1p0 volume Ω 2)
      (g' : Spectral.Point d → Spectral.Point d)
      (hg' : g' =ᵐ[volume.restrict N.domain]
        TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2)) :
      gibbsEnergyOn V.U ε N'.domain
        (fun x => gradient (LocalSaddle.lifting N') x + g' x)
        (fun x => gradient (LocalSaddle.lifting N') x + g' x) =
      gibbsEnergyOn U.U ε N.domain
        (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x +
          TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) x)
        (fun x => gradient (fun y => N.p (⟪y - z.val, (saddleGeometry z).1⟫)) x +
          TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) x) := by
    rw [henergy g']
    unfold gibbsEnergyOn
    congr 1
    apply integral_congr_ae
    filter_upwards [((gibbs_absolutelyContinuous U.U ε).restrict N.domain).ae_le hg'] with x hx
    rw [hx]
  constructor
  · constructor
    · intro hstationary v' g' hvg'
      obtain ⟨w', hg'⟩ := hgrad v' g' hvg'
      rw [hpairing w' g' hg']
      exact hstationary w'
    · intro hstationary w'
      obtain ⟨v', g', hvg', hg'⟩ := hrepresentative w'
      rw [← hpairing w' g' hg']
      exact hstationary v' g' hvg'
  · constructor
    · intro hmin v' g' hvg'
      obtain ⟨w', hg'⟩ := hgrad v' g' hvg'
      rw [henergy_rep w g hg, henergy_rep w' g' hg']
      exact hmin w'
    · intro hmin w'
      obtain ⟨v', g', hvg', hg'⟩ := hrepresentative w'
      have h := hmin v' g' hvg'
      rwa [henergy_rep w g hg, henergy_rep w' g' hg'] at h

open MeasureTheory in
/-- The original box and its realization attain the same conductance. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_saddle_box_attainment_iff
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} {L : CommonHeight V} (a : HeightSaddle L) (N' : SaddleBox a)
    (hd : N'.domain = N.domain)
    (hp : EyringKramer.Multiwell.LocalSaddle.lifting N' =
      (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)))
    (hagree : EqOn V.U U.U (closure N.domain)) :
    ∀ (ε : Spectral.Noise) (κ : ℝ),
      (∃ q, IsLocalSaddleConductance N ε q κ) ↔ IsSaddleConductance N' ε κ := by
  intro ε κ
  obtain ⟨hN, ⟨hclass, hrep⟩, htransport⟩ :=
    realized_saddle_box_variation_transport N a N' hd hp hagree
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class N'
  have henergy := (htransport ε).1
  dsimp only at henergy
  let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
  let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
  let localEnergy (w : TauCeti.W1p0 volume Ω 2) : ℝ :=
    (ε : ℝ) * ∫ x in N.domain,
      ‖gradient lifting x + TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-U.U x / ε)
  have henergy_eq (w : TauCeti.W1p0 volume Ω 2) (g : Spectral.Point d → Spectral.Point d)
      (hg : g =ᵐ[volume] N.domain.indicator
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))) :
      gibbsEnergyOn V.U ε N'.domain
        (fun x => gradient (LocalSaddle.lifting N') x + g x)
        (fun x => gradient (LocalSaddle.lifting N') x + g x) = localEnergy w := by
    have hg' := Filter.EventuallyEq.trans (ae_restrict_of_ae hg)
      (indicator_ae_eq_restrict hN.measurableSet.nullMeasurableSet)
    dsimp only [localEnergy, lifting]
    rw [henergy g, gibbsEnergyOn_eq_integral_density _ U.smooth.continuous ε
      hN.measurableSet]
    simp only [real_inner_self_eq_norm_sq, gibbsDensity]
    congr 1
    apply integral_congr_ae
    filter_upwards [hg'] with x hx
    rw [hx]
  rw [hconductance ε κ]
  constructor
  · rintro ⟨_, _, w, _, hvalue, hmin⟩
    obtain ⟨v, g, hvg, _, hg⟩ := hrep w
    refine ⟨⟨v, g, hvg, hvalue.trans (henergy_eq w g hg).symm⟩, ?_⟩
    intro v' g' hvg'
    obtain ⟨w', ⟨_, hg'⟩, _⟩ := (hclass v' g').mp hvg'
    rw [henergy_eq w' g' hg']
    exact hmin w'
  · rintro ⟨⟨v, g, hvg, hvalue⟩, hmin⟩
    obtain ⟨w, ⟨_, hg⟩, _⟩ := (hclass v g).mp hvg
    refine ⟨fun x => lifting x + TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x,
      hN, w, ae_of_all _ (fun _ => rfl), ?_, ?_⟩
    · exact hvalue.trans (henergy_eq w g hg)
    · intro w'
      obtain ⟨v', g', hvg', _, hg'⟩ := hrep w'
      have h := hmin v' g' hvg'
      rwa [henergy_eq w' g' hg'] at h

end EyringKramer.Multiwell.Hierarchy
