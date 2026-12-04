/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.Boundary
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Green.Normals
import EyringKramer.Poisson.Regularity
import EyringKramer.Poisson.RegularityGenerator
import EyringKramer.Poisson.RegularityGeometry
import EyringKramer.Poisson.Topology
import EyringKramer.Poisson.Variational
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SmoothDomainBoundary
import EyringKramer.Setting.SmoothDomainDefiningFunction
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The boundary source of the committor

Gauss–Green identifies the committor's energy pairing with compact tests away from the target
as integration against its flux on the starting boundary. The flux is nonnegative, has total
mass equal to capacity, and integrates the Poisson solution to the Gibbs integral of the
committor.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Laplacian

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- For an open set, the frontier in a regular sublevel chart is the zero set. -/
private theorem mem_frontier_iff_eq_zero_of_chart {D O : Set 𝓔} {f : 𝓔 → ℝ}
    (hD : IsOpen D) (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f O)
    (hgrad : ∀ x ∈ O, gradient f x ≠ 0)
    (hside : ∀ x ∈ O, x ∈ D ↔ f x < 0) {x : 𝓔} (hx : x ∈ O) :
    x ∈ frontier D ↔ f x = 0 := by
  rw [hD.frontier_eq, Set.mem_sdiff, mem_closure_iff_le_of_chart hO hf hgrad hside hx,
    hside x hx, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

private theorem frontier_closure_eq_of_smooth {D : Set 𝓔} (hD : IsSmoothBoundedDomain D) :
    frontier (closure D) = frontier D := by
  rw [← frontier_compl, hD.frontier_exterior]

private theorem smooth_frontier_isC1Hypersurface {D : Set 𝓔} (hD : IsSmoothBoundedDomain D) :
    IsC1Hypersurface (frontier D) := by
  refine ⟨isClosed_frontier, ?_⟩
  intro p hp
  obtain ⟨O, hO, hpO, f, hf, _, hdf, hside⟩ := hD.exists_open_definingFunction hp
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hgrad (x : 𝓔) (hx : x ∈ O) : gradient f x ≠ 0 :=
    fun h => hdf x hx (TauCeti.gradient_eq_zero_iff.mp h)
  exact ⟨O, hO.mem_nhds hpO, f, hf1, hdf, fun _ hx =>
    mem_frontier_iff_eq_zero_of_chart hD.1 hO hf1.contDiffOn hgrad hside hx⟩

private theorem eq_zero_of_mem_frontier_of_closed_chart {K O : Set 𝓔} {f : 𝓔 → ℝ}
    (hK : IsClosed K) (hO : IsOpen O) (hf : ContinuousOn f O)
    (hside : ∀ x ∈ O, x ∈ K ↔ f x ≤ 0)
    {p : 𝓔} (hp : p ∈ frontier K) (hpO : p ∈ O) :
    f p = 0 := by
  apply le_antisymm ((hside p hpO).1 (hK.frontier_subset hp))
  exact le_of_not_gt fun hneg => hp.2 (mem_interior_iff_mem_nhds.2 <|
    mem_of_superset ((hf p hpO).continuousAt (hO.mem_nhds hpO) |>.eventually
      (eventually_lt_nhds hneg) |>.and (hO.mem_nhds hpO))
      fun x hx => (hside x hx.2).2 hx.1.le)

private theorem outwardNormal_eq_normalized_gradient {K O : Set 𝓔} {ν : 𝓔 → 𝓔}
    (hK : IsClosed K) (hν : IsOutwardNormal K ν) {p : 𝓔} (hp : p ∈ frontier K)
    {f : 𝓔 → ℝ} (hO : IsOpen O) (hpO : p ∈ O) (hf : ContDiffOn ℝ 1 f O)
    (hgrad : gradient f p ≠ 0) (hside : ∀ x ∈ O, x ∈ K ↔ f x ≤ 0) :
    ν p = ‖gradient f p‖⁻¹ • gradient f p := by
  obtain ⟨P, hP, hpP, g, hg, hggrad, hgside, hνp⟩ := hν p hp
  rw [hνp]
  exact Green.normalized_gradient_eq_of_sublevel_germ
    ((hg.contDiffAt (hP.mem_nhds hpP)).differentiableAt one_ne_zero)
    ((hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt one_ne_zero)
    (eq_zero_of_mem_frontier_of_closed_chart hK hP hg.continuousOn hgside hp hpP)
    (eq_zero_of_mem_frontier_of_closed_chart hK hO hf.continuousOn hside hp hpO)
    hggrad hgrad (by
      filter_upwards [hP.mem_nhds hpP, hO.mem_nhds hpO] with y hyP hyO
      exact (hgside y hyP).symm.trans (hside y hyO))

private theorem outwardNormal_eqOn_frontier {K : Set 𝓔} (hK : IsClosed K)
    {ν ν' : 𝓔 → 𝓔} (hν : IsOutwardNormal K ν) (hν' : IsOutwardNormal K ν') :
    EqOn ν ν' (frontier K) := by
  intro x hx
  obtain ⟨O, hO, hxO, f, hf, hgrad, hside, hν'x⟩ := hν' x hx
  exact (outwardNormal_eq_normalized_gradient hK hν hx hO hxO hf hgrad hside).trans hν'x.symm

/-- The normalized gradient descriptions agree on overlaps, giving a continuous normal. -/
private theorem continuousOn_outwardNormal {K : Set 𝓔} (hK : IsClosed K) {ν : 𝓔 → 𝓔}
    (hν : IsOutwardNormal K ν) : ContinuousOn ν (frontier K) := by
  intro p hp
  obtain ⟨O, hO, hpO, f, hf, hgrad, hside, hνp⟩ := hν p hp
  have hgc : ContinuousOn (gradient f) O :=
    (InnerProductSpace.toDual ℝ 𝓔).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hO le_rfl)
  have hgcp := (hgc p hpO).continuousAt (hO.mem_nhds hpO)
  refine ((hgcp.norm.inv₀ (norm_ne_zero_iff.mpr hgrad)).smul hgcp).continuousWithinAt
    |>.congr_of_eventuallyEq ?_ hνp
  have hOn : ∀ᶠ x in 𝓝 p, x ∈ O := hO.mem_nhds hpO
  have hevent : ∀ᶠ x in 𝓝[frontier K] p, x ∈ O ∧ gradient f x ≠ 0 :=
    nhdsWithin_le_nhds (hOn.and (hgcp.eventually_ne hgrad))
  filter_upwards [hevent, self_mem_nhdsWithin] with x hxO hx
  exact outwardNormal_eq_normalized_gradient hK hν hx hO hxO.1 hf hxO.2 hside

/-- Cutting off a terminal exterior by a strictly enclosing ball adds only the outer
sphere to the boundary. The inner normal points into the terminal. -/
private theorem truncated_exterior {A : Set 𝓔} (hA : HasC1Boundary A) {R : ℝ} (hR : 0 < R)
    (hAR : closure A ⊆ ball 0 R) {ν : 𝓔 → 𝓔} (hν : IsOutwardNormal (closure A) ν) :
    let D := ball (0 : 𝓔) R \ closure A
    HasC1Boundary D ∧ frontier D = frontier (closure A) ∪ frontier (ball 0 R) ∧
      ∃ νD : 𝓔 → 𝓔, IsOutwardNormal (closure D) νD ∧
        EqOn νD (-ν) (frontier (closure A)) := by
  let S := ball (0 : 𝓔) R
  let D := S \ closure A
  change HasC1Boundary D ∧ frontier D = frontier (closure A) ∪ frontier S ∧ _
  have hSopen : IsOpen S := isOpen_ball
  have hDopen : IsOpen D := hSopen.sdiff isClosed_closure
  have hfront : frontier D = frontier (closure A) ∪ frontier S := by
    refine Subset.antisymm ?_ ?_
    · have hsub := (frontier_inter_subset S (closure A)ᶜ).trans
        (union_subset_union inter_subset_left inter_subset_right)
      simpa only [D, Set.sdiff_eq, frontier_compl, union_comm] using hsub
    · rintro p (hp | hp)
      · have hpS : p ∈ S := hAR (isClosed_closure.frontier_subset hp)
        rw [Green.mem_frontier_congr (S := (closure A)ᶜ) (by
          filter_upwards [isOpen_ball.mem_nhds hpS] with x hx
          exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩), frontier_compl]
        exact hp
      · have hpA : p ∉ closure A := fun h => hp.2 (hSopen.interior_eq.symm ▸ hAR h)
        rw [Green.mem_frontier_congr (S := S) (by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpA] with x hx
          exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩)]
        exact hp
  have hinner (p : 𝓔) (hp : p ∈ frontier (closure A)) :
      ∃ O : Set 𝓔, IsOpen O ∧ p ∈ O ∧
        ∃ f : 𝓔 → ℝ, ContDiffOn ℝ 1 f O ∧ (∀ x ∈ O, gradient f x ≠ 0) ∧
          (∀ x ∈ O, x ∈ closure A ↔ f x ≤ 0) ∧
          (∀ x ∈ O, x ∈ D ↔ (-f) x < 0) := by
    obtain ⟨O, hO, hpO, f, hf, hg, hs⟩ := hA.2.2 p (frontier_closure_subset hp)
    refine ⟨O ∩ S, hO.inter isOpen_ball, ⟨hpO, hAR (isClosed_closure.frontier_subset hp)⟩,
      f, hf.mono inter_subset_left, fun x hx => hg x hx.1,
      fun x hx => mem_closure_iff_le_of_chart hO hf hg hs hx.1, ?_⟩
    intro x hx
    change x ∈ S \ closure A ↔ -f x < 0
    rw [neg_lt_zero, ← not_le, ← mem_closure_iff_le_of_chart hO hf hg hs hx.1]
    exact ⟨fun h => h.2, fun h => ⟨hx.2, h⟩⟩
  have hC1 : HasC1Boundary D := by
    refine ⟨hDopen, isBounded_ball.subset sdiff_subset, ?_⟩
    intro p hp
    rcases (show p ∈ frontier (closure A) ∪ frontier S from hfront ▸ hp) with hpA | hpS
    · obtain ⟨O, hO, hpO, f, hf, hg, _, hs⟩ := hinner p hpA
      exact ⟨O, hO, hpO, -f, hf.neg, fun x hx => by
        simpa only [TauCeti.gradient_neg, neg_ne_zero] using hg x hx, hs⟩
    · let f : 𝓔 → ℝ := fun x => ‖x‖ ^ 2 - R ^ 2
      have hp0 : p ≠ 0 := fun h => hpS.2 (hSopen.interior_eq.symm ▸ h ▸ mem_ball_self hR)
      have hpA : p ∉ closure A := fun h => hpS.2 (hSopen.interior_eq.symm ▸ hAR h)
      refine ⟨{0}ᶜ ∩ (closure A)ᶜ,
        isOpen_compl_singleton.inter isClosed_closure.isOpen_compl,
        ⟨hp0, hpA⟩, f, ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_⟩
      · intro x hx
        have hg : gradient f x = (2 : ℝ) • x := by
          simp only [f, sub_eq_add_neg, TauCeti.gradient_add_const]
          simpa only [sub_zero] using TauCeti.gradient_norm_sq_sub (0 : 𝓔) x
        rw [hg, smul_ne_zero_iff]
        exact ⟨two_ne_zero, hx.1⟩
      · intro x hx
        change x ∈ S \ closure A ↔ ‖x‖ ^ 2 - R ^ 2 < 0
        rw [sub_neg, sq_lt_sq₀ (norm_nonneg _) hR.le, ← mem_ball_zero_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, hx.2⟩⟩
  obtain ⟨νD, hνD⟩ := hC1.exists_outwardNormal
  refine ⟨hC1, hfront, νD, hνD, ?_⟩
  intro p hp
  have hpD : p ∈ frontier D := hfront.symm ▸ Or.inl hp
  have hpcl : p ∈ frontier (closure D) := by
    refine ⟨subset_closure (frontier_subset_closure hpD), ?_⟩
    intro hpI
    have hcA : closure D ⊆ Aᶜ :=
      closure_minimal (fun x hx hxA => hx.2 (subset_closure hxA)) hA.1.isClosed_compl
    have hnear : ∀ᶠ x in 𝓝 p, x ∈ interior (closure D) := isOpen_interior.mem_nhds hpI
    have hfreq := mem_closure_iff_frequently.mp (isClosed_closure.frontier_subset hp)
    obtain ⟨x, hxA, hxI⟩ := (hfreq.and_eventually hnear).exists
    exact hcA (interior_subset hxI) hxA
  obtain ⟨O, hO, hpO, f, hf, hg, hside, hs⟩ := hinner p hp
  have hneg (x : 𝓔) (hx : x ∈ O) : gradient (-f) x ≠ 0 := by
    rw [TauCeti.gradient_neg, neg_ne_zero]
    exact hg x hx
  rw [outwardNormal_eq_normalized_gradient isClosed_closure hνD hpcl hO hpO (f := -f) hf.neg
    (hneg p hpO) (fun x hx => mem_closure_iff_le_of_chart hO hf.neg hneg hs hx)]
  change _ = -ν p
  rw [outwardNormal_eq_normalized_gradient isClosed_closure hν hp hO hpO hf (hg p hpO) hside,
    TauCeti.gradient_neg, norm_neg, smul_neg]

private theorem gradient_eqOn_of_eqOn_open {W : Set 𝓔} (hW : IsOpen W)
    {f g : 𝓔 → ℝ} (heq : EqOn f g W) : EqOn (gradient f) (gradient g) W := by
  intro x hx
  rw [gradient, gradient, (heq.eventuallyEq_of_mem (hW.mem_nhds hx)).fderiv_eq]

private theorem contDiffOn_gradient_of_isOpen {W : Set 𝓔} (hW : IsOpen W)
    {f : 𝓔 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gradient f) W :=
  (InnerProductSpace.toDual ℝ 𝓔).symm.contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hW (by simp))

/-- The gradients of one-sided smooth extensions agree at the boundary, by continuity
from the open side. -/
private theorem exists_smooth_exterior_gradient {W : Set 𝓔} (hW : IsOpen W)
    {h : 𝓔 → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h W)
    (hup : SmoothUpTo h W (frontier W)) :
    ∃ G : 𝓔 → 𝓔, ContDiffOn ℝ (⊤ : ℕ∞) G (closure W) ∧
      EqOn G (gradient h) W := by
  classical
  have hlocal (p : closure W) : ∃ O : Set 𝓔, ∃ f : 𝓔 → ℝ,
      IsOpen O ∧ (p : 𝓔) ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) f O ∧
        EqOn f h (O ∩ closure W) := by
    by_cases hp : (p : 𝓔) ∈ W
    · exact ⟨W, h, hW, hp, hh, fun _ _ => rfl⟩
    · have hpf : (p : 𝓔) ∈ frontier W := ⟨p.property, hW.interior_eq.symm ▸ hp⟩
      obtain ⟨O, hO, hpO, f, hf, he⟩ := hup p hpf
      rw [← closure_eq_self_union_frontier] at he
      exact ⟨O, f, hO, hpO, hf, he⟩
  choose O f hO hpO hf he using hlocal
  let G (x : 𝓔) : 𝓔 := if hx : x ∈ closure W then gradient (f ⟨x, hx⟩) x else 0
  have hEq (p : closure W) : EqOn G (gradient (f p)) (O p ∩ closure W) := by
    intro x hx
    let q : closure W := ⟨x, hx.2⟩
    have hP : IsOpen (O q ∩ O p) := (hO q).inter (hO p)
    have heq : EqOn (f q) (f p) ((O q ∩ O p) ∩ W) := fun y hy =>
      (he q ⟨hy.1.1, subset_closure hy.2⟩).trans (he p ⟨hy.1.2, subset_closure hy.2⟩).symm
    have hgr := (gradient_eqOn_of_eqOn_open (hP.inter hW) heq).of_subset_closure
      ((contDiffOn_gradient_of_isOpen (hO q) (hf q)).continuousOn.mono
        (inter_subset_left.trans inter_subset_left))
      ((contDiffOn_gradient_of_isOpen (hO p) (hf p)).continuousOn.mono
        (inter_subset_left.trans inter_subset_right))
      (inter_subset_inter_right _ subset_closure)
      (fun _ hy => hP.inter_closure hy)
    simpa only [G, dite_eq_left hx.2] using hgr (show x ∈ (O q ∩ O p) ∩ closure W from
      ⟨⟨hpO q, hx.1⟩, hx.2⟩)
  refine ⟨G, ?_, ?_⟩
  · intro p hp
    let q : closure W := ⟨p, hp⟩
    rw [← contDiffWithinAt_inter ((hO q).mem_nhds (hpO q)), inter_comm]
    exact ((contDiffOn_gradient_of_isOpen (hO q) (hf q)).mono inter_subset_left p
      ⟨hpO q, hp⟩).congr_of_mem (fun _ hx => hEq q hx) ⟨hpO q, hp⟩
  · intro p hp
    let q : closure W := ⟨p, subset_closure hp⟩
    change G p = gradient h p
    rw [show G p = gradient (f q) p from dite_eq_left (subset_closure hp)]
    exact gradient_eqOn_of_eqOn_open ((hO q).inter hW)
        ((he q).mono (inter_subset_inter_right _ subset_closure)) ⟨hpO q, hp⟩

/-- A positive segment in the outward normal direction lies on the exterior side. -/
private theorem eventually_outward_normal_ray {A : Set 𝓔} (hA : IsClosed A) {ν : 𝓔 → 𝓔}
    (hν : IsOutwardNormal A ν) {p : 𝓔} (hp : p ∈ frontier A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • ν p ∉ A := by
  obtain ⟨O, hO, hpO, f, hf, hg, hs, hνp⟩ := hν p hp
  have hf0 := eq_zero_of_mem_frontier_of_closed_chart hA hO hf.continuousOn hs hp hpO
  let ℓ : ℝ → 𝓔 := fun t => p + t • ν p
  have hℓ0 : ℓ 0 = p := by simp only [ℓ, zero_smul, add_zero]
  have hℓ' : HasDerivAt ℓ (ν p) 0 := by
    simpa only [ℓ, id, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (ν p)).const_add p)
  have hf' : HasFDerivAt f (fderiv ℝ f p) (ℓ 0) := hℓ0 ▸
    ((hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt one_ne_zero).hasFDerivAt
  have hdpos : 0 < fderiv ℝ f p (ν p) := by
    rw [← inner_gradient_left, hνp, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hg)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hslope := (hf'.comp_hasDerivAt 0 hℓ').tendsto_slope_zero_right.eventually
    (eventually_gt_nhds hdpos)
  have hℓO : ∀ᶠ t : ℝ in 𝓝[>] 0, ℓ t ∈ O :=
    (hℓ'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hℓ0 ▸ hO.mem_nhds hpO)
  filter_upwards [hslope, hℓO, self_mem_nhdsWithin] with t ht htO (htpos : 0 < t)
  simp only [zero_add, Function.comp_apply, hℓ0, hf0, sub_zero, smul_eq_mul] at ht
  exact fun htA => (pos_of_mul_pos_right ht (inv_nonneg.mpr htpos.le)).not_ge
    ((hs _ htO).1 htA)

private theorem exteriorNormalDeriv_eq_inner {A B W : Set 𝓔} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) (hW : W = (A ∪ B)ᶜ)
    {h : 𝓔 → ℝ} {ν G : 𝓔 → 𝓔} (hν : IsOutwardNormal A ν)
    (hG : ContinuousOn G (closure W)) (hGeq : EqOn G (gradient h) W)
    (hup : SmoothUpTo h W (frontier W)) {p : 𝓔} (hp : p ∈ frontier A)
    (hpW : p ∈ frontier W) :
    exteriorNormalDeriv h ν p = ⟪G p, ν p⟫ := by
  obtain ⟨O, hO, hpO, f, hf, he⟩ := hup p hpW
  rw [← closure_eq_self_union_frontier] at he
  have hWo : IsOpen W := hW.symm ▸ (hA.union hB).isOpen_compl
  have hgrad := gradient_eqOn_of_eqOn_open (hO.inter hWo)
    (he.mono (inter_subset_inter_right _ subset_closure))
  have heq : EqOn G (gradient f) (O ∩ W) := fun _ hx => (hGeq hx.2).trans (hgrad hx).symm
  have heG : EqOn G (gradient f) (O ∩ closure W) :=
    heq.of_subset_closure (hG.mono inter_subset_right)
      ((contDiffOn_gradient_of_isOpen hO hf).continuousOn.mono inter_subset_left)
      (inter_subset_inter_right _ subset_closure) (fun _ hx => hO.inter_closure hx)
  let ℓ : ℝ → 𝓔 := fun t => p + t • ν p
  have hℓ0 : ℓ 0 = p := by simp only [ℓ, zero_smul, add_zero]
  have hℓ' : HasDerivAt ℓ (ν p) 0 := by
    simpa only [ℓ, id, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (ν p)).const_add p)
  have hf' : HasFDerivAt f (fderiv ℝ f p) (ℓ 0) := hℓ0 ▸
    ((hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt
  have hpB : p ∈ Bᶜ := fun h => disjoint_left.mp hAB (hA.frontier_subset hp) h
  have hℓnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ℓ t ∈ O ∩ Bᶜ :=
    (hℓ'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hℓ0 ▸ (hO.inter hB.isOpen_compl).mem_nhds ⟨hpO, hpB⟩)
  have hzero : (h ∘ ℓ) 0 = (f ∘ ℓ) 0 := by
    simpa only [Function.comp_apply, hℓ0] using (he ⟨hpO, frontier_subset_closure hpW⟩).symm
  have hev : h ∘ ℓ =ᶠ[𝓝[Ici 0] 0] f ∘ ℓ := by
    change ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), (h ∘ ℓ) t = (f ∘ ℓ) t
    rw [← Set.insert_Ioi, nhdsWithin_insert, eventually_sup, eventually_pure]
    refine ⟨hzero, ?_⟩
    filter_upwards [eventually_outward_normal_ray hA hν hp, hℓnear] with t ht htO
    have htW : ℓ t ∈ W := by
      rw [hW, compl_union]
      exact ⟨ht, htO.2⟩
    exact (he ⟨htO.1, subset_closure htW⟩).symm
  rw [exteriorNormalDeriv]
  change derivWithin (h ∘ ℓ) (Ici 0) 0 = _
  rw [((hf'.comp_hasDerivAt 0 hℓ').hasDerivWithinAt.congr_of_eventuallyEq hev hzero).derivWithin
    (uniqueDiffWithinAt_Ici _), ← inner_gradient_left,
    heG ⟨hpO, frontier_subset_closure hpW⟩]

private theorem weakGradient_ae_eq_gradient {u : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hg : IsWeakGradient u g) {W : Set 𝓔} (hW : IsOpen W) (hu : ContDiffOn ℝ 1 u W) :
    g =ᵐ[volume.restrict W] gradient u :=
  ((hg.hasWeakFDerivOn ⟨W, hW⟩).ae_eq
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu)).mono
      fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx

private theorem divergence_committor_test (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {h φ : 𝓔 → ℝ} {x : 𝓔} (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hφ : DifferentiableAt ℝ φ x) (hgen : ekGenerator V ε h x = 0) :
    (∑ i : Fin d, (fderiv ℝ
      (fun y => φ y • (((ε : ℝ) * gibbsDensity V ε y) • gradient h y)) x
        (EuclideanSpace.single i 1)) i) =
      (ε : ℝ) * gibbsDensity V ε x * ⟪gradient h x, gradient φ x⟫ := by
  let a : 𝓔 → ℝ := fun y => (ε : ℝ) * gibbsDensity V ε y
  let X : 𝓔 → 𝓔 := fun y => a y • gradient h y
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hh' : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hgrad : DifferentiableAt ℝ (gradient h) x :=
    (hh.gradient_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hXd : DifferentiableAt ℝ X x := (ha.differentiable (by simp) x).smul hgrad
  have htrace (Y : 𝓔 → 𝓔) :
      LinearMap.trace ℝ 𝓔 (fderiv ℝ Y x).toLinearMap =
        ∑ i : Fin d, (fderiv ℝ Y x (EuclideanSpace.single i 1)) i := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul]
    rfl
  have hdiv : LinearMap.trace ℝ 𝓔 (fderiv ℝ X x).toLinearMap = 0 := by
    rw [TauCeti.trace_fderiv_eq_sum_fderiv_apply_single hXd]
    have hmat := gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator V ε hh'
    rw [hgen, mul_zero, TauCeti.PDE.divMatrixGradient_def] at hmat
    convert hmat using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (fun y => TauCeti.PDE.matrixBilinearForm
        (((ε : ℝ) * gibbsDensity V ε y) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (EuclideanSpace.basisFun (Fin d) ℝ i) (gradient h y)) = fun y => X y i := by
      funext y
      simp only [TauCeti.PDE.matrixBilinearForm_smul_one_apply, EuclideanSpace.basisFun_apply,
        PiLp.ofLp_single, single_dotProduct, one_mul, X, PiLp.smul_apply, smul_eq_mul, a]
    rw [hi, EuclideanSpace.basisFun_apply]
    exact ((EuclideanSpace.proj i).differentiableAt.comp x hXd).lineDeriv_eq_fderiv.symm
  change (∑ i : Fin d, (fderiv ℝ (fun y => φ y • X y) x (EuclideanSpace.single i 1)) i) = _
  rw [← htrace, TauCeti.trace_fderiv_smul hφ hXd, hdiv, mul_zero, zero_add,
    ← inner_gradient_left]
  simp only [X, a, real_inner_smul_right, real_inner_comm (gradient φ x)]

/-- For a continuous committor there is an outward normal on `Tm.A` for which
`fluxDensity` is integrable against surface measure on `frontier Tm.A`. Integration
against this flux equals the energy pairing with every smooth compact test whose support
closure avoids `Tm.B`. -/
theorem committor_flux_source (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (h : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g) :
    ∃ ν : 𝓔 → 𝓔, IsOutwardNormal Tm.A ν ∧
      Integrable (fluxDensity V ε h ν) ((μHE[d - 1]).restrict (frontier Tm.A)) ∧
      ∀ φ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Tm.Bᶜ →
        energyForm V ε g (gradient φ) =
          ∫ x, φ x * fluxDensity V ε h ν x ∂((μHE[d - 1]).restrict (frontier Tm.A)) := by
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, _, hB⟩, hab, _⟩ := terminals_assumptions Tm
  have hAc : IsClosed Tm.A := hA ▸ isClosed_closure
  have hBc : IsClosed Tm.B := hB ▸ isClosed_closure
  have hAk : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
  have hAf : frontier Tm.A = frontier Da := hA.symm ▸ frontier_closure_eq_of_smooth hDa
  let W := (Tm.A ∪ Tm.B)ᶜ
  have hW : IsOpen W := (hAc.union hBc).isOpen_compl
  have hfrontW : frontier W = frontier Tm.A ∪ frontier Tm.B := terminals_exterior_frontier V Tm
  obtain ⟨q, hqh, _, hq, hqup, hqA, _, hgen⟩ := committor_smooth_representative V Tm ε h g hh
  have heqh : (q : 𝓔 → ℝ) = h :=
    Measure.eq_of_ae_eq hqh q.continuous h.continuous
  have heq : q = h := ContinuousMap.ext fun x => congrFun heqh x
  subst q
  rw [← hfrontW] at hqup
  obtain ⟨G, hG, hGeq⟩ := exists_smooth_exterior_gradient hW hq hqup
  have hDaC1 := hasC1Boundary_of_isSmoothBoundedDomain hDa
  obtain ⟨ν, hν₀⟩ := hDaC1.exists_outwardNormal
  have hν : IsOutwardNormal Tm.A ν := hA.symm ▸ hν₀
  let a : 𝓔 → ℝ := fun x => (ε : ℝ) * gibbsDensity V ε x
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hAfW : frontier Tm.A ⊆ frontier W := fun x hx => hfrontW.symm ▸ Or.inl hx
  have hflux (x : 𝓔) (hx : x ∈ frontier Tm.A) :
      fluxDensity V ε h ν x = -a x * ⟪G x, ν x⟫ := by
    rw [fluxDensity, exteriorNormalDeriv_eq_inner hAc hBc hab rfl hν hG.continuousOn
      hGeq hqup hx (hAfW hx)]
    simp only [a, neg_mul]
  have hfluxcont : ContinuousOn (fluxDensity V ε h ν) (frontier Tm.A) :=
    (ha.neg.continuous.continuousOn.mul
      ((hG.continuousOn.mono (hAfW.trans frontier_subset_closure)).inner (𝕜 := ℝ)
        (continuousOn_outwardNormal hAc hν))).congr hflux
  have hfk : IsCompact (frontier Tm.A) :=
    hAk.of_isClosed_subset isClosed_frontier hAc.frontier_subset
  have hfa : IsC1Hypersurface (frontier Tm.A) := hAf.symm ▸ smooth_frontier_isC1Hypersurface hDa
  obtain ⟨hm, hfinite⟩ := compact_hypersurface_finite_area (frontier Tm.A) hfk hfa
  have hfluxint : IntegrableOn (fluxDensity V ε h ν) (frontier Tm.A) μHE[d - 1] := by
    rcases (frontier Tm.A).eq_empty_or_nonempty with hempty | hne
    · rw [hempty]
      exact integrableOn_empty
    · obtain ⟨p, _, q, _, hbounds, _⟩ :=
        compact_extrema (frontier Tm.A) hfk hne (fluxDensity V ε h ν) hfluxcont
      apply IntegrableOn.of_bound hfinite (hfluxcont.aestronglyMeasurable hm)
        (max |fluxDensity V ε h ν p| |fluxDensity V ε h ν q|)
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs (hbounds x hx).1 (hbounds x hx).2
  refine ⟨ν, hν, hfluxint, ?_⟩
  intro φ hφ hcφ hφB
  have hφd := hφ.differentiable (by simp)
  have hhweak := hh.1.1.1
  have hgW := weakGradient_ae_eq_gradient hhweak hW (hq.of_le (by simp))
  have hgA : ∀ᵐ x, x ∈ Tm.A → g x = 0 := by
    have hcA : ContDiffOn ℝ 1 (h : 𝓔 → ℝ) (interior Tm.A) :=
      contDiffOn_const.congr (fun _ hx => hqA _ (interior_subset hx))
    have hg := weakGradient_ae_eq_gradient hhweak isOpen_interior hcA
    have hgrad0 : EqOn (gradient h) 0 (interior Tm.A) := by
      intro x hx
      rw [gradient_eqOn_of_eqOn_open isOpen_interior
        (fun _ hy => hqA _ (interior_subset hy) : EqOn h (fun _ => 1) (interior Tm.A)) hx,
        show (fun _ : 𝓔 => (1 : ℝ)) = Function.const 𝓔 1 from rfl, gradient_const]
      rfl
    have hnull : volume (frontier Tm.A) = 0 := hAf.symm ▸ smooth_domain_frontier_volume_zero hDa
    have hn : ∀ᵐ x, x ∉ frontier Tm.A := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).1 hg, hn] with x hx hxn hxA
    have hxi : x ∈ interior Tm.A := not_not.mp fun h => hxn ⟨subset_closure hxA, h⟩
    exact (hx hxi).trans (hgrad0 hxi)
  obtain ⟨R, hR, hball⟩ := (hAk.union hcφ.isCompact).isBounded.subset_ball_lt 0 (0 : 𝓔)
  have hAR : closure Da ⊆ ball 0 R := hA ▸ (subset_union_left.trans hball)
  have hφR : tsupport φ ⊆ ball 0 R := subset_union_right.trans hball
  let D := ball (0 : 𝓔) R \ Tm.A
  obtain ⟨hD, hfrontD, νD, hνD, hνeq⟩ := truncated_exterior hDaC1 hR hAR hν₀
  have hD' : HasC1Boundary D := by simpa only [D, hA] using hD
  have hνD' : IsOutwardNormal (closure D) νD := by simpa only [D, hA] using hνD
  have hfrontD' : frontier D = frontier Tm.A ∪ frontier (ball 0 R) := by
    simpa only [D, hA] using hfrontD
  have hνeq' : EqOn νD (-ν) (frontier Tm.A) := hA.symm ▸ hνeq
  let F : 𝓔 → 𝓔 := fun x => φ x • (a x • G x)
  have hφzero {x : 𝓔} (hx : x ∈ Tm.B) : φ =ᶠ[𝓝 x] 0 := by
    have hxs : x ∉ tsupport φ := fun h => hφB h hx
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hFzero {x : 𝓔} (hx : x ∈ Tm.B) : F =ᶠ[𝓝 x] 0 :=
    (hφzero hx).mono fun y hy => by simp only [F, hy, Pi.zero_apply, zero_smul]
  have hF : ContDiffOn ℝ 1 F (closure D) := by
    have hsub : closure D ∩ Tm.Bᶜ ⊆ closure W := by
      intro x hx
      have hDA : D ⊆ Tm.Aᶜ := fun _ hy => hy.2
      have hcl : x ∈ closure Tm.Aᶜ := closure_mono hDA hx.1
      rw [show W = Tm.Bᶜ ∩ Tm.Aᶜ by
        change (Tm.A ∪ Tm.B)ᶜ = _
        rw [compl_union, inter_comm]]
      exact hBc.isOpen_compl.inter_closure ⟨hx.2, hcl⟩
    have hFext : ContDiffOn ℝ 1 F (closure W) :=
      (hφ.contDiffOn.smul (ha.contDiffOn.smul hG)).of_le (by simp)
    intro x hx
    by_cases hxB : x ∈ Tm.B
    · exact (contDiffAt_const (c := (0 : 𝓔))).congr_of_eventuallyEq (hFzero hxB)
        |>.contDiffWithinAt
    · rw [← contDiffWithinAt_inter (hBc.isOpen_compl.mem_nhds hxB)]
      exact (hFext.mono hsub) x ⟨hx, hxB⟩
  have hvol :
      (∫ x in D, ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i) =
        energyForm V ε g (gradient φ) := by
    have hbulk : (∫ x, a x * ⟪g x, gradient φ x⟫) = energyForm V ε g (gradient φ) := by
      rw [energyForm, gibbs_eq_withDensity,
        TauCeti.MeasureTheory.integral_withDensity_ofReal
          (continuous_gibbsDensity V ε).aemeasurable
          (Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le),
        ← integral_const_mul]
      simp only [a, smul_eq_mul, mul_assoc]
    have hbulkD : (∫ x in D, a x * ⟪g x, gradient φ x⟫) =
        ∫ x, a x * ⟪g x, gradient φ x⟫ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hgA] with x hx hxD
      by_cases hxA : x ∈ Tm.A
      · rw [hx hxA, inner_zero_left, mul_zero]
      · have hxS : x ∉ tsupport φ := fun h => hxD ⟨hφR h, hxA⟩
        rw [TauCeti.gradient_of_notMem_tsupport hxS, inner_zero_right, mul_zero]
    rw [← hbulk, ← hbulkD]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD'.1.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' hW.measurableSet).1 hgW)] with x hx hg
    by_cases hxB : x ∈ Tm.B
    · have hzs : x ∉ tsupport φ := fun h => hφB h hxB
      simp only [(hFzero hxB).fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply,
        PiLp.zero_apply, Finset.sum_const_zero, TauCeti.gradient_of_notMem_tsupport hzs,
        inner_zero_right, mul_zero]
    · have hxW : x ∈ W := by
        change x ∉ Tm.A ∪ Tm.B
        exact fun h => h.elim hx.2 hxB
      have hFeq : F =ᶠ[𝓝 x] fun y => φ y • (a y • gradient h y) := by
        filter_upwards [hW.mem_nhds hxW] with y hy
        exact congrArg (fun z => φ y • (a y • z)) (hGeq hy)
      rw [hFeq.fderiv_eq, hg hxW]
      exact divergence_committor_test V ε (hq.contDiffAt (hW.mem_nhds hxW))
        (hφd x) (hgen x hxW)
  calc
    energyForm V ε g (gradient φ) =
        ∫ x in D, ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i := hvol.symm
    _ = ∫ x in frontier D, ⟪F x, νD x⟫ ∂μHE[d - 1] := gauss_green D hD' νD hνD' F hF
    _ = ∫ x in frontier Tm.A, ⟪F x, νD x⟫ ∂μHE[d - 1] := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
        (hfrontD'.symm ▸ subset_union_left)
      intro x hx
      have hxfront : x ∈ frontier Tm.A ∪ frontier (ball 0 R) := hfrontD' ▸ hx.1
      have hxR := hxfront.resolve_left hx.2
      have hRopen : IsOpen (ball (0 : 𝓔) R) := isOpen_ball
      have hxS : x ∉ tsupport φ := fun h => hxR.2 (hRopen.interior_eq.symm ▸ hφR h)
      simp only [F, image_eq_zero_of_notMem_tsupport hxS, zero_smul, inner_zero_left]
    _ = ∫ x in frontier Tm.A, φ x * fluxDensity V ε h ν x ∂μHE[d - 1] := by
      apply setIntegral_congr_fun hm
      intro x hx
      dsimp only
      rw [hflux x hx, hνeq' hx]
      simp only [F, Pi.neg_apply, real_inner_smul_left, inner_neg_right]
      ring

private theorem energyForm_sub_right (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {g k w : 𝓔 → 𝓔} (hg : MemLp g 2 (gibbs V ε)) (hk : MemLp k 2 (gibbs V ε))
    (hw : MemLp w 2 (gibbs V ε)) :
    energyForm V ε g (k - w) = energyForm V ε g k - energyForm V ε g w := by
  have cs := integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (E := 𝓔) (gibbs V ε)
  simp only [energyForm, Pi.sub_apply, inner_sub_right]
  rw [integral_sub (cs g k hg hk).1 (cs g w hg hw).1, mul_sub]

/-- For a continuous committor and an outward normal on `Tm.A`, the total boundary flux equals
the committor's energy pairing with a smooth compact cutoff equal to one near `Tm.A` and
supported away from `Tm.B`. This pairing equals the committor energy, whose nonnegative
extended real value is the capacity. -/
theorem committor_flux_mass (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (h : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g)
    (ν : 𝓔 → 𝓔) (hν : IsOutwardNormal Tm.A ν)
    (ζ : 𝓔 → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (haζ : ∀ᶠ x in 𝓝ˢ Tm.A, ζ x = 1) (hbζ : Disjoint (tsupport ζ) Tm.B) :
    (∫ x, fluxDensity V ε h ν x ∂((μHE[d - 1]).restrict (frontier Tm.A))) =
        energyForm V ε g (gradient ζ) ∧
      energyForm V ε g (gradient ζ) = energyForm V ε g g ∧
      ENNReal.ofReal (energyForm V ε g g) = capacity Tm ε := by
  obtain ⟨_, _, hA⟩ := Tm.exists_domain_A
  have hAc : IsClosed Tm.A := hA ▸ isClosed_closure
  obtain ⟨ν₀, hν₀, _, hsource⟩ := committor_flux_source V Tm ε h g hh
  have hmass : (∫ x, fluxDensity V ε h ν x
      ∂((μHE[d - 1]).restrict (frontier Tm.A))) = energyForm V ε g (gradient ζ) := by
    rw [hsource ζ hζ hcζ (disjoint_left.mp hbζ)]
    apply setIntegral_congr_fun isClosed_frontier.measurableSet
    intro x hx
    have hζx : ζ x = 1 := haζ.self_of_nhdsSet x (hAc.frontier_subset hx)
    have hνx := outwardNormal_eqOn_frontier hAc hν hν₀ hx
    simp only [hζx, one_mul, fluxDensity, exteriorNormalDeriv, hνx]
  obtain ⟨h₀, g₀, hh₀, hunique, hstationary, hlifting⟩ := committor_exists_unique V Tm ε
  have hg : g =ᵐ[gibbs V ε] g₀ := (ae_gibbs_iff V ε).2 (hunique h g hh).2
  have hv := hlifting ζ hζ hcζ haζ hbζ
  have hgrad : MemLp (gradient ζ) 2 (gibbs V ε) := by
    simpa only [sub_sub_cancel] using hh₀.1.1.2.2.sub hv.1.2.2
  have hzero := hstationary (h₀ - ζ) (g₀ - gradient ζ) hv
  have hsplit := energyForm_sub_right V ε hh₀.1.1.2.2 hh₀.1.1.2.2 hgrad
  have henergy : energyForm V ε g (gradient ζ) = energyForm V ε g g := by
    have heq : energyForm V ε g₀ (gradient ζ) = energyForm V ε g₀ g₀ :=
      (sub_eq_zero.mp (hsplit.symm.trans hzero)).symm
    calc
      energyForm V ε g (gradient ζ) = energyForm V ε g₀ (gradient ζ) :=
        energyForm_congr_ae_gibbs V ε hg EventuallyEq.rfl
      _ = energyForm V ε g₀ g₀ := heq
      _ = energyForm V ε g g := energyForm_congr_ae_gibbs V ε hg.symm hg.symm
  refine ⟨hmass, henergy, ?_⟩
  rw [← energy_eq_ofReal_energyForm V ε hh.1.1.2.2]
  exact hh.2

/-- The exterior flux of a continuous committor is nonnegative at every point of the starting
boundary for an outward normal on `Tm.A`, since the committor attains its maximum there. -/
theorem committor_flux_nonneg (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (h : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g)
    (ν : 𝓔 → 𝓔) (hν : IsOutwardNormal Tm.A ν) :
    ∀ x ∈ frontier Tm.A, 0 ≤ fluxDensity V ε h ν x := by
  obtain ⟨_, _, hA⟩ := Tm.exists_domain_A
  have hAc : IsClosed Tm.A := hA ▸ isClosed_closure
  have hae : ∀ᵐ y ∂volume, h y ≤ 1 :=
    (ae_gibbs_iff V ε).mp ((committor_bounds V Tm ε h g hh).mono fun _ hy => hy.2)
  have hle : ∀ y ∈ Tm.Aᶜ, h y ≤ 1 :=
    ContinuousOn.le_of_ae_le hAc.isOpen_compl h.continuous.continuousOn continuousOn_const
      (ae_restrict_of_ae hae)
  obtain ⟨q, hqh, _, _, _, hqA, _, _⟩ := committor_smooth_representative V Tm ε h g hh
  have hq_eq : (q : 𝓔 → ℝ) = h := Measure.eq_of_ae_eq hqh q.continuous h.continuous
  intro x hx
  have hxone : h x = 1 := congrFun hq_eq x ▸ hqA x (hAc.frontier_subset hx)
  let ray : ℝ → ℝ := fun t => h (x + t • ν x)
  have hmax : IsLocalMaxOn ray (Ici 0) 0 := by
    change ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), ray t ≤ ray 0
    rw [← Set.insert_Ioi, nhdsWithin_insert, eventually_sup, eventually_pure]
    refine ⟨le_rfl, ?_⟩
    filter_upwards [eventually_outward_normal_ray hAc hν hx] with t ht
    simpa only [ray, zero_smul, add_zero, hxone] using hle (x + t • ν x) ht
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc zero_le_one]
    exact Icc_subset_Ici_self
  have hderiv : exteriorNormalDeriv h ν x ≤ 0 := by
    change derivWithin ray (Ici 0) 0 ≤ 0
    rw [← fderivWithin_derivWithin]
    exact hmax.fderivWithin_nonpos htangent
  rw [fluxDensity, neg_mul, neg_mul]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (noise_pos ε).le (gibbsDensity_pos V ε x).le) hderiv)

/-- There is a smooth compact cutoff `ξ` equal to one near `Tm.A` and supported away from
`Tm.B`. At every noise, multiplying a continuous weak Poisson solution `T` by `1 - ξ`
gives a two-terminal Dirichlet test with the product-rule weak gradient. The product `ξ T`
is smooth and compactly supported away from the target and agrees with `T` near the
starting boundary. -/
theorem poisson_pairing_cutoff (V : EKPotential d) (Tm : Terminals V) :
    ∃ ξ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ Tm.Bᶜ ∧ (∀ᶠ x in 𝓝ˢ Tm.A, ξ x = 1) ∧
      ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(𝓔, ℝ)) (g : 𝓔 → 𝓔),
        IsWeakPoissonSolution Tm ε T g →
        MemVD Tm ε (fun x => (1 - ξ x) * T x)
          (fun x => (1 - ξ x) • g x - T x • gradient ξ x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun x => ξ x * T x) ∧
        HasCompactSupport (fun x => ξ x * T x) ∧
        tsupport (fun x => ξ x * T x) ⊆ Tm.Bᶜ ∧
        ∀ᶠ x in 𝓝ˢ (frontier Tm.A), ξ x * T x = T x := by
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, _, hB⟩, hAB, _⟩ := terminals_assumptions Tm
  have hAk : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
  have hAc : IsClosed Tm.A := hA ▸ isClosed_closure
  have hBc : IsClosed Tm.B := hB ▸ isClosed_closure
  obtain ⟨ξ, hξ, hξc, hξB, hξrange, hξA⟩ :=
    smooth_cutoffs.1 Tm.A Tm.Bᶜ hAk hBc.isOpen_compl (disjoint_left.mp hAB)
  refine ⟨ξ, hξ, hξc, hξB, hξA, ?_⟩
  intro ε T g hT
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun x => 1 - ξ x) := contDiff_const.sub hξ
  have hθgrad (x : 𝓔) : gradient (fun y => 1 - ξ y) x = -gradient ξ x := by
    change gradient ((fun _ : 𝓔 => (1 : ℝ)) - ξ) x = _
    rw [TauCeti.gradient_sub (differentiableAt_const 1) (hξ.differentiable (by simp) x)]
    change gradient (Function.const 𝓔 (1 : ℝ)) x - gradient ξ x = _
    rw [gradient_const, zero_sub]
  have hw := (hT.1.1.1.hasWeakFDerivOn ⊤).contDiff_smul_gradient hθ
  simp only [smul_eq_mul, hθgrad, smul_neg, ← sub_eq_add_neg] at hw
  have hweak : IsWeakGradient (fun x => (1 - ξ x) * T x)
      (fun x => (1 - ξ x) • g x - T x • gradient ξ x) := by
    refine ⟨locallyIntegrableOn_univ.mp hw.locallyIntegrableOn,
      locallyIntegrableOn_univ.mp hw.locallyIntegrableOn_gradient, ?_⟩
    intro φ hφ hc v
    have hi := (hw.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, hφ, hc, subset_univ _⟩
    have hline (x) : lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
      (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    simpa only [TestFunction.coe_mk, hline, smul_eq_mul, innerSL_apply_apply, mul_comm]
      using hi
  have hθbound (x : 𝓔) : ‖1 - ξ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hξrange x).2)]
    exact sub_le_self _ (hξrange x).1
  have hvalue : MemLp (fun x => (1 - ξ x) * T x) 2 (gibbs V ε) := by
    apply hT.1.1.2.1.of_le (hθ.continuous.aestronglyMeasurable.mul
      hT.1.1.2.1.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hθbound x) (norm_nonneg _)).trans_eq (one_mul _)
  have hfirst : MemLp (fun x => (1 - ξ x) • g x) 2 (gibbs V ε) := by
    apply hT.1.1.2.2.of_le (hθ.continuous.aestronglyMeasurable.smul
      hT.1.1.2.2.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Pi.smul_apply', norm_smul]
      exact (mul_le_mul_of_nonneg_right (hθbound x) (norm_nonneg _)).trans_eq (one_mul _)
  have hdξ := hξ.continuous_gradient (by simp)
  obtain ⟨C, hC⟩ := hdξ.bounded_above_of_compact_support hξc.gradient
  have hsecond : MemLp (fun x => T x • gradient ξ x) 2 (gibbs V ε) := by
    apply hT.1.1.2.1.of_le_mul (c := C)
      (hT.1.1.2.1.aestronglyMeasurable.smul hdξ.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Pi.smul_apply', norm_smul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  have hD : MemVD Tm ε (fun x => (1 - ξ x) * T x)
      (fun x => (1 - ξ x) • g x - T x • gradient ξ x) := by
    refine ⟨⟨hweak, hvalue, hfirst.sub hsecond⟩, ?_, ?_⟩
    · exact Eventually.of_forall fun x hx => by
        change (1 - ξ x) * T x = 0
        rw [hξA.self_of_nhdsSet x (interior_subset hx), sub_self, zero_mul]
    · filter_upwards [hT.1.2] with x hx hxB
      rw [hx hxB, mul_zero]
  obtain ⟨S, hST, _, hS, _⟩ := weak_poisson_smooth_representative V Tm ε T g hT
  have heq : (S : 𝓔 → ℝ) = T := Measure.eq_of_ae_eq hST S.continuous T.continuous
  have hTs : ContDiffOn ℝ (⊤ : ℕ∞) (T : 𝓔 → ℝ) Tm.Bᶜ := heq ▸ hS
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun x => ξ x * T x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport ξ
    · exact hξ.contDiffAt.mul (hTs.contDiffAt (hBc.isOpen_compl.mem_nhds (hξB hx)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨hD, hprod, hξc.mul_right, tsupport_mul_subset_left.trans hξB, ?_⟩
  filter_upwards [hξA.filter_mono (nhdsSet_mono hAc.frontier_subset)] with x hx
  rw [hx, one_mul]

/-- For a continuous committor and weak Poisson solution, integrating the latter against the
committor flux for an outward normal on `Tm.A` gives the energy pairing of their gradients. -/
theorem committor_poisson_flux_pairing (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (h : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g)
    (ν : 𝓔 → 𝓔) (hν : IsOutwardNormal Tm.A ν)
    (T : C(𝓔, ℝ)) (k : 𝓔 → 𝓔) (hT : IsWeakPoissonSolution Tm ε T k) :
    (∫ x, T x * fluxDensity V ε h ν x ∂((μHE[d - 1]).restrict (frontier Tm.A))) =
      energyForm V ε g k := by
  obtain ⟨ξ, _, _, _, _, hξall⟩ := poisson_pairing_cutoff V Tm
  obtain ⟨hD, hφ, hφc, hφB, hφT⟩ := hξall ε T k hT
  let w : 𝓔 → 𝓔 := fun x => (1 - ξ x) • k x - T x • gradient ξ x
  have hweak : IsWeakGradient (fun x => ξ x * T x) (k - w) := by
    apply (hT.1.1.1.sub hD.1.1).congr_ae _ EventuallyEq.rfl
    exact Eventually.of_forall fun x => by
      change T x - (1 - ξ x) * T x = ξ x * T x
      ring
  have hgrad : gradient (fun x => ξ x * T x) =ᵐ[gibbs V ε] k - w := by
    have heq := weakGradient_ae_eq_gradient hweak isOpen_univ
      (hφ.of_le (by simp)).contDiffOn
    rw [Measure.restrict_univ] at heq
    exact (ae_gibbs_iff V ε).2 heq.symm
  obtain ⟨h₀, g₀, _, hunique, hstationary, _⟩ := committor_exists_unique V Tm ε
  have hg : g =ᵐ[gibbs V ε] g₀ := (ae_gibbs_iff V ε).2 (hunique h g hh).2
  have hzero : energyForm V ε g w = 0 := by
    calc
      energyForm V ε g w = energyForm V ε g₀ w :=
        energyForm_congr_ae_gibbs V ε hg EventuallyEq.rfl
      _ = 0 := hstationary _ w hD
  have henergy : energyForm V ε g (gradient (fun x => ξ x * T x)) =
      energyForm V ε g k := by
    calc
      energyForm V ε g (gradient (fun x => ξ x * T x)) =
          energyForm V ε g (k - w) := energyForm_congr_ae_gibbs V ε EventuallyEq.rfl hgrad
      _ = energyForm V ε g k - energyForm V ε g w :=
        energyForm_sub_right V ε hh.1.1.2.2 hT.1.1.2.2 hD.1.2.2
      _ = energyForm V ε g k := by rw [hzero, sub_zero]
  obtain ⟨_, _, hA⟩ := Tm.exists_domain_A
  have hAc : IsClosed Tm.A := hA ▸ isClosed_closure
  obtain ⟨ν₀, hν₀, _, hsource⟩ := committor_flux_source V Tm ε h g hh
  calc
    (∫ x, T x * fluxDensity V ε h ν x
        ∂((μHE[d - 1]).restrict (frontier Tm.A))) =
        ∫ x, (ξ x * T x) * fluxDensity V ε h ν₀ x
          ∂((μHE[d - 1]).restrict (frontier Tm.A)) := by
      apply setIntegral_congr_fun isClosed_frontier.measurableSet
      intro x hx
      have hφx : ξ x * T x = T x := hφT.self_of_nhdsSet x hx
      have hνx := outwardNormal_eqOn_frontier hAc hν hν₀ hx
      simp only [hφx, fluxDensity, exteriorNormalDeriv, hνx]
    _ = energyForm V ε g (gradient (fun x => ξ x * T x)) :=
      (hsource _ hφ hφc hφB).symm
    _ = energyForm V ε g k := henergy

/-- Given a continuous committor `h` and continuous weak Poisson solution `T`, there is a
finite measure concentrated on `frontier Tm.A` with mass `capacity Tm ε`. Its integral
of `T` equals the Gibbs integral of `h`. -/
theorem capacity_averaging (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (h : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g)
    (T : C(𝓔, ℝ)) (k : 𝓔 → 𝓔) (hT : IsWeakPoissonSolution Tm ε T k) :
    ∃ η : Measure 𝓔, IsFiniteMeasure η ∧ η (frontier Tm.A)ᶜ = 0 ∧
      η (frontier Tm.A) = capacity Tm ε ∧
      (∫ x, T x ∂η) = ∫ x, h x ∂gibbs V ε := by
  obtain ⟨ν, hν, hflux, _⟩ := committor_flux_source V Tm ε h g hh
  let σ : Measure 𝓔 := (μHE[d - 1]).restrict (frontier Tm.A)
  let η := σ.withDensity (fun x => ENNReal.ofReal (fluxDensity V ε h ν x))
  have hm : MeasurableSet (frontier Tm.A) := isClosed_frontier.measurableSet
  have hnonneg : 0 ≤ᵐ[σ] fluxDensity V ε h ν :=
    ae_restrict_of_forall_mem hm (committor_flux_nonneg V Tm ε h g hh ν hν)
  have hfinite : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hflux.hasFiniteIntegral
  obtain ⟨ζ, hζ, hcζ, hbζ, haζ, _⟩ := poisson_pairing_cutoff V Tm
  obtain ⟨hmass, henergy, hcapacity⟩ :=
    committor_flux_mass V Tm ε h g hh ν hν ζ hζ hcζ haζ (disjoint_left.mpr hbζ)
  refine ⟨η, hfinite, ?_, ?_, ?_⟩
  · apply withDensity_absolutelyContinuous σ _
    change (μHE[d - 1]).restrict (frontier Tm.A) (frontier Tm.A)ᶜ = 0
    rw [Measure.restrict_apply hm.compl, compl_inter_self, measure_empty]
  · change σ.withDensity _ (frontier Tm.A) = _
    rw [withDensity_apply _ hm]
    change (∫⁻ x, ENNReal.ofReal (fluxDensity V ε h ν x)
      ∂(((μHE[d - 1]).restrict (frontier Tm.A)).restrict (frontier Tm.A))) = _
    rw [Measure.restrict_restrict hm, inter_self,
      ← ofReal_integral_eq_lintegral_ofReal hflux hnonneg, hmass, henergy, hcapacity]
  · calc
      (∫ x, T x ∂η) = ∫ x, T x * fluxDensity V ε h ν x ∂σ := by
        rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
          hflux.aestronglyMeasurable.aemeasurable hnonneg]
        simp only [σ, smul_eq_mul, mul_comm]
      _ = energyForm V ε g k :=
        committor_poisson_flux_pairing V Tm ε h g hh ν hν T k hT
      _ = energyForm V ε k g := by simp only [energyForm, real_inner_comm]
      _ = ∫ x, h x ∂gibbs V ε := hT.2 h g ⟨hh.1.1, hh.1.2.2⟩

end EyringKramer.Poisson

end
