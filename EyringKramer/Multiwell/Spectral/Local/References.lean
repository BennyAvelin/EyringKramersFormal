/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels
import EyringKramer.Multiwell.Spectral.Local.CubeChainEnergy
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Spectral.Local.PathChains

/-! # Paths and compact estimates for the supplied reference minima -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Spectral

/-- Paths to the fixed lowest reference have the cluster climb, or zero climb above the
internal connecting level. The same height bound includes the supplied reference cube. -/
theorem reference_path_height {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (v : ↥G.V) (x : Point d) (_hx : x ∈ v.val) :
    ∃ γ : Path x (ref v).val.val, range γ ⊆ v.val ∧
      sSup (U.U '' range γ) < U.U x +
        (if N.s ≤ U.U x then 0 else EyringKramer.Multiwell.Comparison.referenceClimb v (ref v)) +
        (if N.s ≤ U.U x then ηa / 8 else 2 * (ηa / 8)) ∧
      sSup (U.U '' (Q v).cube.set) < U.U x +
        (if N.s ≤ U.U x then 0 else EyringKramer.Multiwell.Comparison.referenceClimb v (ref v)) +
        2 * (ηa / 8) := by
  classical
  obtain ⟨a, ha, hv⟩ := G.vertex_cluster v.val v.property
  have hvH : ∀ y ∈ v.val, U.U y < L.H := by
    rw [hv]
    exact fun y hy => connectedComponentIn_subset _ _ hy
  have hvOpen : IsOpen v.val := hv ▸
    (isOpen_lt U.smooth.continuous continuous_const).connectedComponentIn
  have hδ : 0 < ηa / 8 := div_pos _hηa (by norm_num)
  obtain ⟨t, hxt, ht⟩ := exists_between
    (lt_min (hvH x _hx) (lt_add_of_pos_right (U.U x) hδ))
  have htH := (lt_min_iff.mp ht).1
  have htδ := (lt_min_iff.mp ht).2
  let C := connectedComponentIn {y | U.U y < t} x
  have hxC : x ∈ C := mem_connectedComponentIn hxt
  obtain ⟨hCopen, _, _, m, hmC, hmMin, hmLeast⟩ :=
    (Interfaces.sublevel_components U t).1 x hxt
  have hCv : C ⊆ v.val := by
    rw [hv, connectedComponentIn_eq (hv ▸ _hx)]
    exact connectedComponentIn_mono x (fun y hy => lt_trans hy htH)
  let mi : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val :=
    ⟨⟨m, (A.mem_minima m).mpr hmMin⟩, hCv hmC⟩
  have hmx : U.U m ≤ U.U x := hmLeast x hxC
  have hrefx : U.U (ref v).val.val ≤ U.U x := (_href v mi).trans hmx
  have hcube : sSup (U.U '' (Q v).cube.set) < U.U x + ηa / 8 :=
    (Q v).height.trans_le (add_le_add hrefx le_rfl)
  by_cases hhigh : N.s ≤ U.U x
  · have hcutOpen : IsOpen (v.val ∩ {y | U.U y < t}) :=
      hvOpen.inter (isOpen_lt U.smooth.continuous continuous_const)
    have hcutPath := hcutOpen.isConnected_iff_isPathConnected.mp
      ((connecting_level_spec G N).1 v t (hhigh.trans hxt.le) htH)
    obtain ⟨γ, hγ⟩ := hcutPath.joinedIn x ⟨_hx, hxt⟩
      (ref v).val.val ⟨(ref v).property, hrefx.trans_lt hxt⟩
    refine ⟨γ, (range_subset_iff.mpr hγ).trans inter_subset_left, ?_, ?_⟩
    · simp only [ite_eq_left hhigh, add_zero]
      apply ((isCompact_range γ.continuous).sSup_lt_iff_of_continuous
        (range_nonempty γ) U.smooth.continuous.continuousOn _).mpr
      intro y hy
      exact ((range_subset_iff.mpr hγ) hy).2.trans htδ
    · simp only [ite_eq_left hhigh, add_zero]
      linarith only [hcube, hδ]
  · simp only [ite_eq_right hhigh]
    -- Approximate the path-height infimum, as in Comparison.ReferenceChains.
    have hvPath : IsPathConnected v.val := by
      apply hvOpen.isConnected_iff_isPathConnected.mp
      rw [hv]
      exact isConnected_connectedComponentIn_iff.mpr ha
    obtain ⟨p, hp⟩ := hvPath.joinedIn m (hCv hmC) (ref v).val.val (ref v).property
    have hn : {p : Path m (ref v).val.val | MapsTo p univ v.val}.Nonempty :=
      ⟨p, fun i _ => hp i⟩
    have hbound : EyringKramer.Multiwell.Comparison.referencePathHeight v mi (ref v) -
        U.U m ≤ EyringKramer.Multiwell.Comparison.referenceClimb v (ref v) :=
      le_csSup (finite_range _).bddAbove (mem_range_self mi)
    have hlt : EyringKramer.Multiwell.Comparison.referencePathHeight v mi (ref v) <
        U.U m + EyringKramer.Multiwell.Comparison.referenceClimb v (ref v) + ηa / 8 := by
      linarith only [hbound, hδ]
    obtain ⟨_, ⟨q, hqv, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (hn.image _) hlt
    have hmq : U.U m ≤ sSup (U.U '' range q) :=
      le_csSup ((isCompact_range q.continuous).image U.smooth.continuous).bddAbove
        (mem_image_of_mem U.U q.source_mem_range)
    have hslack : 0 < EyringKramer.Multiwell.Comparison.referenceClimb v (ref v) + ηa / 8 := by
      linarith only [hmq, hq]
    have hCpath := hCopen.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxt)
    obtain ⟨p₀, hp₀⟩ := hCpath.joinedIn x hxC m hmC
    have hp₀C : range p₀ ⊆ C := range_subset_iff.mpr hp₀
    refine ⟨p₀.trans q, ?_, ?_, ?_⟩
    · rw [Path.trans_range]
      exact union_subset (hp₀C.trans hCv) (mapsTo_univ_iff_range_subset.mp hqv)
    · apply ((isCompact_range (p₀.trans q).continuous).sSup_lt_iff_of_continuous
        (range_nonempty _) U.smooth.continuous.continuousOn _).mpr
      intro y hy
      rw [Path.trans_range] at hy
      rcases hy with hy | hy
      · have hyU : U.U y < t := connectedComponentIn_subset _ _ (hp₀C hy)
        linarith only [hyU, htδ, hslack]
      · have hyU := le_csSup ((isCompact_range q.continuous).image
          U.smooth.continuous).bddAbove (mem_image_of_mem U.U hy)
        linarith only [hyU, hq, hmx, hδ]
    · linarith only [hcube, hslack]

/-- Energy controls the deviation from the fixed reference mean on a compact subset of
its cluster, with zero climb when the whole compact set is above the connecting level.
The finite-cover argument follows Comparison.reference_mean_weighted_l2. -/
theorem compact_anchor_estimate {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (v : ↥G.V) (P : Set (Point d)) (_hP : IsCompact P) (_hPv : P ⊆ v.val) :
    ∃ CP : ℝ, ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d),
      MemWeightedH1 U.U ε f g →
      (∫ x in P, (f x - EyringKramer.Multiwell.Comparison.referenceMean (Q v).cube.set f) ^ 2
        ∂gibbs U.U ε) ≤ CP * (ε : ℝ)⁻¹ *
          Real.exp ((EyringKramer.Multiwell.Comparison.anchorClimb N v (ref v) P + ηa) / ε) *
          gibbsEnergy U.U ε g g := by
  classical
  let J := EyringKramer.Multiwell.Comparison.anchorClimb N v (ref v) P
  let Jv := EyringKramer.Multiwell.Comparison.referenceClimb v (ref v)
  have hJv : 0 ≤ Jv := by
    let m := (ref v).val.val
    have hmin :
        U.U m ≤ EyringKramer.Multiwell.Comparison.referencePathHeight v (ref v) (ref v) := by
      apply le_csInf
      · exact ⟨_, Path.refl m, fun t _ => by simpa only [Path.refl_apply] using (ref v).property,
          rfl⟩
      · rintro _ ⟨p, _, rfl⟩
        exact le_csSup ((isCompact_range p.continuous).image U.smooth.continuous).bddAbove
          (mem_image_of_mem U.U p.source_mem_range)
    exact (sub_nonneg.mpr hmin).trans
      (le_csSup (finite_range _).bddAbove (mem_range_self (ref v)))
  have hchains (x : P) : ∃ S : Poisson.CubeChain d, x.val ∈ (S.cube 0).set ∧
      S.cube (Fin.last S.length) = (Q v).cube ∧
      sSup (U.U '' S.set) - sInf (U.U '' (S.cube 0).set) ≤ J + ηa := by
    obtain ⟨γ, _, hpath, hcube⟩ :=
      reference_path_height G N ref _href ηa _hηa Q v x (_hPv x.property)
    have hclimb : (if N.s ≤ U.U x then 0 else Jv) ≤ J := by
      by_cases hP : P ⊆ {y | N.s ≤ U.U y}
      · simp only [J, EyringKramer.Multiwell.Comparison.anchorClimb, ite_eq_left hP,
          ite_eq_left (show N.s ≤ U.U x from hP x.property), le_rfl]
      · rw [show J = Jv by
          simp only [J, Jv, EyringKramer.Multiwell.Comparison.anchorClimb, ite_eq_right hP]]
        split_ifs
        · exact hJv
        · exact le_rfl
    have hslack : (if N.s ≤ U.U x then ηa / 8 else 2 * (ηa / 8)) ≤ ηa / 4 := by
      split_ifs <;> linarith only [_hηa]
    let t := U.U x + J + ηa / 2
    let O : Set (Point d) := {y | U.U y < t}
    have hO : IsOpen O := isOpen_lt U.smooth.continuous continuous_const
    have hγO : range γ ⊆ O := by
      intro y hy
      have hyU := le_csSup ((isCompact_range γ.continuous).image U.smooth.continuous).bddAbove
        (mem_image_of_mem U.U hy)
      change U.U y < t
      dsimp only [t]
      linarith only [hyU, hpath, hclimb, hslack, _hηa]
    have hQO : closure (Q v).cube.set ⊆ O := by
      have hB : BddAbove (U.U '' (Q v).cube.set) := ((Metric.isBounded_closedBall.subset
        (Poisson.cube_subset_closedBall (Q v).cube)).isCompact_closure.image
          U.smooth.continuous).bddAbove.mono (image_mono subset_closure)
      have hle : closure (Q v).cube.set ⊆ {y | U.U y ≤ sSup (U.U '' (Q v).cube.set)} :=
        closure_minimal (fun y hy => le_csSup hB (mem_image_of_mem U.U hy))
          (isClosed_le U.smooth.continuous continuous_const)
      intro y hy
      have hyU : U.U y ≤ sSup (U.U '' (Q v).cube.set) := hle hy
      change U.U y < t
      dsimp only [t]
      linarith only [hyU, hcube, hclimb, _hηa]
    obtain ⟨S, hfirst, hlast, hS, hlow⟩ :=
      (cube_chain_along_path U x (ref v).val.val γ O hO hγO (Q v).cube
        (Q v).center hQO ηa _hηa).1
    have hx : x.val ∈ (S.cube 0).set := by
      rw [← hfirst]
      exact Poisson.ball_subset_cube _ (Metric.mem_ball_self (S.cube 0).radius_pos)
    refine ⟨S, hx, hlast, ?_⟩
    have hxS : x.val ∈ S.set := mem_iUnion.mpr ⟨0, hx⟩
    have hsup : sSup (U.U '' S.set) ≤ t :=
      csSup_le ⟨_, mem_image_of_mem U.U hxS⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact (show U.U y < t from hS (subset_closure hy)).le)
    dsimp only [t] at hsup
    linarith only [hsup, hlow, _hηa]
  choose S hx hlast hosc using hchains
  let O (x : P) := ((S x).cube 0).set
  obtain ⟨s, hs⟩ := _hP.elim_finite_subcover O (fun x => Poisson.cube_isOpen _)
    (fun x hxP => mem_iUnion.mpr ⟨⟨x, hxP⟩, hx ⟨x, hxP⟩⟩)
  choose C _ hC using fun x => cube_chain_total_energy_bound U (S x) (J + ηa) (hosc x)
  refine ⟨∑ x ∈ s, C x, fun ε f g hf => ?_⟩
  let μ := gibbs U.U ε
  let a := EyringKramer.Multiwell.Comparison.referenceMean (Q v).cube.set f
  let F : Point d → ℝ := fun x => (f x - a) ^ 2
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  have hF : Integrable F μ := (hf.2.1.sub (memLp_const a)).integrable_sq
  have hmeasure : μ.restrict P ≤ ∑ x ∈ s, μ.restrict (O x) := by
    rw [← Measure.sum_coe_finset]
    exact (Measure.restrict_mono hs le_rfl).trans
      (Measure.restrict_biUnion_le s.finite_toSet.countable)
  have hFO : ∀ x ∈ s, Integrable F (μ.restrict (O x)) := fun _ _ => hF.integrableOn
  calc
    (∫ x in P, F x ∂μ) ≤ ∫ x, F x ∂(∑ y ∈ s, μ.restrict (O y)) :=
      integral_mono_measure hmeasure (ae_of_all _ fun x => sq_nonneg (f x - a))
        (integrable_finsetSum_measure.mpr hFO)
    _ = ∑ y ∈ s, ∫ x in O y, F x ∂μ := integral_finsetSum_measure hFO
    _ ≤ ∑ y ∈ s, C y * (ε : ℝ)⁻¹ * Real.exp ((J + ηa) / ε) * gibbsEnergy U.U ε g g :=
      Finset.sum_le_sum fun y _ => by simpa only [hlast y] using hC y ε f g hf
    _ = _ := by simp only [Finset.sum_mul, J]

end EyringKramer.Multiwell.Spectral

end
