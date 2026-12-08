/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Multiwell.Analytic.DirichletData
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Multiwell.Analytic.SmoothOpenCharts
import EyringKramer.Multiwell.Analytic.SmoothTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import EyringKramer.Poisson.Elliptic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! # Bounded Dirichlet problems and comparison for the Gibbs operator -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped Distributions RealInnerProductSpace Laplacian Topology Manifold

namespace EyringKramer.Multiwell.Analytic

/-- Classical comparison for the Gibbs operator on a bounded open set. -/
theorem classical_gibbs_comparison {d : ℕ} (hd : 1 ≤ d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsOpen D) (hne : D.Nonempty)
    (hbD : Bornology.IsBounded D) (ε : ℝ) (hε : 0 < ε)
    (U u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ∃ C : ℝ, ∀ x ∈ closure D, ‖gradient U x‖ ≤ C)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    (huc : ContinuousOn u (closure D)) (hvc : ContinuousOn v (closure D))
    (hL : ∀ x ∈ D, ε * Δ v x - ⟪gradient U x, gradient v x⟫ ≤
      ε * Δ u x - ⟪gradient U x, gradient u x⟫)
    (hbd : ∀ x ∈ frontier D, u x ≤ v x) : ∀ x ∈ D, u x ≤ v x := by
  obtain ⟨C, hC⟩ := hb
  have hlocal : ∀ x ∈ D, ∃ O ∈ 𝓝 x, ∃ C : ℝ,
      ∀ y ∈ O ∩ D, ‖gradient U y‖ ≤ C :=
    fun _ _ => ⟨univ, Filter.univ_mem, C, fun y hy => hC y (subset_closure hy.2)⟩
  have hdiff : ∀ x ∈ D,
      ε * Δ (v - u) x - ⟪gradient U x, gradient (v - u) x⟫ ≤ 0 := by
    intro x hx
    have hux := hu.contDiffAt (hD.mem_nhds hx)
    have hvx := hv.contDiffAt (hD.mem_nhds hx)
    rw [hvx.laplacian_sub hux,
      TauCeti.gradient_sub (hvx.differentiableAt (by decide))
        (hux.differentiableAt (by decide)), inner_sub_right]
    linarith only [hL x hx]
  have hnonneg := (EyringKramer.Poisson.classical_minimum_principle hd ε hε
    D hD hne hbD (gradient U) hlocal (v - u) (hv.sub hu) (hvc.sub huc) hdiff).2
      (fun x hx => sub_nonneg.mpr (hbd x hx))
  exact fun x hx => sub_nonneg.mp (hnonneg x hx)

private theorem value_posPart_sub_ae {d : ℕ} {D : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p volume D 2) :
    W1p.value (W1p.posPart ENNReal.ofNat_ne_top (u - v)) =ᵐ[volume.restrict (D : Set _)]
      fun x => max (W1p.value u x - W1p.value v x) 0 := by
  rw [W1p.value_posPart]
  filter_upwards [Lp.coeFn_posPart (W1p.value (u - v)), W1p.value_sub_ae u v]
    with x hpos hsub
  rw [hpos, hsub, Pi.sub_apply]

private theorem frontierTrace_posPart {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hL : (D : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume D 2) :
    W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hL hD
        (W1p.posPart ENNReal.ofNat_ne_top u) =
      Lp.posPart (W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hL hD u) := by
  let T := W1p.frontierTraceOfIsLipschitzDomain (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top hL hD
  have hDense := W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) (p := 2) ENNReal.ofNat_ne_top hL hD
  -- Both sides are continuous, so equality on the smooth restrictions suffices.
  refine congr_fun (hDense.equalizer
    (T.continuous.comp (W1p.continuous_posPart ENNReal.ofNat_ne_top))
    (Lp.continuous_posPart.comp T.continuous) ?_) u
  funext φ
  let w := W1p.restrictL (le_top : D ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hv := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : D ≤ ⊤) φ
  have hpos : W1p.value (W1p.posPart ENNReal.ofNat_ne_top w) =ᵐ[volume.restrict (D : Set _)]
      fun x => max (φ x) 0 := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value w), hv] with x hx hy
    rw [hx, hy]
  have ht := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
    ENNReal.ofNat_ne_top hL hD φ.continuous.continuousOn hv
  have htpos := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
    ENNReal.ofNat_ne_top hL hD ((φ.continuous.sup continuous_const).continuousOn) hpos
  apply Lp.ext
  filter_upwards [ht, htpos, Lp.coeFn_posPart (T w)] with x hx hy hz
  change T (W1p.posPart ENNReal.ofNat_ne_top w) x = Lp.posPart (T w) x
  rw [hy, hz, hx]

/-- Weak comparison for the Gibbs energy on a bounded open set. On a smooth bounded
open set, ordered traces make the positive part of the difference an admissible test. -/
theorem weak_gibbs_comparison {d : ℕ} (hd : 1 ≤ d)
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d))))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U) (ε : Ioc (0 : ℝ) 1)
    (hc : ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ D,
      c ≤ (ε : ℝ) * gibbsDensity U ε x ∧ (ε : ℝ) * gibbsDensity U ε x ≤ C) :
    (∀ (u v : W1p volume D 2)
      (_hz : ∃ z : W1p0 volume D 2,
        W1p.value (z : W1p volume D 2) =ᵐ[volume.restrict (D : Set _)]
          fun x => max (W1p.value u x - W1p.value v x) 0)
      (_h : ∀ φ : W1p0 volume D 2,
        (∀ᵐ x ∂volume.restrict (D : Set _), 0 ≤ W1p.value (φ : W1p volume D 2) x) →
        (∫ x in D, (ε : ℝ) * gibbsDensity U ε x *
          ⟪W1p.gradient u x - W1p.gradient v x, W1p.gradient (φ : W1p volume D 2) x⟫) ≤ 0),
      (∀ᵐ x ∂volume.restrict (D : Set _), W1p.value u x ≤ W1p.value v x) ∧
        ∀ u' v' : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn u' D → ContinuousOn v' D →
          u' =ᵐ[volume.restrict (D : Set _)] W1p.value u →
          v' =ᵐ[volume.restrict (D : Set _)] W1p.value v →
          ∀ x ∈ D, u' x ≤ v' x) ∧
    (IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ T : W1p volume D 2 →L[ℝ]
          Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier D)),
        (∀ (w : W1p volume D 2) (v : EuclideanSpace ℝ (Fin d) → ℝ),
          ContinuousOn v (closure D) →
          W1p.value w =ᵐ[volume.restrict (D : Set _)] v →
          T w =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier D)] v) ∧
        ∀ u v : W1p volume D 2,
          (∀ᵐ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier D),
            T u x ≤ T v x) →
          ∃ z : W1p0 volume D 2,
            W1p.value (z : W1p volume D 2) =ᵐ[volume.restrict (D : Set _)]
              fun x => max (W1p.value u x - W1p.value v x) 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  constructor
  · intro u v hz h
    suffices huv : ∀ᵐ x ∂volume.restrict (D : Set _), W1p.value u x ≤ W1p.value v x by
      refine ⟨huv, fun u' v' hu' hv' hu hv => ?_⟩
      apply ContinuousOn.le_of_ae_le (μ := volume) D.isOpen hu' hv'
      filter_upwards [huv, hu, hv] with x hle hx hy
      simpa only [hx, hy] using hle
    let k := fun x => (ε : ℝ) * gibbsDensity U ε x
    let a := fun x => k x • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    obtain ⟨c, C, hc, hbounds⟩ := hc
    -- The upper bound may be vacuous on the empty domain.
    have hell : UniformlyEllipticOn (D : Set _) a c (max C c) :=
      uniformlyEllipticOn_smul_one _ k hc (le_max_right _ _)
        (fun x hx => ⟨(hbounds x hx).1, (hbounds x hx).2.trans (le_max_left _ _)⟩)
    have hk : Measurable k := measurable_const.mul (hU.neg.div_const (ε : ℝ)).exp
    have ha : AEStronglyMeasurable a (volume.restrict (D : Set _)) :=
      hk.aestronglyMeasurable.smul aestronglyMeasurable_const
    have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict (D : Set _)) :=
      memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
        hell.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
        (fun _ hx => hell.upper_bound hx) (fun _ _ => by simp) (fun _ _ => by simp)
    have hboundary : W1p.posPart ENNReal.ofNat_ne_top (u - v) ∈ w1p0Submodule volume D 2 := by
      obtain ⟨z, hz⟩ := hz
      have hEq : W1p.posPart ENNReal.ofNat_ne_top (u - v) = (z : W1p volume D 2) :=
        W1p.ext_value (Lp.ext ((value_posPart_sub_ae u v).trans hz.symm))
      rw [hEq]
      exact z.property
    obtain ⟨r, hr⟩ := hD.subset_ball 0
    let R := max r 0
    have hR : (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R :=
      hr.trans (Metric.ball_subset_ball (le_max_left r 0))
    have hP : 0 ≤ 2 * R := mul_nonneg (by norm_num) (le_max_right _ _)
    have hCoercive := energyFormH1_poincare_constant_pos (beta := 0) le_rfl hP
      (by simpa only [zero_mul] using hc)
    refine value_le_of_energyFormH1_le (b := 0) (c := 0) hcoeff hboundary hCoercive ?_ ?_
    · intro w
      exact hell.mul_norm_sq_le_energyFormH1_self_of_subset_ball (b := 0) (c := 0)
        (beta := 0) (gamma := 0) ha aestronglyMeasurable_const aestronglyMeasurable_const
        (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) hR w.property
    · intro w hw
      apply sub_nonpos.mp
      rw [← energyFormH1_sub_left (b := 0) (c := 0) hcoeff, energyFormH1_zero_zero_eq_setIntegral]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (h w hw)
      filter_upwards [W1p.gradient_sub_ae u v] with x hx
      simp only [a, matrixBilinearForm_smul_one_apply, hx,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Pi.sub_apply, k]
  · intro hSmooth
    have hL := hSmooth.isLipschitzDomain
    have hσ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[(n + 1) - 1] := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← hσ]
    let T := W1p.frontierTraceOfIsLipschitzDomain (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top hL hD
    refine ⟨T, fun w v hv hw => ?_, fun u v huv => ?_⟩
    · exact W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
        ENNReal.ofNat_ne_top hL hD hv hw
    · let z := W1p.posPart ENNReal.ofNat_ne_top (u - v)
      have hz : T z = 0 := by
        change W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hL hD
          (W1p.posPart ENNReal.ofNat_ne_top (u - v)) = 0
        rw [frontierTrace_posPart hL hD]
        change Lp.posPart (T (u - v)) = 0
        rw [map_sub]
        apply Lp.ext
        filter_upwards [Lp.coeFn_posPart (T u - T v), Lp.coeFn_sub (T u) (T v),
          Lp.coeFn_zero ℝ 2 _, huv] with x hp hs hzero hx
        rw [hp, hs, Pi.sub_apply, hzero, Pi.zero_apply, max_eq_right (sub_nonpos.mpr hx)]
      exact ⟨⟨z, (W1p.mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq_zero
        ENNReal.ofNat_ne_top hL hD z).mpr hz⟩, value_posPart_sub_ae u v⟩

variable {d : ℕ}

-- A smooth defining function is the first coordinate in an implicit-function chart.
-- This reduces extension of data at the boundary to Seeley extension.
private theorem exists_smooth_dirichlet_data_extension {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedOpen D) {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b (closure D)) :
    ∃ B : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) B ∧ EqOn B b (closure D) := by
  classical
  let values (x : EuclideanSpace ℝ (Fin d)) : Set ℝ := if x ∈ closure D then {b x} else univ
  have hconv (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (values x) := by
    by_cases hx : x ∈ closure D
    · simpa only [values, ite_eq_left hx] using convex_singleton (𝕜 := ℝ) (b x)
    · simpa only [values, ite_eq_right hx] using (convex_univ : Convex ℝ (univ : Set ℝ))
  have hlocal (p : EuclideanSpace ℝ (Fin d)) : ∃ V ∈ 𝓝 p, ∃ B : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) B V ∧ ∀ x ∈ V, B x ∈ values x := by
    by_cases hp : p ∈ closure D
    · by_cases hpD : p ∈ D
      · exact ⟨D, hD.1.mem_nhds hpD, b, hb.mono subset_closure,
          fun x hx => by simp [values, subset_closure hx]⟩
      have hpfront : p ∈ frontier D := ⟨hp, hD.1.interior_eq.symm ▸ hpD⟩
      obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hside⟩ := hD.2.2 p hpfront
      let F := -ψ
      let A := fderiv ℝ F p
      have hF : ContDiff ℝ (⊤ : ℕ∞) F := hψ.neg
      have hAnonzero : A ≠ 0 := by
        change fderiv ℝ (-ψ) p ≠ 0
        rw [fderiv_neg, neg_ne_zero]
        intro hzero
        exact hgrad p hpO (by simp only [gradient, hzero, map_zero])
      have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr
        (ContinuousLinearMap.surjective_iff_ne_zero.mpr hAnonzero)
      have hker := A.ker_closedComplemented_of_finiteDimensional_range
      have hstrict : HasStrictFDerivAt F A p :=
        hF.contDiffAt.hasStrictFDerivAt (hF.differentiable (by simp) p).hasFDerivAt (by simp)
      let e := hstrict.implicitToOpenPartialHomeomorphOfComplemented F A hA hker
      let V := O ∩ hstrict.implicitCoordSource hA hker
      let S := e.target ∩ e.symm ⁻¹' V
      have hpV : p ∈ V := ⟨hpO, hstrict.mem_implicitCoordSource hA hker⟩
      have heps : p ∈ e.source :=
        hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hA hker
      have hepS : e p ∈ S := ⟨e.map_source heps, by
        change e.symm (e p) ∈ V
        rwa [e.left_inv heps]⟩
      have hV : IsOpen V := hO.inter (hstrict.isOpen_implicitCoordSource hA hker)
      have hS : IsOpen S := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
      have heF (x : EuclideanSpace ℝ (Fin d)) : (e x).1 = F x :=
        hstrict.implicitToOpenPartialHomeomorphOfComplemented_fst hA hker x
      have hpos (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ O) : x ∈ D ↔ 0 < F x := by
        simpa only [F, Pi.neg_apply, neg_pos] using hside x hx
      have hSpos : MapsTo e.symm (S ∩ (Ioi 0 ×ˢ (univ : Set A.ker))) D := by
        intro y hy
        apply (hpos _ hy.1.2.1).2
        rw [← heF, e.right_inv hy.1.1]
        exact hy.2.1
      have hScl : MapsTo e.symm (S ∩ HalfSpaceExtension.upperHalfSpace A.ker) (closure D) := by
        intro y hy
        have hy' : y ∈ closure (Ioi (0 : ℝ) ×ˢ (univ : Set A.ker)) := by
          rw [closure_prod_eq, closure_Ioi, closure_univ]
          exact ⟨HalfSpaceExtension.mem_upperHalfSpace.mp hy.2, mem_univ _⟩
        exact (e.continuousOn_symm y hy.1.1 |>.mono
          (show S ∩ (Ioi 0 ×ˢ (univ : Set A.ker)) ⊆ e.target from fun _ hz => hz.1.1)
          ).mem_closure (hS.inter_closure ⟨hy.1, hy'⟩) hSpos
      have hsymm : ContDiffOn ℝ (⊤ : ℕ∞) e.symm S := by
        intro y hy
        exact (hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem
          hA hker hy.1 hy.2.2 hF.contDiffAt).contDiffWithinAt
      obtain ⟨g, r, hr, -, hg, hge⟩ :=
        HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace
          (hb.comp (hsymm.mono inter_subset_left) hScl) (hS.mem_nhds hepS)
      have he : ContDiff ℝ (⊤ : ℕ∞) e := contDiff_iff_contDiffAt.2 fun _ =>
        hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented hF.contDiffAt hA hker
      let P := (e.source ∩ O) ∩ e ⁻¹' Metric.ball (e p) r
      refine ⟨P, inter_mem ((e.open_source.inter hO).mem_nhds ⟨heps, hpO⟩)
        (he.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
        g ∘ e, (hg.comp he).contDiffOn, ?_⟩
      intro x hx
      by_cases hxD : x ∈ closure D
      · have hxcl : x ∈ closure (O ∩ D) := hO.inter_closure ⟨hx.1.2, hxD⟩
        have hFx : 0 ≤ F x :=
          closure_minimal (s := O ∩ D) (fun y hy => ((hpos y hy.1).1 hy.2).le)
            (isClosed_le continuous_const hF.continuous) hxcl
        have hexH : e x ∈ HalfSpaceExtension.upperHalfSpace A.ker :=
          HalfSpaceExtension.mem_upperHalfSpace.mpr (by rw [heF]; exact hFx)
        have h := hge ⟨hx.2, hexH⟩
        change g (e x) = b (e.symm (e x)) at h
        rw [e.left_inv hx.1.1] at h
        simpa only [values, ite_eq_left hxD, mem_singleton_iff, Function.comp_apply] using h
      · simp only [values, ite_eq_right hxD, mem_univ]
    · refine ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hp, 0,
        contDiffOn_const, fun x hx => ?_⟩
      simp only [values, ite_eq_right hx, mem_univ]
  obtain ⟨B, hB⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) hconv fun p => by
      obtain ⟨V, hV, g, hg, hgv⟩ := hlocal p
      exact ⟨V, hV, g, hg.contMDiffOn, hgv⟩
  refine ⟨B, B.contMDiff.contDiff, fun x hx => ?_⟩
  simpa only [values, ite_eq_left hx, mem_singleton_iff] using hB x

/-- The bounded Dirichlet problem for the Gibbs generator has a unique weak solution and a
representative that is smooth up to the boundary and solves the classical equation. -/
theorem bounded_dirichlet_exists_unique {d : ℕ} (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD : IsSmoothBoundedOpen (D : Set (EuclideanSpace ℝ (Fin d))))
    (b f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b (closure (D : Set (EuclideanSpace ℝ (Fin d)))))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (closure (D : Set (EuclideanSpace ℝ (Fin d))))) :
    let weak := fun w : TauCeti.W1p volume D 2 =>
      EyringKramer.Poisson.IsWeakEllipticSolution D (fun x => (ε : ℝ) * gibbsDensity U.U ε x)
        (fun x => f x * gibbsDensity U.U ε x) (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) ∧
      EyringKramer.Poisson.HasLocalDirichletData D
        (frontier (D : Set (EuclideanSpace ℝ (Fin d)))) (TauCeti.W1p.value w) b
    ∃ w, weak w ∧ (∀ z, weak z → z = w) ∧ ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      v =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] TauCeti.W1p.value w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v D ∧
      EyringKramer.Poisson.SmoothUpTo v D (frontier (D : Set (EuclideanSpace ℝ (Fin d)))) ∧
      EqOn v b (frontier (D : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ x ∈ D, -gibbsGenerator U.U ε v x = f x := by
  classical
  dsimp only
  let X := EuclideanSpace ℝ (Fin d)
  let ρ := gibbsDensity U.U ε
  let a : X → ℝ := fun x => (ε : ℝ) * ρ x
  let A : X → Matrix (Fin d) (Fin d) ℝ := fun x => a x • 1
  let F : X → ℝ := fun x => f x * ρ x
  let K := closure (D : Set X)
  let Γ := frontier (D : Set X)
  have hε : 0 < (ε : ℝ) := ε.property.1
  have hd : 1 ≤ d := U.dim_pos
  have hK : IsCompact K := hD.2.1.isCompact_closure
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := (U.smooth.neg.div_const (ε : ℝ)).exp
  have ha : Continuous a := continuous_const.mul hρ.continuous
  have hA : Continuous A := ha.smul continuous_const
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F K := hf.mul hρ.contDiffOn
  have hFL : MemLp F 2 (volume.restrict (D : Set X)) :=
    hF.continuousOn.memLp_restrict_of_subset_isCompact hK D.isOpen.measurableSet subset_closure 2
  obtain ⟨B, hB, hBb⟩ := exists_smooth_dirichlet_data_extension hD hb
  obtain ⟨b₁, hb₁, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) isOpen_univ (hB.of_le (by simp)).contDiffOn hK
    (show (D : Set X) ⊆ K from subset_closure) (subset_univ _)
  have hcoeff := memLp_energyIntegrand_of_continuousOn (mu := volume)
    (Omega := D) (b := 0) (c := 0) hK hA.continuousOn continuousOn_const continuousOn_const
  obtain ⟨c, hc, hlow⟩ := hK.exists_forall_le' ha.continuousOn
    (fun x _ => mul_pos hε (gibbsDensity_pos U.U ε x))
  obtain ⟨C, hupp⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hell : UniformlyEllipticOn (D : Set X) A c (max C c) :=
    uniformlyEllipticOn_smul_one _ a hc (le_max_right _ _) fun x hx =>
      ⟨hlow x (subset_closure hx), (le_abs_self (a x)).trans
        ((hupp x (subset_closure hx)).trans (le_max_left _ _))⟩
  let equation (w : W1p volume D 2) : Prop :=
    ∀ z : W1p0 volume D 2, energyFormH1 A 0 0 w (z : W1p volume D 2) =
      ∫ x in D, F x * W1p.value (z : W1p volume D 2) x
  have hsol : ∃! w : W1p volume D 2, w - b₁ ∈ w1p0Submodule volume D 2 ∧ equation w := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt U.dim_pos)
    simpa only [equation, Pi.zero_apply, inner_zero_left, integral_zero, zero_add] using
      hell.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded
        (f := F) (G := 0) (c := 0) (gamma := 0) hD.2.1
        (ha.aestronglyMeasurable.smul aestronglyMeasurable_const)
        aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hFL MemLp.zero b₁
  -- The weak equation on compactly supported tests extends by density to H¹₀.
  have hequation (w : W1p volume D 2) :
      equation w ↔ Poisson.IsWeakEllipticSolution D a F (W1p.value w) (W1p.gradient w) := by
    have htest (φ : 𝓓(D, ℝ)) :
        energyFormH1 A 0 0 w (W1p.ofTestFunctionₗ volume D 2 φ) =
          ∫ x in D, a x * ⟪W1p.gradient w x, gradient (φ : X → ℝ) x⟫ := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      apply integral_congr_ae
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_smul_one_apply]
      rfl
    have hforce (z : X → ℝ) : (∫ x in D, (hFL.toLp F) x * z x) = ∫ x in D, F x * z x :=
      integral_congr_ae (hFL.coeFn_toLp.mono fun x hx => congrArg (· * z x) hx)
    let hdense := forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      hcoeff (hFL.toLp F) w
    have hrhs (z : W1p0 volume D 2) : (∫ x in D, (hFL.toLp F) x * W1p.value z.val x) =
        ∫ x in D, F x * W1p.value z.val x := hforce _
    constructor
    · intro hw
      refine ⟨⟨W1p.hasWeakFDerivOn w, fun L _ hLD => ?_⟩, fun φ hφ hcφ hsφ => ?_⟩
      · have hμ := Measure.restrict_mono hLD (le_refl (volume : Measure X))
        exact ⟨(Lp.memLp (W1p.value w)).mono_measure hμ,
          (Lp.memLp (W1p.gradient w)).mono_measure hμ⟩
      · let ψ : 𝓓(D, ℝ) := ⟨φ, hφ, hcφ, hsφ⟩
        have hψ := hdense.mp (fun z => (hw z).trans (hrhs z).symm) ψ
        rw [htest, hforce] at hψ
        exact hψ
    · intro hw z
      refine ((hdense.mpr fun φ => ?_) z).trans (hrhs z)
      rw [htest, hforce]
      exact hw.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have hb₁b : W1p.value b₁ =ᵐ[volume.restrict (D : Set X)] b :=
    hb₁.trans (ae_restrict_of_forall_mem D.isOpen.measurableSet fun _ hx =>
      hBb (subset_closure hx))
  obtain ⟨F₀, hF₀, hF₀F⟩ := exists_smooth_dirichlet_data_extension hD hF
  have hup {k k₀ : X → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k₀) (he : EqOn k₀ k K) :
      Poisson.SmoothUpTo k D Γ := by
    intro _ _
    refine ⟨univ, isOpen_univ, mem_univ _, k₀, hk.contDiffOn, fun _ hx => he ?_⟩
    simpa only [K, closure_eq_self_union_frontier] using hx.2
  -- The same boundary regularity argument applies to every weak solution with the local data.
  have hregular (z : W1p volume D 2)
      (hz : Poisson.IsWeakEllipticSolution D a F (W1p.value z) (W1p.gradient z))
      (hzb : Poisson.HasLocalDirichletData D Γ (W1p.value z) b) :
      ∃ v : X → ℝ, v =ᵐ[volume.restrict (D : Set X)] W1p.value z ∧
        ContDiffOn ℝ (⊤ : ℕ∞) v D ∧ Poisson.SmoothUpTo v D Γ ∧ EqOn v b Γ := by
    exact scalar_gibbs_boundary_regularity hd D Γ Subset.rfl hD.2.2 (ε : ℝ) hε
      U.U F b (W1p.value z) (W1p.gradient z) U.smooth.contDiffOn (hF.mono subset_closure)
      (hup U.smooth (fun _ _ => rfl)) (hup hF₀ hF₀F) (hup hB hBb) hz hzb
  obtain ⟨w, ⟨hwzero, hweq⟩, huniq⟩ := hsol
  have hw := (hequation w).mp hweq
  have hwb : Poisson.HasLocalDirichletData D Γ (W1p.value w) b := by
    intro p _
    refine ⟨univ, isOpen_univ, mem_univ p, fun χ hχ hχc _ => ?_⟩
    obtain ⟨z, hz⟩ := W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc hwzero
    refine ⟨z, hz.trans ?_⟩
    filter_upwards [W1p.value_sub_ae w b₁, hb₁b] with x hx hy
    rw [hx, Pi.sub_apply, hy]
  obtain ⟨v, hvw, hv, hvup, hvbd⟩ := hregular w hw hwb
  refine ⟨w, ⟨hw, hwb⟩, ?_, v, hvw, hv, hvup, hvbd, ?_⟩
  · intro z hz
    obtain ⟨u, huz, hu, huup, hub⟩ := hregular z hz.1 hz.2
    have huc : ContinuousOn u K := by
      refine continuousOn_of_locally_continuousOn fun p hp => ?_
      by_cases hpD : p ∈ (D : Set X)
      · exact ⟨D, D.isOpen, hpD, hu.continuousOn.mono inter_subset_right⟩
      have hpΓ : p ∈ Γ := ⟨hp, D.isOpen.interior_eq.symm ▸ hpD⟩
      obtain ⟨O, hO, hpO, q, hq, heq⟩ := huup p hpΓ
      rw [← closure_eq_self_union_frontier] at heq
      exact ⟨O, hO, hpO, (hq.continuousOn.mono inter_subset_right).congr
        (fun _ hx => (heq ⟨hx.2, hx.1⟩).symm)⟩
    obtain ⟨T, hT, hker, -, -⟩ := smooth_trace_zero_iff_and_extend hd D hD
    refine huniq z ⟨(hker z b₁).mp ?_, (hequation z).mpr hz.1⟩
    rw [map_sub, sub_eq_zero]
    apply Lp.ext
    filter_upwards [hT z u huc huz.symm, hT b₁ b hb.continuousOn hb₁b,
      ae_restrict_mem isClosed_frontier.measurableSet] with x hx hy hxΓ
    rw [hx, hy, hub hxΓ]
  · obtain ⟨_, _, _, _, _, _, hclassical⟩ :=
      scalar_gibbs_interior_estimate hd D U.U U.smooth.contDiffOn (ε : ℝ) hε ∅
        isCompact_empty (empty_subset _) 0
    obtain ⟨q, hqw, hq, hqeq, -⟩ :=
      hclassical F (W1p.value w) (W1p.gradient w) (hF.mono subset_closure) hw
    have hvq : EqOn v q D := Measure.eqOn_open_of_ae_eq
      (hvw.trans hqw.symm) D.isOpen hv.continuousOn hq.continuousOn
    intro x hx
    have he := hvq.eventuallyEq_of_mem (D.isOpen.mem_nhds hx)
    rw [gibbsGenerator, (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, he.gradient_eq]
    -- The weight derivative is the calculation from
    -- Poisson.gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator for arbitrary smooth U.
    have hU := (U.smooth.differentiable (by simp) x).hasFDerivAt
    have had : HasFDerivAt a
        ((ε : ℝ) • (ρ x • ((ε : ℝ)⁻¹ • -fderiv ℝ U.U x))) x := by
      simpa only [a, ρ, gibbsDensity, div_eq_mul_inv, Pi.neg_apply] using
        ((hU.neg.mul_const (ε : ℝ)⁻¹).exp).const_mul (ε : ℝ)
    have hDa : fderiv ℝ a x = -(ρ x) • fderiv ℝ U.U x := by
      rw [had.fderiv]
      ext y
      simp only [smul_apply, neg_apply, smul_eq_mul]
      field_simp [hε.ne']
    have hga : gradient a x = -(ρ x) • gradient U.U x := by
      rw [gradient, hDa, map_smul]
      rfl
    have hqeq' := hqeq x hx
    change -(a x * Δ q x + ⟪gradient a x, gradient q x⟫) = F x at hqeq'
    rw [hga, real_inner_smul_left] at hqeq'
    apply mul_right_cancel₀ (gibbsDensity_pos U.U ε x).ne'
    dsimp only [a, F] at hqeq' ⊢
    linarith only [hqeq', show
      -((ε : ℝ) * Δ q x - ⟪gradient U.U x, gradient q x⟫) * ρ x =
        -((ε : ℝ) * ρ x * Δ q x + -ρ x * ⟪gradient U.U x, gradient q x⟫) by ring]

end EyringKramer.Multiwell.Analytic

end
