/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Multiwell.Comparison.AnchorEstimate
import EyringKramer.Multiwell.Comparison.CollarIncidence
import EyringKramer.Multiwell.Comparison.Orientation
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Comparison.TargetSeparation
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.Collar
import EyringKramer.Multiwell.LocalSaddle.ResidualCoercivity
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Multiwell.Comparison.CapacityUpper
import EyringKramer.Multiwell.Comparison.References
import EyringKramer.Multiwell.Comparison.Trial
import EyringKramer.Multiwell.Comparison.Labels
import EyringKramer.Multiwell.Comparison.TrialEstimates
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.Network.Committor
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization

/-! # Estimates on the cutoff support in the local pairing -/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

/-- On the high-potential cutoff support, the Gibbs density bounds the squared error. -/
theorem local_pairing_high_potential {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : LocalSaddle.IsBoxCutoff N χ) (α : ℝ) :
    let S := tsupport (gradient χ) ∩ {x | L.H - α ≤ U.U x}
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Ioc (0 : ℝ) 1) (q Qe : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ᵐ x ∂volume.restrict S, q x ∈ Icc (0 : ℝ) 1) →
      (∀ᵐ x ∂volume.restrict S, Qe x ∈ Icc (0 : ℝ) 1) →
      AEStronglyMeasurable q ((gibbs U.U ε).restrict S) →
      AEStronglyMeasurable Qe ((gibbs U.U ε).restrict S) →
      (∫ x in S, |q x - Qe x| ^ 2 ∂(gibbs U.U ε)) ≤ C * Real.exp (-(L.H - α) / ε) := by
  intro S
  have hS : IsCompact S :=
    (hχ.2.2.2.1.gradient).inter_right (isClosed_le continuous_const U.smooth.continuous)
  refine ⟨1 + volume.real S, add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg, ?_⟩
  intro ε q Qe hq hQe _ _
  rw [gibbs_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
    (f := fun x => ENNReal.ofReal (gibbsDensity U.U ε x))
    (ENNReal.measurable_ofReal.comp (continuous_gibbsDensity U.smooth.continuous ε).measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hS.measurableSet]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos _ _ _).le, smul_eq_mul]
  calc
    _ ≤ ‖∫ x in S, gibbsDensity U.U ε x * |q x - Qe x| ^ 2‖ := Real.le_norm_self _
    _ ≤ Real.exp (-(L.H - α) / ε) * volume.real S := by
      apply norm_setIntegral_le_of_norm_le_const_ae hS.measure_lt_top
      filter_upwards [hq, hQe, ae_restrict_mem hS.measurableSet] with x hxq hxQe hx
      have hsq : |q x - Qe x| ^ 2 ≤ 1 := by
        simpa only [Real.dist_eq, one_pow] using
          (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (Real.dist_le_of_mem_Icc_01 hxq hxQe)
      have hρ : gibbsDensity U.U ε x ≤ Real.exp (-(L.H - α) / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.2) ε.property.1.le)
      rw [Real.norm_of_nonneg (mul_nonneg (gibbsDensity_pos _ _ _).le (sq_nonneg _))]
      simpa only [mul_one] using mul_le_mul hρ hsq (sq_nonneg _) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _)

private theorem low_pairing_geometry {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} {h : ℝ}
    (N : SaddleNeighborhoods A h) (e : ↥G.E)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : LocalSaddle.IsBoxCutoff (N.box e.val) χ)
    (α : ℝ) (hα : 0 < α) (b : Bool) :
    let sgn : ℝ := if b then 1 else -1
    let v : ↥G.V := if b then ⟨G.head e.val, (G.endpoints_mem _ e.property).2⟩
      else ⟨G.tail e.val, (G.endpoints_mem _ e.property).1⟩
    let K := (tsupport (gradient χ) ∩ {x | U.U x ≤ L.H - α}) ∩
      {x | 0 ≤ sgn * (G.orientation e.val).val * ⟪x - e.val.val, e.val.axis⟫}
    IsCompact K ∧ K ⊆ v.val ∧ K ⊆ {x | N.s ≤ U.U x} ∧
      K ⊆ LocalSaddle.collar (N.box e.val) := by
  intro sgn v K
  have hS : tsupport (gradient χ) ⊆ tsupport χ :=
    (tsupport_comp_subset (g := InnerProductSpace.toDual ℝ _ |>.symm) (map_zero _) _).trans
      (tsupport_fderiv_subset ℝ)
  have hside : Continuous (fun x =>
      sgn * (G.orientation e.val).val * ⟪x - e.val.val, e.val.axis⟫) := by fun_prop
  have hK : IsCompact K :=
    ((hχ.2.2.2.1.gradient).inter_right
      (isClosed_le U.smooth.continuous continuous_const)).inter_right
      (isClosed_le continuous_const hside)
  have hdom : K ⊆ (N.box e.val).domain := fun x hx => hχ.2.2.1 (hS hx.1.1)
  refine ⟨hK, ?_, fun x hx =>
    show N.s ≤ U.U x from (N.above_level e.val (subset_closure (hdom hx))).le, ?_⟩
  · intro x hx
    have hU : U.U x < L.H := lt_of_le_of_lt hx.1.2 (sub_lt_self _ hα)
    have hi := mem_incident_piece_of_mem_cutoffDerivSupport N G e.val χ hχ x hx.1.1 hU.le
    cases b
    · change x ∈ G.tail e.val
      have hs : (G.orientation e.val).val * ⟪x - e.val.val, e.val.axis⟫ ≤ 0 := by
        simpa only [sgn, Bool.false_eq_true, ite_false, neg_one_mul, neg_mul,
          neg_nonneg, Set.mem_ofPred_eq, one_mul] using hx.2
      rcases hi.2.1 with hneg | hpos
      · exact (hi.2.2 hU).1 hneg.1
      · exact False.elim (not_lt_of_ge hs hpos.1)
    · change x ∈ G.head e.val
      have hs : 0 ≤ (G.orientation e.val).val * ⟪x - e.val.val, e.val.axis⟫ := by
        simpa only [sgn, ite_true, one_mul, Set.mem_ofPred_eq] using hx.2
      rcases hi.2.1 with hneg | hpos
      · exact False.elim (not_lt_of_ge hs hneg.1)
      · exact (hi.2.2 hU).2 hpos.1
  · intro x hx
    have hU : U.U x < L.H := lt_of_le_of_lt hx.1.2 (sub_lt_self _ hα)
    have hi := mem_incident_piece_of_mem_cutoffDerivSupport N G e.val χ hχ x hx.1.1 hU.le
    have hcut : x ∈ cutSublevel N := hi.2.1.elim (fun h => h.2.1) (fun h => h.2.1)
    refine ⟨hdom hx, ?_⟩
    change (N.box e.val).r ≤ (saddleQuadratics e.val x).1 ∨
      (N.box e.val).r / 4 ≤ (saddleQuadratics e.val x).2
    by_contra hn
    push Not at hn
    exact hcut.2 (mem_iUnion.mpr ⟨e.val, hn⟩)


/-- The anchor estimate and the saddle collar bound control each low-potential half. -/
theorem local_pairing_low_potential {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (hminRef : ∀ v (m : ClusterMinimum A v.val), U.U (ref v).val.val ≤ U.U m.val.val)
    (_hstart : (ref P.u.val).val = P.m)
    (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Ioc (0 : ℝ) 1 → ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : Ioc (0 : ℝ) 1 → ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hw : ∀ ε (e : ↥G.E), LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧
      IsSaddleConductance (N.box e.val) ε (k ε e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) = k ε e)
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε)) :
    let qz := fun ε (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let _gz := fun ε (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x
    ∃ σ : ℝ, 0 < σ ∧ ∀ η : ℝ, 0 < η →
      ∀ (Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η) (α : ℝ), 0 < α → α < L.H - N.s →
      ∃ C : ℝ, 0 < C ∧ ∀ (e : ↥G.E) (ε : Ioc (0 : ℝ) 1),
        let z := e.val
        let c := fun v : ↥G.V => referenceMean ((Q v).cube.set) (q ε)
        let Qe := localInterpolation G c z (qz ε e)
        ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
          (∫ x in (tsupport (gradient (χ z)) ∩ {x | U.U x ≤ L.H - α}) ∩
            {x | 0 ≤ sgn * (G.orientation z).val * ⟪x - z.val, z.axis⟫},
            |q ε x - Qe x| ^ 2 ∂gibbs U.U ε) ≤
            C / (ε : ℝ) * Real.exp (η / ε) * gibbsEnergy U.U ε (gq ε) (gq ε) +
              C * Real.exp (-(L.H + σ) / ε) := by
  classical
  intro qz gz
  choose D τ hD hτ hcollar using fun e : ↥G.E =>
    LocalSaddle.collar_estimate (N.box e.val)
  let rates := insert 1 (Finset.univ.image τ)
  have hrates : rates.Nonempty := Finset.insert_nonempty _ _
  let σ := rates.min' hrates
  have hσ : 0 < σ := by
    change 0 < rates.min' hrates
    have hm := rates.min'_mem hrates
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm.symm ▸ zero_lt_one
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
      exact he ▸ hτ e
  have hστ (e : ↥G.E) : σ ≤ τ e :=
    rates.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ e)))
  refine ⟨σ, hσ, ?_⟩
  intro η hη Q α hα _hα
  let v (e : ↥G.E) (b : Bool) : ↥G.V :=
    if b then ⟨G.head e.val, (G.endpoints_mem _ e.property).2⟩
    else ⟨G.tail e.val, (G.endpoints_mem _ e.property).1⟩
  let K (e : ↥G.E) (b : Bool) :=
    (tsupport (gradient (χ e.val)) ∩ {x | U.U x ≤ L.H - α}) ∩
      {x | 0 ≤ (if b then (1 : ℝ) else -1) * (G.orientation e.val).val *
        ⟪x - e.val.val, e.val.axis⟫}
  have hgeom (e : ↥G.E) (b : Bool) := low_pairing_geometry N e (χ e.val) (hχ e.val) α hα b
  choose B hB hanchor using fun e b =>
    reference_mean_weighted_l2 P N (v e b) (ref (v e b)) (hminRef (v e b))
      η hη (Q (v e b)) (K e b) (hgeom e b).1 (hgeom e b).2.1
  let C := 1 + 2 * (∑ e : ↥G.E, (B e false + B e true + D e))
  have hsum : 0 ≤ ∑ e : ↥G.E, (B e false + B e true + D e) :=
    Finset.sum_nonneg fun e _ =>
      add_nonneg (add_nonneg (hB e false).le (hB e true).le) (hD e).le
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBC (e : ↥G.E) (b : Bool) : 2 * B e b ≤ C := by
    have he := Finset.single_le_sum (fun e _ =>
      add_nonneg (add_nonneg (hB e false).le (hB e true).le) (hD e).le) (Finset.mem_univ e)
    have hb : B e b ≤ B e false + B e true + D e := by
      cases b <;> linarith only [hB e false, hB e true, hD e]
    dsimp only [C]
    linarith only [he, hb]
  have hDC (e : ↥G.E) : 2 * D e ≤ C := by
    have he := Finset.single_le_sum (fun e _ =>
      add_nonneg (add_nonneg (hB e false).le (hB e true).le) (hD e).le) (Finset.mem_univ e)
    dsimp only [C]
    linarith only [he, hB e false, hB e true]
  refine ⟨C, hC, ?_⟩
  intro e ε z c Qe
  have hweak := (hq ε).1.1.1
  have hqLp := (hq ε).1.1.2.1
  have hgLp := (hq ε).1.1.2.2
  have hlocal (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S) :
      MemLp (q ε) 2 (volume.restrict S) :=
    memLp_restrict_of_memLp_withDensity hS
      (continuous_gibbsDensity U.smooth.continuous ε).continuousOn
      (fun x _ => gibbsDensity_pos U.U ε x) hqLp
  have hdisj := Geometry.starting_ball_disjoint_absorbingSet P
  have hbounds := Analytic.committor_ae_mem_unit_interval U P.m.val (A.radius P.m)
    (A.radius_pos P.m) (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P)
    hdisj ε (q ε) (gq ε) (hq ε)
  have hc (a : ↥G.V) : c a ∈ Icc (0 : ℝ) 1 := by
    have hmean : c a = ⨍ x in (Q a).cube.set, q ε x := by
      change referenceMean (Q a).cube.set (q ε) = _
      rw [setAverage_eq, referenceMean, measureReal_def, smul_eq_mul]
    rw [hmean]
    refine ⟨average_nonneg_of_ae
      ((hbounds.mono fun _ hx => hx.1).filter_mono ae_restrict_le), ?_⟩
    have hn := TauCeti.norm_setAverage_le_of_norm_le_const_ae'
      (μ := volume) (s := (Q a).cube.set) (f := q ε) zero_le_one
      (hbounds.mono fun x hx _ => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
    exact (le_abs_self _).trans hn
  have hdiff : |clusterDifference G c z| ≤ 1 := by
    have ht := hc ⟨G.tail e.val, (G.endpoints_mem _ e.property).1⟩
    have hh := hc ⟨G.head e.val, (G.endpoints_mem _ e.property).2⟩
    rw [clusterDifference]
    simp only [z, clusterValue, (G.endpoints_mem _ e.property).1,
      (G.endpoints_mem _ e.property).2, dite_true]
    exact abs_le.mpr ⟨by linarith only [hh.1, ht.2], by linarith only [hh.2, ht.1]⟩
  have hcoeff : |clusterDifference G c z * (G.orientation z).val| ≤ 1 := by
    rcases (G.orientation z).property with hs | hs <;>
      simpa only [hs, mul_one, mul_neg_one, abs_neg] using hdiff
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class (N.box z)
  have hmin := ((hconductance ε (k ε e)).mp (hw ε e).2.1).2
  have hmin' := fun a g ha => (hw ε e).2.2.trans_le (hmin a g ha)
  have hcol := hcollar e ε (w ε e) (gw ε e) (hw ε e).1 hmin'
  have hcol' : (∫ x in LocalSaddle.collar (N.box z), |w ε e x| ^ 2 ∂gibbs U.U ε) ≤
      D e * Real.exp (-(L.H + σ) / ε) := by
    have hnonneg : 0 ≤ gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box z))
        (gz ε e) (gz ε e) := by
      unfold gibbsEnergyOn
      exact mul_nonneg ε.property.1.le
        (integral_nonneg fun x => real_inner_self_nonneg)
    have hexp : Real.exp (-(L.H + τ e) / ε) ≤ Real.exp (-(L.H + σ) / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add le_rfl (hστ e))) ε.property.1.le)
    exact (le_add_of_nonneg_right hnonneg).trans
      (hcol.trans (mul_le_mul_of_nonneg_left hexp (hD e).le))
  obtain ⟨_, _, hweighted⟩ := LocalSaddle.variation_all_minima_coercivity
    (N.box z) A (N.avoids_balls z) η hη
  have hwLp := (hweighted ε (w ε e) (gw ε e) (hw ε e).1).1.1.2.1
  have hsidebound (b : Bool) :
      (∫ x in K e b, |q ε x - Qe x| ^ 2 ∂gibbs U.U ε) ≤
        C / (ε : ℝ) * Real.exp (η / ε) * gibbsEnergy U.U ε (gq ε) (gq ε) +
          C * Real.exp (-(L.H + σ) / ε) := by
    let μ := gibbs U.U ε
    let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
    have hK := (hgeom e b).1
    let : IsFiniteMeasure (μ.restrict (K e b)) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hdev := (hqLp.restrict (K e b)).sub (memLp_const (c (v e b)))
    have hdevI : IntegrableOn (fun x => (q ε x - c (v e b)) ^ 2) (K e b) μ :=
      hdev.integrable_sq
    have hwI : IntegrableOn (fun x => (w ε e x) ^ 2) (K e b) μ :=
      (hwLp.restrict (K e b)).integrable_sq
    have hi := (hdevI.const_mul 2).add (hwI.const_mul 2)
    have hpoint (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K e b) :
        |q ε x - Qe x| ^ 2 ≤ 2 * (q ε x - c (v e b)) ^ 2 + 2 * (w ε e x) ^ 2 := by
      have hU : U.U x < L.H := lt_of_le_of_lt hx.1.2 (sub_lt_self _ hα)
      have hinc := mem_incident_piece_of_mem_cutoffDerivSupport N G z (χ z) (hχ z)
        x hx.1.1 hU.le
      have hend := (oriented_interpolation_energy z (N.box z) c ε (w ε e)
        (gw ε e) (k ε e) (hw ε e)).2.1 x hinc.1
      have hlift : localInterpolation G c z (LocalSaddle.lifting (N.box z)) x =
          c (v e b) := by
        cases b
        · have hs : (G.orientation z).val * ⟪x - z.val, z.axis⟫ < 0 := by
            rcases hinc.2.1 with hn | hp
            · exact hn.1
            · have hx' : (G.orientation z).val * ⟪x - z.val, z.axis⟫ ≤ 0 := by
                simpa only [K, Bool.false_eq_true, ite_false, neg_one_mul, neg_mul,
                  neg_nonneg, Set.mem_ofPred_eq, one_mul] using hx.2
              exact False.elim (not_lt_of_ge hx' hp.1)
          rw [hend.1 hs]
          simp only [z, clusterValue, (G.endpoints_mem _ e.property).1, dite_true, v,
            Bool.false_eq_true, ite_false]
        · have hs : 0 < (G.orientation z).val * ⟪x - z.val, z.axis⟫ := by
            rcases hinc.2.1 with hn | hp
            · have hx' : 0 ≤ (G.orientation z).val * ⟪x - z.val, z.axis⟫ := by
                simpa only [K, z, ite_true, one_mul, Set.mem_ofPred_eq] using hx.2
              exact False.elim (not_lt_of_ge hx' hn.1)
            · exact hp.1
          rw [hend.2 hs]
          simp only [z, clusterValue, (G.endpoints_mem _ e.property).2, dite_true, v, ite_true]
      have hQ : Qe x = c (v e b) +
          (clusterDifference G c z * (G.orientation z).val) * w ε e x := by
        rw [← hlift]
        dsimp only [Qe, localInterpolation, qz, orientProfile]
        rcases (G.orientation z).property with hs | hs <;>
          simp only [hs, ite_true, show (-1 : ℝ) ≠ 1 by norm_num, ite_false] <;> ring
      have hwbound : ((clusterDifference G c z * (G.orientation z).val) * w ε e x) ^ 2 ≤
          (w ε e x) ^ 2 := by
        simpa only [one_mul, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (show
            |(clusterDifference G c z * (G.orientation z).val) * w ε e x| ≤ |w ε e x| by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans_eq (one_mul _)) 2
      rw [hQ, sq_abs]
      nlinarith only [sq_nonneg ((q ε x - c (v e b)) +
        (clusterDifference G c z * (G.orientation z).val) * w ε e x), hwbound]
    have hsplit : (∫ x in K e b, |q ε x - Qe x| ^ 2 ∂μ) ≤
        2 * (∫ x in K e b, (q ε x - c (v e b)) ^ 2 ∂μ) +
          2 * (∫ x in K e b, (w ε e x) ^ 2 ∂μ) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (hdevI.const_mul 2) (hwI.const_mul 2)]
      exact integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hi
        ((ae_restrict_mem hK.measurableSet).mono fun x hx => hpoint x hx)
    have hanchor' := hanchor e b ε (q ε) (gq ε) hweak hlocal hgLp
    have hclimb : anchorClimb N (v e b) (ref (v e b)) (K e b) = 0 := by
      exact ite_eq_left (show K e b ⊆ {x | N.s ≤ U.U x} from (hgeom e b).2.2.1)
    rw [hclimb, zero_add] at hanchor'
    have hwint : (∫ x in K e b, (w ε e x) ^ 2 ∂μ) ≤
        D e * Real.exp (-(L.H + σ) / ε) := by
      apply le_trans ?_ hcol'
      simp only [sq_abs]
      exact setIntegral_mono_set hwLp.integrable_sq.integrableOn
        (ae_of_all _ fun x => sq_nonneg _) (hgeom e b).2.2.2.eventuallySubset
    have hE : 0 ≤ gibbsEnergy U.U ε (gq ε) (gq ε) := by
      unfold gibbsEnergy
      exact mul_nonneg ε.property.1.le (integral_nonneg fun x => real_inner_self_nonneg)
    simp only [sq_abs] at hanchor'
    calc
      _ ≤ 2 * (B e b / (ε : ℝ) * Real.exp (η / ε) *
          gibbsEnergy U.U ε (gq ε) (gq ε)) +
          2 * (D e * Real.exp (-(L.H + σ) / ε)) :=
        hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hanchor' (by norm_num))
          (mul_le_mul_of_nonneg_left hwint (by norm_num)))
      _ = (2 * B e b) / (ε : ℝ) * Real.exp (η / ε) *
          gibbsEnergy U.U ε (gq ε) (gq ε) +
          (2 * D e) * Real.exp (-(L.H + σ) / ε) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hBC e b) ε.property.1.le) (Real.exp_nonneg _)) hE)
        (mul_le_mul_of_nonneg_right (hDC e) (Real.exp_nonneg _))
  intro sgn hsgn
  rcases hsgn with rfl | rfl
  · exact hsidebound true
  · exact hsidebound false

private theorem cross_error_cauchy_schwarz {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (N : SaddleBox z)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : LocalSaddle.IsBoxCutoff N χ)
    (ε : Ioc (0 : ℝ) 1) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 ((gibbs U.U ε).restrict (tsupport (gradient χ))))
    (hu : MemLp u 2 ((gibbs U.U ε).restrict N.domain)) (M : ℝ)
    (hM : ∀ x, ‖gradient χ x‖ ≤ M) :
    ((ε : ℝ) * ∫ x in N.domain, f x * ⟪u x, gradient χ x⟫ ∂gibbs U.U ε) ^ 2 ≤
      (ε : ℝ) * M ^ 2 * (∫ x in tsupport (gradient χ), |f x| ^ 2 ∂gibbs U.U ε) *
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar N) u u := by
  let S := tsupport (gradient χ)
  let μ := (gibbs U.U ε).restrict S
  have hSC := cutoff_gradient_support N χ hχ
  have hSD : S ⊆ N.domain := hSC.trans inter_subset_left
  have huS : MemLp u 2 μ := hu.mono_measure (Measure.restrict_mono hSD le_rfl)
  have hgrad : MemLp (gradient χ) ⊤ μ :=
    ((hχ.1.of_le (by simp) : ContDiff ℝ 1 χ).continuous_gradient one_ne_zero
      ).memLp_top_of_hasCompactSupport hχ.2.2.2.1.gradient μ
  have hfg : MemLp (fun x => f x • gradient χ x) 2 μ := hf.smul hgrad
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ
    (fun x => f x • gradient χ x) u hfg huS).2
  have hrewrite : (∫ x in N.domain, f x * ⟪u x, gradient χ x⟫ ∂gibbs U.U ε) =
      ∫ x, ⟪f x • gradient χ x, u x⟫ ∂μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (LocalSaddle.affine_trace_class N).1.measurableSet hSD]
    · apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change f x * ⟪u x, gradient χ x⟫ = ⟪f x • gradient χ x, u x⟫
        rw [real_inner_smul_left, real_inner_comm]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx.2, inner_zero_right, mul_zero]
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    ((abs_integral_le_integral_abs (f := fun x => ⟪f x • gradient χ x, u x⟫)).trans hcs) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  have hfint : (∫ x, ‖f x • gradient χ x‖ ^ 2 ∂μ) ≤
      M ^ 2 * ∫ x, |f x| ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hfg.norm.integrable_sq (hf.norm.integrable_sq.const_mul _)
    intro x
    change ‖f x • gradient χ x‖ ^ 2 ≤ M ^ 2 * ‖f x‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm (M ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
  have huint : (ε : ℝ) * (∫ x, ‖u x‖ ^ 2 ∂μ) ≤
      gibbsEnergyOn U.U ε (LocalSaddle.innerCollar N) u u := by
    simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
    apply mul_le_mul_of_nonneg_left _ ε.property.1.le
    exact setIntegral_mono_set (hu.norm.integrable_sq.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl))
      (ae_of_all _ fun _ => sq_nonneg _)
      hSC.eventuallySubset
  rw [hrewrite, mul_pow]
  calc
    _ ≤ (ε : ℝ) ^ 2 * ((M ^ 2 * ∫ x, |f x| ^ 2 ∂μ) * ∫ x, ‖u x‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left
        (hsq.trans (mul_le_mul_of_nonneg_right hfint
          (integral_nonneg fun _ => sq_nonneg _))) (sq_nonneg _)
    _ = ((ε : ℝ) * M ^ 2 * ∫ x, |f x| ^ 2 ∂μ) *
        ((ε : ℝ) * ∫ x, ‖u x‖ ^ 2 ∂μ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left huint
      (mul_nonneg (mul_nonneg ε.property.1.le (sq_nonneg _))
        (integral_nonneg fun _ => sq_nonneg _))

private theorem cross_error_exponential_reduction (d : ℕ) (H σ η α : ℝ)
    (hσ : 0 < σ) (hη : η < σ / 4) (hα : α < σ / 4) :
    ∃ B > 0, ∀ ε : Ioc (0 : ℝ) 1,
      Real.sqrt (ε : ℝ) * Real.exp (-(H + (σ - α) / 2) / ε) +
        (ε : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-(H + (σ - η) / 2) / ε) +
        Real.sqrt (ε : ℝ) * Real.exp (-(H + σ) / ε) ≤
          B * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-H / ε)) *
            Real.exp (-(σ / 8) / ε) := by
  obtain ⟨B, hB, hbound⟩ := Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2)
    (by positivity) (σ / 8) (by positivity)
  refine ⟨3 * B, mul_pos (by norm_num) hB, fun ε => ?_⟩
  have hroot : Real.sqrt (ε : ℝ) ≤ 1 :=
    (Real.sqrt_le_one).2 ε.property.2
  have hpow : (ε : ℝ) ^ ((d : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one ε.property.1.le ε.property.2 (by positivity)
  have he (t : ℝ) (ht : σ / 4 ≤ t) :
      Real.exp (-(H + t) / ε) ≤ Real.exp (-(H + σ / 4) / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (add_le_add le_rfl ht)) ε.property.1.le)
  have hsum :
      Real.sqrt (ε : ℝ) * Real.exp (-(H + (σ - α) / 2) / ε) +
        (ε : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-(H + (σ - η) / 2) / ε) +
        Real.sqrt (ε : ℝ) * Real.exp (-(H + σ) / ε) ≤
          3 * Real.exp (-(H + σ / 4) / ε) := by
    have h₁ := (mul_le_of_le_one_left (Real.exp_nonneg _) hroot).trans
      (he ((σ - α) / 2) (by linarith only [hα, hσ]))
    have h₂ := (mul_le_of_le_one_left (Real.exp_nonneg _) hpow).trans
      (he ((σ - η) / 2) (by linarith only [hη, hσ]))
    have h₃ := (mul_le_of_le_one_left (Real.exp_nonneg _) hroot).trans
      (he σ (by linarith only [hσ]))
    linarith only [h₁, h₂, h₃]
  have hloss := (hbound ε).2 (H + σ / 4) (H + σ / 8) (by ring)
  have hcancel : (ε : ℝ) ^ ((d : ℝ) / 2) * (ε : ℝ) ^ (-((d : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add ε.property.1, add_neg_cancel, Real.rpow_zero]
  have hfinal := mul_le_mul_of_nonneg_left hloss
    (Real.rpow_nonneg ε.property.1.le ((d : ℝ) / 2))
  have hexp : Real.exp (-(H + σ / 8) / ε) =
      Real.exp (-H / ε) * Real.exp (-(σ / 8) / ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hcancel, one_mul, hexp] at hfinal
  calc
    _ ≤ 3 * Real.exp (-(H + σ / 4) / ε) := hsum
    _ ≤ 3 * ((ε : ℝ) ^ ((d : ℝ) / 2) *
        (B * (Real.exp (-H / ε) * Real.exp (-(σ / 8) / ε)))) :=
      mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _ = _ := by ring

/-- The cutoff cross term has the three source rates and an exponential network-scale bound. -/
theorem local_pairing_cross_error {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (hminRef : ∀ v (m : ClusterMinimum A v.val), U.U (ref v).val.val ≤ U.U m.val.val)
    (hstart : (ref P.u.val).val = P.m)
    (χ : HeightSaddle L → EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Ioc (0 : ℝ) 1 → ↥G.E → EuclideanSpace ℝ (Fin d) → ℝ)
    (gw : Ioc (0 : ℝ) 1 → ↥G.E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hw : ∀ ε (e : ↥G.E), LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧
      IsSaddleConductance (N.box e.val) ε (k ε e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) = k ε e)
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε)) :
    let qz := fun ε (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let gz := fun ε (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x
    ∃ σ : ℝ, 0 < σ ∧ ∀ η : ℝ, 0 < η → η < σ / 4 →
      ∀ (Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η) (α : ℝ),
        0 < α → α < min (σ / 4) (L.H - N.s) →
        ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ e : ↥G.E,
            let z := e.val
            let c := fun v : ↥G.V => referenceMean ((Q v).cube.set) (q ε)
            let Qe := localInterpolation G c z (qz ε e)
            let u := fun x => orientGradient G z (gz ε e x)
            let R := (ε : ℝ) * ∫ x in (N.box z).domain,
              (q ε x - Qe x) * ⟪u x, gradient (χ z) x⟫ ∂gibbs U.U ε
            |R| ≤ C * (Real.sqrt (ε : ℝ) * Real.exp (-(L.H + (σ - α) / 2) / ε) +
              (ε : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-(L.H + (σ - η) / 2) / ε) +
              Real.sqrt (ε : ℝ) * Real.exp (-(L.H + σ) / ε)) ∧
            |R| ≤ C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) *
              Real.exp (-δ / ε) := by
  classical
  intro qz gz
  obtain ⟨τ, hτ, hlow⟩ :=
    local_pairing_low_potential P N ref hminRef hstart χ hχ w gw k hw q gq hq
  choose D ρ hD hρ hcollar using fun e : ↥G.E =>
    LocalSaddle.collar_estimate (N.box e.val)
  let rates := insert τ (Finset.univ.image ρ)
  have hrates : rates.Nonempty := Finset.insert_nonempty _ _
  let σ := rates.min' hrates
  have hσ : 0 < σ := by
    change 0 < rates.min' hrates
    rcases Finset.mem_insert.mp (rates.min'_mem hrates) with heq | hm
    · exact heq.symm ▸ hτ
    · obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
      exact heq ▸ hρ e
  have hστ : σ ≤ τ := rates.min'_le _ (Finset.mem_insert_self _ _)
  have hσρ (e : ↥G.E) : σ ≤ ρ e := rates.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ρ (Finset.mem_univ e)))
  refine ⟨σ, hσ, ?_⟩
  intro η hη hησ Q α hα hασ
  obtain ⟨B, hB, hlow⟩ := hlow η hη Q α hα (lt_of_lt_of_le hασ (min_le_right _ _))
  choose T hT hhigh using fun e : ↥G.E =>
    local_pairing_high_potential (N.box e.val) (χ e.val) (hχ e.val) α
  have hχc (e : ↥G.E) : Continuous (gradient (χ e.val)) :=
    ((hχ e.val).1.of_le (by simp) : ContDiff ℝ 1 (χ e.val)).continuous_gradient one_ne_zero
  choose M hM using fun e : ↥G.E =>
    (hχ e.val).2.2.2.1.gradient.exists_bound_of_continuous (hχc e)
  choose cstar hcstar using fun ε : Ioc (0 : ℝ) 1 =>
    Network.exists_unique_network_committor G P.D P.targets_subset P.targets_nonempty P.u
      (k ε) (fun e => LocalSaddle.saddle_conductance_pos (N.box e.val) ε (k ε e) (hw ε e).2.1)
  obtain ⟨F, _, ε₀, hF, _, hε₀, hcapacity⟩ :=
    capacity_le_network_capacity P N k (fun ε e => (hw ε e).2.1) q gq hq cstar
      (fun ε => (hcstar ε).1) (fun ε => (hcstar ε).2.1)
  let J := 1 + ∑ e : ↥G.E, (M e ^ 2 * D e * (T e + 2 * B * F + 2 * B))
  have hcost (e : ↥G.E) :
      0 ≤ M e ^ 2 * D e * (T e + 2 * B * F + 2 * B) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hD e).le)
      (add_nonneg (add_nonneg (hT e).le (by positivity)) (by positivity))
  have hJ : 0 < J := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun e _ => hcost e)
  have hcoef (e : ↥G.E) :
      M e ^ 2 * D e * (T e + 2 * B * F + 2 * B) ≤ J := by
    exact (Finset.single_le_sum (fun e _ => hcost e) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Z, hZ, hreduce⟩ := cross_error_exponential_reduction d L.H σ η α hσ hησ
    (lt_of_lt_of_le hασ (min_le_left _ _))
  let C := (1 + Real.sqrt J) * (1 + Z)
  have hC : 0 < C := mul_pos (by positivity) (by positivity)
  refine ⟨C, σ / 8, ε₀, hC, by positivity, hε₀, ?_⟩
  intro ε hε e z c Qe u R
  let μ := gibbs U.U ε
  let S := tsupport (gradient (χ z))
  let Sₕ := S ∩ {x | L.H - α ≤ U.U x}
  let Sₗ := S ∩ {x | U.U x ≤ L.H - α}
  let K (sgn : ℝ) := Sₗ ∩ {x | 0 ≤ sgn * (G.orientation z).val * ⟪x - z.val, z.axis⟫}
  let f := fun x => q ε x - Qe x
  let I := ∫ x in S, |f x| ^ 2 ∂μ
  let E := gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box z)) u u
  have hS : IsCompact S := (hχ z).2.2.2.1.gradient
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨_, _, hweighted⟩ := LocalSaddle.variation_all_minima_coercivity
    (N.box z) A (N.avoids_balls z) η hη
  have hwLp := (hweighted ε (w ε e) (gw ε e) (hw ε e).1).1.1.2.1
  have hgwLp := (hweighted ε (w ε e) (gw ε e) (hw ε e).1).1.1.2.2
  have hlift : ContDiff ℝ 1 (LocalSaddle.lifting (N.box z)) :=
    LocalSaddle.lifting_contDiff_one (N.box z)
  have hliftS : MemLp (LocalSaddle.lifting (N.box z)) 2 (μ.restrict S) :=
    hlift.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hS hS.measurableSet Subset.rfl 2
  have hqzS : MemLp (qz ε e) 2 (μ.restrict S) := hliftS.add (hwLp.restrict S)
  have hQeS : MemLp Qe 2 (μ.restrict S) := by
    change MemLp (fun x => clusterValue G c (G.tail z) +
      clusterDifference G c z * orientProfile G z (qz ε e x)) 2 (μ.restrict S)
    by_cases hs : (G.orientation z).val = 1
    · simpa only [orientProfile, hs, ite_true, Pi.add_def] using
        (memLp_const (clusterValue G c (G.tail z))).add
          (hqzS.const_mul (clusterDifference G c z))
    · simpa only [orientProfile, hs, ite_false, Pi.add_def, Pi.sub_def] using
        (memLp_const (clusterValue G c (G.tail z))).add
          (((memLp_const (1 : ℝ)).sub hqzS).const_mul (clusterDifference G c z))
  have hfS : MemLp f 2 (μ.restrict S) := ((hq ε).1.1.2.1.restrict S).sub hQeS
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hfi : IntegrableOn (fun x => |f x| ^ 2) S μ := hfS.norm.integrable_sq
  have hHsub : Sₕ ⊆ S := inter_subset_left
  have hKsub (sgn : ℝ) : K sgn ⊆ S := inter_subset_left.trans inter_subset_left
  have hcover : S ⊆ Sₕ ∪ K 1 ∪ K (-1) := by
    intro x hx
    by_cases h : L.H - α ≤ U.U x
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · have hlow : x ∈ Sₗ := ⟨hx, (not_le.mp h).le⟩
      rcases le_total 0 ((G.orientation z).val * ⟪x - z.val, z.axis⟫) with hp | hn
      · exact Or.inl (Or.inr ⟨hlow, by simpa only [Set.mem_ofPred_eq, one_mul] using hp⟩)
      · exact Or.inr ⟨hlow, by
          simpa only [Set.mem_ofPred_eq, neg_one_mul, neg_mul, neg_nonneg, one_mul] using hn⟩
  have hsplit : I ≤ (∫ x in Sₕ, |f x| ^ 2 ∂μ) +
      (∫ x in K 1, |f x| ^ 2 ∂μ) + ∫ x in K (-1), |f x| ^ 2 ∂μ := by
    have hiH := hfi.mono_set hHsub
    have hiP := hfi.mono_set (hKsub 1)
    have hiN := hfi.mono_set (hKsub (-1))
    have hmeasure : μ.restrict S ≤ (μ.restrict Sₕ + μ.restrict (K 1)) + μ.restrict (K (-1)) :=
      (Measure.restrict_mono hcover le_rfl).trans
        ((Measure.restrict_union_le _ _).trans
          (add_le_add (Measure.restrict_union_le Sₕ (K 1)) le_rfl))
    have hi := integral_mono_measure hmeasure (ae_of_all _ fun x => sq_nonneg (|f x|))
      (Integrable.add_measure (Integrable.add_measure hiH hiP) hiN)
    rwa [integral_add_measure (Integrable.add_measure hiH hiP) hiN,
      integral_add_measure hiH hiP] at hi
  have hqrange := Analytic.committor_ae_mem_unit_interval U P.m.val (A.radius P.m)
    (A.radius_pos P.m) (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P)
    (Geometry.starting_ball_disjoint_absorbingSet P) ε (q ε) (gq ε) (hq ε)
  have hc := (reference_means_mem_Icc_and_terminals P ref hstart η Q ε
    (q ε) (gq ε) (hq ε)).1
  obtain ⟨bumps, _, _⟩ := exists_clusterBumps N
  have hQrange := (glued_trial_memWeightedH1 N G bumps χ hχ c hc ε (w ε) (gw ε)
    (k ε) (hw ε)).2.2.2.2 e
  have hhigh' := hhigh e ε (q ε) Qe
    (hqrange.filter_mono ae_restrict_le) (hQrange.filter_mono ae_restrict_le)
    (((hq ε).1.1.2.1.restrict S).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hHsub le_rfl))
    (hQeS.aestronglyMeasurable.mono_measure (Measure.restrict_mono hHsub le_rfl))
  have hcap := (hcapacity ε hε).2
  have hexp (t : ℝ) (ht : σ ≤ t) :
      Real.exp (-(L.H + t) / ε) ≤ Real.exp (-(L.H + σ) / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (add_le_add le_rfl ht)) ε.property.1.le)
  have hIlow (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
      (∫ x in K sgn, |f x| ^ 2 ∂μ) ≤
        B / (ε : ℝ) * Real.exp (η / ε) *
          (F * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε))) +
            B * Real.exp (-(L.H + σ) / ε) := by
    exact (hlow e ε sgn hs).trans (add_le_add
      (mul_le_mul_of_nonneg_left hcap
        (mul_nonneg (div_nonneg hB.le ε.property.1.le) (Real.exp_nonneg _)))
      (mul_le_mul_of_nonneg_left (hexp τ hστ) hB.le))
  have hIb : I ≤ T e * Real.exp (-(L.H - α) / ε) +
      (2 * B) / (ε : ℝ) * Real.exp (η / ε) *
        (F * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε))) +
          (2 * B) * Real.exp (-(L.H + σ) / ε) := by
    have hh := hsplit.trans (add_le_add (add_le_add hhigh' (hIlow 1 (Or.inl rfl)))
      (hIlow (-1) (Or.inr rfl)))
    convert hh using 1
    ring
  have hK : IsCompact {x | U.U x ≤ L.H + 2 * (N.box z).r} :=
    Geometry.isCompact_sublevel U _
  have hgz : MemLp (gz ε e) 2 (μ.restrict (N.box z).domain) :=
    (((hlift.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact
      hK hK.measurableSet Subset.rfl 2).mono_measure
        (Measure.restrict_mono (LocalSaddle.box_subset_potential_sublevel (N.box z)) le_rfl)
      ).add (hgwLp.restrict _)
  have hu : MemLp u 2 (μ.restrict (N.box z).domain) :=
    hgz.const_smul (G.orientation z).val
  have hcs := cross_error_cauchy_schwarz (N.box z) (hχ z) ε f u hfS hu (M e) (hM e)
  have hE : E ≤ D e * Real.exp (-(L.H + σ) / ε) := by
    have hmin := (((LocalSaddle.affine_trace_class (N.box z)).choose_spec.2.2 ε
      (k ε e)).mp (hw ε e).2.1).2
    have hcol := hcollar e ε (w ε e) (gw ε e) (hw ε e).1
      (fun v g hv => (hw ε e).2.2.trans_le (hmin v g hv))
    have heq : E = gibbsEnergyOn U.U ε (LocalSaddle.innerCollar (N.box z))
        (gz ε e) (gz ε e) := by
      rcases (G.orientation z).property with hs | hs <;>
        simp only [E, u, orientGradient, hs, one_smul, neg_one_smul,
          gibbsEnergyOn, inner_neg_left, inner_neg_right, neg_neg]
    rw [heq]
    exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
      (hcol.trans (mul_le_mul_of_nonneg_left (hexp (ρ e) (hσρ e)) (hD e).le))
  let a := Real.sqrt (ε : ℝ) * Real.exp (-(L.H + (σ - α) / 2) / ε)
  let b := (ε : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-(L.H + (σ - η) / 2) / ε)
  let c₀ := Real.sqrt (ε : ℝ) * Real.exp (-(L.H + σ) / ε)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have ha2 : a ^ 2 = (ε : ℝ) * Real.exp (-(L.H - α) / ε) *
      Real.exp (-(L.H + σ) / ε) := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt ε.property.1.le]
    simp only [pow_two, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hb2 : b ^ 2 = (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (η / ε) *
      Real.exp (-L.H / ε) * Real.exp (-(L.H + σ) / ε) := by
    have hp : ((ε : ℝ) ^ ((d : ℝ) / 4)) ^ 2 = (ε : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ε.property.1.le]
      congr 1
      push_cast
      ring
    dsimp only [b]
    rw [mul_pow, hp, pow_two]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hc2 : c₀ ^ 2 = (ε : ℝ) * Real.exp (-(L.H + σ) / ε) ^ 2 := by
    dsimp only [c₀]
    rw [mul_pow, Real.sq_sqrt ε.property.1.le]
  have hR : R ^ 2 ≤ M e ^ 2 * D e *
      (T e * a ^ 2 + (2 * B * F) * b ^ 2 + (2 * B) * c₀ ^ 2) := by
    have hcs' : R ^ 2 ≤ (ε : ℝ) * M e ^ 2 * I * E := hcs
    calc
      _ ≤ ((ε : ℝ) * M e ^ 2 * I) * (D e * Real.exp (-(L.H + σ) / ε)) :=
        hcs'.trans (mul_le_mul_of_nonneg_left hE
          (mul_nonneg (mul_nonneg ε.property.1.le (sq_nonneg _)) hI))
      _ ≤ ((ε : ℝ) * M e ^ 2 *
          (T e * Real.exp (-(L.H - α) / ε) +
            (2 * B) / (ε : ℝ) * Real.exp (η / ε) *
              (F * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε))) +
                (2 * B) * Real.exp (-(L.H + σ) / ε))) *
                  (D e * Real.exp (-(L.H + σ) / ε)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hIb (mul_nonneg ε.property.1.le (sq_nonneg _)))
          (mul_nonneg (hD e).le (Real.exp_nonneg _))
      _ = _ := by
        rw [ha2, hb2, hc2]
        field_simp [ε.property.1.ne']
  have hsum : 0 ≤ a + b + c₀ := add_nonneg (add_nonneg ha hb) hc₀
  have hR' : R ^ 2 ≤ J * (a + b + c₀) ^ 2 := by
    have hA : T e * a ^ 2 + (2 * B * F) * b ^ 2 + (2 * B) * c₀ ^ 2 ≤
        (T e + 2 * B * F + 2 * B) * (a ^ 2 + b ^ 2 + c₀ ^ 2) := by
      have hp : 0 ≤ 2 * B * F := by positivity
      have hq : 0 ≤ 2 * B := by positivity
      calc
        _ ≤ (T e + 2 * B * F + 2 * B) * a ^ 2 +
            (T e + 2 * B * F + 2 * B) * b ^ 2 +
            (T e + 2 * B * F + 2 * B) * c₀ ^ 2 := by
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (by linarith only [hp, hq]) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith only [(hT e).le, hq])
              (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right (by linarith only [(hT e).le, hp])
              (sq_nonneg _))
        _ = _ := by ring
    have hS2 : a ^ 2 + b ^ 2 + c₀ ^ 2 ≤ (a + b + c₀) ^ 2 := by
      nlinarith only [mul_nonneg ha hb, mul_nonneg ha hc₀, mul_nonneg hb hc₀]
    calc
      _ ≤ M e ^ 2 * D e *
          ((T e + 2 * B * F + 2 * B) * (a ^ 2 + b ^ 2 + c₀ ^ 2)) :=
        hR.trans (mul_le_mul_of_nonneg_left hA (mul_nonneg (sq_nonneg _) (hD e).le))
      _ = (M e ^ 2 * D e * (T e + 2 * B * F + 2 * B)) *
          (a ^ 2 + b ^ 2 + c₀ ^ 2) := by ring
      _ ≤ J * (a ^ 2 + b ^ 2 + c₀ ^ 2) :=
        mul_le_mul_of_nonneg_right (hcoef e) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hS2 hJ.le
  have hbound : |R| ≤ Real.sqrt J * (a + b + c₀) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hsum)).mp
    rw [sq_abs, mul_pow (Real.sqrt J) (a + b + c₀), Real.sq_sqrt hJ.le]
    exact hR'
  have hrootC : Real.sqrt J ≤ C := by
    dsimp only [C]
    nlinarith only [Real.sqrt_nonneg J, hZ, mul_nonneg (Real.sqrt_nonneg J) hZ.le]
  constructor
  · exact hbound.trans (mul_le_mul_of_nonneg_right hrootC hsum)
  · have hh := mul_le_mul_of_nonneg_left (hreduce ε) (Real.sqrt_nonneg J)
    have hCZ : Real.sqrt J * Z ≤ C := by
      dsimp only [C]
      nlinarith only [Real.sqrt_nonneg J, hZ]
    exact (hbound.trans hh).trans (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCZ
          (mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)))
        (Real.exp_nonneg _))

end EyringKramer.Multiwell.Comparison
