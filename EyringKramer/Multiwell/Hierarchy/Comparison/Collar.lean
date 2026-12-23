/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Comparison.Cutoffs
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Transport
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Foundations.WeakGradient
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.Spectral.Local.CollarRates
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Poisson.Sobolev

/-! # Sharp density and energy decay on original saddle collars -/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise)

/-- Transport the sharp collar density bound to the original potential and minimizer. -/
theorem original_collar_density {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (s : SeparatingSaddle U) (ε : Noise) (q : Point d → ℝ)
    (κ : ℝ) (hq : IsLocalSaddleConductance (B.boxes s) ε q κ) :
    let z := separatingSaddlePoint s
    let N := B.boxes s
    (∫ x in outerBoxCollar N, (q x - boxProfile N x) ^ 2 ∂gibbs U.U ε) ≤
      (volume N.domain).toReal * Real.exp (-(U.U z.val + 439 * N.r / 2048) / ε) := by
  dsimp only
  obtain ⟨V, L, hH, hboxes⟩ := realized_local_box_minimizer_and_functional B
    ⟨U.U s.val, s.val, s.property, rfl⟩
  obtain ⟨a, N', _, _, hp, ⟨hr, hQ, hd, _⟩, hnoise⟩ := hboxes s rfl
  obtain ⟨hdensity, _, q₀, κ₀, v, g, hvg, hκ, hmin, hq₀, _, _, hN, w,
    hrep, hv, _, _⟩ := hnoise ε
  obtain ⟨_, _, _, _, _, _, _, hunique⟩ :=
    localSaddleConductance_existsUnique (B.boxes s) ε
  have hqq₀ := (hunique q κ hq).2.trans (hunique q₀ κ₀ hq₀).2.symm
  have hqv : q =ᵐ[volume.restrict (B.boxes s).domain]
      (fun x => Multiwell.LocalSaddle.lifting N' x + v x) := by
    filter_upwards [hqq₀, hrep, hv] with x hx hrep' hv'
    rw [hx, hrep', hv', hp]
  have hc : Multiwell.LocalSaddle.collar N' = outerBoxCollar (B.boxes s) := by
    rw [(Spectral.collars_eq N').1]
    simp only [outerBoxCollar, hd, hr, hQ]
  have hmeasure : (gibbs V.U ε).restrict (B.boxes s).domain =
      (gibbs U.U ε).restrict (B.boxes s).domain := by
    simp only [gibbs_eq_withDensity, restrict_withDensity hN.measurableSet]
    apply withDensity_congr_ae
    exact (ae_restrict_mem hN.measurableSet).mono fun _ hx =>
      congrArg ENNReal.ofReal (hdensity (subset_closure hx))
  have hcollarMeasure := Measure.restrict_congr_mono
    (show outerBoxCollar (B.boxes s) ⊆ (B.boxes s).domain from inter_subset_left) hmeasure
  have hqvμ := ((gibbs_absolutelyContinuous U.U ε).restrict (B.boxes s).domain) hqv
  have hintegral :
      (∫ x in outerBoxCollar (B.boxes s),
        (q x - boxProfile (B.boxes s) x) ^ 2 ∂gibbs U.U ε) =
      ∫ x in Multiwell.LocalSaddle.collar N',
        (Multiwell.LocalSaddle.lifting N' x + v x -
          Multiwell.LocalSaddle.lifting N' x) ^ 2 ∂gibbs V.U ε := by
    rw [hc, hcollarMeasure]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hqvμ] with x hx
    rw [hx]
    congr 2
    exact (congrFun hp x).symm
  have hbound := (Spectral.collar_density_gap_sharp N' ε v g hvg
    (fun v' g' hv' => hκ.symm.trans_le (hmin v' g' hv'))).2
  have hH' : L.H = U.U (separatingSaddlePoint s).val := hH
  rw [hintegral]
  simpa only [Spectral.collarRate, hr, hd, hH', Measure.real] using hbound

/-- On the cutoff strip the original minimizer approaches the canonical side indicator. -/
theorem original_collar_side_profile {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (s : SeparatingSaddle U) (χ : Point d → ℝ)
    (hχ : IsHierarchyBoxCutoff (B.boxes s) χ) :
    let z := separatingSaddlePoint s
    let N := B.boxes s
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Noise) (q : Point d → ℝ) (κ : ℝ),
      IsLocalSaddleConductance N ε q κ →
      (∫ x in cutoffStrip χ, (q x - (if 0 < boxAxisCoordinate z x then 1 else 0)) ^ 2
        ∂gibbs U.U ε) ≤ C * Real.exp (-(U.U z.val + 439 * N.r / 2048) / ε) := by
  intro z N
  let Z := cutoffStrip χ
  let S := {x | (localSaddleQuadratics z x).1 < N.r / 256}
  let side : Point d → ℝ := fun x => if 0 < boxAxisCoordinate z x then 1 else 0
  obtain ⟨hZ, hinner, _, hslab⟩ := hierarchy_cutoff_transition_strips B s χ hχ
  have hr := N.radius_pos
  have houter : Z ⊆ outerBoxCollar N := by
    intro x hx
    obtain ⟨hxd, hxg | hxj⟩ := hinner hx
    exacts [⟨hxd, Or.inl (by linarith only [hr, hxg])⟩,
      ⟨hxd, Or.inr (by linarith only [hr, hxj])⟩]
  have haxis : Continuous (boxAxisCoordinate z) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hS : MeasurableSet S := by
    apply measurableSet_lt _ measurable_const
    change Measurable (fun x => (saddleGeometry z).2.1 * boxAxisCoordinate z x ^ 2 / 2)
    exact ((haxis.pow 2).const_mul _).measurable.div_const _
  have hside : Measurable side :=
    Measurable.ite (measurableSet_lt measurable_const haxis.measurable)
      measurable_const measurable_const
  have hside_range (x : Point d) : side x ∈ Icc (0 : ℝ) 1 := by
    dsimp only [side]
    split
    · exact right_mem_Icc.mpr zero_le_one
    · exact left_mem_Icc.mpr zero_le_one
  refine ⟨volume.real (Z ∩ S) + volume.real N.domain + 1,
    by positivity [measureReal_nonneg (μ := volume) (s := Z ∩ S),
      measureReal_nonneg (μ := volume) (s := N.domain)], ?_⟩
  intro ε q κ hq
  let E := Real.exp (-(U.U z.val + 439 * N.r / 2048) / ε)
  let μ := gibbs U.U ε
  let F := fun x => (q x - side x) ^ 2
  let G := fun x => (q x - boxProfile N x) ^ 2
  have hμvol : μ.restrict N.domain ≪ volume.restrict N.domain :=
    (gibbs_absolutelyContinuous U.U ε).restrict _
  obtain ⟨_, q₀, _, _, _, hq₀, _, hunique⟩ := localSaddleConductance_existsUnique N ε
  have hqrange : ∀ᵐ x ∂volume.restrict N.domain, q x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [(hunique q κ hq).2, hq₀] with x heq hx
    exact heq ▸ hx
  have hp : Continuous (boxProfile N) := N.smooth.continuous.comp haxis
  have hqmeas : AEStronglyMeasurable q (μ.restrict N.domain) := by
    obtain ⟨hN, v, hv, _, _⟩ := hq
    let w : TauCeti.W1p volume ⟨N.domain, hN⟩ 2 := v
    change q =ᵐ[volume.restrict N.domain] boxProfile N + ⇑(TauCeti.W1p.value w) at hv
    have hw := Lp.aestronglyMeasurable (TauCeti.W1p.value w)
    exact ((hp.aestronglyMeasurable.add hw).congr hv.symm).mono_ac hμvol
  have hsq (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      (a - b) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr
      ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩)
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  have hint (f : Point d → ℝ) (hf : Measurable f) (hfr : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (fun x => (q x - f x) ^ 2) N.domain μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (hqmeas.aemeasurable.sub hf.aemeasurable |>.pow_const 2 |>.aestronglyMeasurable) ?_
    filter_upwards [hμvol hqrange] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq _ _ hx (hfr x)
  have hF : IntegrableOn F Z μ := (hint side hside hside_range).mono_set
    (hinner.trans inter_subset_left)
  have hZS := hZ.isClosed.measurableSet.inter hS
  have hslab_bound : (∫ x in Z ∩ S, F x ∂μ) ≤ volume.real (Z ∩ S) * E := by
    have hvol : IsFiniteMeasure (volume.restrict (Z ∩ S)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_left).trans_lt
        hZ.measure_lt_top).ne
    rw [show μ = _ from gibbs_eq_withDensity U.U ε,
      setIntegral_withDensity_eq_setIntegral_toReal_smul
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hZS]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
    rw [← smul_eq_mul, ← setIntegral_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg
      (gibbsDensity_pos U.U ε x).le (sq_nonneg _)) (integrable_const E) ?_
    filter_upwards [ae_restrict_mem hZS, ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans (hinner.trans inter_subset_left)) hqrange] with x hx hqx
    have hgap := (hslab x hx.1).2.2 hx.2
    change 887 * N.r / 2048 ≤ U.U x - U.U z.val at hgap
    have hrate : U.U z.val + 439 * N.r / 2048 ≤ U.U x := by linarith only [hgap, hr]
    exact (mul_le_of_le_one_right (gibbsDensity_pos U.U ε x).le
      (hsq _ _ hqx (hside_range x))).trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg hrate) ε.property.1.le))
  have hoff : (∫ x in Z \ S, F x ∂μ) ≤ volume.real N.domain * E := by
    calc
      (∫ x in Z \ S, F x ∂μ) = ∫ x in Z \ S, G x ∂μ := by
        apply setIntegral_congr_fun (hZ.isClosed.measurableSet.diff hS)
        intro x hx
        have hstep : boxProfile N x = side x :=
          N.step (boxAxisCoordinate z x) (le_of_not_gt hx.2)
        change (q x - side x) ^ 2 = (q x - boxProfile N x) ^ 2
        rw [hstep]
      _ ≤ ∫ x in outerBoxCollar N, G x ∂μ :=
        integral_mono_measure (Measure.restrict_mono (sdiff_subset.trans houter) le_rfl)
          (ae_of_all _ fun x => sq_nonneg _) ((hint (boxProfile N) hp.measurable
            (fun x => N.bounds (boxAxisCoordinate z x))).mono_set inter_subset_left)
      _ ≤ volume.real N.domain * E := original_collar_density B s ε q κ hq
  change (∫ x in Z, F x ∂μ) ≤ _
  rw [← integral_inter_add_sdiff hS hF, add_mul, add_mul, one_mul]
  exact (add_le_add hslab_bound hoff).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- Transport the sharp inner collar energy bound to the original weak gradient. -/
theorem original_collar_energy {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (s : SeparatingSaddle U) (hN : IsOpen (B.boxes s).domain) :
    let z := separatingSaddlePoint s
    let N := B.boxes s
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Noise) (q : Point d → ℝ) (qg : Point d → Point d) (κ : ℝ),
      IsLocalSaddleConductance N ε q κ →
      TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q (fun x => innerSL ℝ (qg x)) →
      gibbsEnergyOn U.U ε (innerBoxCollar N) qg qg ≤
        C * Real.exp (-(U.U z.val + 439 * N.r / 2048) / ε) := by
  dsimp only
  obtain ⟨V, L, hH, hboxes⟩ := realized_local_box_minimizer_and_functional B
    ⟨U.U s.val, s.val, s.property, rfl⟩
  obtain ⟨a, N', _, _, hp, ⟨hr, hQ, hd, _⟩, hnoise⟩ := hboxes s rfl
  obtain ⟨_, _, _, _, _, C, hC⟩ := Spectral.collar_energy_sharp N'
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right C 1), ?_⟩
  intro ε q qg κ hq hqg
  obtain ⟨hdensity, _, q₀, κ₀, v, g, hvg, hκ, hmin, hq₀, _, _, _, _, hrep, hv, _, _⟩ :=
    hnoise ε
  obtain ⟨_, _, _, _, _, _, _, hunique⟩ :=
    localSaddleConductance_existsUnique (B.boxes s) ε
  have hqq₀ := (hunique q κ hq).2.trans (hunique q₀ κ₀ hq₀).2.symm
  let ell := Multiwell.LocalSaddle.lifting N'
  let G : Point d → Point d := fun x => gradient ell x + g x
  have hqv : q =ᵐ[volume.restrict (B.boxes s).domain] (fun x => ell x + v x) := by
    filter_upwards [hqq₀, hrep, hv] with x hx hrep' hv'
    rw [hx, hrep', hv']
    exact congrArg (· + _) (congrFun hp x).symm
  have hlift : IsWeakGradient ell (gradient ell) :=
    Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        (Multiwell.LocalSaddle.lifting_contDiff_one N').contDiffOn)
  have hvar := ((Multiwell.LocalSaddle.memVariation_iff N' v g).mp hvg).1
  have hweak : TauCeti.HasWeakFDerivOn volume ⟨(B.boxes s).domain, hN⟩
      (fun x => ell x + v x) (fun x => innerSL ℝ (G x)) :=
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hlift.add hvar)).mono le_top
  have hqG : qg =ᵐ[volume.restrict (B.boxes s).domain] G :=
    (hqg.ae_eq (hweak.congr_ae hqv.symm)).mono fun _ hx => innerSL_inj.mp hx
  have hc : Multiwell.LocalSaddle.innerCollar N' = innerBoxCollar (B.boxes s) := by
    rw [(Spectral.collars_eq N').2]
    simp only [innerBoxCollar, hd, hr, hQ]
  have hsub : innerBoxCollar (B.boxes s) ⊆ (B.boxes s).domain := inter_subset_left
  have hmeasure : (gibbs V.U ε).restrict (B.boxes s).domain =
      (gibbs U.U ε).restrict (B.boxes s).domain := by
    simp only [gibbs_eq_withDensity, restrict_withDensity hN.measurableSet]
    apply withDensity_congr_ae
    exact (ae_restrict_mem hN.measurableSet).mono fun _ hx =>
      congrArg ENNReal.ofReal (hdensity (subset_closure hx))
  have henergy : gibbsEnergyOn U.U ε (innerBoxCollar (B.boxes s)) qg qg =
      gibbsEnergyOn V.U ε (Multiwell.LocalSaddle.innerCollar N') G G := by
    rw [gibbsEnergyOn, gibbsEnergyOn, hc, Measure.restrict_congr_mono hsub hmeasure]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (((gibbs_absolutelyContinuous U.U ε).restrict (B.boxes s).domain) hqG)] with x hx
    rw [hx]
  obtain ⟨hfirst, hsecond⟩ := hC ε v g hvg
    (fun v' g' hv' => hκ.symm.trans_le (hmin v' g' hv'))
  have hH' : L.H = U.U (separatingSaddlePoint s).val := hH
  rw [henergy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
  simpa only [Spectral.collarRate, hr, hH'] using hfirst.trans hsecond

/-- The inner collar energy and cutoff-strip side error decay at the same sharp rate. -/
theorem original_collar_bound {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (s : SeparatingSaddle U) (hN : IsOpen (B.boxes s).domain)
    (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff (B.boxes s) χ) :
    let z := separatingSaddlePoint s
    let N := B.boxes s
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : Noise) (q : Point d → ℝ) (qg : Point d → Point d) (κ : ℝ),
      IsLocalSaddleConductance N ε q κ →
      TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q (fun x => innerSL ℝ (qg x)) →
      gibbsEnergyOn U.U ε (innerBoxCollar N) qg qg +
        (∫ x in cutoffStrip χ, (q x - (if 0 < boxAxisCoordinate z x then 1 else 0)) ^ 2
          ∂gibbs U.U ε) ≤ C * Real.exp (-(U.U z.val + 439 * N.r / 2048) / ε) := by
  intro z N
  obtain ⟨CE, hCE, henergy⟩ := original_collar_energy B s hN
  obtain ⟨CS, hCS, hside⟩ := original_collar_side_profile B s χ hχ
  refine ⟨CE + CS, add_pos hCE hCS, ?_⟩
  intro ε q qg κ hq hqg
  rw [add_mul]
  exact add_le_add (henergy ε q qg κ hq hqg) (hside ε q κ hq)

end EyringKramer.Multiwell.Hierarchy

end
