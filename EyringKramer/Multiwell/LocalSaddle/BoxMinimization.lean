/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Foundations.WeakGradient
import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import EyringKramer.Multiwell.LocalSaddle.BoxRigidity
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Analytic.Hilbert
import EyringKramer.Multiwell.Analytic.SobolevCalculus
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # The Dirichlet minimizer in a saddle box -/

public noncomputable section

open Matrix MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

private theorem isCompact_closure_box (N : SaddleBox z) : IsCompact (closure N.domain) := by
  apply (Geometry.isCompact_sublevel U (L.H + 2 * N.r)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_le U.smooth.continuous continuous_const)
  exact box_subset_potential_sublevel N

private theorem box_energyFormH1_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ε : Ioc (0 : ℝ) 1) (u v : W1p volume Ω 2)
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] g)
    (hh : W1p.gradient v =ᵐ[volume.restrict (Ω : Set _)] h) :
    energyFormH1
        (fun x => ((ε : ℝ) * gibbsDensity U.U ε x) • (1 : Matrix (Fin d) (Fin d) ℝ))
        0 0 u v =
      gibbsEnergyOn U.U ε (Ω : Set _) g h := by
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  rw [energyFormH1_zero_zero_eq_setIntegral, gibbsEnergyOn, gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
      hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      _ Ω.isOpen.measurableSet, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg, hh] with x hxg hxh
  rw [matrixBilinearForm_smul_one_apply, hxg, hxh, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε x).le, smul_eq_mul,
    mul_assoc, dotProduct_comm]

/-- At fixed noise, the prescribed affine trace class has an energy minimizer. Its gradient
is orthogonal to the variations, and the minimizing variation is unique almost everywhere. -/
theorem box_minimizer_exists_unique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemVariation N v g ∧
        (∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
          (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          MemVariation N w h →
            gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
                (fun x => gradient (lifting N) x + g x) ≤
              gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + h x)
                (fun x => gradient (lifting N) x + h x)) ∧
        (∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
          (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          MemVariation N w h →
            gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x) h = 0) ∧
        (∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
          (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          MemVariation N w h →
            gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + h x)
                (fun x => gradient (lifting N) x + h x) =
              gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
                (fun x => gradient (lifting N) x + g x) →
            w =ᵐ[volume] v ∧ h =ᵐ[volume] g) := by
  obtain ⟨hN, hclass, hrep, _⟩ := affine_trace_class N
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨N.domain, hN⟩
  let H : Type := W1p volume Ω 2
  let H₀ : Type := W1p0 volume Ω 2
  let c : EuclideanSpace ℝ (Fin d) := 0
  have hcompact := isCompact_closure_box N
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_ball c
  have hball : (Ω : Set _) ⊆ Metric.ball c (max R 1) :=
    subset_closure.trans (hR.trans (Metric.ball_subset_ball (le_max_left R 1)))
  have hRpos : 0 < max R 1 := zero_lt_one.trans_le (le_max_right R 1)
  have hpoincare := (Analytic.dirichlet_poincare_on_ball U.dim_pos c (max R 1) hRpos).1 Ω hball
  have hlift := lifting_contDiff_one N
  obtain ⟨p, _, hp⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hlift.contDiffOn hcompact
      subset_closure (subset_univ _)
  let ρ := fun x => (ε : ℝ) * gibbsDensity U.U ε x
  have hρ : Continuous ρ := continuous_const.mul (continuous_gibbsDensity U.smooth.continuous ε)
  have hρpos (x : EuclideanSpace ℝ (Fin d)) : 0 < ρ x :=
    mul_pos ε.property.1 (gibbsDensity_pos U.U ε x)
  have hK := isCompact_closedBall c (max R 1)
  have hKne := (Metric.nonempty_closedBall.mpr hRpos.le :
    (Metric.closedBall c (max R 1)).Nonempty)
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hρ.continuousOn
  obtain ⟨b, _, hmax⟩ := hK.exists_isMaxOn hKne hρ.continuousOn
  let A := fun x => ρ x • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hell : UniformlyEllipticOn (Ω : Set _) A (ρ a) (ρ b) := by
    refine uniformlyEllipticOn_smul_one _ ρ (hρpos a) (hmax ha) fun {x} hx => ?_
    have hxK := Metric.ball_subset_closedBall (hball hx)
    exact ⟨hmin hxK, hmax hxK⟩
  have hA : AEStronglyMeasurable A (volume.restrict (Ω : Set _)) :=
    hρ.aestronglyMeasurable.smul_const _
  have hcoeff := hell.memLp_energyIntegrand_zero_zero hA
  let B : H →L[ℝ] H →L[ℝ] ℝ := energyFormH1L hcoeff
  let form : H₀ →L[ℝ] H₀ →L[ℝ] ℝ := energyFormH1L0 hcoeff
  let C := ρ a / ((2 * max R 1) ^ 2 + 1)
  have hC : 0 < C := div_pos (hρpos a) (by positivity)
  have hlower (w : H₀) :
      C * ‖w‖ ^ 2 ≤ energyFormH1 A 0 0 (w : H) (w : H) :=
    hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift hA aestronglyMeasurable_zero
      (fun _ _ => rfl) (gamma := 0) (fun _ _ => by simp) (fun _ _ => le_rfl) (hpoincare w)
  have hcoercive : IsCoercive form := isCoercive_energyFormH1L0 hcoeff hC hlower
  let i : H₀ →L[ℝ] H := (w1p0Submodule volume Ω 2).toSubmodule.subtypeL
  obtain ⟨u, hu, _⟩ := Analytic.lax_milgram_existsUnique form hcoercive (-(B p).comp i)
  have hB (s t : H) : B s t = energyFormH1 A 0 0 s t :=
    energyFormH1L_apply (a := A) (b := 0) (c := 0) hcoeff s t
  have hform (s t : H₀) : form s t = energyFormH1 A 0 0 (s : H) (t : H) :=
    energyFormH1L0_apply (a := A) (b := 0) (c := 0) hcoeff s t
  have hstation (w : H₀) : B (p + (u : H)) (w : H) = 0 := by
    have hw : B (u : H) (w : H) = -B p (w : H) := by
      rw [hB, ← hform]
      exact hu w
    rw [map_add, add_apply, hw, add_neg_cancel]
  have henergy (s t : H) {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hg : W1p.gradient s =ᵐ[volume.restrict N.domain] g)
      (hh : W1p.gradient t =ᵐ[volume.restrict N.domain] h) :
      B s t = gibbsEnergyOn U.U ε N.domain g h := by
    rw [hB]
    exact box_energyFormH1_eq ε s t hg hh
  have hsymm (s t : H) : B s t = B t s := by
    rw [henergy s t Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl,
      henergy t s Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl]
    simp only [gibbsEnergyOn, real_inner_comm]
  have hgap (w : H₀) :
      B (p + (w : H)) (p + (w : H)) =
        B (p + (u : H)) (p + (u : H)) + B (↑(w - u) : H) (↑(w - u) : H) := by
    have hadd : p + (w : H) = p + (u : H) + (↑(w - u) : H) := by
      change p + (w : H) = p + (u : H) + ((w : H) - (u : H))
      abel
    calc
      _ = B (p + (u : H) + (↑(w - u) : H)) (p + (u : H) + (↑(w - u) : H)) :=
        congrArg (fun s => B s s) hadd
      _ = _ := by
        rw [map_add B, add_apply, map_add (B (p + (u : H))), map_add (B (↑(w - u) : H)),
          hsymm (↑(w - u) : H) (p + (u : H)), hstation (w - u), add_zero, zero_add]
  have hdiff_lower (w : H₀) :
      C * ‖w - u‖ ^ 2 ≤ B (↑(w - u) : H) (↑(w - u) : H) := by
    rw [hB]
    exact hlower (w - u)
  have hrestrict {F : Type} [Zero F] {f k : EuclideanSpace ℝ (Fin d) → F}
      (hk : f =ᵐ[volume] N.domain.indicator k) : f =ᵐ[volume.restrict N.domain] k :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hk)
      (indicator_ae_eq_restrict hN.measurableSet.nullMeasurableSet)
  have hgrad_add (w : H₀) {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hh : W1p.gradient (w : H) =ᵐ[volume.restrict N.domain] h) :
      W1p.gradient (p + (w : H)) =ᵐ[volume.restrict N.domain]
        (fun x => gradient (lifting N) x + h x) := by
    filter_upwards [W1p.gradient_add_ae p (w : H), hp, hh] with x hx hpx hhx
    exact hx.trans (congrArg₂ (· + ·) hpx hhx)
  obtain ⟨v, g, hvg, hv, hg⟩ := hrep u
  have hgu := hgrad_add u hg.symm
  have hEu := henergy _ _ hgu hgu
  refine ⟨v, g, hvg, ?_, ?_, ?_⟩
  · intro w h hwh
    obtain ⟨t, ⟨_, ht⟩, _⟩ := (hclass w h).mp hwh
    have hgt := hgrad_add t (hrestrict ht).symm
    rw [← hEu, ← henergy _ _ hgt hgt, hgap t]
    exact le_add_of_nonneg_right ((mul_nonneg hC.le (sq_nonneg _)).trans (hdiff_lower t))
  · intro w h hwh
    obtain ⟨t, ⟨_, ht⟩, _⟩ := (hclass w h).mp hwh
    rw [← henergy _ _ hgu (hrestrict ht).symm]
    exact hstation t
  · intro w h hwh heq
    obtain ⟨t, ⟨htv, htg⟩, _⟩ := (hclass w h).mp hwh
    have hgt := hgrad_add t (hrestrict htg).symm
    rw [← hEu, ← henergy _ _ hgt hgt, hgap t, add_eq_left] at heq
    have ht0 : t - u = 0 := by
      have hnon := (hdiff_lower t).trans_eq heq
      by_contra hne
      exact (not_lt_of_ge hnon) (mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    have htu := sub_eq_zero.mp ht0
    obtain ⟨s, ⟨hsv, hsg⟩, _⟩ := (hclass v g).mp hvg
    have hsu : s = u := by
      apply Subtype.ext
      apply W1p.ext_value
      exact Lp.ext ((hrestrict hsv).symm.trans hv)
    rw [htu, ← hsu] at htv htg
    exact ⟨htv.trans hsv.symm, htg.trans hsg.symm⟩

private abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The box minimizer stays in the range of its prescribed boundary lifting. -/
theorem box_minimizer_mem_Icc {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : MemVariation N v g)
    (hmin : ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemVariation N w h →
        gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
            (fun x => gradient (lifting N) x + g x) ≤
          gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + h x)
            (fun x => gradient (lifting N) x + h x)) :
    ∀ᵐ x ∂volume.restrict N.domain, (fun x => lifting N x + v x) x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hN, _, _, _⟩ := affine_trace_class N
  obtain ⟨hvg, hvLp, hgLp, hvzero⟩ := (memVariation_iff N v g).mp hv
  let p := lifting N
  let P := gradient p
  let q := p + v
  let G := P + g
  let D := {x | 0 < q x ∧ q x < 1}
  let qc := fun x => min 1 (max 0 (q x))
  let Gc := D.indicator G
  let w := qc - p
  let h := Gc - P
  have hp := lifting_contDiff_one N
  have hP := hp.continuous_gradient one_ne_zero
  have hpweak : IsWeakGradient p P := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    (hasWeakFDerivOn_gradient_of_contDiffOn hp.contDiffOn)
  have hpLp (K : Set (X d)) (hK : IsCompact K) :
      MemLp p 2 (volume.restrict K) ∧ MemLp P 2 (volume.restrict K) :=
    ⟨hp.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hK hK.measurableSet subset_rfl 2,
      hP.continuousOn.memLp_restrict_of_subset_isCompact hK hK.measurableSet subset_rfl 2⟩
  have hq : Poisson.MemH1LocOn ⊤ q G := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hpweak.add hvg),
      fun K hK _ => ?_⟩
    exact ⟨(hpLp K hK).1.add (hvLp.restrict K), (hpLp K hK).2.add (hgLp.restrict K)⟩
  have hc : Poisson.MemH1LocOn ⊤ qc Gc :=
    (Analytic.sobolev_parts_clip_powers U.dim_pos ⊤ q G hq).1.2.2.1
  have hw : Poisson.MemH1LocOn ⊤ w h := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp
      ((Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hc.1).sub hpweak), fun K hK hKT => ?_⟩
    obtain ⟨hqK, hGK⟩ := hc.2 K hK hKT
    exact ⟨hqK.sub (hpLp K hK).1, hGK.sub (hpLp K hK).2⟩
  -- The lifting already lies in [0,1], so clipping changes nothing outside the box.
  have hwzero : ∀ᵐ x ∂volume, x ∉ N.domain → w x = 0 := by
    filter_upwards [hvzero] with x hx hxN
    obtain ⟨h₀, h₁⟩ := N.bounds ⟪x - z.val, z.axis⟫
    simp only [w, Pi.sub_apply, qc, q, Pi.add_apply, hx hxN, add_zero,
      max_eq_right (show 0 ≤ p x from h₀), min_eq_right (show p x ≤ 1 from h₁), sub_self]
  have hzero : ∀ᵐ x ∂volume, x ∉ N.domain → h x = 0 := by
    have hlevel := (Analytic.sobolev_parts_clip_powers U.dim_pos ⊤ w h hw).1.2.2.2.2 w h hw
    rw [Opens.coe_top, Measure.restrict_univ] at hlevel
    filter_upwards [hwzero, hlevel] with x hx hz hxN
    exact hz (hx hxN)
  have hmeas := hN.measurableSet
  have hcompact := isCompact_closure_box N
  have hLp {F : Type} [NormedAddCommGroup F] {f : X d → F}
      (hf : MemLp f 2 (volume.restrict (closure N.domain)))
      (hfzero : ∀ᵐ x ∂volume, x ∉ N.domain → f x = 0) : MemLp f 2 volume := by
    have hfi : MemLp (N.domain.indicator f) 2 volume :=
      (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr
        (hf.mono_measure (Measure.restrict_mono subset_closure le_rfl))
    exact hfi.ae_eq (indicator_ae_eq_of_restrict_compl_ae_eq_zero hmeas
      ((ae_restrict_iff' hmeas.compl).mpr hfzero))
  obtain ⟨hwLp, hhLp⟩ := hw.2 (closure N.domain) hcompact (subset_univ _)
  have hwh : MemVariation N w h := (memVariation_iff N w h).mpr
    ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hw.1,
      hLp hwLp hwzero, hLp hhLp hzero, hwzero⟩
  have hadd : (fun x => gradient (lifting N) x + h x) = Gc := by
    funext x
    exact add_sub_cancel _ _
  have henergy : gibbsEnergyOn U.U ε N.domain Gc Gc ≤ gibbsEnergyOn U.U ε N.domain G G := by
    have hρ := continuous_gibbsDensity U.smooth.continuous ε
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hρ.continuousOn
    have hGLp : MemLp G 2 (volume.restrict N.domain) :=
      (hq.2 (closure N.domain) hcompact (subset_univ _)).2.mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    have hInt : IntegrableOn (fun x => gibbsDensity U.U ε x * ‖G x‖ ^ 2) N.domain volume :=
      ((hGLp.integrable_norm_pow (p := 2) (by decide)).mul_bdd hρ.aestronglyMeasurable
        ((ae_restrict_iff' hmeas).2 (ae_of_all _ fun x hx => hC x (subset_closure hx)))).congr
          (ae_of_all _ fun _ => mul_comm _ _)
    simp only [gibbsEnergyOn, gibbs_eq_withDensity, real_inner_self_eq_norm_sq]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
      hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hmeas,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
        hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hmeas]
    simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_mono_of_nonneg (ae_of_all _ fun x =>
        mul_nonneg (gibbsDensity_pos U.U ε x).le (sq_nonneg _)) hInt (ae_of_all _ fun x => ?_))
      ε.property.1.le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self G x) 2)
      (gibbsDensity_pos U.U ε x).le
  obtain ⟨v₀, g₀, hv₀, hmin₀, _, hunique⟩ := box_minimizer_exists_unique N ε
  have hminEq := le_antisymm (hmin v₀ g₀ hv₀) (hmin₀ v g hv)
  have hclipEq := le_antisymm (hadd.symm ▸ henergy) (hmin w h hwh)
  have heq := (hunique v g hv hminEq).1.trans
    (hunique w h hwh (hclipEq.trans hminEq)).1.symm
  filter_upwards [ae_restrict_of_ae heq] with x hx
  have hqx : p x + v x = qc x := by rw [hx, show w x = qc x - p x from rfl, add_sub_cancel]
  change p x + v x ∈ Icc (0 : ℝ) 1
  rw [hqx]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem box_isConnected (N : SaddleBox z) : IsConnected N.domain := by
  have hcenter : z.val ∈ N.domain := by
    simpa [SaddleBox.domain, saddleQuadratics] using N.radius_pos
  apply IsPathConnected.isConnected
  refine StarConvex.isPathConnected (a := z.val) ?_ hcenter
  intro x hx a b ha hb hab
  have hb' : b ≤ 1 := by linarith
  have hsub : a • z.val + b • x - z.val = b • (x - z.val) := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_right_comm, ← add_smul, hab, one_smul]
    abel
  have hscale : saddleQuadratics z (a • z.val + b • x) =
      (b ^ 2 * (saddleQuadratics z x).1, b ^ 2 * (saddleQuadratics z x).2) := by
    simp only [saddleQuadratics, hsub, real_inner_smul_left, ← smul_smul, ← smul_sub,
      WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 1 <;> ring
  have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb', mul_nonneg hb (sub_nonneg.mpr hb')]
  have hlt {q R : ℝ} (hR : 0 < R) (hq : q < R) : b ^ 2 * q < R := calc
    _ ≤ b ^ 2 * max q 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg b)
    _ ≤ max q 0 := mul_le_of_le_one_left (le_max_right _ _) hb2
    _ < R := max_lt hq hR
  rcases hx with ⟨hg, hj⟩
  rw [SaddleBox.domain, mem_ofPred_eq, hscale]
  exact ⟨hlt (mul_pos (by norm_num) N.radius_pos) hg, hlt N.radius_pos hj⟩

private theorem box_constant_eq_lifting_at_face (N : SaddleBox z) {a c : ℝ}
    (ha : z.lam * a ^ 2 / 2 = 4 * N.r) (ha0 : a ≠ 0)
    {Ω : Opens (X d)} (hΩ : (Ω : Set (X d)) = N.domain)
    (w : W1p0 (volume : Measure (X d)) Ω 2)
    (hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set (X d)),
      gradient (lifting N) x + W1p.gradient (w : W1p volume Ω 2) x = 0)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (X d)),
      lifting N x + W1p.value (w : W1p volume Ω 2) x = c) :
    c = if 0 < a then 1 else 0 := by
  let s : X d → ℝ := fun x => ⟪x - z.val, z.axis⟫
  let F : ℝ → X d := fun t => z.val + (t * a) • z.axis
  let b := F 1
  let A : X d → ℝ := fun x => z.lam * s x ^ 2 / 2
  have hs : Continuous s := (continuous_id.sub continuous_const).inner continuous_const
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hF : Continuous F := by dsimp [F]; fun_prop
  have haxis : (⟪z.axis, z.axis⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq,
    z.axis_spec.2.1, one_pow]
  have hsF (t : ℝ) : s (F t) = t * a := by
    change ⟪z.val + (t * a) • z.axis - z.val, z.axis⟫ = t * a
    rw [add_sub_cancel_left, real_inner_smul_left, haxis, mul_one]
  have hqF (t : ℝ) : saddleQuadratics z (F t) = (t ^ 2 * (4 * N.r), 0) := by
    have hsub : F t - z.val = (t * a) • z.axis := add_sub_cancel_left _ _
    change (A (F t), WithLp.ofLp (F t - z.val - s (F t) • z.axis) ⬝ᵥ
      (z.precision *ᵥ WithLp.ofLp (F t - z.val - s (F t) • z.axis)) / 2) = _
    rw [hsF, hsub, sub_self]
    simp only [WithLp.ofLp_zero, zero_dotProduct, zero_div, Prod.mk.injEq, and_true]
    change z.lam * s (F t) ^ 2 / 2 = _
    rw [hsF, ← ha]
    ring
  have hbs : s b = a := by simpa only [one_mul] using hsF 1
  have hbA : A b = 4 * N.r := by
    change z.lam * s b ^ 2 / 2 = 4 * N.r
    rwa [hbs]
  let E : Set (X d) := {x | 4 * N.r < A x}
  have hE : IsOpen E := isOpen_lt continuous_const hA
  have hEout : E ⊆ (Ω : Set (X d))ᶜ := by
    rw [hΩ]
    exact fun _ hx hmem => lt_asymm hx hmem.1
  have hr : 0 < 4 * N.r := mul_pos (by norm_num) N.radius_pos
  -- The axial line approaches the face center from both open sides.
  have hbΩ : b ∈ closure (Ω : Set (X d)) := by
    rw [hΩ]
    apply map_mem_closure hF (s := Ioo (0 : ℝ) 1) (by simp [closure_Ioo zero_ne_one])
    intro t ht
    rw [SaddleBox.domain, mem_ofPred_eq, hqF]
    exact ⟨mul_lt_of_lt_one_left hr (pow_lt_one₀ ht.1.le ht.2 (by decide)),
      N.radius_pos⟩
  have hbE : b ∈ closure E := by
    apply map_mem_closure hF (s := Ioi (1 : ℝ)) (by simp [closure_Ioi])
    intro t ht
    change 4 * N.r < (saddleQuadratics z (F t)).1
    rw [hqF]
    exact lt_mul_of_one_lt_left hr (one_lt_pow₀ ht (by decide))
  have hbplateau : ∀ᶠ x in nhds b,
      N.r / 256 < A x ∧ (0 < s x ↔ 0 < a) := by
    have hg : {x | N.r / 256 < A x} ∈ nhds b :=
      (isOpen_lt continuous_const hA).mem_nhds (show N.r / 256 < A b by
        rw [hbA]; linarith [N.radius_pos])
    rcases lt_or_gt_of_ne ha0 with han | hap
    · filter_upwards [hg, (isOpen_lt hs continuous_const).mem_nhds
        (show s b < 0 by rwa [hbs])] with x hx hsign
      exact ⟨hx, iff_of_false (not_lt_of_gt hsign) (not_lt_of_gt han)⟩
    · filter_upwards [hg, (isOpen_lt continuous_const hs).mem_nhds
        (show 0 < s b by rwa [hbs])] with x hx hsign
      exact ⟨hx, iff_of_true hsign hap⟩
  let k : ℝ := if 0 < a then 1 else 0
  have hlift : lifting N =ᶠ[nhds b] (fun _ => k) := by
    filter_upwards [hbplateau] with x hx
    change N.p (s x) = k
    rw [N.step _ hx.1.le]
    simp only [k, hx.2]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlift
  let B : Opens (X d) := ⟨Metric.ball b δ, Metric.isOpen_ball⟩
  let u : W1p (volume : Measure (X d)) ⊤ 2 := W1p0.extendByZeroL (le_top : Ω ≤ ⊤) w
  let uB := W1p.restrictL (le_top : B ≤ ⊤) u
  have hvalue := (W1p.value_restrictL_ae (le_top : B ≤ ⊤) u).trans
    (ae_restrict_of_ae (W1p0.value_extendByZeroL_top_ae w))
  have hg := (W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) u).trans
    (ae_restrict_of_ae (W1p0.gradient_extendByZeroL_top_ae w))
  have hgz : ∀ᵐ x ∂volume.restrict (B : Set (X d)), W1p.gradient uB x = 0 := by
    filter_upwards [hg, ae_restrict_mem B.isOpen.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hgrad)] with x hx hxB hq
    rw [hx]
    by_cases hmem : x ∈ (Ω : Set (X d))
    · have hlift' : lifting N =ᶠ[nhds x] fun _ => k :=
        Filter.mem_of_superset (B.isOpen.mem_nhds hxB) hball
      have hd := hlift'.gradient_eq.trans (gradient_fun_const x k)
      simpa only [indicator_of_mem hmem, hd, zero_add] using hq hmem
    · exact indicator_of_notMem hmem _
  obtain ⟨m, hm⟩ := zero_weak_gradient_eq_const B (Metric.isConnected_ball hδ) uB hgz
  have hm' := hvalue.symm.trans hm
  have hBm : (B : Set (X d)) ∈ nhds b := Metric.ball_mem_nhds b hδ
  -- The exterior intersection forces the constant of the extension to vanish.
  have hzero : m = 0 := by
    have hBe := B.isOpen.inter hE
    have hne := mem_closure_iff_nhds.mp hbE _ hBm
    obtain ⟨x, hx, hxm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((hBe.measure_pos volume hne).ne')
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hm')
    rw [indicator_of_notMem (hEout hx.2)] at hxm
    exact hxm.symm
  have hBo := B.isOpen.inter Ω.isOpen
  have hne := mem_closure_iff_nhds.mp hbΩ _ hBm
  obtain ⟨x, hx, hxm, hxc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((hBo.measure_pos volume hne).ne')
    ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hm').and
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hc))
  rw [indicator_of_mem hx.2, hzero] at hxm
  rw [show lifting N x = k from hball hx.1, hxm, add_zero] at hxc
  exact hxc.symm

/-- The opposite axial boundary values force strictly positive saddle conductance. -/
theorem saddle_conductance_pos {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) (κ : ℝ)
    (hκ : IsSaddleConductance N ε κ) : 0 < κ := by
  obtain ⟨hN, hclass, _, hconductance⟩ := affine_trace_class N
  obtain ⟨v, g, hvg, hmin, _, _⟩ := box_minimizer_exists_unique N ε
  let qg : X d → X d := fun x => gradient (lifting N) x + g x
  obtain ⟨⟨v', g', hv'g', hκ'⟩, hκmin⟩ := (hconductance ε κ).mp hκ
  have hκq : κ = gibbsEnergyOn U.U ε N.domain qg qg :=
    le_antisymm (hκmin v g hvg) (hκ' ▸ hmin v' g' hv'g')
  let Ω : Opens (X d) := ⟨N.domain, hN⟩
  obtain ⟨w, ⟨_, hwg⟩, _⟩ := (hclass v g).mp hvg
  have hwg' : W1p.gradient (w : W1p volume Ω 2) =ᵐ[volume.restrict N.domain] g := by
    filter_upwards [hwg.restrict, ae_restrict_mem (μ := volume) hN.measurableSet] with x hx hxN
    simpa only [indicator_of_mem hxN] using hx.symm
  have hcompact := isCompact_closure_box N
  obtain ⟨p, hp, hpg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ (lifting_contDiff_one N).contDiffOn
    hcompact subset_closure (subset_univ _)
  let q := p + (w : W1p volume Ω 2)
  have hqg : W1p.gradient q =ᵐ[volume.restrict N.domain] qg := by
    filter_upwards [W1p.gradient_add_ae p (w : W1p volume Ω 2), hpg, hwg'] with x hx hpx hwx
    exact hx.trans (congrArg₂ (· + ·) hpx hwx)
  have hgLp := (Lp.memLp (W1p.gradient q)).ae_eq hqg
  let ρ := gibbsDensity U.U ε
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hρ.continuousOn
  have hInt : IntegrableOn (fun x => ‖qg x‖ ^ 2 * ρ x) N.domain volume :=
    (hgLp.integrable_norm_pow (p := 2) (by decide)).mul_bdd hρ.aestronglyMeasurable
      ((ae_restrict_iff' hN.measurableSet).2 (ae_of_all _ fun x hx => hC x (subset_closure hx)))
  have hκρ : κ = (ε : ℝ) * ∫ x in N.domain, ‖qg x‖ ^ 2 * ρ x := by
    rw [hκq, gibbsEnergyOn, gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
        hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
        _ hN.measurableSet]
    simp only [real_inner_self_eq_norm_sq, ENNReal.toReal_ofReal (gibbsDensity_pos _ _ _).le,
      smul_eq_mul, mul_comm, ρ]
  have hnon (x : X d) : 0 ≤ ‖qg x‖ ^ 2 * ρ x :=
    mul_nonneg (sq_nonneg _) (gibbsDensity_pos _ _ _).le
  have hκnon : 0 ≤ κ := hκρ ▸ mul_nonneg ε.property.1.le (integral_nonneg hnon)
  by_contra! hκnonpos
  have hκzero := hκnonpos.antisymm hκnon
  have hIntzero := (mul_eq_zero.mp (hκρ.symm.trans hκzero)).resolve_left ε.property.1.ne'
  have hgzero : ∀ᵐ x ∂volume.restrict N.domain, qg x = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnon hInt).mp hIntzero] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_right
      (gibbsDensity_pos _ _ _).ne'))
  have hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set (X d)),
      gradient (lifting N) x + W1p.gradient (w : W1p volume Ω 2) x = 0 := by
    filter_upwards [hwg', hgzero] with x hx hqx
    simpa only [hx] using hqx
  have hq : ∀ᵐ x ∂volume.restrict (Ω : Set (X d)), W1p.gradient q x = 0 := hqg.trans hgzero
  obtain ⟨c, hc⟩ := zero_weak_gradient_eq_const Ω (box_isConnected N) q hq
  have hc' : ∀ᵐ x ∂volume.restrict (Ω : Set (X d)),
      lifting N x + W1p.value (w : W1p volume Ω 2) x = c := by
    filter_upwards [W1p.value_add_ae p (w : W1p volume Ω 2), hp, hc] with x hx hpx hcx
    rwa [hx, Pi.add_apply, hpx] at hcx
  let a := Real.sqrt (8 * N.r / z.lam)
  have hlam := z.axis_spec.1
  have har : 0 < 8 * N.r / z.lam := div_pos (mul_pos (by norm_num) N.radius_pos) hlam
  have ha : 0 < a := Real.sqrt_pos.2 har
  have ha' : z.lam * a ^ 2 / 2 = 4 * N.r := by
    dsimp only [a]
    rw [Real.sq_sqrt har.le, mul_comm z.lam, div_mul_cancel₀ _ hlam.ne']
    ring
  have hna : z.lam * (-a) ^ 2 / 2 = 4 * N.r := by simpa only [neg_sq] using ha'
  have hplus := box_constant_eq_lifting_at_face N ha' ha.ne' rfl w hgrad hc'
  have hminus := box_constant_eq_lifting_at_face N hna (neg_ne_zero.mpr ha.ne') rfl w hgrad hc'
  rw [ite_eq_left ha] at hplus
  rw [ite_eq_right (neg_nonpos.mpr ha.le).not_gt] at hminus
  exact one_ne_zero (hplus.symm.trans hminus)

/-- The prescribed affine trace class has a unique positive minimum energy. -/
theorem conductance_exists_unique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) :
    (∃! κ, IsSaddleConductance N ε κ) ∧
      ∀ κ, IsSaddleConductance N ε κ → 0 < κ := by
  obtain ⟨_, _, _, hconductance⟩ := affine_trace_class N
  obtain ⟨v, g, hvg, hmin, _, _⟩ := box_minimizer_exists_unique N ε
  let qg := fun x => gradient (lifting N) x + g x
  let κ := gibbsEnergyOn U.U ε N.domain qg qg
  have hκ : IsSaddleConductance N ε κ :=
    (hconductance ε κ).mpr ⟨⟨v, g, hvg, rfl⟩, hmin⟩
  refine ⟨⟨κ, hκ, ?_⟩, saddle_conductance_pos N ε⟩
  intro κ' hκ'
  obtain ⟨⟨w, h, hwh, hw⟩, hmin'⟩ := (hconductance ε κ').mp hκ'
  exact le_antisymm (hmin' v g hvg) (hw ▸ hmin w h hwh)

end EyringKramer.Multiwell.LocalSaddle
