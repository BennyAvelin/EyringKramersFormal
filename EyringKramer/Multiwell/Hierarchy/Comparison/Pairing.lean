/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Multiwell.Hierarchy.Comparison.Cutoffs
public import EyringKramer.Multiwell.Hierarchy.Analytic.MinimumAverages
public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import TauCeti.Analysis.Sobolev.W1p.Basic
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.SaddleSideIncidence
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Hierarchy.Comparison.Collar
import EyringKramer.Multiwell.Hierarchy.Comparison.CollarChains
import EyringKramer.Multiwell.Hierarchy.Geometry.DescendingComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Comparison.CutoffSupport
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Transport
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.L2Space

/-! # Weighted Sobolev pairs and pairing estimates on the physical saddle box

The diagonal loss and strip estimates adapt the common-height arguments in
`Comparison.GlobalPairing` and `Spectral.Energy.Pairing` to the original boxes.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise)

/-- Restriction to a saddle box preserves the value-gradient pair and compares its norms. -/
theorem box_restrict_weighted_pair {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ x ∈ N.domain, c ≤ gibbsDensity U.U ε x ∧ gibbsDensity U.U ε x ≤ C) ∧
      ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
        ∃ w : TauCeti.W1p volume ⟨N.domain, hN⟩ 2,
          TauCeti.W1p.value w =ᵐ[volume.restrict N.domain] f ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict N.domain] g ∧
          let M := ∫ x in N.domain, (f x) ^ 2
          let Mε := ∫ x in N.domain, (f x) ^ 2 ∂gibbs U.U ε
          let E := ∫ x in N.domain, ‖g x‖ ^ 2
          let Eε := ∫ x in N.domain, ‖g x‖ ^ 2 ∂gibbs U.U ε
          c * M ≤ Mε ∧ Mε ≤ C * M ∧ c * E ≤ Eε ∧ Eε ≤ C * E := by
  obtain ⟨c, C, hc, hC, hbound, _, hvalue, hgradient, hmass, henergy, _⟩ :=
    local_box_fixed_noise_weight_equivalence N ε
  refine ⟨c, C, hc, hC, fun x hx => hbound x (subset_closure hx), ?_⟩
  intro f g hf
  have hfN := (hvalue f).mp (hf.2.1.restrict N.domain)
  have hgN := (hgradient g).mp (hf.2.2.restrict N.domain)
  have hweak := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hf.1
  obtain ⟨w, hw, hwg⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
      (Omega := ⟨N.domain, hN⟩) hfN hgN (hweak.mono le_top)
  refine ⟨w, hw, hwg, ?_⟩
  have hm := hmass f hfN
  have he := henergy g hgN
  simpa only [sq_abs] using And.intro hm.1 (And.intro hm.2 he)

private theorem box_affine_sobolev_representative
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain)
    (v : TauCeti.W1p0 volume ⟨N.domain, hN⟩ 2) {q : Point d → ℝ} {qg : Point d → Point d}
    (hqv : q =ᵐ[volume.restrict N.domain] fun x =>
      boxProfile N x + TauCeti.W1p.value (v : TauCeti.W1p volume ⟨N.domain, hN⟩ 2) x)
    (hqg : TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q (fun x => innerSL ℝ (qg x))) :
    let Ω : TopologicalSpace.Opens (Point d) := ⟨N.domain, hN⟩
    ∃ uq : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value uq =ᵐ[volume.restrict N.domain] q ∧
      TauCeti.W1p.gradient uq =ᵐ[volume.restrict N.domain] qg ∧
      (fun x => gradient (boxProfile N) x +
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x) =ᵐ[volume.restrict N.domain]
        qg := by
  intro Ω
  obtain ⟨p, hp, hpg⟩ := local_box_profile_sobolev N hN
  change TauCeti.W1p.value p =ᵐ[volume.restrict N.domain] boxProfile N at hp
  change TauCeti.W1p.gradient p =ᵐ[volume.restrict N.domain] gradient (boxProfile N) at hpg
  let uq := p + (v : TauCeti.W1p volume Ω 2)
  have huq : TauCeti.W1p.value uq =ᵐ[volume.restrict N.domain] q := by
    filter_upwards [TauCeti.W1p.value_add_ae p (v : TauCeti.W1p volume Ω 2), hp, hqv]
      with x hx hpx hqx
    rw [hx, Pi.add_apply, hpx, hqx]
  have huqg : TauCeti.W1p.gradient uq =ᵐ[volume.restrict N.domain] qg := by
    have hderiv := ((TauCeti.W1p.hasWeakFDerivOn uq).congr_ae huq).ae_eq hqg
    exact hderiv.mono fun _ hx => innerSL_inj.mp hx
  refine ⟨uq, huq, huqg, ?_⟩
  filter_upwards [TauCeti.W1p.gradient_add_ae p (v : TauCeti.W1p volume Ω 2),
    hpg, huqg] with x hx hpx hqx
  rw [← hqx, hx, Pi.add_apply, hpx]

private theorem hierarchy_box_cutoff_smooth_compact
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (χ : Point d → ℝ) (hχ : IsHierarchyBoxCutoff N χ) :
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ N.domain := by
  obtain ⟨_, _, hα, hβ, _, _, hαzero, hβone, hβzero, hprod⟩ := hχ
  obtain ⟨hsmooth, hsupport, hsub, _⟩ :=
    hierarchy_box_cutoff_support N χ hα hβ hαzero (hβone 0 (half_pos N.radius_pos).le)
      hβzero hprod
  exact ⟨hsmooth, hsupport, hsub⟩

/-- The cutoff defect is an admissible zero-boundary test with the exact product gradient. -/
theorem box_pairing_test {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise) (χ : Point d → ℝ)
    (hχ : IsHierarchyBoxCutoff N χ) (f : Point d → ℝ) (g : Point d → Point d)
    (hf : MemWeightedH1 U.U ε f g) (q : Point d → ℝ) (qg : Point d → Point d) (κ : ℝ)
    (hq : IsLocalSaddleConductance N ε q κ)
    (hqg : TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q
      (fun x => innerSL ℝ (qg x))) (aneg apos : ℝ) :
    ∃ w : TauCeti.W1p0 volume ⟨N.domain, hN⟩ 2,
      TauCeti.W1p.value (w : TauCeti.W1p volume ⟨N.domain, hN⟩ 2)
        =ᵐ[volume.restrict N.domain] (fun x => χ x * (f x - aneg - (apos - aneg) * q x)) ∧
      TauCeti.W1p.gradient (w : TauCeti.W1p volume ⟨N.domain, hN⟩ 2)
        =ᵐ[volume.restrict N.domain] fun x =>
          χ x • (g x - (apos - aneg) • qg x) +
            (f x - aneg - (apos - aneg) * q x) • gradient χ x := by
  classical
  let Ω : TopologicalSpace.Opens (Point d) := ⟨N.domain, hN⟩
  obtain ⟨_, _, _, _, _, hrestrict⟩ := box_restrict_weighted_pair N hN ε
  obtain ⟨u, hu, hug, _⟩ := hrestrict f g hf
  obtain ⟨_, v, hqv, _, _⟩ := hq
  obtain ⟨uq, huq, huqg, _⟩ := box_affine_sobolev_representative N hN v hqv hqg
  have hcompact := (local_saddle_box_product_domain N).2.2.2.2.1
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Point d))) :=
    isFiniteMeasure_restrict.mpr
      (measure_mono (subset_closure (s := N.domain)) |>.trans_lt hcompact.measure_lt_top).ne
  let c : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const aneg
  let t : TauCeti.W1p volume Ω 2 := u - c - (apos - aneg) • uq
  have ht : TauCeti.W1p.value t =ᵐ[volume.restrict N.domain]
      fun x => f x - aneg - (apos - aneg) * q x := by
    filter_upwards [TauCeti.W1p.value_sub_ae (u - c) ((apos - aneg) • uq),
      TauCeti.W1p.value_sub_ae u c, TauCeti.W1p.value_const_ae (Omega := Ω) (p := 2) aneg,
      TauCeti.W1p.value_smul_ae (apos - aneg) uq, hu, huq] with x ht hc hcx hs hux hqx
    simp only [t, c, ht, hc, hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcx, hux, hqx]
  have htg : TauCeti.W1p.gradient t =ᵐ[volume.restrict N.domain]
      fun x => g x - (apos - aneg) • qg x := by
    filter_upwards [TauCeti.W1p.gradient_sub_ae (u - c) ((apos - aneg) • uq),
      TauCeti.W1p.gradient_sub_ae u c, TauCeti.W1p.gradient_smul_ae (apos - aneg) uq,
      Lp.coeFn_zero (Point d) 2 (volume.restrict N.domain), hug, huqg]
      with x ht hc hs hzero hux hqx
    simp only [t, ht, hc, hs, c, TauCeti.W1p.gradient_const, Pi.sub_apply,
      Pi.smul_apply, hzero, Pi.zero_apply, hux, hqx, sub_zero]
  obtain ⟨hsmooth, hsupport, hsub⟩ := hierarchy_box_cutoff_smooth_compact N χ hχ
  obtain ⟨w, hw, hwg, _⟩ := local_box_cutoff_zero_extension N hN t χ hsmooth hsupport hsub
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw, ht] with x hx htx
    rw [hx, htx]
  · filter_upwards [hwg, ht, htg] with x hx htx htgx
    rw [hx, htx, htgx]

/-- Testing the local saddle equation with the cutoff defect gives the box pairing. -/
theorem box_pairing_identity {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise) (χ : Point d → ℝ)
    (hχ : IsHierarchyBoxCutoff N χ) (f : Point d → ℝ) (g : Point d → Point d)
    (hf : MemWeightedH1 U.U ε f g) (q : Point d → ℝ) (qg : Point d → Point d) (κ : ℝ)
    (hq : IsLocalSaddleConductance N ε q κ)
    (hqg : TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q
      (fun x => innerSL ℝ (qg x))) (aneg apos : ℝ) :
    let δ := apos - aneg
    gibbsEnergyOn U.U ε N.domain (fun x => χ x • qg x) g =
      δ * gibbsEnergyOn U.U ε N.domain (fun x => χ x • qg x) qg -
        gibbsEnergyOn U.U ε N.domain qg
          (fun x => (f x - aneg - δ * q x) • gradient χ x) := by
  classical
  intro δ
  let Ω : TopologicalSpace.Opens (Point d) := ⟨N.domain, hN⟩
  let μ := gibbs U.U ε
  let lifting := boxProfile N
  let r := fun x => f x - aneg - δ * q x
  let gt := fun x => χ x • (g x - δ • qg x) + r x • gradient χ x
  obtain ⟨w, _, hwg⟩ := box_pairing_test N hN ε χ hχ f g hf q qg κ hq hqg aneg apos
  obtain ⟨_, q₀, κ₀, _, _, _, ⟨_, v, hq₀, hstation⟩, hunique⟩ :=
    localSaddleConductance_existsUnique N ε
  have hqv := (hunique q κ hq).2.trans hq₀
  obtain ⟨uq, _, huqg, hGq⟩ := box_affine_sobolev_representative N hN v hqv hqg
  have hstationμ : (∫ x in N.domain,
      ⟪gradient lifting x + TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫ ∂μ) = 0 := by
    dsimp only [μ]
    rw [gibbs_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
        (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hN.measurableSet]
    have hs := hstation w
    change (∫ x in N.domain,
      ⟪gradient lifting x + TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫ *
          Real.exp (-U.U x / ε)) = 0 at hs
    simpa only [gibbsDensity, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
      mul_comm] using hs
  have hGqμ := ((gibbs_absolutelyContinuous U.U ε).restrict N.domain) hGq
  have hwgμ := ((gibbs_absolutelyContinuous U.U ε).restrict N.domain) hwg
  have htest : gibbsEnergyOn U.U ε N.domain qg gt = 0 := by
    unfold gibbsEnergyOn
    have heq : (∫ x in N.domain, ⟪qg x, gt x⟫ ∂μ) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) hstationμ
      filter_upwards [hGqμ, hwgμ] with x hqx hwx
      rw [hqx, hwx]
    rw [heq, mul_zero]
  obtain ⟨_, _, _, _, _, _, _, hLp, _⟩ := local_box_fixed_noise_weight_equivalence N ε
  have hqLp : MemLp qg 2 (μ.restrict N.domain) :=
    (hLp qg).2 ((Lp.memLp (TauCeti.W1p.gradient uq)).ae_eq huqg)
  have hgtLp : MemLp gt 2 (μ.restrict N.domain) :=
    (hLp gt).2 ((Lp.memLp (TauCeti.W1p.gradient
      (w : TauCeti.W1p volume Ω 2))).ae_eq hwg)
  obtain ⟨hsmooth, hsupport, _⟩ := hierarchy_box_cutoff_smooth_compact N χ hχ
  have hχLp := hsmooth.continuous.memLp_top_of_hasCompactSupport hsupport
    (μ.restrict N.domain)
  have hχq : MemLp (fun x => χ x • qg x) 2 (μ.restrict N.domain) := hχLp.smul hqLp
  have hleft := hχq.integrable_inner (𝕜 := ℝ) (hf.2.2.restrict N.domain)
  have hdiag := (hχq.integrable_inner (𝕜 := ℝ) hqLp).const_mul δ
  have hcut : MemLp (fun x => r x • gradient χ x) 2 (μ.restrict N.domain) := by
    have hsub := hgtLp.sub (hχLp.smul ((hf.2.2.restrict N.domain).sub
      (hqLp.const_smul δ)))
    refine hsub.ae_eq (ae_of_all _ fun x => ?_)
    change (χ x • (g x - δ • qg x) + r x • gradient χ x) -
      χ x • (g x - δ • qg x) = r x • gradient χ x
    exact add_sub_cancel_left _ _
  have hcross := hqLp.integrable_inner (𝕜 := ℝ) hcut
  have hsplit (x : Point d) :
      ⟪qg x, gt x⟫ = ⟪χ x • qg x, g x⟫ - δ * ⟪χ x • qg x, qg x⟫ +
        ⟪qg x, r x • gradient χ x⟫ := by
    simp only [gt, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp only [gibbsEnergyOn, hsplit] at htest
  change (ε : ℝ) * (∫ x in N.domain,
    ⟪χ x • qg x, g x⟫ - δ * ⟪χ x • qg x, qg x⟫ +
      ⟪qg x, r x • gradient χ x⟫ ∂μ) = 0 at htest
  have hdiff : Integrable (fun x => ⟪χ x • qg x, g x⟫ - δ * ⟪χ x • qg x, qg x⟫)
      (μ.restrict N.domain) := hleft.sub hdiag
  rw [integral_add hdiff hcross, integral_sub hleft hdiag,
    integral_const_mul] at htest
  change (ε : ℝ) * (∫ x in N.domain, ⟪χ x • qg x, g x⟫ ∂μ) =
    δ * ((ε : ℝ) * ∫ x in N.domain, ⟪χ x • qg x, qg x⟫ ∂μ) -
      (ε : ℝ) * ∫ x in N.domain, ⟪qg x, r x • gradient χ x⟫ ∂μ
  linarith only [htest]

/-- Identify the energy from the minimizing representative with its supplied weak gradient. -/
private theorem box_pairing_profile_data {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise)
    {q : Point d → ℝ} {qg : Point d → Point d} {κ : ℝ}
    (hq : IsLocalSaddleConductance N ε q κ)
    (hqg : TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q (fun x => innerSL ℝ (qg x))) :
    MemLp q 2 ((gibbs U.U ε).restrict N.domain) ∧
      MemLp qg 2 ((gibbs U.U ε).restrict N.domain) ∧
      gibbsEnergyOn U.U ε N.domain qg qg = κ := by
  obtain ⟨_, v, hqv, hκ, _⟩ := hq
  obtain ⟨u, hu, hug, hG⟩ := box_affine_sobolev_representative N hN v hqv hqg
  obtain ⟨_, _, _, _, _, _, hval, hLp, _⟩ := local_box_fixed_noise_weight_equivalence N ε
  refine ⟨(hval q).2 ((Lp.memLp (TauCeti.W1p.value u)).ae_eq hu),
    (hLp qg).2 ((Lp.memLp (TauCeti.W1p.gradient u)).ae_eq hug), ?_⟩
  rw [hκ, gibbsEnergyOn, gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hN.measurableSet]
  congr 1
  apply integral_congr_ae
  filter_upwards [hG] with x hx
  simp only [← hx, gibbsDensity, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    smul_eq_mul, real_inner_self_eq_norm_sq, mul_comm]
  rfl

/-- With one cutoff factor, the diagonal loss is bounded by the energy on the inner collar. -/
private theorem box_pairing_diagonal_loss {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise)
    {χ : Point d → ℝ} (hχ : IsHierarchyBoxCutoff N χ) {u : Point d → Point d}
    (hu : MemLp u 2 ((gibbs U.U ε).restrict N.domain)) :
    |gibbsEnergyOn U.U ε N.domain (fun x => χ x • u x) u -
      gibbsEnergyOn U.U ε N.domain u u| ≤ gibbsEnergyOn U.U ε (innerBoxCollar N) u u := by
  let μ := gibbs U.U ε
  obtain ⟨hsm, hcomp, _⟩ := hierarchy_box_cutoff_smooth_compact N χ hχ
  have hv : MemLp (fun x => χ x • u x) 2 (μ.restrict N.domain) :=
    (hsm.continuous.memLp_top_of_hasCompactSupport hcomp (μ.restrict N.domain)).smul hu
  obtain ⟨α, β, _, _, hrange, hα, _, hβ, _, hprod⟩ := hχ
  have hr (x : Point d) : χ x ∈ Icc (0 : ℝ) 1 := by
    rw [hprod]
    have ha := (hrange (localSaddleQuadratics z x).1).1
    have hb := (hrange (localSaddleQuadratics z x).2).2
    split_ifs
    · simpa only [mul_one] using ha
    · exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
  let loss : Point d → ℝ := fun x => (1 - χ x) * ‖u x‖ ^ 2
  have hpoint (x : Point d) : ⟪u x, u x⟫ - ⟪χ x • u x, u x⟫ = loss x := by
    simp only [loss, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_mul, one_mul]
  have huu := hu.integrable_inner (𝕜 := ℝ) hu
  have hvu := hv.integrable_inner (𝕜 := ℝ) hu
  have hloss : IntegrableOn loss N.domain μ := (huu.sub hvu).congr (ae_of_all _ hpoint)
  have heq : gibbsEnergyOn U.U ε N.domain u u -
      gibbsEnergyOn U.U ε N.domain (fun x => χ x • u x) u =
        (ε : ℝ) * ∫ x in N.domain, loss x ∂μ := by
    rw [gibbsEnergyOn, gibbsEnergyOn, ← mul_sub, ← integral_sub huu hvu]
    simp only [hpoint]
    rfl
  have hcut : (∫ x in N.domain, loss x ∂μ) = ∫ x in innerBoxCollar N, loss x ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hN.measurableSet inter_subset_left
    intro x hx
    have hg : (localSaddleQuadratics z x).1 < 2 * N.r :=
      lt_of_not_ge fun h => hx.2 ⟨hx.1, Or.inl h⟩
    have hj : (localSaddleQuadratics z x).2 < N.r / 2 :=
      lt_of_not_ge fun h => hx.2 ⟨hx.1, Or.inr h⟩
    simp only [loss, hprod x, hα _ hg.le, hβ _ hj.le, ite_self, mul_one, sub_self, zero_mul]
  have hnonneg (x : Point d) : 0 ≤ loss x :=
    mul_nonneg (sub_nonneg.mpr (hr x).2) (sq_nonneg _)
  rw [abs_sub_comm, heq, abs_of_nonneg (mul_nonneg ε.property.1.le (integral_nonneg hnonneg)),
    hcut, gibbsEnergyOn]
  simp only [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (hloss.mono_set inter_subset_left)
      (hu.norm.integrable_sq.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (fun x => mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (hr x).1))) ε.property.1.le

/-- A scalar defect paired with the cutoff gradient is controlled by its strip norm. -/
private theorem box_pairing_strip_term {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise)
    {χ : Point d → ℝ} (hsm : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (hstrip : cutoffStrip χ ⊆ innerBoxCollar N)
    {u : Point d → Point d} (hu : MemLp u 2 ((gibbs U.U ε).restrict N.domain))
    (M : ℝ) (hM : ∀ x, ‖gradient χ x‖ ≤ M)
    {v : Point d → ℝ} (hv : MemLp v 2 ((gibbs U.U ε).restrict (cutoffStrip χ))) :
    |gibbsEnergyOn U.U ε N.domain u (fun x => v x • gradient χ x)| ≤
      M * Real.sqrt ((ε : ℝ) * gibbsEnergyOn U.U ε (innerBoxCollar N) u u *
        ∫ x in cutoffStrip χ, (v x) ^ 2 ∂gibbs U.U ε) := by
  let μ := gibbs U.U ε
  let S := cutoffStrip χ
  have hSD : S ⊆ N.domain := hstrip.trans inter_subset_left
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have huS := hu.mono_measure (Measure.restrict_mono hSD le_rfl)
  have hgrad := (hsm.continuous_gradient one_ne_zero).memLp_top_of_hasCompactSupport
    hcomp.gradient (μ.restrict S)
  have hvg : MemLp (fun x => v x • gradient χ x) 2 (μ.restrict S) := hv.smul hgrad
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 _ _ _ huS hvg).2
  have hcut : (∫ x in N.domain, ⟪u x, v x • gradient χ x⟫ ∂μ) =
      ∫ x in S, ⟪u x, v x • gradient χ x⟫ ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hN.measurableSet hSD
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx.2, smul_zero, inner_zero_right]
  have hvI : (∫ x in S, ‖v x • gradient χ x‖ ^ 2 ∂μ) ≤
      M ^ 2 * ∫ x in S, (v x) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hvg.norm.integrable_sq (hv.integrable_sq.const_mul _)
    intro x
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm (M ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
  have huI : (∫ x in S, ‖u x‖ ^ 2 ∂μ) ≤ ∫ x in innerBoxCollar N, ‖u x‖ ^ 2 ∂μ :=
    setIntegral_mono_set (hu.norm.integrable_sq.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl))
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hstrip)
  rw [gibbsEnergyOn, abs_mul, abs_of_nonneg ε.property.1.le, hcut]
  calc
    _ ≤ (ε : ℝ) * (Real.sqrt (∫ x in S, ‖u x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x in S, ‖v x • gradient χ x‖ ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hcs) ε.property.1.le
    _ ≤ (ε : ℝ) * (Real.sqrt (∫ x in innerBoxCollar N, ‖u x‖ ^ 2 ∂μ) *
        Real.sqrt (M ^ 2 * ∫ x in S, (v x) ^ 2 ∂μ)) := by
      gcongr
      exact ε.property.1.le
    _ = _ := by
      simp only [gibbsEnergyOn, real_inner_self_eq_norm_sq]
      rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM₀, ← mul_assoc (ε : ℝ) (ε : ℝ),
        ← sq, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)),
        Real.sqrt_mul (sq_nonneg (ε : ℝ)), Real.sqrt_sq ε.property.1.le]
      change _ = M * ((ε : ℝ) * Real.sqrt (∫ x in innerBoxCollar N, ‖u x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x in S, (v x) ^ 2 ∂μ))
      ring

/-- Combine the diagonal loss and the two terms in the strip defect before normalization. -/
private theorem box_pairing_unnormalized_error {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z) (hN : IsOpen N.domain) (ε : Noise)
    {χ : Point d → ℝ} (hχ : IsHierarchyBoxCutoff N χ)
    (hstrip : IsCompact (cutoffStrip χ) ∧ cutoffStrip χ ⊆ innerBoxCollar N)
    (M : ℝ) (hM : ∀ x, ‖gradient χ x‖ ≤ M)
    {f : Point d → ℝ} {g : Point d → Point d} (hf : MemWeightedH1 U.U ε f g)
    {q : Point d → ℝ} {qg : Point d → Point d} {κ : ℝ}
    (hq : IsLocalSaddleConductance N ε q κ)
    (hqg : TauCeti.HasWeakFDerivOn volume ⟨N.domain, hN⟩ q (fun x => innerSL ℝ (qg x)))
    (aneg apos T A₀ : ℝ) (hT : 0 ≤ T) (hA₀ : 0 ≤ A₀)
    (hcollar : gibbsEnergyOn U.U ε (innerBoxCollar N) qg qg +
      (∫ x in cutoffStrip χ,
        (q x - (if 0 < boxAxisCoordinate z x then 1 else 0)) ^ 2 ∂gibbs U.U ε) ≤ T)
    (hchain : (∫ x in cutoffStrip χ,
      (f x - (if 0 < boxAxisCoordinate z x then apos else aneg)) ^ 2 ∂gibbs U.U ε) ≤
        A₀ * gibbsEnergy U.U ε g g) :
    let Δ := apos - aneg
    let I := gibbsEnergyOn U.U ε N.domain (fun x => χ x • qg x) g
    |I - κ * Δ| ≤ (1 + M) * T * |Δ| +
      M * Real.sqrt ((ε : ℝ) * T * A₀) * Real.sqrt (gibbsEnergy U.U ε g g) := by
  intro Δ I
  let μ := gibbs U.U ε
  let S := cutoffStrip χ
  let step (x : Point d) : ℝ := if 0 < boxAxisCoordinate z x then 1 else 0
  let side (x : Point d) : ℝ := if 0 < boxAxisCoordinate z x then apos else aneg
  let r (x : Point d) := f x - side x
  let p (x : Point d) := q x - step x
  let R (v : Point d → ℝ) := gibbsEnergyOn U.U ε N.domain qg (fun x => v x • gradient χ x)
  let J := gibbsEnergyOn U.U ε N.domain (fun x => χ x • qg x) qg
  let E := gibbsEnergyOn U.U ε (innerBoxCollar N) qg qg
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  let : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.mpr hstrip.1.measure_lt_top.ne
  obtain ⟨hqLp, hqgLp, henergy⟩ := box_pairing_profile_data N hN ε hq hqg
  obtain ⟨hsm, hcomp, _⟩ := hierarchy_box_cutoff_smooth_compact N χ hχ
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have he : 0 ≤ E := by
    simp only [E, gibbsEnergyOn, real_inner_self_eq_norm_sq]
    exact mul_nonneg ε.property.1.le (integral_nonneg fun _ => sq_nonneg _)
  have heT : E ≤ T :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans hcollar
  have hpT : (∫ x in S, (p x) ^ 2 ∂μ) ≤ T := (le_add_of_nonneg_left he).trans hcollar
  have hdiag : |J - κ| ≤ T := by
    rw [← henergy]
    exact (box_pairing_diagonal_loss N hN ε hχ hqgLp).trans heT
  have hpos : MeasurableSet {x | 0 < boxAxisCoordinate z x} :=
    measurableSet_lt measurable_const
      ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hstep : MemLp step 2 (μ.restrict S) := by
    refine ((memLp_const (μ := μ.restrict S) (p := 2) (1 : ℝ)).indicator
      hpos.nullMeasurableSet).ae_eq (ae_of_all _ fun x => ?_)
    simp only [step, indicator_apply, mem_ofPred_eq]
  have hs (x : Point d) : side x = aneg + Δ * step x := by
    dsimp only [side, step, Δ]
    split_ifs <;> ring
  have hside : MemLp side 2 (μ.restrict S) :=
    ((memLp_const aneg).add (hstep.const_mul Δ)).ae_eq (ae_of_all _ fun x => (hs x).symm)
  have hr := (hf.2.1.restrict S).sub hside
  have hp := (hqLp.mono_measure (Measure.restrict_mono
    (hstrip.2.trans inter_subset_left) le_rfl)).sub hstep
  have hcs {v : Point d → ℝ} (hv : MemLp v 2 (μ.restrict S)) :=
    box_pairing_strip_term N hN ε (hsm.of_le (by simp)) hcomp hstrip.2 hqgLp M hM hv
  have hRr : |R r| ≤ M * Real.sqrt ((ε : ℝ) * T * A₀) *
      Real.sqrt (gibbsEnergy U.U ε g g) := by
    calc
      _ ≤ M * Real.sqrt ((ε : ℝ) * E * ∫ x in S, (r x) ^ 2 ∂μ) := hcs hr
      _ ≤ M * Real.sqrt (((ε : ℝ) * T * A₀) * gibbsEnergy U.U ε g g) := by
        rw [mul_assoc ((ε : ℝ) * T) A₀]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
          (mul_le_mul_of_nonneg_left heT ε.property.1.le) hchain
          (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg ε.property.1.le hT))) hM₀
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg ε.property.1.le hT) hA₀), ← mul_assoc]
  have hRp : |R p| ≤ M * T := by
    calc
      _ ≤ M * Real.sqrt ((ε : ℝ) * E * ∫ x in S, (p x) ^ 2 ∂μ) := hcs hp
      _ ≤ M * Real.sqrt (T * T) := by
        gcongr
        exact (mul_le_of_le_one_left he ε.property.2).trans heT
      _ = _ := by rw [← sq, Real.sqrt_sq hT]
  have hRsplit : R (fun x => f x - aneg - Δ * q x) = R r - Δ * R p := by
    have hre (x : Point d) : f x - aneg - Δ * q x = r x - Δ * p x := by
      dsimp only [r, p]
      rw [hs]
      ring
    let F (v : Point d → ℝ) (x : Point d) := ⟪qg x, v x • gradient χ x⟫
    have hcut (v : Point d → ℝ) :
        (∫ x in N.domain, F v x ∂μ) = ∫ x in S, F v x ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hN.measurableSet
        (hstrip.2.trans inter_subset_left)
      intro x hx
      simp only [F, image_eq_zero_of_notMem_tsupport hx.2, smul_zero, inner_zero_right]
    have hgrad := ((hsm.of_le (by simp) : ContDiff ℝ 1 χ).continuous_gradient
      one_ne_zero).memLp_top_of_hasCompactSupport hcomp.gradient (μ.restrict S)
    have hqS := hqgLp.mono_measure (Measure.restrict_mono
      (hstrip.2.trans inter_subset_left) le_rfl)
    have hin (v : Point d → ℝ) (hv : MemLp v 2 (μ.restrict S)) :
        Integrable (F v) (μ.restrict S) := by
      have hvg : MemLp (fun x => v x • gradient χ x) 2 (μ.restrict S) := hv.smul hgrad
      exact hqS.integrable_inner (𝕜 := ℝ) hvg
    simp only [R, gibbsEnergyOn]
    change (ε : ℝ) * (∫ x in N.domain, F (fun y => f y - aneg - Δ * q y) x ∂μ) =
      (ε : ℝ) * (∫ x in N.domain, F r x ∂μ) -
        Δ * ((ε : ℝ) * (∫ x in N.domain, F p x ∂μ))
    rw [hcut, hcut r, hcut p]
    have hsplit (x : Point d) : F (fun y => f y - aneg - Δ * q y) x = F r x - Δ * F p x := by
      simp only [F, hre, real_inner_smul_right]
      ring
    simp_rw [hsplit]
    rw [integral_sub (hin r hr) ((hin p hp).const_mul Δ), integral_const_mul]
    ring
  have hI : I = Δ * J - R (fun x => f x - aneg - Δ * q x) :=
    box_pairing_identity N hN ε χ hχ f g hf q qg κ hq hqg aneg apos
  rw [hI, hRsplit, show Δ * J - (R r - Δ * R p) - κ * Δ =
    Δ * (J - κ + R p) - R r by ring]
  calc
    _ ≤ |Δ * (J - κ + R p)| + |R r| := abs_sub _ _
    _ ≤ |Δ| * (T + M * T) +
        M * Real.sqrt ((ε : ℝ) * T * A₀) * Real.sqrt (gibbsEnergy U.U ε g g) := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add hdiag hRp)) (abs_nonneg _)) hRr
    _ = _ := by ring

-- The estimate holds on any finite edge family.
set_option linter.unusedVariables false in
/-- The box pairing divided by the square root of the exact conductance has a uniform
exponentially small error controlled by the global energy and this edge's difference. -/
theorem box_pairing_relative_error {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (χ : SeparatingSaddle U → Point d → ℝ)
    (hχ : ∀ z, IsHierarchyBoxCutoff (B.boxes z) (χ z)) (L : ℝ) (hL : 0 < L)
    (q : Noise → SeparatingSaddle U → Point d → ℝ)
    (κ : Noise → SeparatingSaddle U → ℝ)
    (hq : ∀ ε z, IsLocalSaddleConductance (B.boxes z) ε (q ε z) (κ ε z))
    (qg : Noise → SeparatingSaddle U → Point d → Point d)
    (hopen : ∀ z, IsOpen (B.boxes z).domain)
    (hqg : ∀ ε z, TauCeti.HasWeakFDerivOn volume ⟨(B.boxes z).domain, hopen z⟩
      (q ε z) (fun x => innerSL ℝ (qg ε z x))) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ z : LeafEdge ps,
        ∀ (f : Point d → ℝ) (g : Point d → Point d),
        MemWeightedH1 U.U ε f g →
        let a := minimumAverages (U := U) L hL ε f
        let Δz := a (leafHead ρ ends z) - a (leafTail ρ ends z)
        let k := κ ε z.2.val
        let I := gibbsEnergyOn U.U ε (B.boxes z.2.val).domain
          (fun x => χ z.2.val x • qg ε z.2.val x) g
        |I / Real.sqrt k - Real.sqrt k * Δz| ≤ C * Real.exp (-c / ε) *
          (Real.sqrt (gibbsEnergy U.U ε g g) + Real.sqrt k * |Δz|) := by
  classical
  rcases isEmpty_or_nonempty (LeafEdge ps) with hEmpty | hNonempty
  · exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
      fun _ _ z => (hEmpty.false z).elim⟩
  let : Nonempty (LeafEdge ps) := hNonempty
  let : Finite (SeparatingSaddle U) := (finite_separatingLevels_edges_mergers U).2.1
  let : Fintype (LeafEdge ps) := Fintype.ofFinite _
  obtain ⟨_, Q, F, _, hF, ⟨p, hp⟩, _, _, hcoeff⟩ := exists_local_library_inputs B
  obtain ⟨M₀, δ₀, hM₀, hδ₀, hδ₀₁, hseries⟩ :=
    local_series B κ (fun ε s => ⟨q ε s, hq ε s⟩) Q F hF p hp 0
  have hedge (z : LeafEdge ps) :
      ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
        ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ (f : Point d → ℝ) (g : Point d → Point d),
          MemWeightedH1 U.U ε f g →
          let a := minimumAverages (U := U) L hL ε f
          let Δ := a (leafHead ρ ends z) - a (leafTail ρ ends z)
          let k := κ ε z.2.val
          let I := gibbsEnergyOn U.U ε (B.boxes z.2.val).domain
            (fun x => χ z.2.val x • qg ε z.2.val x) g
          |I / Real.sqrt k - Real.sqrt k * Δ| ≤ C * Real.exp (-c / ε) *
            (Real.sqrt (gibbsEnergy U.U ε g g) + Real.sqrt k * |Δ|) := by
    let s := z.2.val
    let N := B.boxes s
    let H := U.U s.val
    let σ := 439 * N.r / 2048
    let θ := 193 * N.r / 1024
    let η := 53 * N.r / 4096
    let c := η / 4
    have hη : 0 < η := div_pos (mul_pos (by norm_num) N.radius_pos) (by norm_num)
    have hc : 0 < c := by dsimp [c]; positivity
    have hgap : σ = θ + η + η := by dsimp [σ, θ, η]; ring
    let e := ends z.1.val
    obtain ⟨Ca, δa, hCa, hδa, _, hchain⟩ :=
      box_strip_chain_estimate B s (χ s) (hχ s) (e.tail z.2).val (e.head z.2).val
        (e.edge z.2) (leafTail ρ ends z) (leafHead ρ ends z)
        (mem_childMinima.mp (ρ.child_mem _ _)) (mem_childMinima.mp (ρ.child_mem _ _)) L hL η hη
    obtain ⟨Cc, hCc, hcollar⟩ := original_collar_bound B s (hopen s) (χ s) (hχ s)
    obtain ⟨hcompact, hstrip, _, _⟩ := hierarchy_cutoff_transition_strips B s (χ s) (hχ s)
    obtain ⟨hsm, hcomp, _⟩ := hierarchy_box_cutoff_smooth_compact N (χ s) (hχ s)
    obtain ⟨M, hM⟩ := hcomp.gradient.exists_bound_of_continuous
      ((hsm.of_le (by simp) : ContDiff ℝ 1 (χ s)).continuous_gradient one_ne_zero)
    have hM₁ := (norm_nonneg _).trans (hM 0)
    obtain ⟨D, hD, habsorb⟩ := Analytic.inv_rpow_mul_exp_le d (Nat.cast_nonneg d)
      (η / 2) (half_pos hη)
    let l := ((2 * Real.pi) ^ ((d : ℝ) / 2) *
      (saddleGeometry (separatingSaddlePoint s)).2.1 /
        (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth s.val).det|)) / 2
    have hl : 0 < l := by
      have hdet := U.morse s.val (separatingSaddlePoint s).property.1
      have hlam := (saddle_geometry_spec (separatingSaddlePoint s)).2.1
      dsimp only [l]
      exact half_pos (div_pos (mul_pos (by positivity) hlam)
        (mul_pos (by positivity) (Real.sqrt_pos.mpr (abs_pos.mpr hdet))))
    let Cd := Cc * D / l
    let Cm := Cc * Ca * D / l
    let C := (1 + M) * Cd + M * Real.sqrt Cm
    have hCd : 0 < Cd := by dsimp only [Cd]; positivity
    have hCm : 0 < Cm := by dsimp only [Cm]; positivity
    have hdiagC : 0 < (1 + M) * Cd := mul_pos (by linarith only [hM₁]) hCd
    have hmixC : 0 ≤ M * Real.sqrt Cm := by positivity
    refine ⟨C, c, min δ₀ (min δa (l / M₀)), add_pos_of_pos_of_nonneg hdiagC hmixC, hc,
      lt_min hδ₀ (lt_min hδa (div_pos hl hM₀)), (min_le_left _ _).trans hδ₀₁, ?_⟩
    intro ε hε f g hf a Δ k I
    have he := ε.property.1
    let K := thermalScale d H ε
    have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos he _) (Real.exp_pos _)
    have herr : |k / K - 2 * l| ≤ M₀ * (ε : ℝ) := by
      have hrem := (hseries ε (hε.trans (min_le_left _ _))).1 s
      have heq : 2 * l = (2 * Real.pi) ^ ((d : ℝ) / 2) *
          (saddleGeometry (separatingSaddlePoint s)).2.1 /
            (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth s.val).det|) := by
        dsimp only [l]
        ring
      rw [heq]
      simpa only [k, K, H, normalizedEdgeWeight, separatingSaddlePoint, Nat.zero_add,
        Finset.sum_range_one, pow_zero, pow_one, one_mul, (hcoeff p hp).1 s, mul_one] using hrem
    have hsmall : M₀ * (ε : ℝ) ≤ l := by
      rw [mul_comm]
      exact (le_div_iff₀ hM₀).mp (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlk : l * K ≤ k := (le_div_iff₀ hK).mp (by linarith only [(abs_le.mp herr).1, hsmall])
    have hk : 0 < k := (mul_pos hl hK).trans_le hlk
    let T := Cc * Real.exp (-(H + σ) / ε)
    let A₀ := Ca * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) * Real.exp ((θ + η) / ε)
    let W := Real.exp (-c / ε)
    have hW : 0 < W := Real.exp_pos _
    have hW₁ : W ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) he.le)
    have hscale (r : ℝ) : Real.exp (-(H + r) / ε) =
        K * (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-r / ε) := by
      change _ = ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-H / ε)) * _ * _
      calc
        _ = ((ε : ℝ) ^ ((d : ℝ) / 2) * (ε : ℝ) ^ (-(d : ℝ) / 2)) *
            (Real.exp (-H / ε) * Real.exp (-r / ε)) := by
          rw [← Real.rpow_add he, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
            Real.rpow_zero, one_mul, ← Real.exp_add]
          congr 1
          ring
        _ = _ := by ring
    have hWsq : W ^ 2 = Real.exp (-(η / 2) / ε) := by
      dsimp only [W]
      rw [pow_two, ← Real.exp_add]
      congr 1
      dsimp only [c]
      ring
    have hrate : (ε : ℝ) ^ (-(d : ℝ)) * Real.exp (-η / ε) ≤ D * W ^ 2 := by
      rw [hWsq]
      exact (habsorb ε).2 η (η / 2) (by ring)
    have hσrate : (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-σ / ε) ≤ D * W ^ 2 := by
      refine (mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.rpow_nonneg he.le _)).trans hrate
      · exact Real.rpow_le_rpow_of_exponent_ge he ε.property.2 (by
          linarith only [Nat.cast_nonneg (α := ℝ) d])
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by
            have hθ : 0 ≤ θ := div_nonneg (mul_nonneg (by norm_num) N.radius_pos.le)
              (by norm_num)
            linarith only [hgap, hη, hθ]) he.le)
    have hTk : T ≤ Cd * W * k := by
      calc
        T = Cc * K * ((ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-σ / ε)) := by
          dsimp only [T]
          rw [hscale]
          ring
        _ ≤ Cc * K * (D * W ^ 2) := by gcongr
        _ = Cd * W ^ 2 * (l * K) := by dsimp only [Cd]; field_simp
        _ ≤ Cd * W * k := by
          gcongr
          exact (pow_two W).symm ▸ mul_le_of_le_one_left hW.le hW₁
    have hmix : (ε : ℝ) * T * A₀ ≤ Cm * W ^ 2 * k := by
      have hpow : (ε : ℝ) * (ε : ℝ) ^ (-1 - (d : ℝ) / 2) =
          (ε : ℝ) ^ (-(d : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one (ε : ℝ)]
        rw [← Real.rpow_add he]
        congr 1
        ring
      have hexp : Real.exp (-(H + σ) / ε) * Real.exp ((θ + η) / ε) =
          Real.exp (-(H + η) / ε) := by
        rw [← Real.exp_add, hgap]
        congr 1
        ring
      calc
        _ = (Cc * Ca) * ((ε : ℝ) * (ε : ℝ) ^ (-1 - (d : ℝ) / 2)) *
            (Real.exp (-(H + σ) / ε) * Real.exp ((θ + η) / ε)) := by
          dsimp only [T, A₀]
          ring
        _ = Cc * Ca * K * ((ε : ℝ) ^ (-(d : ℝ)) * Real.exp (-η / ε)) := by
          have hpow₂ : (ε : ℝ) ^ (-(d : ℝ)) =
              (ε : ℝ) ^ (-(d : ℝ) / 2) * (ε : ℝ) ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_add he]
            congr 1
            ring
          rw [hpow, hexp, hscale η, hpow₂]
          ac_rfl
        _ ≤ Cc * Ca * K * (D * W ^ 2) := by gcongr
        _ = Cm * W ^ 2 * (l * K) := by dsimp only [Cm]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlk (by positivity)
    have hroot : Real.sqrt ((ε : ℝ) * T * A₀) ≤ Real.sqrt Cm * W * Real.sqrt k := by
      apply (Real.sqrt_le_sqrt hmix).trans_eq
      rw [Real.sqrt_mul (mul_nonneg hCm.le (sq_nonneg _)), Real.sqrt_mul hCm.le,
        Real.sqrt_sq hW.le]
    have hchain' : (∫ x in cutoffStrip (χ s),
        (f x - (if 0 < boxAxisCoordinate (separatingSaddlePoint s) x then a (leafHead ρ ends z)
          else a (leafTail ρ ends z))) ^ 2 ∂gibbs U.U ε) ≤ A₀ * gibbsEnergy U.U ε g g := by
      have h := hchain ε (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) f g hf
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) h
      dsimp only
      split_ifs <;> rfl
    have hraw : |I - k * Δ| ≤ (1 + M) * T * |Δ| +
        M * Real.sqrt ((ε : ℝ) * T * A₀) * Real.sqrt (gibbsEnergy U.U ε g g) :=
      box_pairing_unnormalized_error N (hopen s) ε (hχ s) ⟨hcompact, hstrip⟩ M hM hf
        (hq ε s) (hqg ε s) (a (leafTail ρ ends z)) (a (leafHead ρ ends z)) T A₀
        (by dsimp only [T]; positivity) (by dsimp only [A₀]; positivity)
        (hcollar ε (q ε s) (qg ε s) (κ ε s) (hq ε s) (hqg ε s)) hchain'
    have hsq := Real.mul_self_sqrt hk.le
    have hab : |I / Real.sqrt k - Real.sqrt k * Δ| * Real.sqrt k = |I - k * Δ| := by
      calc
        _ = |(I / Real.sqrt k - Real.sqrt k * Δ) * Real.sqrt k| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg k)]
        _ = _ := by
          rw [sub_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hk), mul_right_comm, hsq]
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hk)).mp
    rw [hab]
    let E := Real.sqrt (gibbsEnergy U.U ε g g)
    calc
      _ ≤ (1 + M) * T * |Δ| + M * Real.sqrt ((ε : ℝ) * T * A₀) * E := hraw
      _ ≤ (1 + M) * (Cd * W * k) * |Δ| + M * (Real.sqrt Cm * W * Real.sqrt k) * E := by
        gcongr
      _ = ((1 + M) * Cd * W * (Real.sqrt k * |Δ|) + M * Real.sqrt Cm * W * E) * Real.sqrt k := by
        nth_rw 1 [← hsq]
        ring
      _ ≤ (C * W * (E + Real.sqrt k * |Δ|)) * Real.sqrt k := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg k)
        rw [mul_add, add_comm (C * W * E)]
        gcongr
        · exact le_add_of_nonneg_right hmixC
        · exact le_add_of_nonneg_left hdiagC.le
  choose C c δ hC hc hδ hδ₁ hbound using hedge
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  let δ₁ := Finset.univ.inf' Finset.univ_nonempty δ
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun z _ => hc z)
  have hδ₁pos : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun z _ => hδ z)
  have hδle (z : LeafEdge ps) : δ₁ ≤ δ z := Finset.inf'_le δ (Finset.mem_univ z)
  have hcLe (z : LeafEdge ps) : c₀ ≤ c z := Finset.inf'_le c (Finset.mem_univ z)
  let z₀ := Classical.choice hNonempty
  have hC₀pos := (hC z₀).trans_le (hC₀ z₀)
  refine ⟨C₀, c₀, δ₁, hC₀pos, hc₀, hδ₁pos,
    (hδle z₀).trans (hδ₁ z₀), ?_⟩
  intro ε hε z f g hf a Δ k I
  refine (hbound z ε (hε.trans (hδle z)) f g hf).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hC₀ z) (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (hcLe z)) ε.property.1.le))
      (Real.exp_pos _).le hC₀pos.le) (by positivity)

/-- The physical domains for distinct occurrences in the leaf-edge sum are disjoint. -/
private theorem lower_pairwise_boxes {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) {ps : Finset (Merger U)}
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P) :
    Pairwise (fun i j : LeafEdge ps =>
      Disjoint (B.boxes i.2.val).domain (B.boxes j.2.val).domain) := by
  rintro ⟨⟨P, hP⟩, ⟨z, hzP⟩⟩ ⟨⟨Q, hQ⟩, ⟨w, hwQ⟩⟩ hij
  apply Disjoint.mono subset_closure subset_closure (B.disjoint ?_)
  intro h
  change z = w at h
  subst w
  have hne : P ≠ Q := by rintro rfl; exact hij rfl
  obtain ⟨_, _, _, v, w, _, _, _, _, _, _, hzv, hzw, _, _, _, hv, hw, _, hedge, _⟩ :=
    saddleSideIncidence U (separatingSaddlePoint z)
  have hz : z.val ∈ closure v ∩ closure w := ⟨closure_mono hv hzv, closure_mono hw hzw⟩
  have hchild := (mergerTree U).2.2.2.2.1
  -- The two canonical sides meet at the same point in both pairs of child closures.
  have incident (R : Merger U) (hr : z ∈ R.edges) :
      v ∈ R.children ∧ U.U z.val = R.val.1 := by
    let e : MergerEdge R := ⟨z, hr⟩
    obtain ⟨ht, hh, hdist⟩ := (hedge _ _).mp ((ends R).edge e)
    refine ⟨ht ▸ ((ends R).tail e).property, ?_⟩
    exact ((mem_closure_inter_iff_separatingEdge U R.val.1 v w
      (ht ▸ hchild R ((ends R).tail e)) (hh ▸ hchild R ((ends R).head e)) hdist z.val).mp hz).1
  obtain ⟨hvP, hlevelP⟩ := incident P hzP
  obtain ⟨hvQ, hlevelQ⟩ := incident Q hwQ
  have hd := ((exists_descendingMergerOrder_and_commute U).2 P Q hne
    (hlevelP.symm.trans hlevelQ)).1
  have hm := mem_childMinima.mp (ρ.child_mem P ⟨v, hvP⟩)
  exact Set.disjoint_left.mp hd ⟨v, hvP, hm⟩ ⟨v, hvQ, hm⟩

/-- In the normalized pairing the cutoff costs no factor in the box energy. -/
private theorem lower_normalized_pairing_le {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z) (ε : Noise)
    {χ : Point d → ℝ} (hχ : Continuous χ) (hcomp : HasCompactSupport χ)
    (hrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {u g : Point d → Point d} {κ : ℝ}
    (hu : MemLp u 2 ((gibbs U.U ε).restrict N.domain))
    (hg : MemLp g 2 ((gibbs U.U ε).restrict N.domain))
    (hκ : gibbsEnergyOn U.U ε N.domain u u = κ) (hk : 0 < κ) :
    |gibbsEnergyOn U.U ε N.domain (fun x => χ x • u x) g / Real.sqrt κ| ≤
      Real.sqrt (gibbsEnergyOn U.U ε N.domain g g) := by
  let μ := (gibbs U.U ε).restrict N.domain
  let v : Point d → Point d := fun x => χ x • u x
  have hv : MemLp v 2 μ := (hχ.memLp_top_of_hasCompactSupport hcomp μ).smul hu
  have hcut : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := by
    apply integral_mono hv.norm.integrable_sq hu.norm.integrable_sq
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    rw [show v x = χ x • u x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hrange x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hrange x).2
  have hε := ε.property.1.le
  have hs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 μ v g hv hg).2
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hk),
    ← hκ, gibbsEnergyOn, gibbsEnergyOn, gibbsEnergyOn,
    abs_mul, abs_of_nonneg hε]
  simp only [real_inner_self_eq_norm_sq, Real.sqrt_mul hε]
  calc
    _ ≤ (ε : ℝ) * (Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hs) hε
    _ ≤ (ε : ℝ) * (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by gcongr
    _ = _ := by
      change (ε : ℝ) * _ = (Real.sqrt ε * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) *
        (Real.sqrt ε * Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ))
      nth_rw 1 [← Real.sq_sqrt hε]
      ring

/-- Averages on the minima have leaf energy bounded by the continuum energy up to
an exponentially small relative error. -/
theorem minimum_averages_relative_energy {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U}
    (B : SaddleBoxFamily A) (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (L : ℝ) (hL : 0 < L) (κ : Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ (f : Point d → ℝ) (g : Point d → Point d),
        MemWeightedH1 U.U ε f g →
        leafEnergy ps ρ ends (κ ε) (minimumAverages (U := U) L hL ε f) ≤
          (1 + C * Real.exp (-c / ε)) * gibbsEnergy U.U ε g g := by
  classical
  have hcut (z : SeparatingSaddle U) : ∃ χ : Point d → ℝ,
      IsHierarchyBoxCutoff (B.boxes z) χ ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
        HasCompactSupport χ ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨_, _, _, hboxes⟩ :=
      realized_local_box_coordinates B ⟨U.U z.val, z.val, z.property, rfl⟩
    obtain ⟨az, N', _, _, _, ⟨hr, hQ, hd, _⟩, _⟩ := hboxes z rfl
    obtain ⟨χ, hχ, hsm, hcomp, _, hrange, _⟩ :=
      exists_hierarchy_box_cutoff (B.boxes z) az N' hr hd hQ
    exact ⟨χ, hχ, hsm, hcomp, hrange⟩
  choose χ hχ hsm hcomp hrange using hcut
  choose q hq using hκ
  have hopen (z : SeparatingSaddle U) : IsOpen (B.boxes z).domain :=
    (local_saddle_box_product_domain (B.boxes z)).2.1
  have hweak (ε : Noise) (z : SeparatingSaddle U) : ∃ qg : Point d → Point d,
      TauCeti.HasWeakFDerivOn volume ⟨(B.boxes z).domain, hopen z⟩
        (q ε z) (fun x => innerSL ℝ (qg x)) := by
    let N := B.boxes z
    let Ω : TopologicalSpace.Opens (Point d) := ⟨N.domain, hopen z⟩
    obtain ⟨_, v, hqv, _, _⟩ := hq ε z
    have hs : ContDiff ℝ 1 (boxProfile N) := (N.smooth.of_le (by norm_num)).comp
      ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
    have hl := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω) hs.contDiffOn
    have hv := TauCeti.W1p.hasWeakFDerivOn (v : TauCeti.W1p volume Ω 2)
    have heq : q ε z =ᵐ[volume.restrict (Ω : Set (Point d))]
        boxProfile N + TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) := hqv
    refine ⟨fun x => gradient (boxProfile N) x +
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x, ?_⟩
    exact ((hl.add hv).congr_ae heq.symm).congr_ae_deriv
      (ae_of_all _ fun _ => (map_add (innerSL ℝ) _ _).symm)
  choose qg hqg using hweak
  have hk (ε : Noise) (z : SeparatingSaddle U) : 0 < κ ε z := by
    obtain ⟨_, _, _, _, hpos, _, _, hunique⟩ :=
      localSaddleConductance_existsUnique (B.boxes z) ε
    exact (hunique _ _ (hq ε z)).1.symm ▸ hpos
  obtain ⟨C, c, δ, hC, hc, hδ, hδ₁, herr⟩ :=
    box_pairing_relative_error B ps complete ρ ends χ hχ L hL q κ hq qg hopen hqg
  let n : ℝ := Real.sqrt (Fintype.card (LeafEdge ps) : ℝ)
  let D := (1 + n) * C
  have hD : 0 < D := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)) hC
  have hdecay : Filter.Tendsto (fun r : ℝ => D * Real.exp (-c / r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)).const_mul D
  obtain ⟨δ', hδ', hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨16 * D, c, min δ δ', mul_pos (by norm_num) hD, hc, lt_min hδ hδ',
    (min_le_left _ _).trans hδ₁, ?_⟩
  intro ε hε f g hf
  let a := minimumAverages (U := U) L hL ε f
  let E := gibbsEnergy U.U ε g g
  let b (i : LeafEdge ps) := gibbsEnergyOn U.U ε (B.boxes i.2.val).domain g g
  let X (i : LeafEdge ps) :=
    Real.sqrt (κ ε i.2.val) * (a (leafHead ρ ends i) - a (leafTail ρ ends i))
  let t := C * Real.exp (-c / ε)
  let T := D * Real.exp (-c / ε)
  have ht : 0 ≤ t := mul_nonneg hC.le (Real.exp_nonneg _)
  have htT : t ≤ T := by
    calc
      t = 1 * t := (one_mul _).symm
      _ ≤ (1 + n) * t :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht
      _ = T := (mul_assoc _ _ _).symm
  have hT : T ≤ 1 / 2 := (hsmall ⟨ε.property.1, hε.trans (min_le_right _ _)⟩).le
  have hb (i : LeafEdge ps) : 0 ≤ b i :=
    mul_nonneg ε.property.1.le (integral_nonneg fun _ => real_inner_self_nonneg)
  have hE : 0 ≤ E :=
    mul_nonneg ε.property.1.le (integral_nonneg fun _ => real_inner_self_nonneg)
  have hsum : ∑ i, b i ≤ E := by
    let s (i : LeafEdge ps) := (B.boxes i.2.val).domain
    let G (x : Point d) := ‖g x‖ ^ 2
    have hint : Integrable G (gibbs U.U ε) := hf.2.2.norm.integrable_sq
    have hUnion := integral_iUnion_fintype (μ := gibbs U.U ε) (f := G) (s := s)
      (fun i => (hopen i.2.val).measurableSet)
      (lower_pairwise_boxes B ρ ends) (fun _ => hint.integrableOn)
    simp only [b, E, gibbsEnergyOn, gibbsEnergy, real_inner_self_eq_norm_sq, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ ε.property.1.le
    change (∑ i, ∫ x in s i, G x ∂gibbs U.U ε) ≤ ∫ x, G x ∂gibbs U.U ε
    rw [← hUnion]
    exact setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)
  have hedge (i : LeafEdge ps) : (1 - t) * |X i| ≤ Real.sqrt (b i) + t * Real.sqrt E := by
    let z := i.2.val
    let I := gibbsEnergyOn U.U ε (B.boxes z).domain (fun x => χ z x • qg ε z x) g
    have h := herr ε (hε.trans (min_le_left _ _)) i f g hf
    change |I / Real.sqrt (κ ε z) - X i| ≤ t *
      (Real.sqrt E + Real.sqrt (κ ε z) * |a (leafHead ρ ends i) - a (leafTail ρ ends i)|) at h
    have habs : |X i| =
        Real.sqrt (κ ε z) * |a (leafHead ρ ends i) - a (leafTail ρ ends i)| := by
      dsimp only [X]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← habs] at h
    obtain ⟨_, hqLp, henergy⟩ :=
      box_pairing_profile_data (B.boxes z) (hopen z) ε (hq ε z) (hqg ε z)
    have hI : |I / Real.sqrt (κ ε z)| ≤ Real.sqrt (b i) :=
      lower_normalized_pairing_le (B.boxes z) ε (hsm z).continuous (hcomp z) (hrange z)
        hqLp (hf.2.2.restrict _) henergy (hk ε z)
    have htri := abs_sub_abs_le_abs_sub (X i) (I / Real.sqrt (κ ε z))
    rw [abs_sub_comm (X i)] at htri
    linarith only [h, hI, htri]
  let x : EuclideanSpace ℝ (LeafEdge ps) := WithLp.toLp 2 X
  let y : EuclideanSpace ℝ (LeafEdge ps) := WithLp.toLp 2 fun i => Real.sqrt (b i)
  let ones : EuclideanSpace ℝ (LeafEdge ps) := WithLp.toLp 2 fun _ => 1
  have hy : ‖y‖ ≤ Real.sqrt E := by
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (by
      simpa only [y, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hb _)] using hsum)
  have hones : ‖ones‖ = n := by
    simp only [ones, n, PiLp.norm_eq_of_L2, norm_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcoef : 0 ≤ 1 - t := by linarith only [htT, hT]
  have hnorm : (1 - t) * ‖x‖ ≤ (1 + T) * Real.sqrt E := by
    calc
      _ = ‖(1 - t) • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
      _ ≤ ‖y + (t * Real.sqrt E) • ones‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        change |(1 - t) * X i| ≤ |Real.sqrt (b i) + t * Real.sqrt E * 1|
        rw [abs_mul, abs_of_nonneg hcoef, mul_one,
          abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _)))]
        exact hedge i
      _ ≤ ‖y‖ + ‖(t * Real.sqrt E) • ones‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)), hones]
        have htn : t * n ≤ T := by
          have hTt : T = t + t * n := by dsimp only [T, D, t]; ring
          rw [hTt]
          exact le_add_of_nonneg_left ht
        calc
          _ ≤ Real.sqrt E + T * Real.sqrt E := by
            rw [mul_right_comm t]
            exact add_le_add hy (mul_le_mul_of_nonneg_right htn (Real.sqrt_nonneg _))
          _ = _ := by ring
  have hroot : ‖x‖ ≤ (1 + 4 * T) * Real.sqrt E := by
    have hsmall' : 0 < 1 - T := by linarith only [hT]
    apply (mul_le_mul_iff_right₀ hsmall').mp
    have hfac : 1 + T ≤ (1 + 4 * T) * (1 - T) := by
      nlinarith only [mul_nonneg (ht.trans htT) (sub_nonneg.mpr hT)]
    calc
      _ ≤ (1 - t) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left htT _) (norm_nonneg _)
      _ ≤ (1 + T) * Real.sqrt E := hnorm
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm (1 - T)]
        exact mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)
  have hx : ‖x‖ ^ 2 = leafEnergy ps ρ ends (κ ε) a := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [x, Real.norm_eq_abs, sq_abs, X, mul_pow, Real.sq_sqrt (hk ε _).le]
    rw [(leaf_forms_eq A ps ρ ends (κ ε) ∅ ε a 0).2.1, Fintype.sum_sigma]
    exact Finset.sum_coe_sort ps fun P => ∑ z : MergerEdge P, κ ε z.val *
      (a (ρ.child P ((ends P).head z)) - a (ρ.child P ((ends P).tail z))) ^ 2
  have hfac : (1 + 4 * T) ^ 2 ≤ 1 + 16 * T := by
    nlinarith only [mul_nonneg (ht.trans htT) (sub_nonneg.mpr hT)]
  rw [← hx]
  calc
    _ ≤ ((1 + 4 * T) * Real.sqrt E) ^ 2 := by gcongr
    _ = (1 + 4 * T) ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE]
    _ ≤ (1 + 16 * T) * E := mul_le_mul_of_nonneg_right hfac hE
    _ = _ := by dsimp only [T, E]; ring

end EyringKramer.Multiwell.Hierarchy
