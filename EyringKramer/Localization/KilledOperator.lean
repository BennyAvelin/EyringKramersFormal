/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.FormRepresentation
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Variational
import EyringKramer.Poisson.RegularityGenerator
import EyringKramer.Poisson.RegularityGeometry
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The killed Gibbs operator and the committor error

The zero-terminal Sobolev space embeds densely in the killed Gibbs space.
The form representation theorem gives the operator, and integration by parts
identifies the image of the committor minus the well cutoff.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace TauCeti
open scoped ENNReal Laplacian InnerProductSpace RealInnerProductSpace Distributions LinearPMap

namespace EyringKramer.Localization

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem isClosed_terminals {V : EKPotential d} (Tm : Terminals V) :
    IsClosed Tm.A ∧ IsClosed Tm.B := by
  obtain ⟨Da, _, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, _, hB⟩ := Tm.exists_domain_B
  exact ⟨hA ▸ isClosed_closure, hB ▸ isClosed_closure⟩

private theorem ae_zero_on_terminals {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {u : 𝓔 → ℝ} {g : 𝓔 → 𝓔} (hu : MemVD Tm ε u g) :
    ∀ᵐ x ∂gibbs V ε, x ∈ Tm.A ∪ Tm.B → u x = 0 := by
  obtain ⟨Da, hDa, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, hDb, hB⟩ := Tm.exists_domain_B
  have hnA : volume (frontier Tm.A) = 0 := by
    rw [hA]
    exact measure_mono_null frontier_closure_subset (Poisson.smooth_domain_frontier_volume_zero hDa)
  have hnB : volume (frontier Tm.B) = 0 := by
    rw [hB]
    exact measure_mono_null frontier_closure_subset (Poisson.smooth_domain_frontier_volume_zero hDb)
  apply (ae_gibbs_iff V ε).2
  filter_upwards [hu.2.1, hu.2.2, measure_eq_zero_iff_ae_notMem.mp hnA,
    measure_eq_zero_iff_ae_notMem.mp hnB] with x ha hb hna hnb hx
  rcases hx with hx | hx
  · exact ha (by by_contra hi; exact hna ⟨subset_closure hx, hi⟩)
  · exact hb (by by_contra hi; exact hnb ⟨subset_closure hx, hi⟩)

private def killedValue {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    spaceVD Tm ε →L[ℝ] Lp ℝ 2 ((gibbs V ε).restrict (Tm.A ∪ Tm.B)ᶜ) :=
  (Lp.restrictOfSubsetL (μ := gibbs V ε) (show (Tm.A ∪ Tm.B)ᶜ ⊆
    ((⊤ : Opens 𝓔) : Set 𝓔) from subset_univ _)).comp
      (Sobolev1JetLp.valueL.comp (spaceVD Tm ε).subtypeL)

private theorem killedValue_ae {V : EKPotential d} {Tm : Terminals V} {ε : Ioc (0 : ℝ) 1}
    (J : spaceVD Tm ε) : killedValue Tm ε J =ᵐ[killedGibbs Tm ε] jetValue J.val := by
  have hs : (Tm.A ∪ Tm.B)ᶜ ⊆ ((⊤ : Opens 𝓔) : Set 𝓔) := subset_univ _
  have happly : killedValue Tm ε J =
      Lp.restrictOfSubsetL hs (Sobolev1JetLp.value J.val) := by
    rw [killedValue, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Sobolev1JetLp.valueL_apply]
  change killedValue Tm ε J =ᵐ[(gibbs V ε).restrict (Tm.A ∪ Tm.B)ᶜ] jetValue J.val
  rw [happly]
  exact Lp.coeFn_restrictOfSubsetL hs (Sobolev1JetLp.value J.val)

private theorem exists_dirichletJet {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {u : 𝓔 → ℝ} {g : 𝓔 → 𝓔} (hu : MemVD Tm ε u g) :
    ∃ J : spaceVD Tm ε, killedValue Tm ε J =ᵐ[killedGibbs Tm ε] u ∧
      jetGradient J.val =ᵐ[volume] g := by
  have huv := jetValue_toH1Jet hu.1
  have hJ : toH1Jet hu.1 ∈ spaceVD Tm ε := by
    refine ⟨⟨toH1Jet_mem hu.1, ?_⟩, ?_⟩
    · apply mem_jetsVanishingOn.mpr
      filter_upwards [huv, hu.2.1] with x hx hA hxA
      exact hx.trans (hA hxA)
    · apply mem_jetsVanishingOn.mpr
      filter_upwards [huv, hu.2.2] with x hx hB hxB
      exact hx.trans (hB hxB)
  exact ⟨⟨_, hJ⟩, (killedValue_ae ⟨_, hJ⟩).trans
    (ae_restrict_of_ae ((ae_gibbs_iff V ε).2 huv)), jetGradient_toH1Jet hu.1⟩

private theorem killedValue_injective {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : Function.Injective (killedValue Tm ε) := by
  apply (killedValue Tm ε).toLinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro J hJ
  have hzero : killedValue Tm ε J = 0 := hJ
  have hout : ∀ᵐ x ∂gibbs V ε, x ∈ (Tm.A ∪ Tm.B)ᶜ → jetValue J.val x = 0 := by
    apply (ae_restrict_iff' ((isClosed_terminals Tm).1.union
      (isClosed_terminals Tm).2).isOpen_compl.measurableSet).1
    exact (killedValue_ae J).symm.trans (hzero ▸ Lp.coeFn_zero _ _ _)
  have huv : jetValue J.val =ᵐ[volume] 0 := (ae_gibbs_iff V ε).1 (by
    filter_upwards [hout, ae_zero_on_terminals (memVD_jet J.property)] with x ho hi
    exact (em (x ∈ Tm.A ∪ Tm.B)).elim hi ho)
  have hw := ((memVD_jet J.property).1.1.congr_ae huv EventuallyEq.rfl).hasWeakFDerivOn ⊤
  have hG := hw.ae_eq (hasWeakFDerivOn_zero (μ := (volume : Measure 𝓔)) (Ω := ⊤)
    (F := ℝ))
  have hgrad : jetGradient J.val =ᵐ[volume] 0 := by
    have hG' : (fun x => innerSL ℝ (jetGradient J.val x)) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hG
    filter_upwards [hG'] with x hx
    have h := DFunLike.congr_fun hx (jetGradient J.val x)
    simpa only [innerSL_apply_apply, Pi.zero_apply, zero_apply, inner_self_eq_zero] using h
  apply Subtype.ext
  apply Sobolev1JetLp.ext
  · apply Lp.ext
    exact ae_restrict_of_ae ((ae_gibbs_iff V ε).2 (huv.trans jetValue_zero.symm))
  · apply Lp.ext
    exact ae_restrict_of_ae ((ae_gibbs_iff V ε).2 (hgrad.trans jetGradient_zero.symm))

private theorem killedValue_norm {V : EKPotential d} {Tm : Terminals V} {ε : Ioc (0 : ℝ) 1}
    (J : spaceVD Tm ε) : ‖killedValue Tm ε J‖ = ‖Sobolev1JetLp.value J.val‖ := by
  have hz : ∀ᵐ x ∂gibbs V ε, x ∉ (Tm.A ∪ Tm.B)ᶜ → jetValue J.val x = 0 := by
    filter_upwards [ae_zero_on_terminals (memVD_jet J.property)] with x hx h
    exact hx (not_not.mp h)
  calc
    ‖killedValue Tm ε J‖ = (eLpNorm (jetValue J.val) 2 (killedGibbs Tm ε)).toReal :=
      (Lp.norm_def _).trans (congrArg ENNReal.toReal (eLpNorm_congr_ae (killedValue_ae J)))
    _ = (eLpNorm (jetValue J.val) 2 (gibbs V ε)).toReal :=
      congrArg ENNReal.toReal (eLpNorm_restrict_eq_of_ae_compl_eq_zero hz)
    _ = ‖Sobolev1JetLp.value J.val‖ := by
      simp only [Lp.norm_def, gibbs_restrict_top, jetValue]

private theorem memWeightedH1_of_contDiff_of_memLp {V : EKPotential d} (ε : Ioc (0 : ℝ) 1)
    {f : 𝓔 → ℝ} (hf : ContDiff ℝ 1 f) (hv : MemLp f 2 (gibbs V ε))
    (hg : MemLp (gradient f) 2 (gibbs V ε)) : MemWeightedH1 V ε f (gradient f) := by
  refine ⟨?_, hv, hg⟩
  have hchar := (Poisson.weighted_weak_gradient_closed (gibbsDensity V ε)
    (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε)).1.2.2.2.2
  rw [← gibbs_eq_withDensity V ε] at hchar
  apply (hchar f (gradient f) hv hg).2
  intro Ω hΩ
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    isOpen_univ hf.contDiffOn hΩ.isCompact_closure subset_closure (subset_univ _)

private theorem l2_inner_eq_integral {μ : Measure 𝓔} (y z : Lp ℝ 2 μ) :
    ⟪y, z⟫ = ∫ x, y x * z x ∂μ := by
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem killedValue_dense {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : DenseRange (killedValue Tm ε) := by
  let j : spaceVD Tm ε →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε) := killedValue Tm ε
  let R := j.toLinearMap.range
  change Dense (R : Set (Lp ℝ 2 (killedGibbs Tm ε)))
  suffices h : Rᗮ = ⊥ by
    have hc : R.topologicalClosure = ⊤ := by
      rw [← R.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
    rw [dense_iff_closure_eq]
    change (R.topologicalClosure : Set (Lp ℝ 2 (killedGibbs Tm ε))) = univ
    rw [hc, Submodule.top_coe]
  apply le_antisymm ?_ bot_le
  intro y hy
  rw [Submodule.mem_bot]
  let W := (Tm.A ∪ Tm.B)ᶜ
  have hW : IsOpen W := ((isClosed_terminals Tm).1.union (isClosed_terminals Tm).2).isOpen_compl
  have hloc : LocallyIntegrableOn (y : 𝓔 → ℝ) W (killedGibbs Tm ε) := by
    have heq : (killedGibbs Tm ε).restrict W = killedGibbs Tm ε := by
      have hsub : W ⊆ (Tm.A ∪ Tm.B)ᶜ := Subset.rfl
      rw [killedGibbs, Measure.restrict_restrict_of_subset hsub]
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    rw [heq]
    let instFiniteGibbs : IsFiniteMeasure (gibbs V ε) := ⟨Poisson.gibbs_mass_finite V ε⟩
    let instFiniteKilledGibbs : IsFiniteMeasure (killedGibbs Tm ε) := isFiniteMeasureRestrict _ _
    exact (Lp.memLp y).locallyIntegrable (by norm_num)
  have hy0 := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun f hf hc hs => by
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hmem := memWeightedH1_of_contDiff_of_memLp (V := V) ε hf₁
      (hf.continuous.memLp_of_hasCompactSupport hc) (hc.memLp_gradient hf₁)
    have hv : MemVD Tm ε f (gradient f) := ⟨hmem,
      .of_forall fun x hx => image_eq_zero_of_notMem_tsupport
        (fun h => hs h (Or.inl (interior_subset hx))),
      .of_forall fun x hx => image_eq_zero_of_notMem_tsupport
        (fun h => hs h (Or.inr (interior_subset hx)))⟩
    obtain ⟨J, hJ, _⟩ := exists_dirichletJet hv
    have hinner := (Submodule.mem_orthogonal R y).mp hy (j J) ⟨J, rfl⟩
    rw [l2_inner_eq_integral] at hinner
    calc
      (∫ x, f x • y x ∂killedGibbs Tm ε) =
          ∫ x, j J x * y x ∂killedGibbs Tm ε :=
        integral_congr_ae (hJ.mono
          fun x hx => congrArg (fun t => t * y x) hx.symm)
      _ = 0 := hinner)
  apply Lp.ext
  filter_upwards [hy0, ae_restrict_mem hW.measurableSet,
    Lp.coeFn_zero ℝ 2 (killedGibbs Tm ε)] with x hx hxW hz
  exact (hx hxW).trans hz.symm

private theorem existsUnique_dirichletOperator {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    ∃! A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε),
      IsSelfAdjoint A ∧ IsDirichletOperator Tm ε A := by
  let instCompleteDirichletSpace : CompleteSpace (spaceVD Tm ε) :=
    ((Poisson.weighted_weak_gradient_closed (gibbsDensity V ε) (continuous_gibbsDensity V ε)
      (gibbsDensity_pos V ε)).2 V Tm ε).2.1
  let j : spaceVD Tm ε →L[ℝ] Lp ℝ 2 (killedGibbs Tm ε) := killedValue Tm ε
  let G := Sobolev1JetLp.gradientL.comp (spaceVD Tm ε).subtypeL
  -- The jet norm gives the form identity at unit gradient weight.
  let a := (innerSL ℝ).bilinearComp G G
  have ha (J K : spaceVD Tm ε) : a J K =
      ⟪Sobolev1JetLp.gradient J.val, Sobolev1JetLp.gradient K.val⟫ := by
    simp only [a, G, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Sobolev1JetLp.gradientL_apply, innerSL_apply_apply]
  have hnorm (J : spaceVD Tm ε) : ‖J‖ ^ 2 = ‖j J‖ ^ 2 + a J J := by
    have hvalue : ‖j J‖ = ‖Sobolev1JetLp.value J.val‖ := killedValue_norm J
    rw [hvalue, ha, real_inner_self_eq_norm_sq]
    exact Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq J.val
  obtain ⟨B, ⟨hB, _, hBgraph⟩, _⟩ := closed_symmetric_form_operator j
    (killedValue_injective Tm ε) (killedValue_dense Tm ε) a
    (fun J K => by rw [ha, ha, real_inner_comm])
    (fun J => by rw [ha]; exact real_inner_self_nonneg) hnorm
  let A := (ε : ℝ) • B
  have hscale (x y : Lp ℝ 2 (killedGibbs Tm ε)) :
      (x, y) ∈ A.graph ↔ (x, (ε : ℝ)⁻¹ • y) ∈ B.graph := by
    simp only [A, LinearPMap.mem_graph_iff, LinearPMap.smul_domain, LinearPMap.smul_apply]
    constructor
    · rintro ⟨u, rfl, hu⟩
      exact ⟨u, rfl, by rw [← hu, inv_smul_smul₀ (noise_ne_zero ε)]⟩
    · rintro ⟨u, rfl, hu⟩
      exact ⟨u, rfl, by rw [hu, smul_inv_smul₀ (noise_ne_zero ε)]⟩
  have hform {u v : 𝓔 → 𝓔} {J K : spaceVD Tm ε}
      (hJu : jetGradient J.val =ᵐ[volume] u) (hKv : jetGradient K.val =ᵐ[volume] v) :
      energyForm V ε u v = (ε : ℝ) * a J K := by
    rw [energyForm, ha, L2.inner_def, integral_gibbs_restrict_top]
    congr 1
    apply integral_congr_ae
    filter_upwards [(ae_gibbs_iff V ε).2 hJu, (ae_gibbs_iff V ε).2 hKv] with x hu hv
    change ⟪u x, v x⟫ = ⟪jetGradient J.val x, jetGradient K.val x⟫
    rw [hu, hv]
  have hpair (y : Lp ℝ 2 (killedGibbs Tm ε)) {v : 𝓔 → ℝ} {K : spaceVD Tm ε}
      (hv : j K =ᵐ[killedGibbs Tm ε] v) :
      ⟪y, j K⟫ = ∫ x, y x * v x ∂killedGibbs Tm ε := by
    rw [l2_inner_eq_integral]
    exact integral_congr_ae (hv.mono fun x hx => congrArg (fun t => y x * t) hx)
  have hA : IsDirichletOperator Tm ε A := by
    intro x y
    rw [hscale, hBgraph]
    simp only [real_inner_smul_left]
    constructor
    · rintro ⟨J, rfl, hJ⟩
      refine ⟨jetValue J.val, jetGradient J.val, memVD_jet J.property, killedValue_ae J, ?_⟩
      intro v w hv
      obtain ⟨K, hKv, hKw⟩ := exists_dirichletJet hv
      rw [hform (J := J) EventuallyEq.rfl hKw, hJ K, ← mul_assoc,
        mul_inv_cancel₀ (noise_ne_zero ε), one_mul, hpair y hKv]
    · rintro ⟨u, g, hu, hx, hU⟩
      obtain ⟨J, hJv, hJg⟩ := exists_dirichletJet hu
      refine ⟨J, Lp.ext (hJv.trans hx.symm), fun K => ?_⟩
      have h := hU _ _ (memVD_jet K.property)
      rw [hform (K := K) hJg EventuallyEq.rfl,
        ← hpair y (killedValue_ae K)] at h
      rw [← h, ← mul_assoc, inv_mul_cancel₀ (noise_ne_zero ε), one_mul]
  refine ⟨A, ⟨?_, hA⟩, fun C hC => ?_⟩
  · have hB' : B† = B := hB
    change ((ε : ℝ) • B)† = (ε : ℝ) • B
    rw [LinearPMap.adjoint_smul B (noise_ne_zero ε), hB']
    rfl
  · apply LinearPMap.eq_of_eq_graph
    ext ⟨x, y⟩
    exact (hC.2 x y).trans (hA x y).symm

/-- The generator of a smooth compactly supported function belongs to the Gibbs L² space. -/
theorem memLp_ekGenerator {V : EKPotential d} (ε : Ioc (0 : ℝ) 1)
    {f : 𝓔 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    MemLp (ekGenerator V ε f) 2 (gibbs V ε) := by
  have hcont : Continuous fun x => ⟪gradient V.U x, gradient f x⟫ :=
    (V.isEKPotential.smooth.continuous_gradient (by simp)).inner
      (hf.continuous_gradient (by simp))
  have hs : HasCompactSupport fun x => ⟪gradient V.U x, gradient f x⟫ :=
    hc.gradient.mono fun x hx h => hx (by simp only [h, inner_zero_right])
  have hlap := (hf.of_le (by simp) : ContDiff ℝ 2 f).continuous_laplacian
  exact ((hlap.memLp_of_hasCompactSupport hc.laplacian).const_smul (ε : ℝ)).sub
    (hcont.memLp_of_hasCompactSupport hs)

private theorem energyForm_gradient_of_smooth_test {V : EKPotential d} (ε : Ioc (0 : ℝ) 1)
    {f φ : 𝓔 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    energyForm V ε (gradient f) (gradient φ) =
      -(∫ x, φ x * ekGenerator V ε f x ∂gibbs V ε) := by
  let a := fun x => (ε : ℝ) * gibbsDensity V ε x
  let M := fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  let ψ : TestFunction (⊤ : Opens 𝓔) ℝ ⊤ := ⟨φ, hφ, hc, subset_univ _⟩
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hmatrix (x u v : 𝓔) : PDE.matrixBilinearForm (M x) u v = a x * ⟪v, u⟫ := by
    simp only [M, PDE.matrixBilinearForm_smul_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  have hflux (i : Fin d) : ContDiff ℝ 1
      (fun x => PDE.matrixBilinearForm (M x) (EuclideanSpace.basisFun (Fin d) ℝ i)
        (gradient f x)) := by
    simp only [hmatrix]
    exact (ha.of_le (by simp)).mul
      ((hf.gradient_right (by simp)).inner ℝ contDiff_const)
  have hd (x : 𝓔) : PDE.divMatrixGradient M f x =
      gibbsDensity V ε x * ekGenerator V ε f x :=
    Poisson.gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator V ε
      (((hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).differentiable
        one_ne_zero) x)
  have he := PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
    (mu := volume) (a := M) (g := f) (fun i => (hflux i).contDiffOn) ψ
  have hleft : energyForm V ε (gradient f) (gradient φ) =
      ∫ x, PDE.matrixBilinearForm (M x) (gradient ψ x) (gradient f x) := by
    rw [energyForm, gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity V ε).aemeasurable
      (.of_forall fun x => (gibbsDensity_pos V ε x).le), ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (ε : ℝ) * (gibbsDensity V ε x • ⟪gradient f x, gradient φ x⟫) =
        PDE.matrixBilinearForm (M x) (gradient φ x) (gradient f x)
      rw [hmatrix, smul_eq_mul, ← mul_assoc]
  rw [hleft, he, gibbs_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (continuous_gibbsDensity V ε).aemeasurable (.of_forall fun x => (gibbsDensity_pos V ε x).le)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    change φ x * PDE.divMatrixGradient M f x =
      gibbsDensity V ε x • (φ x * ekGenerator V ε f x)
    rw [hd, smul_eq_mul, mul_left_comm]

private theorem energyForm_gradient_of_memVD {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {f v : 𝓔 → ℝ} {w : 𝓔 → 𝓔}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hv : MemVD Tm ε v w) :
    energyForm V ε (gradient f) w =
      -(∫ x, ekGenerator V ε f x * v x ∂killedGibbs Tm ε) := by
  have hi : interior (Tm.A ∪ Tm.B) = interior Tm.A ∪ interior Tm.B :=
    interior_union_of_disjoint_closure (by
      simpa only [(isClosed_terminals Tm).1.closure_eq, (isClosed_terminals Tm).2.closure_eq]
        using Tm.disjoint)
  have hz : ∀ᵐ x, x ∈ interior (Tm.A ∪ Tm.B) → v x = 0 := by
    rw [hi]
    filter_upwards [hv.2.1, hv.2.2] with x hA hB hx
    exact hx.elim hA hB
  obtain ⟨φ, hφ, hlim⟩ := Poisson.zero_trace_smooth_density V Tm ε (Tm.A ∪ Tm.B)
    (Or.inl rfl) v w hv.1 hz
  have hφv : Tendsto (fun n => eLpNorm (v - φ n) 2 (gibbs V ε)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro n
    simpa only [eLpNorm_sub_comm (f := v) (g := φ n)] using
      (le_self_add : eLpNorm (φ n - v) 2 (gibbs V ε) ≤ _)
  have hφw : Tendsto (fun n => eLpNorm (w - gradient (φ n)) 2 (gibbs V ε)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro n
    simpa only [eLpNorm_sub_comm (f := w) (g := gradient (φ n))] using
      (le_add_self : eLpNorm (gradient (φ n) - w) 2 (gibbs V ε) ≤ _)
  have henergy : Tendsto (fun n => energyForm V ε (gradient f) (gradient (φ n))) atTop
      (𝓝 (energyForm V ε (gradient f) w)) := by
    have h := (tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2)
      hv.1.2.2 (fun n => (hφ n).2.1.memLp_gradient ((hφ n).1.of_le (by simp)))
      (hc.memLp_gradient (hf.of_le (by simp))) hφw).const_mul (ε : ℝ)
    simpa only [energyForm, real_inner_comm (gradient f _)] using h
  have hforcing : Tendsto
      (fun n => -(∫ x, φ n x * ekGenerator V ε f x ∂gibbs V ε)) atTop
      (𝓝 (-(∫ x, v x * ekGenerator V ε f x ∂gibbs V ε))) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      (tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2)
        hv.1.2.1 (fun n => (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2.1)
        (memLp_ekGenerator ε hf hc) hφv).neg
  have heq := tendsto_nhds_unique henergy
    (hforcing.congr fun n => (energyForm_gradient_of_smooth_test ε hf (hφ n).1 (hφ n).2.1).symm)
  rw [heq, killedGibbs, setIntegral_eq_integral_of_ae_compl_eq_zero]
  · simp only [mul_comm]
  · filter_upwards [ae_zero_on_terminals hv] with x hx h
    rw [hx (not_not.mp h), mul_zero]

/-- The killed Gibbs form has a unique self-adjoint operator, and the committor error belongs to its
domain with forcing given by the generator of the cutoff. -/
theorem committor_cutoff_operator_equation (V : EKPotential d) (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z)
    (θ : ℝ → ℝ) (hθ : IsScalarCutoff b c θ) (ε : Ioc (0 : ℝ) 1) :
    (∃! A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε),
      IsSelfAdjoint A ∧ IsDirichletOperator Tm ε A) ∧
    ∀ (A : Lp ℝ 2 (killedGibbs Tm ε) →ₗ.[ℝ] Lp ℝ 2 (killedGibbs Tm ε))
      (_hA : IsDirichletOperator Tm ε A), ∀ (h : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
        (_hh : IsCommittor Tm ε h g),
      MemVD Tm ε (fun x => h x - wellCutoff V c θ x)
        (fun x => g x - gradient (wellCutoff V c θ) x) ∧
      ∃ e : Lp ℝ 2 (killedGibbs Tm ε),
        (e : 𝓔 → ℝ) =ᵐ[killedGibbs Tm ε] (fun x => h x - wellCutoff V c θ x) ∧
        ∃ he : e ∈ A.domain,
          (A ⟨e, he⟩ : 𝓔 → ℝ) =ᵐ[killedGibbs Tm ε]
            ekGenerator V ε (wellCutoff V c θ) := by
  refine ⟨existsUnique_dirichletOperator Tm ε, ?_⟩
  intro A hA h g hh
  let f := wellCutoff V c θ
  obtain ⟨hf, hc, _, hfA, hfB, _⟩ := (exists_localization_cutoff V Tm b c hlevels).2 θ hθ
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfH := memWeightedH1_of_contDiff_of_memLp (V := V) ε hf₁
    (hf.continuous.memLp_of_hasCompactSupport hc) (hc.memLp_gradient hf₁)
  have he : MemVD Tm ε (h - f) (g - gradient f) := by
    have hhH := hh.isCapacityAdmissible
    refine ⟨⟨hhH.1.1.sub hfH.1, hhH.1.2.1.sub hfH.2.1, hhH.1.2.2.sub hfH.2.2⟩, ?_, ?_⟩
    · filter_upwards [hhH.2.1] with x hx hxa
      rw [Pi.sub_apply, hx hxa, show f x = 1 from hfA x (interior_subset hxa), sub_self]
    · filter_upwards [hhH.2.2] with x hx hxb
      rw [Pi.sub_apply, hx hxb, show f x = 0 from hfB x (interior_subset hxb), sub_self]
  have hemem : MemLp (h - f) 2 (killedGibbs Tm ε) := he.1.2.1.restrict _
  let e := hemem.toLp (h - f)
  have he' : e =ᵐ[killedGibbs Tm ε] (h - f) := hemem.coeFn_toLp
  let F := ekGenerator V ε f
  have hF : MemLp F 2 (killedGibbs Tm ε) := (memLp_ekGenerator ε hf hc).restrict _
  let y := hF.toLp F
  obtain ⟨h₀, g₀, _, hunique, hstationary, _⟩ := Poisson.committor_exists_unique V Tm ε
  have hg := (ae_gibbs_iff V ε).2 (hunique h g hh).2
  have hgraph : (e, y) ∈ A.graph := (hA e y).2 ⟨h - f, g - gradient f, he, he', by
    intro v w hv
    have hg₀ : energyForm V ε g w = energyForm V ε g₀ w := by
      unfold energyForm
      congr 1
      exact integral_congr_ae (hg.mono fun x hx => congrArg (fun t => ⟪t, w x⟫) hx)
    have hsub : energyForm V ε (g - gradient f) w =
        energyForm V ε g w - energyForm V ε (gradient f) w := by
      unfold energyForm
      simp only [Pi.sub_apply, inner_sub_left]
      rw [integral_sub (hh.1.1.2.2.integrable_inner_of_holderConjugate hv.1.2.2)
        (hfH.2.2.integrable_inner_of_holderConjugate hv.1.2.2), mul_sub]
    rw [hsub, hg₀, hstationary v w hv, zero_sub,
      energyForm_gradient_of_memVD Tm ε hf hc hv, neg_neg]
    exact integral_congr_ae (hF.coeFn_toLp.symm.mono fun x hx => congrArg (· * v x) hx)⟩
  obtain ⟨u, hu, huy⟩ := (LinearPMap.mem_graph_iff A).1 hgraph
  exact ⟨he, u.val, hu.symm ▸ he', u.property, huy ▸ hF.coeFn_toLp⟩

end EyringKramer.Localization

end
