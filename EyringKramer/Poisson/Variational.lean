/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Variational

import EyringKramer.Setting.Assumptions
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Hilbert
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Smooth liftings, the capacity minimizer and the weak Poisson solution

A compact smooth cutoff separating the terminals belongs to every weighted H¹ space.
Subtracting it identifies capacity-admissible pairs with the zero-trace space `MemVD`.
Lax–Milgram on `spaceVD` gives the unique capacity minimizer and its stationarity.
Integration against the Gibbs measure gives a continuous load on `spaceVB`.
Target coercivity then gives the unique weak Poisson solution by Lax–Milgram.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

private theorem smooth_isWeakGradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsWeakGradient f (gradient f) := by
  have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Ω := ⊤)
    (hf.of_le (by simp)).contDiffOn
  refine ⟨hf.continuous.locallyIntegrable, (hf.continuous_gradient (by simp)).locallyIntegrable,
    fun φ hφ hφc v => ?_⟩
  have hid := (hw.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul
    ⟨φ, hφ, hφc, subset_univ _⟩
  have hline (x) : lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
    (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [TestFunction.coe_mk, hline, smul_eq_mul, innerSL_apply_apply, mul_comm] using hid

/-- Smooth compactly supported functions belong to the Gibbs-weighted Sobolev space with
their classical gradients. -/
theorem memWeightedH1_of_contDiff_of_hasCompactSupport {d : ℕ} (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    MemWeightedH1 V ε f (gradient f) := by
  exact ⟨smooth_isWeakGradient hf, hf.continuous.memLp_of_hasCompactSupport hs,
    hs.memLp_gradient (hf.of_le (by simp))⟩

private theorem weightedH1_sub {d : ℕ} {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g) (hv : MemWeightedH1 V ε v h) :
    MemWeightedH1 V ε (u - v) (g - h) :=
  ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hu.2.2.sub hv.2.2⟩

private theorem weightedH1_add {d : ℕ} {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g) (hv : MemWeightedH1 V ε v h) :
    MemWeightedH1 V ε (u + v) (g + h) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, hu.2.2.add hv.2.2⟩

private theorem memVD_sub_smooth_lifting {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {u ξ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsCapacityAdmissible Tm ε u g) (hξ : MemWeightedH1 V ε ξ (gradient ξ))
    (hξA : ∀ᶠ x in 𝓝ˢ Tm.A, ξ x = 1) (hξB : Disjoint (tsupport ξ) Tm.B) :
    MemVD Tm ε (u - ξ) (g - gradient ξ) := by
  refine ⟨weightedH1_sub hu.1 hξ, ?_, ?_⟩
  · filter_upwards [hu.2.1] with x hx hxA
    simp only [Pi.sub_apply, hx hxA, hξA.self_of_nhdsSet x (interior_subset hxA), sub_self]
  · filter_upwards [hu.2.2] with x hx hxB
    have hξzero : ξ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => disjoint_left.mp hξB hs (interior_subset hxB))
    simp only [Pi.sub_apply, hx hxB, hξzero, sub_self]

/-- There is a smooth compact lifting `ζ` equal to one near `Tm.A`, zero near `Tm.B`,
and with support closure disjoint from `Tm.B`. At every `ε ∈ (0, 1]` it belongs to the
weighted Sobolev space, and capacity admissibility of `(u, g)` is equivalent to membership
of `(u - ζ, g - ∇ζ)` in the two-terminal Dirichlet space. -/
theorem smooth_lifting {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ ζ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      (∀ᶠ x in 𝓝ˢ Tm.A, ζ x = 1) ∧ (∀ᶠ x in 𝓝ˢ Tm.B, ζ x = 0) ∧
      Disjoint (tsupport ζ) Tm.B ∧ ∀ ε : Ioc (0 : ℝ) 1,
        MemWeightedH1 V ε ζ (gradient ζ) ∧
        ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          (IsCapacityAdmissible Tm ε u g ↔ MemVD Tm ε (u - ζ) (g - gradient ζ)) := by
  obtain ⟨hA, hB, hAB, _⟩ := terminals_assumptions Tm
  obtain ⟨Da, hDa, hAeq⟩ := hA
  obtain ⟨Db, _, hBeq⟩ := hB
  have hAc : IsCompact Tm.A := hAeq ▸ hDa.2.2.1.isCompact_closure
  have hBc : IsClosed Tm.B := hBeq ▸ isClosed_closure
  obtain ⟨ζ, hζ, hζc, hζsupp, _, hζA⟩ :=
    smooth_cutoffs.1 Tm.A Tm.Bᶜ hAc hBc.isOpen_compl (disjoint_left.mp hAB)
  have hdis : Disjoint (tsupport ζ) Tm.B := disjoint_left.mpr hζsupp
  have hζB : ∀ᶠ x in 𝓝ˢ Tm.B, ζ x = 0 := by
    have hneigh : (tsupport ζ)ᶜ ∈ 𝓝ˢ Tm.B :=
      (isClosed_tsupport ζ).isOpen_compl.mem_nhdsSet.mpr (disjoint_right.mp hdis)
    filter_upwards [hneigh] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  refine ⟨ζ, hζ, hζc, hζA, hζB, hdis, fun ε => ?_⟩
  have hζH := memWeightedH1_of_contDiff_of_hasCompactSupport V ε hζ hζc
  refine ⟨hζH, fun u g => ⟨?_, ?_⟩⟩
  · intro hu
    exact memVD_sub_smooth_lifting hu hζH hζA hdis
  · rintro ⟨hu, huA, huB⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [sub_add_cancel] using weightedH1_add hu hζH
    · filter_upwards [huA] with x hx hxA
      have heq := hx hxA
      change u x - ζ x = 0 at heq
      rw [hζA.self_of_nhdsSet x (interior_subset hxA)] at heq
      exact sub_eq_zero.mp heq
    · filter_upwards [huB] with x hx hxB
      have heq := hx hxB
      change u x - ζ x = 0 at heq
      rwa [hζB.self_of_nhdsSet x (interior_subset hxB), sub_zero] at heq

/-- Taking the Gibbs integral of the value defines a continuous linear functional on the
target Dirichlet space. Its absolute value is bounded by the Gibbs-weighted `L²` norm of
the value times the square root of the total Gibbs mass. -/
theorem poisson_load_continuous {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    ∃ F : spaceVB Tm ε →L[ℝ] ℝ,
      (∀ J : spaceVB Tm ε, F J = ∫ x, jetValue (J : H1Jet V ε) x ∂gibbs V ε) ∧
      ∀ J : spaceVB Tm ε, |F J| ≤ Real.sqrt ((gibbs V ε Set.univ).toReal) *
        (eLpNorm (jetValue (J : H1Jet V ε)) 2 (gibbs V ε)).toReal := by
  let ν := (gibbs V ε).restrict
    ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))
  have hmass := gibbs_mass_finite V ε
  have hν : ν Set.univ < ∞ := by
    simpa only [ν, gibbs_restrict_top] using hmass
  let value : spaceVB Tm ε →L[ℝ] Lp ℝ 2 ν :=
    TauCeti.Sobolev1JetLp.valueL.comp (spaceVB Tm ε).subtypeL
  let F : spaceVB Tm ε →L[ℝ] ℝ :=
    (Set.setIntegralLp (μ := ν) (p := 2) (𝕜 := ℝ) Set.univ hν).comp value
  have hF (J : spaceVB Tm ε) : F J = ∫ x, jetValue (J : H1Jet V ε) x ∂gibbs V ε := by
    simp only [F, value, ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
      Submodule.subtypeL_apply, setIntegral_univ, TauCeti.Sobolev1JetLp.valueL_apply,
      jetValue, ν, gibbs_restrict_top]
  let instFiniteGibbsForLoad : IsFiniteMeasure (gibbs V ε) := ⟨hmass⟩
  refine ⟨F, hF, fun J => ?_⟩
  rw [hF]
  have hJ := memLp_jetValue (J : H1Jet V ε)
  have hcs := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs V ε)
    (fun _ => (1 : ℝ)) (jetValue (J : H1Jet V ε)) (memLp_const 1) hJ).2
  calc
    _ ≤ ∫ x, |jetValue (J : H1Jet V ε) x| ∂gibbs V ε := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := gibbs V ε) (jetValue (J : H1Jet V ε))
    _ ≤ _ := by
      rw [toReal_eLpNorm, lpNorm_two_eq_sqrt_integral_norm_sq hJ.aestronglyMeasurable]
      simpa only [RCLike.inner_apply, conj_trivial, mul_one, norm_one, one_pow,
        integral_const, smul_eq_mul, measureReal_def] using hcs

/-! ## The affine Dirichlet minimizer -/

/-- Weighted Sobolev membership is invariant under volume-almost-everywhere equality of
the value and weak gradient. -/
theorem _root_.EyringKramer.MemWeightedH1.congr_ae {d : ℕ} {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemWeightedH1 V ε u g) (hv : u =ᵐ[volume] v) (hk : g =ᵐ[volume] k) :
    MemWeightedH1 V ε v k :=
  ⟨hu.1.congr_ae hv hk, hu.2.1.ae_eq ((ae_gibbs_iff V ε).2 hv),
    hu.2.2.ae_eq ((ae_gibbs_iff V ε).2 hk)⟩

private theorem memVD_congr_ae {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemVD Tm ε u g) (hv : u =ᵐ[volume] v) (hk : g =ᵐ[volume] k) :
    MemVD Tm ε v k := by
  refine ⟨hu.1.congr_ae hv hk, ?_, ?_⟩
  · filter_upwards [hu.2.1, hv] with x hx hxe hxA
    exact hxe.symm.trans (hx hxA)
  · filter_upwards [hu.2.2, hv] with x hx hxe hxB
    exact hxe.symm.trans (hx hxB)

/-- The energy form depends only on the Gibbs-almost-everywhere classes of its two arguments. -/
theorem energyForm_congr_ae_gibbs {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {g g' k k' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : g =ᵐ[gibbs V ε] g') (hk : k =ᵐ[gibbs V ε] k') :
    energyForm V ε g k = energyForm V ε g' k' := by
  unfold energyForm
  congr 1
  apply integral_congr_ae
  filter_upwards [hg, hk] with x hx hy
  rw [hx, hy]

private theorem energyForm_congr_ae {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {g g' k k' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : g =ᵐ[volume] g') (hk : k =ᵐ[volume] k') :
    energyForm V ε g k = energyForm V ε g' k' :=
  energyForm_congr_ae_gibbs V ε ((ae_gibbs_iff V ε).2 hg) ((ae_gibbs_iff V ε).2 hk)

private theorem energyBilin_symm {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (J K : weightedH1 V ε) : energyBilin V ε J K = energyBilin V ε K J := by
  rw [energyBilin_apply, energyBilin_apply]
  unfold energyForm
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_inner_comm _ _

private def dirichletInclusion {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : spaceVD Tm ε →L[ℝ] weightedH1 V ε :=
  (spaceVD Tm ε).subtypeL.codRestrict (weightedH1 V ε) (fun J => J.property.1.1)

private def dirichletForm {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : spaceVD Tm ε →L[ℝ] spaceVD Tm ε →L[ℝ] ℝ :=
  (energyBilin V ε).bilinearComp (dirichletInclusion Tm ε) (dirichletInclusion Tm ε)

private theorem dirichletForm_apply {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (J K : spaceVD Tm ε) :
    dirichletForm Tm ε J K = energyForm V ε
      (jetGradient (J : H1Jet V ε)) (jetGradient (K : H1Jet V ε)) :=
  energyBilin_apply V ε _ _

private theorem dirichletForm_coercive {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : IsCoercive (dirichletForm Tm ε) := by
  obtain ⟨C, hC, hbound⟩ := two_terminal_coercivity V Tm 1 zero_lt_one
  let M := C * (ε : ℝ)⁻¹ * Real.exp (1 / (ε : ℝ)) + (ε : ℝ)⁻¹
  have hε := noise_pos ε
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, fun J => ?_⟩
  have hJ := memVD_jet J.property
  have hnorm : ‖J‖ ^ 2 = (∫ x, jetValue (J : H1Jet V ε) x ^ 2 ∂gibbs V ε) +
      ∫ x, ‖jetGradient (J : H1Jet V ε) x‖ ^ 2 ∂gibbs V ε :=
    (weighted_weak_gradient_closed (gibbsDensity V ε) (continuous_gibbsDensity V ε)
      (gibbsDensity_pos V ε)).1.2.2.1 (J : H1Jet V ε)
  have henergy : (∫ x, ‖jetGradient (J : H1Jet V ε) x‖ ^ 2 ∂gibbs V ε) =
      (ε : ℝ)⁻¹ * dirichletForm Tm ε J J := by
    rw [dirichletForm_apply, energyForm]
    simp only [real_inner_self_eq_norm_sq]
    rw [← mul_assoc, inv_mul_cancel₀ (noise_pos ε).ne', one_mul]
  have hbound' := hbound ε _ _ hJ
  rw [← dirichletForm_apply Tm ε J J] at hbound'
  have hle : ‖J‖ ^ 2 ≤ M * dirichletForm Tm ε J J := by
    rw [hnorm, henergy]
    dsimp only [M]
    rw [add_mul]
    exact add_le_add hbound' le_rfl
  calc
    M⁻¹ * ‖J‖ * ‖J‖ = M⁻¹ * ‖J‖ ^ 2 := by ring
    _ ≤ M⁻¹ * (M * dirichletForm Tm ε J J) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

private def toDirichletJet {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {ε : Ioc (0 : ℝ) 1} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemVD Tm ε u g) : spaceVD Tm ε := by
  refine ⟨toH1Jet hu.1, ⟨toH1Jet_mem hu.1, ?_⟩, ?_⟩
  · filter_upwards [jetValue_toH1Jet hu.1, hu.2.1] with x hx hA hxA
    exact hx.trans (hA hxA)
  · filter_upwards [jetValue_toH1Jet hu.1, hu.2.2] with x hx hB hxB
    exact hx.trans (hB hxB)

/-- The capacity minimizer exists, and its value and gradient are unique
Lebesgue-almost everywhere. Its energy pairing with every two-terminal zero-trace test
vanishes. If `ζ` is smooth, compactly supported, equal to one near `A`, and has support closure
disjoint from `B`, then `(h - ζ, g - ∇ζ)` belongs to `MemVD`. -/
theorem committor_exists_unique {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    ∃ h : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCommittor Tm ε h g ∧
        (∀ (q : EuclideanSpace ℝ (Fin d) → ℝ)
          (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsCommittor Tm ε q k → q =ᵐ[volume] h ∧ k =ᵐ[volume] g) ∧
        (∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          MemVD Tm ε v w → energyForm V ε g w = 0) ∧
        ∀ ζ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
          (∀ᶠ x in 𝓝ˢ Tm.A, ζ x = 1) → Disjoint (tsupport ζ) Tm.B →
          MemVD Tm ε (h - ζ) (g - gradient ζ) := by
  obtain ⟨ζ, _, _, _, _, _, hζall⟩ := smooth_lifting V Tm
  obtain ⟨hζH, hζaffine⟩ := hζall ε
  let Z := toWeightedH1 hζH
  let i := dirichletInclusion Tm ε
  let a := dirichletForm Tm ε
  let F : spaceVD Tm ε →L[ℝ] ℝ := -((energyBilin V ε Z).comp i)
  let lift (J : spaceVD Tm ε) : weightedH1 V ε := i J + Z
  have instCompleteTwoTerminalDirichlet : CompleteSpace (spaceVD Tm ε) :=
    ((weighted_weak_gradient_closed (gibbsDensity V ε) (continuous_gibbsDensity V ε)
      (gibbsDensity_pos V ε)).2 V Tm ε).2.1
  have hsymm (J K : spaceVD Tm ε) : a J K = a K J :=
    energyBilin_symm V ε (i J) (i K)
  obtain ⟨u, hsol, _, hprinciple⟩ := lax_milgram a (dirichletForm_coercive V Tm ε) F
  obtain ⟨hmin, hunique⟩ := hprinciple hsymm
  have hquadratic (J : spaceVD Tm ε) :
      energyBilin V ε (lift J) (lift J) =
        2 * ((1 / 2 : ℝ) * a J J - F J) + energyBilin V ε Z Z := by
    change energyBilin V ε (i J + Z) (i J + Z) =
      2 * ((1 / 2 : ℝ) * energyBilin V ε (i J) (i J) -
        -energyBilin V ε Z (i J)) + energyBilin V ε Z Z
    let J₀ : H1Jet V ε := i J
    let Z₀ : H1Jet V ε := Z
    have hadd := jetGradient_add J₀ Z₀
    simp only [energyBilin_apply]
    change energyForm V ε (jetGradient (J₀ + Z₀)) (jetGradient (J₀ + Z₀)) =
      2 * ((1 / 2 : ℝ) * energyForm V ε (jetGradient J₀) (jetGradient J₀) -
        -energyForm V ε (jetGradient Z₀) (jetGradient J₀)) +
        energyForm V ε (jetGradient Z₀) (jetGradient Z₀)
    rw [energyForm_congr_ae V ε hadd hadd,
      energyForm_add_add_self V ε (memLp_jetGradient J₀) (memLp_jetGradient Z₀),
      energyForm_comm V ε (jetGradient J₀) (jetGradient Z₀)]
    ring
  have hvalue (J : spaceVD Tm ε) :
      jetValue (lift J : H1Jet V ε) =ᵐ[volume] jetValue (J : H1Jet V ε) + ζ := by
    filter_upwards [jetValue_add (i J : H1Jet V ε) (Z : H1Jet V ε),
      jetValue_toH1Jet hζH] with x hx hy
    exact hx.trans (congrArg (fun t => jetValue (J : H1Jet V ε) x + t) hy)
  have hgradient (J : spaceVD Tm ε) :
      jetGradient (lift J : H1Jet V ε) =ᵐ[volume]
        jetGradient (J : H1Jet V ε) + gradient ζ := by
    filter_upwards [jetGradient_add (i J : H1Jet V ε) (Z : H1Jet V ε),
      jetGradient_toH1Jet hζH] with x hx hy
    exact hx.trans (congrArg (fun t => jetGradient (J : H1Jet V ε) x + t) hy)
  have hadmissible (J : spaceVD Tm ε) : IsCapacityAdmissible Tm ε
      (jetValue (lift J : H1Jet V ε)) (jetGradient (lift J : H1Jet V ε)) := by
    apply (hζaffine _ _).mpr
    apply memVD_congr_ae (memVD_jet J.property)
    · filter_upwards [hvalue J] with x hx
      simp only [Pi.sub_apply, hx, Pi.add_apply, add_sub_cancel_right]
    · filter_upwards [hgradient J] with x hx
      simp only [Pi.sub_apply, hx, Pi.add_apply, add_sub_cancel_right]
  have hrepresent (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hq : IsCapacityAdmissible Tm ε q k) :
      ∃ J : spaceVD Tm ε, jetValue (lift J : H1Jet V ε) =ᵐ[volume] q ∧
        jetGradient (lift J : H1Jet V ε) =ᵐ[volume] k := by
    have hD := (hζaffine q k).mp hq
    let J := toDirichletJet hD
    refine ⟨J, ?_, ?_⟩
    · filter_upwards [hvalue J, jetValue_toH1Jet hD.1] with x hx hy
      change jetValue (J : H1Jet V ε) x = q x - ζ x at hy
      rw [hx, Pi.add_apply, hy, sub_add_cancel]
    · filter_upwards [hgradient J, jetGradient_toH1Jet hD.1] with x hx hy
      change jetGradient (J : H1Jet V ε) x = k x - gradient ζ x at hy
      rw [hx, Pi.add_apply, hy, sub_add_cancel]
  let h := jetValue (lift u : H1Jet V ε)
  let g := jetGradient (lift u : H1Jet V ε)
  have hminEnergy (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hq : IsCapacityAdmissible Tm ε q k) : energyForm V ε g g ≤ energyForm V ε k k := by
    obtain ⟨J, _, hJg⟩ := hrepresent q k hq
    calc
      _ = energyBilin V ε (lift u) (lift u) := (energyBilin_apply V ε _ _).symm
      _ ≤ energyBilin V ε (lift J) (lift J) := by
        rw [hquadratic, hquadratic]
        linarith only [hmin J]
      _ = _ := (energyBilin_apply V ε _ _).trans (energyForm_congr_ae V ε hJg hJg)
  have hc : IsCommittor Tm ε h g := by
    refine ⟨hadmissible u, le_antisymm ?_ (capacity_le_energy (hadmissible u))⟩
    rw [capacity_eq_iInf_energy]
    refine le_iInf fun q => le_iInf fun k => le_iInf fun hq => ?_
    rw [energy_eq_ofReal_energyForm V ε (hadmissible u).1.2.2,
      energy_eq_ofReal_energyForm V ε hq.1.2.2]
    exact ENNReal.ofReal_le_ofReal (hminEnergy q k hq)
  refine ⟨h, g, hc, ?_, ?_, ?_⟩
  · intro q k hq
    obtain ⟨J, hJv, hJg⟩ := hrepresent q k hq.1
    have hnonneg (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
        0 ≤ energyForm V ε k k := by
      unfold energyForm
      exact mul_nonneg (noise_pos ε).le (integral_nonneg fun x => by
        rw [real_inner_self_eq_norm_sq]
        exact sq_nonneg _)
    have heq : energyForm V ε k k = energyForm V ε g g := by
      apply (ENNReal.ofReal_eq_ofReal_iff (hnonneg k) (hnonneg g)).mp
      rw [← energy_eq_ofReal_energyForm V ε hq.1.1.2.2,
        ← energy_eq_ofReal_energyForm V ε hc.1.1.2.2, hq.2, hc.2]
    have hJenergy : energyBilin V ε (lift J) (lift J) =
        energyBilin V ε (lift u) (lift u) := by
      rw [energyBilin_apply, energyBilin_apply]
      exact (energyForm_congr_ae V ε hJg hJg).trans heq
    have hJu : J = u := by
      apply hunique J
      intro K
      have henergy_le : energyBilin V ε (lift J) (lift J) ≤
          energyBilin V ε (lift K) (lift K) := by
        rw [hJenergy, hquadratic, hquadratic]
        linarith only [hmin K]
      rw [hquadratic, hquadratic] at henergy_le
      linarith only [henergy_le]
    rw [hJu] at hJv hJg
    exact ⟨hJv.symm, hJg.symm⟩
  · intro v w hv
    let J := toDirichletJet hv
    calc
      energyForm V ε g w = energyBilin V ε (lift u) (i J) := by
        rw [energyBilin_apply]
        exact energyForm_congr_ae V ε (Filter.EventuallyEq.rfl)
          (jetGradient_toH1Jet hv.1).symm
      _ = a u J + energyBilin V ε Z (i J) := by
        change energyBilin V ε (i u + Z) (i J) = _
        rw [map_add, add_apply]
        rfl
      _ = 0 := by
        rw [hsol]
        exact neg_add_cancel _
  · intro ξ hξ hξc hξA hξB
    exact memVD_sub_smooth_lifting hc.1
      (memWeightedH1_of_contDiff_of_hasCompactSupport V ε hξ hξc) hξA hξB

/-- A capacity minimizer takes values in `[0, 1]` almost everywhere for the Gibbs measure. -/
theorem committor_bounds {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hh : IsCommittor Tm ε h g) : ∀ᵐ x ∂gibbs V ε, 0 ≤ h x ∧ h x ≤ 1 := by
  classical
  let F : ℝ → ℝ := fun t => min (max t 0) 1
  let v := F ∘ h
  let w := {x | 0 < h x ∧ h x < 1}.indicator g
  have hF : LipschitzWith 1 F := (LipschitzWith.id.max_const 0).min_const 1
  have hF0 : F 0 = 0 := by norm_num [F]
  have hF1 : F 1 = 1 := by norm_num [F]
  have hbelow {t : ℝ} (ht : t < 0) : F =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp only [F, max_eq_right hs.le, min_eq_left zero_le_one]
  have hmiddle {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : F =ᶠ[𝓝 t] id := by
    filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds ht1] with s hs0 hs1
    change min (max s 0) 1 = s
    rw [max_eq_left hs0.le, min_eq_left hs1.le]
  have habove {t : ℝ} (ht : 1 < t) : F =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact min_eq_right ((le_max_left s 0).trans' hs.le)
  have hlocal := memH1LocOn_top_of_memWeightedH1 hh.1.1
  have haffine (t : ℝ) (ht : t ∉ ({0, 1} : Finset ℝ)) :
      ∃ a b : ℝ, ∀ᶠ s in 𝓝 t, F s = a * s + b := by
    have ht0 : t ≠ 0 := fun heq => ht (by simp only [heq, Finset.mem_insert_self])
    have ht1 : t ≠ 1 := fun heq => ht (by simp only [heq, Finset.mem_insert,
      Finset.mem_singleton, or_true])
    rcases lt_or_gt_of_ne ht0 with hl | hr
    · exact ⟨0, 0, (hbelow hl).mono fun _ hs => by
        simpa only [zero_mul, add_zero] using hs⟩
    · rcases lt_or_gt_of_ne ht1 with hl | hr1
      · exact ⟨1, 0, (hmiddle hr hl).mono fun _ hs => by
          simpa only [id_eq, one_mul, add_zero] using hs⟩
      · exact ⟨0, 1, (habove hr1).mono fun _ hs => by
          simpa only [zero_mul, zero_add] using hs⟩
  have hchain := (sobolev_piecewise_affine_chain ⊤ h g hlocal F 1 hF {0, 1}
    haffine).1.1
  have hgradient (x : EuclideanSpace ℝ (Fin d)) :
      (if h x ∈ ({0, 1} : Finset ℝ) then 0 else deriv F (h x)) • g x = w x := by
    rcases lt_trichotomy (h x) 0 with hx | hx | hx
    · have hderiv := ((hasDerivAt_const (h x) (0 : ℝ)).congr_of_eventuallyEq
        (hbelow hx)).deriv
      simp only [Finset.mem_insert, hx.ne, Finset.mem_singleton,
        ne_of_lt (hx.trans zero_lt_one), or_self, ↓reduceIte, hderiv, zero_smul,
        mem_ofPred_eq, hx.not_gt, false_and, not_false_eq_true, indicator_of_notMem, w]
    · simp only [hx, Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false,
        ↓reduceIte, zero_smul, mem_ofPred_eq, lt_self_iff_false, zero_lt_one, and_true,
        not_false_eq_true, indicator_of_notMem, w]
    · rcases lt_trichotomy (h x) 1 with hy | hy | hy
      · have hderiv := ((hasDerivAt_id (h x)).congr_of_eventuallyEq
          (hmiddle hx hy)).deriv
        simp only [Finset.mem_insert, hx.ne', Finset.mem_singleton, hy.ne, or_self,
          ↓reduceIte, hderiv, one_smul, mem_ofPred_eq, hx, hy, and_self, indicator_of_mem, w]
      · simp only [hy, Finset.mem_insert, one_ne_zero, Finset.mem_singleton, or_true,
          ↓reduceIte, zero_smul, mem_ofPred_eq, zero_lt_one, lt_self_iff_false, and_false,
          not_false_eq_true, indicator_of_notMem, w]
      · have hderiv := ((hasDerivAt_const (h x) (1 : ℝ)).congr_of_eventuallyEq
          (habove hy)).deriv
        simp only [Finset.mem_insert, hx.ne', Finset.mem_singleton, hy.ne', or_self,
          ↓reduceIte, hderiv, zero_smul, mem_ofPred_eq, hy.not_gt, and_false,
          not_false_eq_true, indicator_of_notMem, w]
  simp only [hgradient] at hchain
  have hvw : IsWeakGradient v w := isWeakGradient_iff_hasWeakFDerivOn_top.mpr hchain
  have hv : IsCapacityAdmissible Tm ε v w := by
    refine ⟨⟨hvw, hF.comp_memLp hF0 hh.1.1.2.1, ?_⟩, ?_, ?_⟩
    · exact hh.1.1.2.2.indicator
        ((nullMeasurableSet_lt aemeasurable_const hh.1.1.2.1.aemeasurable).inter
          (nullMeasurableSet_lt hh.1.1.2.1.aemeasurable aemeasurable_const))
    · filter_upwards [hh.1.2.1] with x hx hxA
      change F (h x) = 1
      rw [hx hxA, hF1]
    · filter_upwards [hh.1.2.2] with x hx hxB
      change F (h x) = 0
      rw [hx hxB, hF0]
  have henergy : energy V ε w ≤ energy V ε g := by
    unfold energy
    refine mul_le_mul_right ?_ _
    apply lintegral_mono
    intro x
    exact pow_le_pow_left' (eNorm_indicator_le_eNorm_self g x) 2
  have hclip : IsCommittor Tm ε v w :=
    ⟨hv, le_antisymm (henergy.trans_eq hh.2) (capacity_le_energy hv)⟩
  obtain ⟨q, k, _, hunique, _⟩ := committor_exists_unique V Tm ε
  have heq : h =ᵐ[volume] v := (hunique h g hh).1.trans (hunique v w hclip).1.symm
  filter_upwards [(ae_gibbs_iff V ε).2 heq] with x hx
  rw [hx]
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- The weak Poisson equation on the target Dirichlet space has a solution whose value and
weak gradient are unique Lebesgue-almost everywhere. -/
theorem weak_poisson_exists_unique {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    ∃ T : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsWeakPoissonSolution Tm ε T g ∧
        ∀ (S : EuclideanSpace ℝ (Fin d) → ℝ)
          (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsWeakPoissonSolution Tm ε S k → S =ᵐ[volume] T ∧ k =ᵐ[volume] g := by
  have hclosed := weighted_weak_gradient_closed (gibbsDensity V ε)
    (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε)
  have instCompleteTargetDirichletForPoisson : CompleteSpace (spaceVB Tm ε) :=
    (hclosed.2 V Tm ε).2.2.1
  let i : spaceVB Tm ε →L[ℝ] weightedH1 V ε :=
    (spaceVB Tm ε).subtypeL.codRestrict _ (fun J => spaceVB_le_weightedH1 Tm ε J.property)
  let a := (energyBilin V ε).bilinearComp i i
  have ha (J K : spaceVB Tm ε) : a J K =
      energyForm V ε (jetGradient (J : H1Jet V ε)) (jetGradient (K : H1Jet V ε)) :=
    energyBilin_apply V ε (i J) (i K)
  have hcoercive : IsCoercive a := by
    obtain ⟨C, hC, hbound⟩ := target_coercivity V Tm ε
    have hε := noise_pos ε
    have hM : 0 < C + (ε : ℝ)⁻¹ := add_pos hC (inv_pos.mpr hε)
    refine ⟨(C + (ε : ℝ)⁻¹)⁻¹, inv_pos.mpr hM, fun J => ?_⟩
    rw [mul_assoc, ← pow_two, inv_mul_le_iff₀ hM]
    have hnorm : ‖J‖ ^ 2 = (∫ x, jetValue (J : H1Jet V ε) x ^ 2 ∂gibbs V ε) +
        ∫ x, ‖jetGradient (J : H1Jet V ε) x‖ ^ 2 ∂gibbs V ε :=
      hclosed.1.2.2.1 (J : H1Jet V ε)
    have hgrad : (∫ x, ‖jetGradient (J : H1Jet V ε) x‖ ^ 2 ∂gibbs V ε) =
        (ε : ℝ)⁻¹ * a J J := by
      rw [ha, energyForm]
      simp only [real_inner_self_eq_norm_sq, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    have hvalue := hbound _ _ (memVB_jet J.property)
    rw [← ha J J] at hvalue
    rw [hnorm, hgrad, add_mul]
    exact add_le_add hvalue le_rfl
  obtain ⟨F, hF, _⟩ := poisson_load_continuous V Tm ε
  obtain ⟨U, hU, hunique, _⟩ := lax_milgram a hcoercive F
  let toJet {v : EuclideanSpace ℝ (Fin d) → ℝ}
      {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hv : MemVB Tm ε v w) : spaceVB Tm ε := by
    refine ⟨toH1Jet hv.1, toH1Jet_mem hv.1, ?_⟩
    filter_upwards [jetValue_toH1Jet hv.1, hv.2] with x hx hzero hxB
    exact hx.trans (hzero hxB)
  refine ⟨jetValue (U : H1Jet V ε), jetGradient (U : H1Jet V ε),
    ⟨memVB_jet U.property, ?_⟩, ?_⟩
  · intro v w hv
    let J := toJet hv
    calc
      energyForm V ε (jetGradient (U : H1Jet V ε)) w = a U J :=
        ((ha U J).trans (energyForm_congr_ae V ε EventuallyEq.rfl
          (jetGradient_toH1Jet hv.1))).symm
      _ = F J := hU J
      _ = ∫ x, v x ∂gibbs V ε :=
        (hF J).trans (integral_congr_ae ((ae_gibbs_iff V ε).2 (jetValue_toH1Jet hv.1)))
  · intro S k hS
    let J := toJet hS.memVB
    have hJU : J = U := hunique J fun K => calc
      a J K = energyForm V ε k (jetGradient (K : H1Jet V ε)) :=
        (ha J K).trans (energyForm_congr_ae V ε (jetGradient_toH1Jet hS.memVB.1)
          EventuallyEq.rfl)
      _ = ∫ x, jetValue (K : H1Jet V ε) x ∂gibbs V ε :=
        hS.2 _ _ (memVB_jet K.property)
      _ = F K := (hF K).symm
    have hv : jetValue (J : H1Jet V ε) =ᵐ[volume] S := jetValue_toH1Jet hS.memVB.1
    have hg : jetGradient (J : H1Jet V ε) =ᵐ[volume] k := jetGradient_toH1Jet hS.memVB.1
    rw [hJU] at hv hg
    exact ⟨hv.symm, hg.symm⟩

/-- Every weak Poisson solution is nonnegative Gibbs-almost everywhere. -/
theorem weak_poisson_nonneg {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsWeakPoissonSolution Tm ε T g) : ∀ᵐ x ∂gibbs V ε, 0 ≤ T x := by
  classical
  let F : ℝ → ℝ := fun t => min t 0
  let v := F ∘ T
  let w := {x | T x < 0}.indicator g
  have hF : LipschitzWith 1 F := LipschitzWith.id.min_const 0
  have hneg {t : ℝ} (ht : t < 0) : F =ᶠ[𝓝 t] id := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    exact min_eq_left hs.le
  have hpos {t : ℝ} (ht : 0 < t) : F =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact min_eq_right hs.le
  have hlocal := memH1LocOn_top_of_memWeightedH1 hT.memVB.1
  have haffine (t : ℝ) (ht : t ∉ ({0} : Finset ℝ)) :
      ∃ a b : ℝ, ∀ᶠ s in 𝓝 t, F s = a * s + b := by
    rcases lt_or_gt_of_ne (show t ≠ 0 by simpa only [Finset.mem_singleton] using ht) with hl | hr
    · exact ⟨1, 0, (hneg hl).mono fun _ hs => by
        simpa only [id_eq, one_mul, add_zero] using hs⟩
    · exact ⟨0, 0, (hpos hr).mono fun _ hs => by simpa only [zero_mul, add_zero] using hs⟩
  have hchain := (sobolev_piecewise_affine_chain ⊤ T g hlocal F 1 hF {0} haffine).1.1
  have hgradient (x : EuclideanSpace ℝ (Fin d)) :
      (if T x ∈ ({0} : Finset ℝ) then 0 else deriv F (T x)) • g x = w x := by
    rcases lt_trichotomy (T x) 0 with hx | hx | hx
    · have hderiv := ((hasDerivAt_id (T x)).congr_of_eventuallyEq (hneg hx)).deriv
      simp only [Finset.mem_singleton, hx.ne, ite_false, hderiv, one_smul,
        w, indicator_of_mem (show x ∈ {y | T y < 0} from hx)]
    · simp only [w, Finset.mem_singleton, hx, ite_true, zero_smul, indicator_apply,
        mem_ofPred_eq, lt_irrefl, ite_false]
    · have hderiv := ((hasDerivAt_const (T x) (0 : ℝ)).congr_of_eventuallyEq (hpos hx)).deriv
      simp only [w, Finset.mem_singleton, hx.ne', ite_false, hderiv, zero_smul, indicator_apply,
        mem_ofPred_eq, hx.not_gt]
  simp only [hgradient] at hchain
  have hvw : IsWeakGradient v w := isWeakGradient_iff_hasWeakFDerivOn_top.mpr hchain
  have hv : MemVB Tm ε v w := by
    refine ⟨⟨hvw, hF.comp_memLp (min_self 0) hT.memVB.1.2.1, ?_⟩, ?_⟩
    · exact hT.memVB.1.2.2.indicator
        (nullMeasurableSet_lt hT.memVB.1.2.1.aemeasurable aemeasurable_const)
    · filter_upwards [hT.memVB.2] with x hx hxB
      change min (T x) 0 = 0
      rw [hx hxB, min_self]
  have henergy : energyForm V ε g w = energyForm V ε w w := by
    unfold energyForm
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : T x < 0
    · simp only [w, indicator_apply, mem_ofPred_eq, hx, ite_true]
    · simp only [w, indicator_apply, mem_ofPred_eq, hx, ite_false, inner_zero_right]
  have hle : energyForm V ε w w ≤ 0 := by
    rw [← henergy, hT.2 v w hv]
    exact integral_nonpos fun x => min_le_right (T x) 0
  obtain ⟨M, hM, hbound⟩ := target_coercivity V Tm ε
  have hsquare : (∫ x, v x ^ 2 ∂gibbs V ε) = 0 :=
    le_antisymm ((hbound v w hv).trans (mul_nonpos_of_nonneg_of_nonpos hM.le hle))
      (integral_nonneg fun x => sq_nonneg (v x))
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v x))
    hv.1.2.1.integrable_sq).mp hsquare
  filter_upwards [hzero] with x hx
  have hmin : min (T x) 0 = 0 := sq_eq_zero_iff.mp hx
  simpa only [hmin] using min_le_left (T x) 0

end EyringKramer.Poisson

end
