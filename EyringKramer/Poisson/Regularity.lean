/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects

import EyringKramer.Poisson.Variational
import EyringKramer.Poisson.Elliptic
import EyringKramer.Poisson.Sobolev
import EyringKramer.Poisson.RegularityGeometry
import EyringKramer.Poisson.RegularityGenerator
import EyringKramer.Poisson.RegularityTrace
import EyringKramer.Poisson.RegularityPoissonTrace
import EyringKramer.Poisson.RegularityPoissonGenerator
import EyringKramer.Lib.Sobolev.WeakDifferential
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Smooth representatives of the committor and Poisson solution

Stationarity transfers from the minimizer selected by `committor_exists_unique` to any
committor. Scalar interior and boundary regularity then give a continuous representative,
smooth off the terminals and smooth from the exterior up to their boundaries. Its classical
equation follows by integration by parts and the identification of the Gibbs generator.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- Every committor is stationary against zero-trace weighted Sobolev tests. -/
private theorem committor_energyForm_eq_zero (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : IsCommittor Tm ε h g)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : MemVD Tm ε v w) : energyForm V ε g w = 0 := by
  obtain ⟨_, g₀, _, hunique, hstationary, _⟩ := committor_exists_unique V Tm ε
  have hg : g =ᵐ[gibbs V ε] g₀ := (ae_gibbs_iff V ε).2 (hunique h g hh).2
  calc
    energyForm V ε g w = energyForm V ε g₀ w := by
      unfold energyForm
      congr 1
      exact integral_congr_ae (hg.mono fun x hx => congrArg (fun z => ⟪z, w x⟫) hx)
    _ = 0 := hstationary v w hv

/-- The scalar energy integral for a supported test is its weighted energy pairing. -/
private theorem setIntegral_gibbs_gradient_eq_energyForm (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) (W : Set 𝓔) (g : 𝓔 → 𝓔) (φ : 𝓔 → ℝ)
    (hs : tsupport φ ⊆ W) :
    (∫ x in W, (ε : ℝ) * gibbsDensity V ε x * ⟪g x, gradient φ x⟫) =
      energyForm V ε g (gradient φ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [TauCeti.gradient_of_notMem_tsupport (fun h => hx (hs h)),
      inner_zero_right, mul_zero])]
  rw [energyForm, gibbs_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_gibbsDensity V ε).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]

/-- A committor solves the scalar divergence equation on every open set off the terminals. -/
private theorem committor_isWeakEllipticSolution (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {h : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hh : IsCommittor Tm ε h g) (W : TopologicalSpace.Opens 𝓔)
    (hW : (W : Set 𝓔) ⊆ (Tm.A ∪ Tm.B)ᶜ) :
    IsWeakEllipticSolution W (fun x => (ε : ℝ) * gibbsDensity V ε x) 0 h g := by
  refine ⟨memH1LocOn_of_memWeightedH1 hh.1.1 W, ?_⟩
  intro φ hφ hc hs
  have hφH := memWeightedH1_of_contDiff_of_hasCompactSupport V ε hφ hc
  have hv : MemVD Tm ε φ (gradient φ) := by
    refine ⟨hφH, Eventually.of_forall ?_, Eventually.of_forall ?_⟩
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport fun hxφ =>
        hW (hs hxφ) (Or.inl (interior_subset hx))
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport fun hxφ =>
        hW (hs hxφ) (Or.inr (interior_subset hx))
  rw [setIntegral_gibbs_gradient_eq_energyForm V ε W g φ hs,
    committor_energyForm_eq_zero V Tm ε hh φ (gradient φ) hv]
  simp only [Pi.zero_apply, zero_mul, integral_zero]

/-- Off the terminals a committor has a smooth representative in its Lebesgue class. -/
private theorem committor_exists_interior_representative (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {h : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hh : IsCommittor Tm ε h g) (W : TopologicalSpace.Opens 𝓔)
    (hW : (W : Set 𝓔) ⊆ (Tm.A ∪ Tm.B)ᶜ) :
    ∃ v : 𝓔 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v W ∧
      v =ᵐ[volume.restrict (W : Set 𝓔)] h := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ε : ℝ) * gibbsDensity V ε x) :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hpos (x : 𝓔) (_ : x ∈ W) : 0 < (ε : ℝ) * gibbsDensity V ε x :=
    mul_pos (noise_pos ε) (gibbsDensity_pos V ε x)
  have hweak := committor_isWeakEllipticSolution V Tm ε hh W hW
  obtain ⟨_, _, _, _, _, _, hregular⟩ := scalar_elliptic_interior_regularity W
    (fun x => (ε : ℝ) * gibbsDensity V ε x) ha.contDiffOn hpos
    ∅ isCompact_empty (empty_subset _) 0
  obtain ⟨v, hv, hvh, _⟩ := hregular 0 h g contDiffOn_const hweak
  exact ⟨v, hv, hvh⟩

private theorem smoothUpTo_of_contDiff {f : 𝓔 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (W Γ : Set 𝓔) : SmoothUpTo f W Γ := by
  intro p _
  exact ⟨univ, isOpen_univ, mem_univ p, f, hf.contDiffOn, fun _ _ => rfl⟩

/-- Interior and boundary representatives with smooth exterior data glue continuously. -/
private theorem glue_smooth_representatives (W : TopologicalSpace.Opens 𝓔)
    {s v b : 𝓔 → ℝ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) s W)
    (hvs : v =ᵐ[volume.restrict (W : Set 𝓔)] s)
    (hvup : SmoothUpTo v (W : Set 𝓔) (frontier (W : Set 𝓔)))
    (hvΓ : EqOn v b (frontier (W : Set 𝓔))) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ∃ q : C(𝓔, ℝ), EqOn q s W ∧ EqOn q b (W : Set 𝓔)ᶜ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q W ∧
      SmoothUpTo q (W : Set 𝓔) (frontier (W : Set 𝓔)) := by
  classical
  have hΓW (x : 𝓔) (hx : x ∈ frontier (W : Set 𝓔)) : x ∉ (W : Set 𝓔) := by
    simpa only [W.isOpen.interior_eq] using hx.2
  let q : 𝓔 → ℝ := (W : Set 𝓔).piecewise s b
  have hqs : EqOn q s W := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hqb (x : 𝓔) (hx : x ∉ (W : Set 𝓔)) : q x = b x :=
    piecewise_eq_of_notMem _ _ _ hx
  have hqW : ContDiffOn ℝ (⊤ : ℕ∞) q W := hs.congr hqs
  have hqup : SmoothUpTo q (W : Set 𝓔) (frontier (W : Set 𝓔)) := by
    intro p hp
    obtain ⟨O, hO, hpO, f, hf, he⟩ := hvup p hp
    have hfs : EqOn f s (O ∩ (W : Set 𝓔)) := by
      apply Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (hO.inter W.isOpen)
        (hf.continuousOn.mono inter_subset_left) (hs.continuousOn.mono inter_subset_right)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hvs,
        ae_restrict_mem (hO.inter W.isOpen).measurableSet] with x hx hxO
      exact (he ⟨hxO.1, Or.inl hxO.2⟩).trans hx
    refine ⟨O, hO, hpO, f, hf, ?_⟩
    intro x hx
    rcases hx.2 with hxW | hxΓ
    · exact (hfs ⟨hx.1, hxW⟩).trans (hqs hxW).symm
    · exact (he ⟨hx.1, Or.inr hxΓ⟩).trans
        ((hvΓ hxΓ).trans (hqb x (hΓW x hxΓ)).symm)
  have hqcl : ContinuousOn q (closure (W : Set 𝓔)) := by
    intro p hp
    by_cases hpW : p ∈ (W : Set 𝓔)
    · exact (hqW.contDiffAt (W.isOpen.mem_nhds hpW)).continuousAt.continuousWithinAt
    · have hpΓ : p ∈ frontier (W : Set 𝓔) :=
        (show p ∈ frontier (W : Set 𝓔) from ⟨hp, by simpa only [W.isOpen.interior_eq]⟩)
      obtain ⟨O, hO, hpO, f, hf, he⟩ := hqup p hpΓ
      apply ((hf.contDiffAt (hO.mem_nhds hpO)).continuousAt.continuousWithinAt
        (s := closure (W : Set 𝓔))).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hpO), self_mem_nhdsWithin]
        with x hxO hxcl
      have hx : x ∈ (W : Set 𝓔) ∪ frontier (W : Set 𝓔) := by
        rw [← closure_eq_self_union_frontier]
        exact hxcl
      exact (he ⟨hxO, hx⟩).symm
  have hqcompl : ContinuousOn q (W : Set 𝓔)ᶜ := hb.continuous.continuousOn.congr
    (fun x hx => hqb x hx)
  have hqcont : Continuous q := by
    have hcover : closure (W : Set 𝓔) ∪ (W : Set 𝓔)ᶜ = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ (W : Set 𝓔)
      · exact Or.inl (subset_closure hx)
      · exact Or.inr hx
    exact continuousOn_univ.mp (hcover ▸
      hqcl.union_of_isClosed hqcompl isClosed_closure W.isOpen.isClosed_compl)
  exact ⟨⟨q, hqcont⟩, hqs, fun x hx => hqb x hx, hqW, hqup⟩

/-- Interior and one-sided boundary representatives glue continuously across both terminals. -/
private theorem committor_continuous_representative (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (h : 𝓔 → ℝ) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g) :
    ∃ q : C(𝓔, ℝ), q =ᵐ[volume] h ∧ IsCommittor Tm ε q g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q (Tm.A ∪ Tm.B)ᶜ ∧
      SmoothUpTo q (Tm.A ∪ Tm.B)ᶜ (frontier Tm.A ∪ frontier Tm.B) ∧
      (∀ x ∈ Tm.A, q x = 1) ∧ ∀ x ∈ Tm.B, q x = 0 := by
  classical
  obtain ⟨Da, hDa, hA⟩ := Tm.exists_domain_A
  obtain ⟨Db, hDb, hB⟩ := Tm.exists_domain_B
  have hclosedA : IsClosed Tm.A := hA ▸ isClosed_closure
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  let W : TopologicalSpace.Opens 𝓔 :=
    ⟨(Tm.A ∪ Tm.B)ᶜ, (hclosedA.union hclosedB).isOpen_compl⟩
  let Γ := frontier Tm.A ∪ frontier Tm.B
  have hfront : frontier (W : Set 𝓔) = Γ := terminals_exterior_frontier V Tm
  have hΓ : Γ ⊆ frontier (W : Set 𝓔) := hfront.symm.subset
  obtain ⟨ζ, hζ, hcζ, hζA, hζB, _, hζall⟩ := smooth_lifting V Tm
  have hD : MemVD Tm ε (h - ζ) (g - gradient ζ) := (hζall ε).2 h g |>.mp hh.1
  have htrace : HasLocalDirichletData W Γ h ζ := by
    intro p _
    refine ⟨univ, isOpen_univ, mem_univ p, ?_⟩
    intro χ hχ hc _
    exact memVD_localization_exists_w1p0 V Tm ε hD W rfl χ hχ hc
  let a := fun x => (ε : ℝ) * gibbsDensity V ε x
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hpos (x : 𝓔) : 0 < a x := mul_pos (noise_pos ε) (gibbsDensity_pos V ε x)
  have hposΓ : ∀ p ∈ Γ, ∃ O ∈ 𝓝 p, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ O ∩ (W : Set 𝓔), c ≤ a x := by
    intro p _
    refine ⟨{x | a p / 2 < a x},
      (isOpen_lt continuous_const ha.continuous).mem_nhds (half_lt_self (hpos p)),
      a p / 2, half_pos (hpos p), fun x hx => hx.1.le⟩
  have hweak := committor_isWeakEllipticSolution V Tm ε hh W Subset.rfl
  obtain ⟨v, hvh, hvup, hvΓ⟩ := scalar_elliptic_boundary_regularity W Γ hΓ
    (terminals_exterior_boundary_charts V Tm W rfl) a 0 ζ h g ha.contDiffOn
    contDiffOn_const (smoothUpTo_of_contDiff ha _ _)
    (smoothUpTo_of_contDiff contDiff_const _ _) (smoothUpTo_of_contDiff hζ _ _)
    (fun x _ => hpos x) hposΓ hweak htrace
  obtain ⟨s, hs, hsh⟩ := committor_exists_interior_representative V Tm ε hh W Subset.rfl
  obtain ⟨q, hqs, hqb, hqW, hqup⟩ := glue_smooth_representatives W (b := ζ) hs
    (hvh.trans hsh.symm) (by rwa [hfront]) (by
      intro x hx
      exact hvΓ x (hfront ▸ hx)) hζ
  rw [hfront] at hqup
  have hqζ (x : 𝓔) (hx : x ∉ (W : Set 𝓔)) : q x = ζ x := hqb hx
  have hqA (x : 𝓔) (hx : x ∈ Tm.A) : q x = 1 :=
    (hqζ x (fun h => h (Or.inl hx))).trans (hζA.self_of_nhdsSet x hx)
  have hqB (x : 𝓔) (hx : x ∈ Tm.B) : q x = 0 :=
    (hqζ x (fun h => h (Or.inr hx))).trans (hζB.self_of_nhdsSet x hx)
  have hnullA : volume (frontier Tm.A) = 0 := by
    rw [hA]
    exact measure_mono_null frontier_closure_subset (smooth_domain_frontier_volume_zero hDa)
  have hnullB : volume (frontier Tm.B) = 0 := by
    rw [hB]
    exact measure_mono_null frontier_closure_subset (smooth_domain_frontier_volume_zero hDb)
  have hnotΓ : ∀ᵐ x, x ∉ Γ := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using measure_union_null hnullA hnullB
  have hqae : q =ᵐ[volume] h := by
    filter_upwards [(ae_restrict_iff' W.isOpen.measurableSet).1 hsh,
      hh.1.2.1, hh.1.2.2, hnotΓ] with x hx hxa hxb hxΓ
    by_cases hxW : x ∈ (W : Set 𝓔)
    · exact (hqs hxW).trans (hx hxW)
    · have hxAB : x ∈ Tm.A ∪ Tm.B := not_not.mp hxW
      rcases hxAB with hxA | hxB
      · have hxi : x ∈ interior Tm.A := by
          by_contra hni
          exact hxΓ (Or.inl ⟨subset_closure hxA, hni⟩)
        exact (hqA x hxA).trans (hxa hxi).symm
      · have hxi : x ∈ interior Tm.B := by
          by_contra hni
          exact hxΓ (Or.inr ⟨subset_closure hxB, hni⟩)
        exact (hqB x hxB).trans (hxb hxi).symm
  have hqc : IsCommittor Tm ε q g := by
    refine ⟨⟨hh.1.1.congr_ae hqae.symm EventuallyEq.rfl,
      Eventually.of_forall fun x hx => hqA x (interior_subset hx),
      Eventually.of_forall fun x hx => hqB x (interior_subset hx)⟩, hh.2⟩
  exact ⟨q, hqae, hqc, hqW, hqup, hqA, hqB⟩

/-- The variational committor has a globally continuous representative, smooth on the
exterior and up to each terminal boundary from the exterior. It retains the same weak gradient,
equals `1` on `Tm.A` and `0` on `Tm.B`, and satisfies `ekGenerator V ε q x = 0` outside both
terminals. -/
theorem committor_smooth_representative (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (h : 𝓔 → ℝ) (g : 𝓔 → 𝓔) (hh : IsCommittor Tm ε h g) :
    ∃ q : C(𝓔, ℝ), q =ᵐ[volume] h ∧ IsCommittor Tm ε q g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q (Tm.A ∪ Tm.B)ᶜ ∧
      SmoothUpTo q (Tm.A ∪ Tm.B)ᶜ (frontier Tm.A ∪ frontier Tm.B) ∧
      (∀ x ∈ Tm.A, q x = 1) ∧ (∀ x ∈ Tm.B, q x = 0) ∧
      ∀ x ∈ (Tm.A ∪ Tm.B)ᶜ, ekGenerator V ε q x = 0 := by
  obtain ⟨q, hqh, hqc, hq, hqup, hqA, hqB⟩ :=
    committor_continuous_representative V Tm ε h g hh
  obtain ⟨_, _, hA⟩ := Tm.exists_domain_A
  obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
  have hclosedA : IsClosed Tm.A := hA ▸ isClosed_closure
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  let W : TopologicalSpace.Opens 𝓔 :=
    ⟨(Tm.A ∪ Tm.B)ᶜ, (hclosedA.union hclosedB).isOpen_compl⟩
  exact ⟨q, hqh, hqc, hq, hqup, hqA, hqB,
    ekGenerator_eq_zero_of_isWeakEllipticSolution V ε W hq
      (committor_isWeakEllipticSolution V Tm ε hqc W Subset.rfl)⟩

/-- The variational Poisson equation is the scalar Gibbs divergence equation off `B`. -/
private theorem weak_poisson_isWeakEllipticSolution (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {T : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (hT : IsWeakPoissonSolution Tm ε T g) (W : TopologicalSpace.Opens 𝓔)
    (hW : (W : Set 𝓔) ⊆ Tm.Bᶜ) :
    IsWeakEllipticSolution W (fun x => (ε : ℝ) * gibbsDensity V ε x)
      (gibbsDensity V ε) T g := by
  refine ⟨memH1LocOn_of_memWeightedH1 hT.1.1 W, ?_⟩
  intro φ hφ hc hs
  have hφH := memWeightedH1_of_contDiff_of_hasCompactSupport V ε hφ hc
  have hv : MemVB Tm ε φ (gradient φ) := by
    refine ⟨hφH, Eventually.of_forall ?_⟩
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun hxφ =>
      hW (hs hxφ) (interior_subset hx)
  rw [setIntegral_gibbs_gradient_eq_energyForm V ε W g φ hs, hT.2 φ (gradient φ) hv]
  rw [gibbs_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_gibbsDensity V ε).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos V ε _).le, smul_eq_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]).symm

/-- Interior and boundary representatives glue continuously across the absorbing terminal. -/
private theorem weak_poisson_continuous_representative (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (T : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
      (hT : IsWeakPoissonSolution Tm ε T g) :
    ∃ q : C(𝓔, ℝ), q =ᵐ[volume] T ∧ IsWeakPoissonSolution Tm ε q g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q Tm.Bᶜ ∧
      SmoothUpTo q Tm.Bᶜ (frontier Tm.B) ∧
      ∀ x ∈ Tm.B, q x = 0 := by
  classical
  obtain ⟨Db, hDb, hB⟩ := Tm.exists_domain_B
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  let W : TopologicalSpace.Opens 𝓔 :=
    ⟨Tm.Bᶜ, hclosedB.isOpen_compl⟩
  let Γ := frontier Tm.B
  have hfront : frontier (W : Set 𝓔) = Γ := frontier_compl Tm.B
  have hΓ : Γ ⊆ frontier (W : Set 𝓔) := hfront.symm.subset
  have htrace : HasLocalDirichletData W Γ T 0 := by
    intro p _
    refine ⟨univ, isOpen_univ, mem_univ p, ?_⟩
    intro χ hχ hc _
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using
      memVB_localization_exists_w1p0 V Tm ε hT.1 W rfl χ hχ hc
  have hbd : ∀ p ∈ Γ, ∃ O : Set 𝓔, IsOpen O ∧ p ∈ O ∧ ∃ ψ : 𝓔 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x ∈ O, gradient ψ x ≠ 0) ∧
      (∀ x ∈ O, (x ∈ W ↔ ψ x < 0)) ∧
      ∀ x ∈ O ∩ frontier (W : Set 𝓔), x ∈ Γ := by
    intro p hp
    have hpD : p ∈ frontier Db := by
      change p ∈ frontier Tm.B at hp
      rw [hB] at hp
      exact frontier_closure_subset hp
    obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hdef⟩ := smooth_domain_exterior_chart hDb hpD
    exact ⟨O, hO, hpO, ψ, hψ, hgrad, fun x hx => by
      change x ∈ Tm.Bᶜ ↔ ψ x < 0
      rw [hB]
      exact hdef x hx,
      fun x hx => hfront ▸ hx.2⟩
  let a := fun x => (ε : ℝ) * gibbsDensity V ε x
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (gibbsDensity V ε) :=
    (V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  have hpos (x : 𝓔) : 0 < a x := mul_pos (noise_pos ε) (gibbsDensity_pos V ε x)
  have hposΓ : ∀ p ∈ Γ, ∃ O ∈ 𝓝 p, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ O ∩ (W : Set 𝓔), c ≤ a x := by
    intro p _
    refine ⟨{x | a p / 2 < a x},
      (isOpen_lt continuous_const ha.continuous).mem_nhds (half_lt_self (hpos p)),
      a p / 2, half_pos (hpos p), fun x hx => hx.1.le⟩
  have hweak := weak_poisson_isWeakEllipticSolution V Tm ε hT W Subset.rfl
  obtain ⟨v, hvh, hvup, hvΓ⟩ := scalar_elliptic_boundary_regularity W Γ hΓ
    hbd a (gibbsDensity V ε) 0 T g ha.contDiffOn hρ.contDiffOn
    (smoothUpTo_of_contDiff ha _ _) (smoothUpTo_of_contDiff hρ _ _)
    (smoothUpTo_of_contDiff contDiff_const _ _) (fun x _ => hpos x) hposΓ hweak htrace
  obtain ⟨_, _, _, _, _, _, hregular⟩ := scalar_elliptic_interior_regularity W
    a ha.contDiffOn (fun x _ => hpos x) ∅ isCompact_empty (empty_subset _) 0
  obtain ⟨s, hs, hsh, _⟩ := hregular (gibbsDensity V ε) T g hρ.contDiffOn hweak
  obtain ⟨q, hqs, hqb, hqW, hqup⟩ := glue_smooth_representatives W (b := (0 : 𝓔 → ℝ)) hs
    (hvh.trans hsh.symm) (by rwa [hfront]) (by
      intro x hx
      exact hvΓ x (hfront ▸ hx)) contDiff_const
  rw [hfront] at hqup
  have hqB (x : 𝓔) (hx : x ∈ Tm.B) : q x = 0 := hqb (not_not.mpr hx)
  have hnullB : volume (frontier Tm.B) = 0 := by
    rw [hB]
    exact measure_mono_null frontier_closure_subset (smooth_domain_frontier_volume_zero hDb)
  have hnotΓ : ∀ᵐ x, x ∉ Γ := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnullB
  have hqae : q =ᵐ[volume] T := by
    filter_upwards [(ae_restrict_iff' W.isOpen.measurableSet).1 hsh,
      hT.1.2, hnotΓ] with x hx hxb hxΓ
    by_cases hxW : x ∈ (W : Set 𝓔)
    · exact (hqs hxW).trans (hx hxW)
    · have hxB : x ∈ Tm.B := not_not.mp hxW
      have hxi : x ∈ interior Tm.B := by
        by_contra hni
        exact hxΓ ⟨subset_closure hxB, hni⟩
      exact (hqB x hxB).trans (hxb hxi).symm
  have hqc : IsWeakPoissonSolution Tm ε q g := by
    refine ⟨⟨hT.1.1.congr_ae hqae.symm EventuallyEq.rfl,
      Eventually.of_forall fun x hx => hqB x (interior_subset hx)⟩, hT.2⟩
  exact ⟨q, hqae, hqc, hqW, hqup, hqB⟩

/-- A weak Poisson solution has a globally continuous representative `S` with the same weak
gradient. It is smooth off `Tm.B` and up to its boundary from the exterior, vanishes on `Tm.B`,
and satisfies `ekGenerator V ε S x = -1` on the exterior. -/
theorem weak_poisson_smooth_representative (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (T : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
    (hT : IsWeakPoissonSolution Tm ε T g) :
    ∃ S : C(𝓔, ℝ), S =ᵐ[volume] T ∧ IsWeakPoissonSolution Tm ε S g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S Tm.Bᶜ ∧ SmoothUpTo S Tm.Bᶜ (frontier Tm.B) ∧
      (∀ x ∈ Tm.B, S x = 0) ∧ ∀ x ∈ Tm.Bᶜ, ekGenerator V ε S x = -1 := by
  obtain ⟨S, hST, hSweak, hS, hSup, hSB⟩ :=
    weak_poisson_continuous_representative V Tm ε T g hT
  obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
  have hclosedB : IsClosed Tm.B := hB ▸ isClosed_closure
  let W : TopologicalSpace.Opens 𝓔 := ⟨Tm.Bᶜ, hclosedB.isOpen_compl⟩
  exact ⟨S, hST, hSweak, hS, hSup, hSB,
    ekGenerator_eq_neg_one_of_isWeakEllipticSolution V ε W hS
      (weak_poisson_isWeakEllipticSolution V Tm ε hSweak W Subset.rfl)⟩

/-- A weak Poisson solution has a globally continuous representative with the same weak
gradient. It is nonnegative everywhere, vanishes on `Tm.B`, and is a classical solution of
the Poisson equation on `Tm.Bᶜ`. -/
theorem weak_poisson_classical_representative (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (T : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
    (hT : IsWeakPoissonSolution Tm ε T g) :
    ∃ S : C(𝓔, ℝ), S =ᵐ[volume] T ∧ IsWeakPoissonSolution Tm ε S g ∧
      IsNonnegPoissonSolution Tm ε S := by
  obtain ⟨S, hST, hSweak, hS, _, hSB, hSgen⟩ :=
    weak_poisson_smooth_representative V Tm ε T g hT
  have hSnonneg : ∀ᵐ x ∂volume, 0 ≤ S x :=
    (ae_gibbs_iff V ε).1 (weak_poisson_nonneg V Tm ε S g hSweak)
  refine ⟨S, hST, hSweak, (isNonnegPoissonSolution_iff Tm ε S).2 ?_⟩
  exact ⟨S.continuous, hSB, hS.of_le (by simp), hSgen,
    (Continuous.ae_le_iff_le volume continuous_const S.continuous).1 hSnonneg⟩

end EyringKramer.Poisson

end
