/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Foundations.Gibbs
public import EyringKramer.Foundations.WeakGradient
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz

/-!
# Weighted Sobolev spaces and the energy form

Define the Sobolev space `H¹(μ_ε)` for the Gibbs measure, its subspaces `𝒱_D` and `𝒱_B`
with zero terminal values, and the energy. The terminal conditions hold almost everywhere
on the interiors of the terminals.

At the function level an element is a pair consisting of a function and its weak gradient,
both in `L²(μ_ε)`. The capacity is the infimum of the energy over pairs with value one on
`A` and value zero on `B`.

On the Hilbert space carrier the pairs are represented by value-gradient jets in
`L²(μ_ε; ℝ × ℝ^d)`, with the Euclidean product norm. The weak gradient condition cuts out
the submodule `weightedH1`. The terminal conditions define the submodules `spaceVD` and
`spaceVB`. The energy on `weightedH1` is a continuous bilinear form.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-! ### Function level -/

/-- A pair `(u, g)` belongs to `H¹(μ_ε)` if `g` is a weak gradient of `u` and both are in
`L²(μ_ε)`. -/
def MemWeightedH1 (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsWeakGradient u g ∧ MemLp u 2 (gibbs V ε) ∧ MemLp g 2 (gibbs V ε)

/-- A pair `(u, g)` belongs to `𝒱_D` if it is in `H¹(μ_ε)` and `u` vanishes Lebesgue almost
everywhere on the interiors of `A` and `B`. -/
def MemVD {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemWeightedH1 V ε u g ∧ (∀ᵐ x, x ∈ interior Tm.A → u x = 0) ∧
    ∀ᵐ x, x ∈ interior Tm.B → u x = 0

/-- A pair `(u, g)` belongs to `𝒱_B` if it is in `H¹(μ_ε)` and `u` vanishes Lebesgue almost
everywhere on the interior of `B`. -/
def MemVB {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemWeightedH1 V ε u g ∧ ∀ᵐ x, x ∈ interior Tm.B → u x = 0

/-- The extended nonnegative energy `ε ∫ ‖g‖² dμ_ε` of a gradient field `g`.
Capacity minimizes this energy over admissible function-gradient pairs. -/
def energy (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal ε * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε

/-- A gradient that is almost everywhere strongly measurable for `μ_ε` and has finite energy
belongs to `L²(μ_ε)`. -/
theorem memLp_two_of_energy_lt_top {d : ℕ} {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : AEStronglyMeasurable g (gibbs V ε)) (h : energy V ε g < ∞) :
    MemLp g 2 (gibbs V ε) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top hm, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  by_contra! htop
  rw [top_le_iff] at htop
  have hε : ENNReal.ofReal (ε : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr ε.property.1).ne'
  rw [energy, htop, ENNReal.mul_top hε] at h
  exact lt_irrefl _ h

/-- The energy form `ε ∫ g · h dμ_ε` on gradient fields `g` and `h`. -/
def energyForm (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε : ℝ) * ∫ x, ⟪g x, h x⟫ ∂gibbs V ε

/-- The energy form is symmetric. -/
theorem energyForm_comm (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    energyForm V ε g k = energyForm V ε k g := by
  simp only [energyForm, real_inner_comm]

/-- For two square-integrable gradients, the energy form on their sum equals the sum of
the two diagonal terms and twice the mixed term. -/
theorem energyForm_add_add_self (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {g k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (gibbs V ε)) (hk : MemLp k 2 (gibbs V ε)) :
    energyForm V ε (g + k) (g + k) =
      energyForm V ε g g + 2 * energyForm V ε g k + energyForm V ε k k := by
  have hgg := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs V ε) g g hg hg).1
  have hgk := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs V ε) g k hg hk).1
  have hkk := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs V ε) k k hk hk).1
  have hsum : Integrable (fun x => ⟪g x, g x⟫ + 2 * ⟪g x, k x⟫) (gibbs V ε) :=
    hgg.add (hgk.const_mul 2)
  simp only [energyForm, Pi.add_apply, real_inner_add_add_self]
  rw [integral_add hsum hkk, integral_add hgg (hgk.const_mul 2), integral_const_mul]
  ring

/-- A pair `(u, g)` is admissible for capacity if it is in `H¹(μ_ε)` and `u` equals one on the
interior of `A` and zero on the interior of `B`, Lebesgue almost everywhere. -/
def IsCapacityAdmissible {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemWeightedH1 V ε u g ∧ (∀ᵐ x, x ∈ interior Tm.A → u x = 1) ∧
    ∀ᵐ x, x ∈ interior Tm.B → u x = 0

/-- Capacity is the infimum of `energy V ε g` over admissible pairs `(u, g)`. -/
theorem capacity_eq_iInf_energy {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    capacity Tm ε = ⨅ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_ : IsCapacityAdmissible Tm ε u g), energy V ε g := by
  simp only [capacity, IsCapacityAdmissible, MemWeightedH1, energy, and_assoc]

/-- Capacity is at most the energy of any admissible function. -/
theorem capacity_le_energy {V : EKPotential d} {Tm : Terminals V} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsCapacityAdmissible Tm ε u g) : capacity Tm ε ≤ energy V ε g := by
  rw [capacity_eq_iInf_energy]
  exact iInf₂_le_of_le u g (iInf_le_of_le h le_rfl)

/-- Vanishing on both terminals implies membership in the space of functions vanishing on `B`. -/
theorem MemVD.memVB {V : EKPotential d} {Tm : Terminals V} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MemVD Tm ε u g) : MemVB Tm ε u g :=
  ⟨h.1, h.2.2⟩

/-- For a square-integrable gradient the energy is the real energy form on the diagonal. -/
theorem energy_eq_ofReal_energyForm (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (gibbs V ε)) :
    energy V ε g = ENNReal.ofReal (energyForm V ε g g) := by
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (gibbs V ε) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hl : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    congr 1 with x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hi : ∫ x, ⟪g x, g x⟫ ∂gibbs V ε = ∫ x, ‖g x‖ ^ 2 ∂gibbs V ε := by
    congr 1 with x
    exact real_inner_self_eq_norm_sq (g x)
  rw [energy, energyForm, hl, hi, ENNReal.ofReal_mul (noise_pos ε).le]

/-! ### The Hilbert carrier -/

/-- The ambient space of value-gradient jets `L²(μ_ε; ℝ × ℝ^d)` (Tau Ceti's
`TauCeti.Sobolev1JetLp` on the whole space). -/
abbrev H1Jet (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :=
  TauCeti.Sobolev1JetLp (gibbs V ε) (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2

/-- The value component of a jet, as a function. -/
def jetValue {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (J : H1Jet V ε) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  ⇑(TauCeti.Sobolev1JetLp.value J)

/-- The gradient component of a jet, as a function. -/
def jetGradient {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (J : H1Jet V ε) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  ⇑(TauCeti.Sobolev1JetLp.gradient J)

/-- Restricting the Gibbs measure to the whole space preserves the measure. -/
theorem gibbs_restrict_top (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    (gibbs V ε).restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = gibbs V ε := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- The integral against the Gibbs measure is unchanged by restriction to the whole space. -/
theorem integral_gibbs_restrict_top (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f x ∂(gibbs V ε).restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = ∫ x, f x ∂gibbs V ε := by
  rw [gibbs_restrict_top]

private theorem ae_of_ae_jet {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {p : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ x ∂(gibbs V ε).restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))), p x) : ∀ᵐ x, p x := by
  rw [gibbs_restrict_top] at h
  exact (ae_gibbs_iff V ε).1 h

/-- The value of a sum of jets is almost everywhere the sum of their values. -/
theorem jetValue_add {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (J K : H1Jet V ε) :
    jetValue (J + K) =ᵐ[volume] jetValue J + jetValue K := by
  have h : TauCeti.Sobolev1JetLp.value (J + K) =
      TauCeti.Sobolev1JetLp.value J + TauCeti.Sobolev1JetLp.value K :=
    by simpa only [TauCeti.Sobolev1JetLp.valueL_apply] using
      map_add TauCeti.Sobolev1JetLp.valueL J K
  unfold jetValue
  rw [h]
  exact ae_of_ae_jet (Lp.coeFn_add _ _)

/-- The gradient of a sum of jets is almost everywhere the sum of their gradients. -/
theorem jetGradient_add {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (J K : H1Jet V ε) :
    jetGradient (J + K) =ᵐ[volume] jetGradient J + jetGradient K := by
  have h : TauCeti.Sobolev1JetLp.gradient (J + K) =
      TauCeti.Sobolev1JetLp.gradient J + TauCeti.Sobolev1JetLp.gradient K :=
    by simpa only [TauCeti.Sobolev1JetLp.gradientL_apply] using
      map_add TauCeti.Sobolev1JetLp.gradientL J K
  unfold jetGradient
  rw [h]
  exact ae_of_ae_jet (Lp.coeFn_add _ _)

/-- The value of a scaled jet is almost everywhere the scaled value. -/
theorem jetValue_smul {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (c : ℝ) (J : H1Jet V ε) :
    jetValue (c • J) =ᵐ[volume] c • jetValue J := by
  have h : TauCeti.Sobolev1JetLp.value (c • J) = c • TauCeti.Sobolev1JetLp.value J :=
    by simpa only [TauCeti.Sobolev1JetLp.valueL_apply] using
      map_smul TauCeti.Sobolev1JetLp.valueL c J
  unfold jetValue
  rw [h]
  exact ae_of_ae_jet (Lp.coeFn_smul _ _)

/-- The gradient of a scaled jet is almost everywhere the scaled gradient. -/
theorem jetGradient_smul {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (c : ℝ) (J : H1Jet V ε) :
    jetGradient (c • J) =ᵐ[volume] c • jetGradient J := by
  have h : TauCeti.Sobolev1JetLp.gradient (c • J) = c • TauCeti.Sobolev1JetLp.gradient J :=
    by simpa only [TauCeti.Sobolev1JetLp.gradientL_apply] using
      map_smul TauCeti.Sobolev1JetLp.gradientL c J
  unfold jetGradient
  rw [h]
  exact ae_of_ae_jet (Lp.coeFn_smul _ _)

/-- The value of the zero jet vanishes almost everywhere. -/
theorem jetValue_zero {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} :
    jetValue (0 : H1Jet V ε) =ᵐ[volume] 0 := by
  have h : TauCeti.Sobolev1JetLp.value (0 : H1Jet V ε) = 0 :=
    by simpa only [TauCeti.Sobolev1JetLp.valueL_apply] using
      map_zero (TauCeti.Sobolev1JetLp.valueL (mu := gibbs V ε)
        (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (p := 2))
  unfold jetValue
  rw [h]
  exact ae_of_ae_jet (Lp.coeFn_zero _ _ _)

/-- The gradient of the zero jet vanishes almost everywhere. -/
theorem jetGradient_zero {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} :
    jetGradient (0 : H1Jet V ε) =ᵐ[volume] 0 := by
  have h : TauCeti.Sobolev1JetLp.gradient (0 : H1Jet V ε) = 0 :=
    by simpa only [TauCeti.Sobolev1JetLp.gradientL_apply] using
      map_zero (TauCeti.Sobolev1JetLp.gradientL (mu := gibbs V ε)
        (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (p := 2))
  unfold jetGradient
  rw [h]
  exact ae_of_ae_jet (Lp.coeFn_zero _ _ _)

/-- `H¹(μ_ε)` as the submodule of jets `(u, g)` with `g` the weak gradient of `u`. -/
def weightedH1 (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : Submodule ℝ (H1Jet V ε) where
  carrier := {J | IsWeakGradient (jetValue J) (jetGradient J)}
  zero_mem' := isWeakGradient_zero.congr_ae jetValue_zero.symm jetGradient_zero.symm
  add_mem' {J K} hJ hK :=
    (IsWeakGradient.add hJ hK).congr_ae (jetValue_add J K).symm (jetGradient_add J K).symm
  smul_mem' c J hJ :=
    (hJ.const_smul c).congr_ae (jetValue_smul c J).symm (jetGradient_smul c J).symm

/-- The jets whose value vanishes almost everywhere on the interior of `s`. -/
def jetsVanishingOn (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1Jet V ε) where
  carrier := {J | ∀ᵐ x, x ∈ interior s → jetValue J x = 0}
  zero_mem' := jetValue_zero.mono fun x hx _ => hx.trans rfl
  add_mem' {J K} hJ hK := by
    have hJ' : ∀ᵐ x, x ∈ interior s → jetValue J x = 0 := hJ
    have hK' : ∀ᵐ x, x ∈ interior s → jetValue K x = 0 := hK
    change ∀ᵐ x, x ∈ interior s → jetValue (J + K) x = 0
    filter_upwards [jetValue_add J K, hJ', hK'] with x hx h1 h2 hs
    rw [hx, Pi.add_apply, h1 hs, h2 hs, add_zero]
  smul_mem' c J hJ := by
    have hJ' : ∀ᵐ x, x ∈ interior s → jetValue J x = 0 := hJ
    change ∀ᵐ x, x ∈ interior s → jetValue (c • J) x = 0
    filter_upwards [jetValue_smul c J, hJ'] with x hx h1 hs
    rw [hx, Pi.smul_apply, h1 hs, smul_zero]

/-- A jet lies in `H¹(μ_ε)` exactly when its gradient component is a weak gradient of its value. -/
theorem mem_weightedH1 {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} {J : H1Jet V ε} :
    J ∈ weightedH1 V ε ↔ IsWeakGradient (jetValue J) (jetGradient J) :=
  Iff.rfl

/-- Membership in the vanishing submodule means that the jet value vanishes almost everywhere on the
interior. -/
theorem mem_jetsVanishingOn {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {s : Set (EuclideanSpace ℝ (Fin d))} {J : H1Jet V ε} :
    J ∈ jetsVanishingOn V ε s ↔ ∀ᵐ x, x ∈ interior s → jetValue J x = 0 :=
  Iff.rfl

/-- The submodule `𝒱_D` of weighted Sobolev jets whose values vanish almost everywhere on
the interiors of `A` and `B`. -/
def spaceVD {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    Submodule ℝ (H1Jet V ε) :=
  weightedH1 V ε ⊓ jetsVanishingOn V ε Tm.A ⊓ jetsVanishingOn V ε Tm.B

/-- The submodule `𝒱_B` of weighted Sobolev jets whose values vanish almost everywhere on
the interior of `B`. -/
def spaceVB {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    Submodule ℝ (H1Jet V ε) :=
  weightedH1 V ε ⊓ jetsVanishingOn V ε Tm.B

/-- The Sobolev submodule with both terminal conditions lies in the submodule with the condition on
`B`. -/
theorem spaceVD_le_spaceVB {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    spaceVD Tm ε ≤ spaceVB Tm ε :=
  fun _ h => ⟨h.1.1, h.2⟩

/-- The submodule with the terminal condition on `B` lies in the weighted Sobolev submodule. -/
theorem spaceVB_le_weightedH1 {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    spaceVB Tm ε ≤ weightedH1 V ε :=
  fun _ h => h.1

/-- The value component of a jet is square integrable for the Gibbs measure. -/
theorem memLp_jetValue {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (J : H1Jet V ε) :
    MemLp (jetValue J) 2 (gibbs V ε) := by
  have h : MemLp (jetValue J) 2 ((gibbs V ε).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (TauCeti.Sobolev1JetLp.value J)
  rwa [gibbs_restrict_top] at h

/-- The gradient component of a jet is square integrable for the Gibbs measure. -/
theorem memLp_jetGradient {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} (J : H1Jet V ε) :
    MemLp (jetGradient J) 2 (gibbs V ε) := by
  have h : MemLp (jetGradient J) 2 ((gibbs V ε).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (TauCeti.Sobolev1JetLp.gradient J)
  rwa [gibbs_restrict_top] at h

/-- The components of an element of the carrier form an element of `H¹(μ_ε)`. -/
theorem memWeightedH1_jet {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} {J : H1Jet V ε}
    (hJ : J ∈ weightedH1 V ε) : MemWeightedH1 V ε (jetValue J) (jetGradient J) :=
  ⟨hJ, memLp_jetValue J, memLp_jetGradient J⟩

/-- The components of a jet in `spaceVD` satisfy the function-level conditions on both terminals. -/
theorem memVD_jet {V : EKPotential d} {Tm : Terminals V} {ε : Ioc (0 : ℝ) 1} {J : H1Jet V ε}
    (hJ : J ∈ spaceVD Tm ε) : MemVD Tm ε (jetValue J) (jetGradient J) :=
  ⟨memWeightedH1_jet hJ.1.1, mem_jetsVanishingOn.1 hJ.1.2, mem_jetsVanishingOn.1 hJ.2⟩

/-- The components of a jet in `spaceVB` satisfy the function-level condition on `B`. -/
theorem memVB_jet {V : EKPotential d} {Tm : Terminals V} {ε : Ioc (0 : ℝ) 1} {J : H1Jet V ε}
    (hJ : J ∈ spaceVB Tm ε) : MemVB Tm ε (jetValue J) (jetGradient J) :=
  ⟨memWeightedH1_jet hJ.1, mem_jetsVanishingOn.1 hJ.2⟩

/-- The value-gradient pair of an element of `H¹(μ_ε)` is a square-integrable jet. -/
theorem memLp_jetPair {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MemWeightedH1 V ε u g) :
    MemLp (fun x => (WithLp.toLp 2 (u x, g x) : TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin d))))
      2 ((gibbs V ε).restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [gibbs_restrict_top]
  exact MemLp.of_fst_of_snd_prodLp
    ⟨by simpa only [WithLp.toLp_fst] using h.2.1, by simpa only [WithLp.toLp_snd] using h.2.2⟩

/-- The jet of an element `(u, g)` of `H¹(μ_ε)`. -/
def toH1Jet {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : MemWeightedH1 V ε u g) :
    H1Jet V ε :=
  (memLp_jetPair h).toLp _

/-- Passing to the jet representative recovers the original value almost everywhere. -/
theorem jetValue_toH1Jet {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MemWeightedH1 V ε u g) : jetValue (toH1Jet h) =ᵐ[volume] u := by
  unfold jetValue toH1Jet
  refine ae_of_ae_jet (V := V) (ε := ε) ?_
  filter_upwards [TauCeti.Sobolev1JetLp.value_apply_ae ((memLp_jetPair h).toLp _),
    (memLp_jetPair h).coeFn_toLp] with x h1 h2
  rw [h1, h2]
  rfl

/-- Passing to the jet representative recovers the original weak gradient almost everywhere. -/
theorem jetGradient_toH1Jet {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MemWeightedH1 V ε u g) : jetGradient (toH1Jet h) =ᵐ[volume] g := by
  unfold jetGradient toH1Jet
  refine ae_of_ae_jet (V := V) (ε := ε) ?_
  filter_upwards [TauCeti.Sobolev1JetLp.gradient_apply_ae ((memLp_jetPair h).toLp _),
    (memLp_jetPair h).coeFn_toLp] with x h1 h2
  rw [h1, h2]
  rfl

/-- The jet of a function with square-integrable value and weak gradient lies in the weighted
Sobolev submodule. -/
theorem toH1Jet_mem {V : EKPotential d} {ε : Ioc (0 : ℝ) 1}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MemWeightedH1 V ε u g) : toH1Jet h ∈ weightedH1 V ε :=
  h.1.congr_ae (jetValue_toH1Jet h).symm (jetGradient_toH1Jet h).symm

/-- The element of the carrier represented by `(u, g) ∈ H¹(μ_ε)`. -/
def toWeightedH1 {V : EKPotential d} {ε : Ioc (0 : ℝ) 1} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : MemWeightedH1 V ε u g) :
    weightedH1 V ε :=
  ⟨toH1Jet h, toH1Jet_mem h⟩

/-! ### The energy form on the carrier -/

/-- The gradient component as a continuous linear map on `H¹(μ_ε)`. -/
def h1GradientL (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    weightedH1 V ε →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2
      ((gibbs V ε).restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.Sobolev1JetLp.gradientL.comp (weightedH1 V ε).subtypeL

/-- Applying the continuous gradient map gives the gradient coordinate of the underlying jet. -/
theorem h1GradientL_apply (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) (J : weightedH1 V ε) :
    h1GradientL V ε J = TauCeti.Sobolev1JetLp.gradient (J : H1Jet V ε) := by
  simp only [h1GradientL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.Sobolev1JetLp.gradientL_apply]

/-- The energy form `𝓔_ε(u, v) = ε ⟪∇u, ∇v⟫_{L²(μ_ε)}` as a continuous bilinear form on
`H¹(μ_ε)`. -/
def energyBilin (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    weightedH1 V ε →L[ℝ] weightedH1 V ε →L[ℝ] ℝ :=
  (ε : ℝ) • (innerSL ℝ).bilinearComp (h1GradientL V ε) (h1GradientL V ε)

/-- The continuous bilinear form equals `energyForm` on the two jets' gradient coordinates. -/
theorem energyBilin_apply (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) (J K : weightedH1 V ε) :
    energyBilin V ε J K =
      energyForm V ε (jetGradient (J : H1Jet V ε)) (jetGradient (K : H1Jet V ε)) := by
  simp only [energyBilin, energyForm, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  rw [L2.inner_def, integral_gibbs_restrict_top, h1GradientL_apply, h1GradientL_apply]
  rfl

end EyringKramer

end
