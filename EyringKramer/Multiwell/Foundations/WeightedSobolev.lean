/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.Gibbs
public import EyringKramer.Foundations.WeakGradient
public import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Gibbs-weighted Sobolev spaces with prescribed zeros

Function-level statements use a value and its weak gradient. Their Hilbert-space representatives
are Tau Ceti's value-gradient jets, as in the two-well weighted Sobolev construction. The zero
condition is imposed almost everywhere on the given set. Closedness and trace results require
separate proofs.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace EyringKramer.Multiwell

variable {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {ε : Ioc (0 : ℝ) 1}

/-- A weak value-gradient pair with both components square-integrable against the Gibbs measure. -/
def MemWeightedH1 (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsWeakGradient u g ∧ MemLp u 2 (gibbs U ε) ∧ MemLp g 2 (gibbs U ε)

/-- Weighted Sobolev membership with the value zero Lebesgue almost everywhere on `F`. -/
def MemWeightedH1ZeroOn (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (F : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemWeightedH1 U ε u g ∧ ∀ᵐ x ∂volume, x ∈ F → u x = 0

/-- The ambient whole-space `L²` of value-gradient jets for the Gibbs measure. -/
abbrev H1Jet (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1) :=
  TauCeti.Sobolev1JetLp (gibbs U ε) (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2

/-- The value representative of a weighted jet. -/
def jetValue (J : H1Jet U ε) : EuclideanSpace ℝ (Fin d) → ℝ :=
  ⇑(TauCeti.Sobolev1JetLp.value J)

/-- The gradient representative of a weighted jet. -/
def jetGradient (J : H1Jet U ε) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  ⇑(TauCeti.Sobolev1JetLp.gradient J)

theorem gibbs_restrict_top (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1) :
    (gibbs U ε).restrict (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = gibbs U ε := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_volume_of_ae_jet (hU : Measurable U) {p : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ x ∂(gibbs U ε).restrict (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))), p x) : ∀ᵐ x ∂volume, p x := by
  rw [gibbs_restrict_top] at h
  exact (ae_gibbs_iff hU ε).mp h

open TauCeti.Sobolev1JetLp

/-- The value representative of a weighted jet lies in Gibbs-weighted `L²`. -/
theorem memLp_jetValue (J : H1Jet U ε) : MemLp (jetValue J) 2 (gibbs U ε) := by
  have hv : MemLp (jetValue J) 2 ((gibbs U ε).restrict
      (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (value J)
  rwa [gibbs_restrict_top] at hv

/-- The gradient representative of a weighted jet lies in Gibbs-weighted `L²`. -/
theorem memLp_jetGradient (J : H1Jet U ε) : MemLp (jetGradient J) 2 (gibbs U ε) := by
  have hg : MemLp (jetGradient J) 2 ((gibbs U ε).restrict
      (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (gradient J)
  rwa [gibbs_restrict_top] at hg

theorem jetValue_zero (hU : Measurable U) : jetValue (0 : H1Jet U ε) =ᵐ[volume] 0 := by
  have hv : value (0 : H1Jet U ε) = 0 := by rw [← valueL_apply, map_zero]
  rw [jetValue, hv]
  exact ae_volume_of_ae_jet hU (Lp.coeFn_zero _ _ _)

theorem jetGradient_zero (hU : Measurable U) : jetGradient (0 : H1Jet U ε) =ᵐ[volume] 0 := by
  have hg : gradient (0 : H1Jet U ε) = 0 := by rw [← gradientL_apply, map_zero]
  rw [jetGradient, hg]
  exact ae_volume_of_ae_jet hU (Lp.coeFn_zero _ _ _)

theorem jetValue_add (hU : Measurable U) (J K : H1Jet U ε) :
    jetValue (J + K) =ᵐ[volume] jetValue J + jetValue K := by
  have hv : value (J + K) = value J + value K := by
    rw [← valueL_apply, map_add, valueL_apply, valueL_apply]
  simp only [jetValue, hv]
  exact ae_volume_of_ae_jet hU (Lp.coeFn_add _ _)

theorem jetGradient_add (hU : Measurable U) (J K : H1Jet U ε) :
    jetGradient (J + K) =ᵐ[volume] jetGradient J + jetGradient K := by
  have hg : gradient (J + K) = gradient J + gradient K := by
    rw [← gradientL_apply, map_add, gradientL_apply, gradientL_apply]
  simp only [jetGradient, hg]
  exact ae_volume_of_ae_jet hU (Lp.coeFn_add _ _)

theorem jetValue_smul (hU : Measurable U) (c : ℝ) (J : H1Jet U ε) :
    jetValue (c • J) =ᵐ[volume] c • jetValue J := by
  have hv : value (c • J) = c • value J := by rw [← valueL_apply, map_smul, valueL_apply]
  simp only [jetValue, hv]
  exact ae_volume_of_ae_jet hU (Lp.coeFn_smul _ _)

theorem jetGradient_smul (hU : Measurable U) (c : ℝ) (J : H1Jet U ε) :
    jetGradient (c • J) =ᵐ[volume] c • jetGradient J := by
  have hg : gradient (c • J) = c • gradient J := by
    rw [← gradientL_apply, map_smul, gradientL_apply]
  simp only [jetGradient, hg]
  exact ae_volume_of_ae_jet hU (Lp.coeFn_smul _ _)

/-- Weighted `H¹` is the submodule of jets whose gradient is the weak gradient of their value. -/
def weightedH1 (hU : Measurable U) (ε : Ioc (0 : ℝ) 1) : Submodule ℝ (H1Jet U ε) where
  carrier := {J | IsWeakGradient (jetValue J) (jetGradient J)}
  zero_mem' := isWeakGradient_zero.congr_ae (jetValue_zero hU).symm (jetGradient_zero hU).symm
  add_mem' {J K} hJ hK :=
    (IsWeakGradient.add hJ hK).congr_ae (jetValue_add hU J K).symm (jetGradient_add hU J K).symm
  smul_mem' c J hJ :=
    (IsWeakGradient.const_smul hJ c).congr_ae (jetValue_smul hU c J).symm
      (jetGradient_smul hU c J).symm

/-- The weighted Sobolev submodule `𝒱_F` with values vanishing almost everywhere on `F`. -/
def weightedH1ZeroOn (hU : Measurable U) (ε : Ioc (0 : ℝ) 1)
    (F : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1Jet U ε) :=
  weightedH1 hU ε ⊓
    { carrier := {J | ∀ᵐ x ∂volume, x ∈ F → jetValue J x = 0}
      zero_mem' := (jetValue_zero hU).mono fun _ hx _ => hx
      add_mem' {J K} hJ hK := by
        change ∀ᵐ x ∂volume, x ∈ F → jetValue J x = 0 at hJ
        change ∀ᵐ x ∂volume, x ∈ F → jetValue K x = 0 at hK
        change ∀ᵐ x ∂volume, x ∈ F → jetValue (J + K) x = 0
        filter_upwards [jetValue_add hU J K, hJ, hK] with x hx h1 h2 hs
        rw [hx, Pi.add_apply, h1 hs, h2 hs, add_zero]
      smul_mem' c J hJ := by
        change ∀ᵐ x ∂volume, x ∈ F → jetValue J x = 0 at hJ
        change ∀ᵐ x ∂volume, x ∈ F → jetValue (c • J) x = 0
        filter_upwards [jetValue_smul hU c J, hJ] with x hx h1 hs
        rw [hx, Pi.smul_apply, h1 hs, smul_zero] }

theorem mem_weightedH1 {hU : Measurable U} {J : H1Jet U ε} :
    J ∈ weightedH1 hU ε ↔ MemWeightedH1 U ε (jetValue J) (jetGradient J) :=
  ⟨fun h => ⟨h, memLp_jetValue J, memLp_jetGradient J⟩, fun h => h.1⟩

theorem mem_weightedH1ZeroOn {hU : Measurable U} {F : Set (EuclideanSpace ℝ (Fin d))}
    {J : H1Jet U ε} :
    J ∈ weightedH1ZeroOn hU ε F ↔ MemWeightedH1ZeroOn U ε F (jetValue J) (jetGradient J) :=
  and_congr mem_weightedH1 Iff.rfl

section Representatives

variable {u : EuclideanSpace ℝ (Fin d) → ℝ}
variable {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- A square-integrable value and gradient give a square-integrable product jet. -/
theorem memLp_jetPair (h : MemWeightedH1 U ε u g) :
    MemLp (fun x => (WithLp.toLp 2 (u x, g x) :
      TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin d)))) 2
      ((gibbs U ε).restrict (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [gibbs_restrict_top]
  exact MemLp.of_fst_of_snd_prodLp
    ⟨by simpa only [WithLp.toLp_fst] using h.2.1, by simpa only [WithLp.toLp_snd] using h.2.2⟩

/-- Take the `L²` class of a weighted Sobolev value-gradient pair. -/
def toH1Jet (h : MemWeightedH1 U ε u g) : H1Jet U ε :=
  (memLp_jetPair h).toLp _

theorem jetValue_toH1Jet (hU : Measurable U) (h : MemWeightedH1 U ε u g) :
    jetValue (toH1Jet h) =ᵐ[volume] u := by
  unfold jetValue toH1Jet
  refine ae_volume_of_ae_jet (ε := ε) hU ?_
  filter_upwards [value_apply_ae ((memLp_jetPair h).toLp _), (memLp_jetPair h).coeFn_toLp]
    with x hv hpair
  rw [hv, hpair]
  rfl

theorem jetGradient_toH1Jet (hU : Measurable U) (h : MemWeightedH1 U ε u g) :
    jetGradient (toH1Jet h) =ᵐ[volume] g := by
  unfold jetGradient toH1Jet
  refine ae_volume_of_ae_jet (ε := ε) hU ?_
  filter_upwards [gradient_apply_ae ((memLp_jetPair h).toLp _), (memLp_jetPair h).coeFn_toLp]
    with x hg hpair
  rw [hg, hpair]
  rfl

theorem toH1Jet_mem_weightedH1 (hU : Measurable U) (h : MemWeightedH1 U ε u g) :
    toH1Jet h ∈ weightedH1 hU ε :=
  h.1.congr_ae (jetValue_toH1Jet hU h).symm (jetGradient_toH1Jet hU h).symm

/-- The element of weighted `H¹` represented by a square-integrable weak value-gradient pair. -/
def toWeightedH1 (hU : Measurable U) (h : MemWeightedH1 U ε u g) : weightedH1 hU ε :=
  ⟨toH1Jet h, toH1Jet_mem_weightedH1 hU h⟩

theorem toH1Jet_mem_weightedH1ZeroOn (hU : Measurable U)
    {F : Set (EuclideanSpace ℝ (Fin d))} (h : MemWeightedH1ZeroOn U ε F u g) :
    toH1Jet h.1 ∈ weightedH1ZeroOn hU ε F :=
  ⟨toH1Jet_mem_weightedH1 hU h.1, by
    filter_upwards [jetValue_toH1Jet hU h.1, h.2] with x hx hzero hF
    exact hx.trans (hzero hF)⟩

end Representatives

open scoped RealInnerProductSpace

/-- The Gibbs energy on weighted Sobolev jets as a continuous bilinear form. -/
def gibbsEnergyBilin (hU : Measurable U) (ε : Ioc (0 : ℝ) 1) :
    weightedH1 hU ε →L[ℝ] weightedH1 hU ε →L[ℝ] ℝ :=
  (ε : ℝ) • (innerSL ℝ).bilinearComp
    (gradientL.comp (weightedH1 hU ε).subtypeL) (gradientL.comp (weightedH1 hU ε).subtypeL)

theorem gibbsEnergyBilin_apply (hU : Measurable U) (J K : weightedH1 hU ε) :
    gibbsEnergyBilin hU ε J K =
      gibbsEnergy U ε (jetGradient (J : H1Jet U ε)) (jetGradient (K : H1Jet U ε)) := by
  simp only [gibbsEnergyBilin, gibbsEnergy, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    gradientL_apply, L2.inner_def]
  congr 1
  have hIntegral (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ x in (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))), f x ∂gibbs U ε) = ∫ x, f x ∂gibbs U ε := by
    rw [Opens.coe_top, setIntegral_univ]
  exact hIntegral fun x => ⟪jetGradient (J : H1Jet U ε) x, jetGradient (K : H1Jet U ε) x⟫

end EyringKramer.Multiwell

end
