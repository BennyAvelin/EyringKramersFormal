module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers

import EyringKramer.Multiwell.Hierarchy.Comparison.Cutoffs

/-! # The Sobolev correction for a local merger trial -/

set_option autoImplicit false

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise)

/-- The interior box correction for signed merger labels has a weighted Sobolev gradient. -/
theorem local_merger_box_correction_memWeightedH1 {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (z : SeparatingSaddle U)
    (χ : Point d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcompact : HasCompactSupport χ) (hsub : tsupport χ ⊆ (B.boxes z).domain)
    (ε : Noise) (q : Point d → ℝ) (κ : ℝ)
    (hq : IsLocalSaddleConductance (B.boxes z) ε q κ)
    (l r : ℝ) (F : Point d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ g, MemWeightedH1 U.U ε
      ((B.boxes z).domain.indicator (fun x => χ x * (l + (r - l) * q x - F x))) g := by
  obtain ⟨hN, v, hq, _, _⟩ := hq
  let N := B.boxes z
  let Ω : TopologicalSpace.Opens (Point d) := ⟨N.domain, hN⟩
  let lifting := boxProfile N
  let f := fun x => l + (r - l) * lifting x - F x
  have hlift : ContDiff ℝ (⊤ : ℕ∞) lifting := by
    unfold lifting boxProfile boxAxisCoordinate
    exact N.smooth.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.add (contDiff_const.mul hlift)).sub hF
  obtain ⟨u, hu, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
    (hf.of_le (by norm_num)).contDiffOn
    (local_saddle_box_product_domain N).2.2.2.2.1 subset_closure (subset_univ _)
  let w : TauCeti.W1p volume Ω 2 := u + (r - l) • (v : TauCeti.W1p volume Ω 2)
  obtain ⟨_, _, _, hext⟩ := local_box_cutoff_zero_extension N hN w χ hχ hcompact hsub
  have heq : N.domain.indicator (fun x => χ x * TauCeti.W1p.value w x)
      =ᵐ[volume] N.domain.indicator (fun x => χ x * (l + (r - l) * q x - F x)) := by
    apply (ae_eq_restrict_iff_indicator_ae_eq hN.measurableSet).1
    filter_upwards [TauCeti.W1p.value_add_ae u ((r - l) • (v : TauCeti.W1p volume Ω 2)),
      TauCeti.W1p.value_smul_ae (r - l) (v : TauCeti.W1p volume Ω 2), hu, hq]
      with x hadd hsmul hu hq
    change q x = lifting x + TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x at hq
    change χ x * TauCeti.W1p.value
      (u + (r - l) • (v : TauCeti.W1p volume Ω 2)) x = _
    simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hu, hq]
    dsimp only [f, lifting, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨_, (hext ε).1.congr_ae heq Filter.EventuallyEq.rfl,
    (hext ε).2.1.ae_eq ((ae_eq_gibbs_iff U.smooth.continuous.measurable ε).2 heq), (hext ε).2.2⟩

end EyringKramer.Multiwell.Hierarchy

end
