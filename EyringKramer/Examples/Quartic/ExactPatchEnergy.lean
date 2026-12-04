/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactProfile
public import EyringKramer.Examples.Quartic.ExactCoordinates
import EyringKramer.Examples.Quartic.Admissibility
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Energy gap of the exact-profile patch field

The exact-profile patch has compact support above the saddle energy, giving the
exponentially small energy relative to `capacityLeading`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The patch stays in a fixed compact set above the saddle energy, uniformly in epsilon. -/
theorem exact_patch_spec {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r) :
    ∃ C δ : ℝ, 0 < δ ∧ ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
      K ⊆ {x | V.U V.z + δ ≤ V.U x} ∧ ∀ ε : Ioc (0 : ℝ) 1,
      tsupport (patchField r ς p Z χ ℓ ε) ⊆ K ∧
      (∀ x, ‖patchField r ς p Z χ ℓ ε x‖ ≤ C) ∧
      ∀ x ∈ tsupport (patchField r ς p Z χ ℓ ε) ∩ neck V r,
        saddleLongQuad V (saddleS V x) ≤ (r : ℝ) / 16 ∧
        (r : ℝ) / 4 ≤ saddleTransQuad V (saddleY V x) ∧
        V.U V.z + 19 * (r : ℝ) / 128 ≤ V.U x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let N := neck V r
  let s : E → ℝ := fun x => ς * saddleS V x
  let g : E → ℝ := fun x => saddleLongQuad V (saddleS V x)
  let G : E → ℝ := fun x => saddleTransQuad V (saddleY V x)
  let c := liftedCutoff V χ
  let e := ς • saddleAxis V
  let j := neckj V r
  have hlam := (saddleAxis_spec V).1
  have he : ‖saddleAxis V‖ = 1 := (saddleAxis_spec V).2.1
  obtain ⟨R, hR, hU⟩ := r.property.potential_bounds
  have hr := r.property.pos
  have hg : Continuous g := by
    dsimp only [g, saddleLongQuad, saddleS]
    fun_prop
  have hG : Continuous G := by
    dsimp only [G, saddleTransQuad, saddleY, saddleS, dotProduct, Matrix.mulVec]
    fun_prop
  have hN : IsOpen N := (isOpen_lt hg continuous_const).inter (isOpen_lt hG continuous_const)
  have hNbar : closure N ⊆ {x | g x ≤ 4 * (r : ℝ) ∧ G x ≤ (r : ℝ)} :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le hg continuous_const).inter (isClosed_le hG continuous_const))
  have hbox (x : E) (hx : x ∈ closure N) : x ∈ neckBox V R :=
    ⟨(hNbar hx).1.trans_lt (by linarith only [hR, hr]),
      (hNbar hx).2.trans_lt (by linarith only [hR, hr])⟩
  have hNc : IsCompact (closure N) := r.property.isCompact_closure_neck
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : E => ς * innerSL ℝ (saddleAxis V) (x - V.z))
    fun_prop
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (χ ∘ fun x => (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))
    exact hχ.1.comp (by fun_prop)
  have hproj (x : E) :
      ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z) : E) = saddleY V x := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ he]
    rfl
  have hc₁ (x : E) (hx : G x ≤ (r : ℝ) / 4) : c x = 1 := by
    apply hχ.2.2.2.2.1
    rwa [hproj]
  have hc₀ (x : E) (hx : (r : ℝ) / 2 ≤ G x) : c x = 0 := by
    apply hχ.2.2.2.2.2.1
    rwa [hproj]
  have hlong (x : E) : saddleLongQuad V (s x) = g x := by
    rcases hς.1 with h | h <;> simp only [s, g, h, one_mul, neg_one_mul, saddleLongQuad, neg_sq]
  have hJ : neckJ V (r : ℝ) = Ioo (-j) j := neckJ_eq_Ioo V hlam r
  have hjsq : j ^ 2 = (r : ℝ) / (8 * saddleLam V) :=
    Real.sq_sqrt (div_nonneg hr.le (mul_nonneg (by norm_num) hlam.le))
  have hjquad : saddleLongQuad V j = (r : ℝ) / 16 := by
    unfold saddleLongQuad
    rw [hjsq]
    field_simp
    norm_num
  have hplateau (x : E) (hx : (r : ℝ) / 16 ≤ g x) :
      s x ≤ -j ∨ j ≤ s x := by
    have h : s x ∉ neckJ V r := fun hsJ => (not_lt_of_ge hx) (hlong x ▸ hsJ)
    simpa only [hJ, mem_Ioo, not_and_or, not_lt] using h
  have hderiv₀ (x : E) (hx : (r : ℝ) / 16 < g x) : deriv p (s x) = 0 := by
    have hn (hsx : s x = j ∨ s x = -j) : False := by
      have hh := hlong x
      rcases hsx with h | h
      · rw [h, hjquad] at hh
        exact hx.ne hh
      · rw [h, show saddleLongQuad V (-j) = saddleLongQuad V j by
          simp only [saddleLongQuad, neg_sq], hjquad] at hh
        exact hx.ne hh
    rcases hplateau x hx.le with h | h
    · have hp' : p =ᶠ[𝓝 (s x)] (fun _ => 1) := by
        filter_upwards [Iio_mem_nhds (lt_of_le_of_ne h (fun hn' => hn (Or.inr hn')))]
          with t ht
        exact hp.2.2.2.1 _ ht.le
      rw [hp'.deriv_eq, deriv_const]
    · have hp' : p =ᶠ[𝓝 (s x)] (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne h (fun hn' => hn (Or.inl hn'.symm)))]
          with t ht
        exact hp.2.2.2.2.1 _ ht.le
      rw [hp'.deriv_eq, deriv_const]
  have hdc : Continuous (gradient c) := hc.continuous_gradient (by simp)
  have hdp : Continuous (fun x => deriv p (s x)) :=
    (hp.1.continuous_deriv (by simp)).comp hs.continuous
  obtain ⟨M, hM⟩ := hNc.bddAbove_image hdp.norm.continuousOn
  obtain ⟨B, hB⟩ := hNc.bddAbove_image hdc.norm.continuousOn
  have hζc : Continuous (gradient Z.ζ) := Z.contDiff.continuous_gradient (by simp)
  obtain ⟨Bζ, hBζ⟩ := Z.hasCompactSupport.gradient.exists_bound_of_continuous hζc
  have hχbd (x : E) : c x ∈ Icc (0 : ℝ) 1 := hχ.2.2.2.1 _
  let patch : Ioc (0 : ℝ) 1 → E → E := fun ε x =>
    ((1 - c x) * deriv p (s x)) • e +
      (profile ℓ ε (s x) - p (s x)) • gradient c x
  have hqp (ε : Ioc (0 : ℝ) 1) (x : E) (hx : (r : ℝ) / 16 ≤ g x) :
      profile ℓ ε (s x) = p (s x) := by
    have hspec := exact_profile_spec ℓ ε
    rw [hℓ] at hspec
    obtain ⟨_, hqleft, hqright, _, _⟩ := hspec
    rcases hplateau x hx with h | h
    · exact (hqleft _ h).trans (hp.2.2.2.1 _ h).symm
    · exact (hqright _ h).trans (hp.2.2.2.2.1 _ h).symm
  have hpatch (ε : Ioc (0 : ℝ) 1) (x : E) (hx : x ∈ N) :
      ‖patch ε x‖ ≤ M * ‖e‖ + B := by
    have hc' := hχbd x
    have hp' := hp.2.2.1 (s x)
    have hq' := (exact_profile_spec ℓ ε).2.2.2.1 (s x)
    have hcm : ‖1 - c x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc'.2)]
      exact sub_le_self _ hc'.1
    have hsub : ‖profile ℓ ε (s x) - p (s x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [hp'.1, hp'.2, hq'.1, hq'.2]
    have hpx : ‖deriv p (s x)‖ ≤ M := hM (mem_image_of_mem _ (subset_closure hx))
    have hcx : ‖gradient c x‖ ≤ B := hB (mem_image_of_mem _ (subset_closure hx))
    dsimp only [patch]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul hcm hpx (norm_nonneg _) zero_le_one
    · rw [norm_smul]
      simpa only [one_mul] using mul_le_mul hsub hcx (norm_nonneg _) zero_le_one
-- The closed neck part also bounds support accumulating at the neck boundary.
  let S : Set E := {x | g x ≤ (r : ℝ) / 16 ∧ (r : ℝ) / 4 ≤ G x}
  let K := (closure N ∩ S) ∪ (tsupport (gradient Z.ζ) \ N)
  have hS : IsClosed S :=
    (isClosed_le hg continuous_const).inter (isClosed_le continuous_const hG)
  have hZc : IsCompact (tsupport (gradient Z.ζ)) := Z.hasCompactSupport.gradient
  have hK : IsCompact K := (hNc.inter_right hS).union (hZc.diff hN)
  have hgap (x : E) (hx : x ∈ closure N) (hxS : x ∈ S) :
      V.U V.z + 19 * (r : ℝ) / 128 ≤ V.U x := by
    have h := (hU x (hbox x hx)).1
    obtain ⟨hs, hy⟩ := hxS
    linarith only [h, hs, hy]
  let δ := min (19 * (r : ℝ) / 128) Z.δs
  have hδ : 0 < δ := lt_min (by positivity) Z.δs_pos
  refine ⟨max (M * ‖e‖ + B) Bζ, δ, hδ, K, hK, ?_, ?_⟩
  · intro x hx
    change V.U V.z + δ ≤ V.U x
    rcases hx with hx | hx
    · exact (add_le_add_right (show δ ≤ 19 * (r : ℝ) / 128 from min_le_left _ _) _).trans
        (hgap x hx.1 hx.2)
    · have hsupport : Function.support (gradient Z.ζ) ⊆ Function.support (fderiv ℝ Z.ζ) := by
        intro y hy hn
        exact hy (by rw [gradient, hn, map_zero])
      have hsep : V.U V.z + Z.δs ≤ V.U x :=
        Z.tsupport_fderiv_diff_subset ⟨closure_mono hsupport hx.1, hx.2⟩
      exact (add_le_add_right (show δ ≤ Z.δs from min_le_right _ _) _).trans hsep
  · intro ε
    let q := profile ℓ ε
    have hpatch₀ (x : E) (hx : x ∈ N) (hxS : x ∉ S) :
        patchField r ς p Z χ ℓ ε x = 0 := by
      change ¬(g x ≤ (r : ℝ) / 16 ∧ (r : ℝ) / 4 ≤ G x) at hxS
      rw [patchField, ite_eq_left hx]
      rcases not_and_or.1 hxS with hs' | hy
      · have hs' := lt_of_not_ge hs'
        have heq : q (s x) = p (s x) := hqp ε x hs'.le
        change ((1 - c x) * deriv p (s x)) • e + (q (s x) - p (s x)) • gradient c x = 0
        rw [hderiv₀ x hs', heq, mul_zero, sub_self, zero_smul, zero_smul, add_zero]
      · have hy := lt_of_not_ge hy
        have hloc : c =ᶠ[𝓝 x] (fun _ => 1) := by
          filter_upwards [(isOpen_lt hG continuous_const).mem_nhds hy] with y hy'
          exact hc₁ y (le_of_lt hy')
        change ((1 - c x) * deriv p (s x)) • e + (q (s x) - p (s x)) • gradient c x = 0
        rw [hc₁ x hy.le, hloc.gradient_eq, gradient_fun_const, sub_self, zero_mul,
          zero_smul, smul_zero, add_zero]
    have hsup : tsupport (patchField r ς p Z χ ℓ ε) ⊆ K := by
      apply closure_minimal ?_ hK.isClosed
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl ⟨subset_closure hxN, by_contra (fun h => hx (hpatch₀ x hxN h))⟩
      · right
        refine ⟨subset_tsupport _ ?_, hxN⟩
        change patchField r ς p Z χ ℓ ε x ≠ 0 at hx
        rwa [patchField, ite_eq_right hxN] at hx
    refine ⟨hsup, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ N
      · rw [patchField, ite_eq_left hx]
        exact le_max_of_le_left (hpatch ε x hx)
      · rw [patchField, ite_eq_right hx]
        exact le_max_of_le_right (hBζ x)
    · intro x hx
      rcases hsup hx.1 with h | h
      · exact ⟨h.2.1, h.2.2, hgap x h.1 h.2⟩
      · exact (h.2 hx.2).elim

/-- The patch energy is bounded by the volume of its fixed compact support times the uniform
squared norm bound and the Gibbs density at the potential gap, with the noise prefactor. -/
theorem exact_patch_energy_exponentially_small {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : Ioc (0 : ℝ) 1,
      energy V ε (patchField r ς p Z χ ℓ ε) ≤
        ENNReal.ofReal (C * (ε : ℝ) * Real.exp (-(V.U V.z + δ) / ε)) := by
  obtain ⟨M, δ, hδ, K, hK, hgap, hpatch⟩ :=
    exact_patch_spec Tm r ς hς p hp Z χ hχ ℓ hℓ
  have hvolume : ENNReal.ofReal (volume.real K) = volume K :=
    ENNReal.ofReal_toReal (hK.measure_lt_top (μ := volume)).ne
  refine ⟨M ^ 2 * volume.real K, δ, hδ, fun ε => ?_⟩
  obtain ⟨hsupport, hbound, _⟩ := hpatch ε
  let Y := patchField r ς p Z χ ℓ ε
  let w := Real.exp (-(V.U V.z + δ) / ε)
  have hsupport' : (fun x => ‖Y x‖ₑ ^ 2).support ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero : Y x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hsupport h))
    apply hx
    change ‖Y x‖ₑ ^ 2 = 0
    rw [hzero, eNorm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hmass : gibbs V ε K ≤ ENNReal.ofReal w * volume K := by
    rw [gibbs_eq_withDensity, withDensity_apply _ hK.isClosed.measurableSet,
      ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (hgap hx)) (noise_pos ε).le
  have hnorm :
      (∫⁻ x, ‖Y x‖ₑ ^ 2 ∂gibbs V ε) ≤ ENNReal.ofReal (M ^ 2) * gibbs V ε K := by
    rw [← setLIntegral_eq_of_support_subset (μ := gibbs V ε) hsupport',
      ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro x _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
  change ENNReal.ofReal (ε : ℝ) * (∫⁻ x, ‖Y x‖ₑ ^ 2 ∂gibbs V ε) ≤
    ENNReal.ofReal (M ^ 2 * volume.real K * (ε : ℝ) * w)
  calc
    _ ≤ ENNReal.ofReal (ε : ℝ) * (ENNReal.ofReal (M ^ 2) * gibbs V ε K) :=
      mul_le_mul_right hnorm _
    _ ≤ ENNReal.ofReal (ε : ℝ) * (ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal w * volume K)) :=
      mul_le_mul_right (mul_le_mul_right hmass _) _
    _ = _ := by
      rw [ENNReal.ofReal_mul' (show 0 ≤ w from (Real.exp_pos _).le),
        ENNReal.ofReal_mul' (noise_pos ε).le, ENNReal.ofReal_mul (sq_nonneg M), hvolume]
      ac_rfl


/-- The patch energy is exponentially small relative to the exact capacity factor. -/
theorem exact_patch_energy_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (p : ℝ → ℝ) (hp : IsNeckProfile (neckj V r) p) (Z : Separator V Tm r ς p)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      energy V ε (patchField r ς p Z χ ℓ ε) ≤
        ENNReal.ofReal (capacityLeading ℓ ε * (C * Real.exp (-c / ε))) := by
  obtain ⟨P, δ, hδ, hpatch⟩ :=
    exact_patch_energy_exponentially_small Tm r ς hς p hp Z χ hχ ℓ hℓ
  obtain ⟨_, _, _, _, _, _, _, hval, _⟩ := small_terminals.2 V hU hA
  obtain ⟨M, hM, hpoly⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (show (0 : ℝ) ≤ 1 by norm_num) (half_pos hδ)
  refine ⟨|P| * M + 1, δ / 2, by positivity, half_pos hδ, fun ε => ?_⟩
  have hε := ε.property.1
  have hJ := (exact_profile_spec ℓ ε).1
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hε)
  have hJle : saddleIntegral ℓ ε ≤ 1 :=
    (saddleIntegral_le_length ℓ ε).trans (by linarith only [ℓ.property.2])
  have hrootge := noise_le_sqrt_two_pi_mul ε
  have hL := capacityLeading_pos ℓ ε
  have hcoeff : P * saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * (ε : ℝ)) ≤
      |P| / (ε : ℝ) := by
    calc
      _ ≤ |P| * saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self P) hJ.le) hroot.le
      _ ≤ |P| / Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
        div_le_div_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hJle (abs_nonneg P))
          hroot.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg P) hε hrootge
  have hhalf : (1 / (ε : ℝ)) * Real.exp (-(δ / 2) / ε) ≤ M := by
    simpa only [Real.rpow_one, neg_mul, ← div_eq_mul_inv, one_div, neg_div] using
      hpoly ((ε : ℝ)⁻¹) (inv_nonneg.mpr hε.le)
  have hexp : Real.exp (-δ / (ε : ℝ)) =
      Real.exp (-(δ / 2) / ε) * Real.exp (-(δ / 2) / ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hratio : P * (ε : ℝ) * Real.exp (-(V.U V.z + δ) / ε) /
        capacityLeading ℓ ε ≤ (|P| * M + 1) * Real.exp (-(δ / 2) / ε) := by
    calc
      _ = (P * saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε)) *
          Real.exp (-δ / (ε : ℝ)) := by
        rw [hval, show -(1 / 4 + δ) / (ε : ℝ) =
          -1 / (4 * ε) + -δ / ε by ring, Real.exp_add]
        unfold capacityLeading
        field_simp [hJ.ne', hroot.ne', hε.ne', Real.exp_ne_zero]
      _ ≤ (|P| / (ε : ℝ)) * Real.exp (-δ / ε) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      _ = |P| * ((1 / (ε : ℝ)) * Real.exp (-(δ / 2) / ε)) *
          Real.exp (-(δ / 2) / ε) := by rw [hexp]; ring
      _ ≤ |P| * M * Real.exp (-(δ / 2) / ε) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
  exact (hpatch ε).trans (ENNReal.ofReal_le_ofReal (by
    simpa only [mul_comm (capacityLeading ℓ ε)] using (div_le_iff₀ hL).mp hratio))

end EyringKramer.Quartic

end
