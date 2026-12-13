/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Calculus.Gradient

/-! # Local Sobolev approximation and multiplication

Smooth compactly supported functions approximate zero-boundary Sobolev functions
in the unweighted Sobolev graph norm. Bounded domain-smooth multipliers with bounded
gradient preserve weak differentiability and weighted L² membership.
-/

public section

open MeasureTheory TopologicalSpace Filter Topology
open scoped Distributions Gradient

namespace EyringKramer.Multiwell.Spectral

/-- Smooth compactly supported functions are dense in the zero-boundary Sobolev space. -/
theorem h1zero_smooth_density {d : ℕ} (O : Opens (Point d))
    (u : TauCeti.W1p volume O 2) (_hu : u ∈ TauCeti.w1p0Submodule volume O 2) :
    ∃ φ : ℕ → 𝓓(O, ℝ),
      Tendsto (fun n => TauCeti.W1p.ofTestFunctionₗ volume O 2 (φ n)) atTop (𝓝 u) := by
  exact TauCeti.mem_w1p0Submodule_iff_exists_seq_tendsto.mp _hu

/-- A Sobolev function supported in a compact subset of the domain has zero boundary values. -/
theorem h1zero_of_compact_support {d : ℕ} (O : Opens (Point d))
    (u : TauCeti.W1p volume O 2) (K : Set (Point d)) (_hK : IsCompact K) (_hKO : K ⊆ O)
    (_hu : ∀ᵐ x ∂volume.restrict O, x ∉ K → TauCeti.W1p.value u x = 0) :
    u ∈ TauCeti.w1p0Submodule volume O 2 := by
  exact TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top _hK _hKO _hu

/-- A bounded smooth multiplier with bounded gradient preserves weighted Sobolev membership. -/
theorem weighted_smooth_multiplier {d : ℕ} (O : Opens (Point d)) (ρ : Point d → ℝ)
    (_hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ O) (_hρpos : ∀ x ∈ O, 0 < ρ x)
    (f : Point d → ℝ) (g : Point d → Point d)
    (_hweak : TauCeti.HasWeakFDerivOn volume O f (fun x => innerSL ℝ (g x)))
    (_hf : MemLp f 2 ((volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict O))
    (_hg : MemLp g 2 ((volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict O))
    (χ : Point d → ℝ) (_hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O) (M : ℝ)
    (_hb : ∀ x ∈ O, |χ x| ≤ M ∧ ‖gradient χ x‖ ≤ M) :
    let μ := (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict O
    TauCeti.HasWeakFDerivOn volume O (fun x => χ x * f x)
        (fun x => innerSL ℝ (χ x • g x + f x • gradient χ x)) ∧
      MemLp (fun x => χ x * f x) 2 μ ∧
      MemLp (fun x => χ x • g x + f x • gradient χ x) 2 μ := by
  dsimp only
  have hχm := _hχ.continuousOn.aestronglyMeasurable
    (μ := volume.withDensity (fun x => ENNReal.ofReal (ρ x))) O.isOpen.measurableSet
  have hgradm := (TauCeti.measurable_gradient χ).aestronglyMeasurable
    (μ := (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict O)
  have hmem := ae_restrict_mem
    (μ := volume.withDensity (fun x => ENNReal.ofReal (ρ x))) O.isOpen.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · exact _hweak.contDiffOn_smul_gradient _hχ
  · refine _hf.of_le_mul (c := M) (hχm.mul _hf.aestronglyMeasurable) ?_
    filter_upwards [hmem] with x hx
    rw [norm_mul, Real.norm_eq_abs (χ x)]
    exact mul_le_mul_of_nonneg_right (_hb x hx).1 (norm_nonneg _)
  · apply MemLp.add
    · refine _hg.of_le_mul (c := M) (hχm.smul _hg.aestronglyMeasurable) ?_
      filter_upwards [hmem] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (_hb x hx).1 (norm_nonneg _)
    · refine _hf.of_le_mul (c := M) (_hf.aestronglyMeasurable.smul hgradm) ?_
      filter_upwards [hmem] with x hx
      rw [norm_smul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (_hb x hx).2 (norm_nonneg _)

open TauCeti (W1p Sobolev1JetLp) in
/-- Multiplication by a bounded domain-smooth function with bounded gradient preserves
zero-boundary Sobolev membership. -/
theorem h1zero_local_smooth_multiplier {d : ℕ} (O : Opens (Point d))
    (u : TauCeti.W1p volume O 2) (_hu : u ∈ TauCeti.w1p0Submodule volume O 2)
    (χ : Point d → ℝ) (_hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O) (M : ℝ)
    (_hb : ∀ x ∈ O, |χ x| ≤ M ∧ ‖gradient χ x‖ ≤ M) :
    ∃ v : TauCeti.W1p volume O 2, v ∈ TauCeti.w1p0Submodule volume O 2 ∧
      TauCeti.W1p.value v =ᵐ[volume.restrict O] (fun x => χ x * TauCeti.W1p.value u x) := by
  classical
  -- The weighted product rule at unit density supplies both components of the product.
  have hμ : (volume : Measure (Point d)).withDensity (fun _ => ENNReal.ofReal 1) = volume := by
    rw [withDensity_const, ENNReal.ofReal_one, one_smul]
  have hproduct (w : W1p volume O 2) :
      ∃ v : W1p volume O 2,
        W1p.value v =ᵐ[volume.restrict O] (fun x => χ x * W1p.value w x) ∧
        W1p.gradient v =ᵐ[volume.restrict O]
          (fun x => χ x • W1p.gradient w x + W1p.value w x • gradient χ x) := by
    have h := weighted_smooth_multiplier O (fun _ => 1) contDiffOn_const
      (fun _ _ => zero_lt_one) (W1p.value w) (W1p.gradient w) (W1p.hasWeakFDerivOn w)
      (by rw [hμ]; exact Lp.memLp (W1p.value w))
      (by rw [hμ]; exact Lp.memLp (W1p.gradient w)) χ _hχ M _hb
    dsimp only at h
    rw [hμ] at h
    exact W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL h.2.1 h.2.2 h.1
  choose T hvalue hgradient using hproduct
  have hsub (a b : W1p volume O 2) : T (a - b) = T a - T b := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [hvalue (a - b), hvalue a, hvalue b, W1p.value_sub_ae a b,
      W1p.value_sub_ae (T a) (T b)] with x hab ha hb hw hv
    rw [hab, hv, hw, Pi.sub_apply, Pi.sub_apply, ha, hb, mul_sub]
  let K : NNReal := ⟨max M 0, le_max_right _ _⟩
  have hM : M ≤ (K : ℝ) := le_max_left _ _
  have hnorm (w : W1p volume O 2) : ‖T w‖ ≤ 3 * (K : ℝ) * ‖w‖ := by
    let J : Sobolev1JetLp volume O 2 := w
    have hv : ‖W1p.value (T w)‖ ≤ (K : ℝ) * ‖J‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hvalue w, W1p.value_apply_ae w, ae_restrict_mem O.isOpen.measurableSet]
        with x hv hw hx
      rw [hv, norm_mul, Real.norm_eq_abs (χ x), hw]
      exact mul_le_mul ((_hb x hx).1.trans hM) (WithLp.norm_fst_le ℝ (J x))
        (norm_nonneg _) K.coe_nonneg
    have hg : ‖W1p.gradient (T w)‖ ≤ ((K : ℝ) + K) * ‖J‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hgradient w, W1p.value_apply_ae w, W1p.gradient_apply_ae w,
        ae_restrict_mem O.isOpen.measurableSet] with x hg hv hw hx
      rw [hg, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, hw]
        exact mul_le_mul ((_hb x hx).1.trans hM) (WithLp.norm_snd_le ℝ (J x))
          (norm_nonneg _) K.coe_nonneg
      · rw [norm_smul, hv, mul_comm (K : ℝ)]
        exact mul_le_mul (WithLp.norm_fst_le ℝ (J x)) ((_hb x hx).2.trans hM)
          (norm_nonneg _) (norm_nonneg _)
    calc
      ‖T w‖ ≤ ‖W1p.value (T w)‖ + ‖W1p.gradient (T w)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient _
      _ ≤ (K : ℝ) * ‖w‖ + ((K : ℝ) + K) * ‖w‖ := add_le_add hv hg
      _ = 3 * (K : ℝ) * ‖w‖ := by ring
  have hT : LipschitzWith (3 * K) T := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← hsub]
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hnorm (a - b)
  -- A product with a test function is smooth across the boundary of its compact support.
  obtain ⟨φ, hφ⟩ := h1zero_smooth_density O u _hu
  choose ψ hψ using fun n => TestFunction.exists_coe_eq_smul_of_contDiffOn _hχ (φ n)
  have htest (n : ℕ) :
      T (W1p.ofTestFunctionₗ volume O 2 (φ n)) = W1p.ofTestFunctionₗ volume O 2 (ψ n) := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [hvalue (W1p.ofTestFunctionₗ volume O 2 (φ n)),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ n),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (ψ n)] with x hp hf hg
    rw [hp, hf, hg, hψ n]
    rfl
  refine ⟨T u, TauCeti.mem_w1p0Submodule_iff_exists_seq_tendsto.mpr ⟨ψ, ?_⟩, hvalue u⟩
  have hlim : Tendsto (fun n => T (W1p.ofTestFunctionₗ volume O 2 (φ n))) atTop (𝓝 (T u)) :=
    (hT.continuous.tendsto u).comp hφ
  simpa only [htest] using hlim

/-- The Sobolev positive part has weak gradient equal to the original gradient on `{u > 0}`
and zero elsewhere, almost everywhere. -/
theorem positive_part_gradient {d : ℕ} (O : Opens (Point d))
    (u : TauCeti.W1p volume O 2) :
    ∃ v : TauCeti.W1p volume O 2,
      (TauCeti.W1p.value v =ᵐ[volume.restrict O] fun x => max (TauCeti.W1p.value u x) 0) ∧
      (TauCeti.W1p.gradient v =ᵐ[volume.restrict O]
        {x | 0 < TauCeti.W1p.value u x}.indicator (TauCeti.W1p.gradient u)) := by
  have hp : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  refine ⟨TauCeti.W1p.posPart hp u, ?_, TauCeti.W1p.gradient_posPart_ae hp u⟩
  rw [TauCeti.W1p.value_posPart]
  exact Lp.coeFn_posPart (TauCeti.W1p.value u)

/-- A zero-boundary Sobolev function on a bounded open set with zero gradient vanishes. -/
theorem h1zero_eq_zero_of_gradient_eq_zero {d : ℕ} (O : Opens (Point d))
    (_hd : 1 ≤ d) (_hb : Bornology.IsBounded (O : Set (Point d)))
    (u : TauCeti.W1p volume O 2) (_hu : u ∈ TauCeti.w1p0Submodule volume O 2)
    (_hg : TauCeti.W1p.gradient u =ᵐ[volume.restrict O] (0 : Point d → Point d)) :
    TauCeti.W1p.value u =ᵐ[volume.restrict O] (0 : Point d → ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt _hd)
  obtain ⟨R, hball⟩ := _hb.subset_ball (0 : Point (n + 1))
  have hP := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball _hu
  have hg : TauCeti.W1p.gradient u = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr _hg
  rw [hg, norm_zero, mul_zero] at hP
  exact Lp.eq_zero_iff_ae_eq_zero.mp (norm_le_zero_iff.mp hP)

end EyringKramer.Multiwell.Spectral
