/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
public import EyringKramer.Multiwell.Hierarchy.Analytic.MinimumAverages
public import EyringKramer.Multiwell.Hierarchy.Analytic.SquareBounds
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Spectral.Analytic.AnnularTail
import EyringKramer.Poisson.CubeChains
import TauCeti.Analysis.Calculus.Gradient

/-! # Finite localization cover for the zero-average estimate -/

public section

open MeasureTheory Metric Set
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point Noise)

/-- A compact regular patch has effective potential at least one at small noise,
and hence a uniform lower energy bound. -/
theorem regular_patch_energy_lower {d : ℕ} (U : MorsePotential d)
    (K : Set (Point d)) (hK : IsCompact K)
    (hreg : ∀ x ∈ K, fderiv ℝ U.U x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ →
      (∀ x ∈ K, 1 ≤ effectivePotential U ε x) ∧
      ∀ (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
        tsupport f ⊆ K → (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤ gibbsEnergy U.U ε g g := by
  have hU₂ : ContDiff ℝ 2 U.U := U.smooth.of_le (by norm_num)
  have hgrad : Continuous (fun x => ‖gradient U.U x‖ ^ 2) :=
    (hU₂.continuous_gradient (by norm_num)).norm.pow 2
  obtain ⟨a, ha, hagrad⟩ := hK.exists_forall_le' hgrad.continuousOn (fun x hx =>
    sq_pos_of_pos (norm_pos_iff.mpr (fun hz => hreg x hx (TauCeti.gradient_eq_zero_iff.mp hz))))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hU₂.continuous_laplacian.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hden : 0 < 4 * (1 + B) := by positivity
  refine ⟨min 1 (a / (4 * (1 + B))), lt_min zero_lt_one (div_pos ha hden),
    min_le_left _ _, fun ε hε => ?_⟩
  have hsmall : (ε : ℝ) * (4 * (1 + B)) ≤ a :=
    (le_div_iff₀ hden).mp (hε.trans (min_le_right _ _))
  have hpatch (x : Point d) (hx : x ∈ K) : 1 ≤ effectivePotential U ε x := by
    have hg := hagrad x hx
    have hΔ : Δ U.U x ≤ B :=
      (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have hquot : 1 + B ≤ ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) ε.property.1)).mpr
      nlinarith only [hsmall, hg]
    dsimp only [effectivePotential]
    linarith only [hquot, hΔ, hB]
  refine ⟨hpatch, fun f g hf hs => ?_⟩
  obtain ⟨_, _, hbound⟩ := weighted_gradient_square_bound U
  obtain ⟨hi, henergy, _⟩ := (hbound ε).2.2 f g hf
  refine (integral_mono hf.2.1.integrable_sq hi (fun x => ?_)).trans henergy
  by_cases hx : x ∈ tsupport f
  · exact le_mul_of_one_le_left (sq_nonneg _) (hpatch x (hs hx))
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide), mul_zero]

/-- The ground-state bound controls the mass of a minimum patch up to the
mass in its shrinking cube. -/
theorem minimum_patch_energy_lower {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (c M : Minimum U → ℝ)
    (hcurv : ∀ m : Minimum U, 0 < c m ∧ 0 ≤ M m ∧
      ∀ x ∈ Metric.closedBall m.val (A.radius m),
        c m * ‖x - m.val‖ ≤ ‖gradient U.U x‖ ∧ |Δ U.U x| ≤ M m)
    (L : ℝ) (hL : 0 < L) (hwidth : ∀ m, (c m) ^ 2 * L ^ 2 / 4 - M m / 2 ≥ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ δ → ∀ m : Minimum U,
      ∀ (f : Point d → ℝ) (g : Point d → Point d),
        MemWeightedH1 U.U ε f g → tsupport f ⊆ Metric.closedBall m.val (A.radius m) →
        (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤ gibbsEnergy U.U ε g g +
          (1 + M m / 2) * (∫ x in (minimumCube m L hL ε).set, (f x) ^ 2 ∂gibbs U.U ε) := by
  obtain ⟨δ, hδ, hδone, hfit⟩ := minimum_cubes_fit A L hL
  obtain ⟨_, _, hbound⟩ := weighted_gradient_square_bound U
  refine ⟨δ, hδ, hδone, ?_⟩
  intro ε hε m f g hf hs
  let Q := minimumCube m L hL ε
  let correction (x : Point d) := (1 + M m / 2) * (f x) ^ 2
  have hQ : MeasurableSet Q.set := Q.isOpen_set.measurableSet
  have hQB : Q.set ⊆ Metric.closedBall m.val (A.radius m) :=
    subset_closure.trans ((hfit ε hε m).trans ball_subset_closedBall)
  have hden : 0 < 4 * (ε : ℝ) := mul_pos (by norm_num) ε.property.1
  obtain ⟨hc, _, hcurvBall⟩ := hcurv m
  obtain ⟨hΨ, henergy, _⟩ := (hbound ε).2.2 f g hf
  have hmass := hf.2.1.integrable_sq
  have hcorrection : Integrable (Q.set.indicator correction) (gibbs U.U ε) :=
    (hmass.const_mul (1 + M m / 2)).indicator hQ
  have hpoint (x : Point d) : (f x) ^ 2 ≤
      effectivePotential U ε x * (f x) ^ 2 + Q.set.indicator correction x := by
    by_cases hx : x ∈ Q.set
    · have hΔ := (le_abs_self (Δ U.U x)).trans (hcurvBall x (hQB hx)).2
      have hgrad : 0 ≤ ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) :=
        div_nonneg (sq_nonneg _) hden.le
      have hlow : -(M m / 2) ≤ effectivePotential U ε x := by
        dsimp only [effectivePotential]
        linarith only [hgrad, hΔ]
      rw [indicator_of_mem hx]
      dsimp only [correction]
      calc
        (f x) ^ 2 = -(M m / 2) * (f x) ^ 2 + (1 + M m / 2) * (f x) ^ 2 := by ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)) _
    rw [indicator_of_notMem hx, add_zero]
    by_cases hxs : x ∈ tsupport f
    · have hdist : L * Real.sqrt (ε : ℝ) ≤ ‖x - m.val‖ := by
        apply le_of_not_gt
        intro h
        apply hx (Poisson.ball_subset_cube Q ?_)
        simpa only [Metric.mem_ball, dist_eq_norm, Q, minimumCube] using h
      obtain ⟨hgrad, hΔ⟩ := hcurvBall x (hs hxs)
      have hgradSq : (c m * (L * Real.sqrt (ε : ℝ))) ^ 2 ≤ ‖gradient U.U x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hdist hc.le).trans hgrad) 2
      have hquot : (c m) ^ 2 * L ^ 2 / 4 ≤ ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) := by
        apply (le_div_iff₀ hden).mpr
        calc
          _ = (c m * (L * Real.sqrt (ε : ℝ))) ^ 2 := by
            rw [mul_pow (c m), mul_pow L, Real.sq_sqrt ε.property.1.le]
            ring
          _ ≤ _ := hgradSq
      have hlow : 1 ≤ effectivePotential U ε x :=
        (hwidth m).trans (sub_le_sub hquot (div_le_div_of_nonneg_right
          ((le_abs_self _).trans hΔ) (by norm_num)))
      exact le_mul_of_one_le_left (sq_nonneg _) hlow
    · rw [image_eq_zero_of_notMem_tsupport hxs, zero_pow (by decide), mul_zero]
  have hcompare := integral_mono hmass (hΨ.add hcorrection) hpoint
  rw [integral_add' hΨ hcorrection, integral_indicator hQ] at hcompare
  dsimp only [correction] at hcompare
  rw [integral_const_mul] at hcompare
  exact hcompare.trans (add_le_add_left henergy _)

/-- A compactly supported Sobolev pair in a negative-curvature patch has a uniform energy gap. -/
theorem negative_patch_energy_lower {d : ℕ} (U : MorsePotential d)
    (O : Set (Point d)) (hO : IsOpen O) (e : Point d) (he : ‖e‖ = 1)
    (γ : ℝ) (hγ : 0 < γ) (hneg : ∀ x ∈ O, directionalCurvature U e x ≤ -γ)
    (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d)
    (hf : MemWeightedH1 U.U ε f g) (hs : HasCompactSupport f) (hsub : tsupport f ⊆ O) :
    γ * (∫ x, (f x) ^ 2 ∂gibbs U.U ε) ≤ gibbsEnergy U.U ε g g := by
  have hcurv : Continuous (directionalCurvature U e) :=
    (U.smooth.continuous_iteratedFDeriv (m := 2) (by norm_num)).eval_const _
  have hci : Integrable (fun x => directionalCurvature U e x * (f x) ^ 2)
      (gibbs U.U ε) := by
    have hi := hf.2.1.integrable_sq.integrableOn.continuousOn_mul hcurv.continuousOn hs
    apply hi.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide), mul_zero]
  have hupper := integral_mono hci (hf.2.1.integrable_sq.const_mul (-γ))
    (fun x => show directionalCurvature U e x * (f x) ^ 2 ≤ -γ * (f x) ^ 2 from by
      by_cases hx : x ∈ tsupport f
      · exact mul_le_mul_of_nonneg_right (hneg x (hsub hx)) (sq_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide), mul_zero, mul_zero])
  rw [integral_const_mul, neg_mul] at hupper
  have hid := weighted_directional_square_identity U O hO e he ε f g hf hs hsub
  have hnonneg : 0 ≤ (ε : ℝ) * (∫ x,
      (⟪g x, e⟫ - (ε : ℝ)⁻¹ * fderiv ℝ U.U x e * f x) ^ 2 ∂gibbs U.U ε) :=
    mul_nonneg ε.property.1.le (integral_nonneg fun _ => sq_nonneg _)
  have hdir : (ε : ℝ) * (∫ x, (⟪g x, e⟫ : ℝ) ^ 2 ∂gibbs U.U ε) ≤
      gibbsEnergy U.U ε g g := by
    simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
    apply mul_le_mul_of_nonneg_left _ ε.property.1.le
    apply integral_mono (hf.2.2.inner_const e).integrable_sq hf.2.2.norm.integrable_sq
    intro x
    apply sq_le_sq.mpr
    simpa only [he, mul_one, abs_of_nonneg (norm_nonneg _)] using
      abs_real_inner_le_norm (g x) e
  have hmass : 0 ≤ γ * (∫ x, (f x) ^ 2 ∂gibbs U.U ε) :=
    mul_nonneg hγ.le (integral_nonneg fun _ => sq_nonneg _)
  linarith only [hupper, hid, hnonneg, hdir, hmass]

-- The exterior energy estimate uses the confinement hypothesis separately from the cover.
set_option linter.unusedVariables false in
/-- Compactly contained minimum, regular, and negative-curvature patches cover the core
of a large ball, with a smooth exterior cutoff on the surrounding annulus. -/
theorem exists_localization_cover {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hout : ∀ x : Point d, R₀ ≤ ‖x‖ →
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) :
    ∃ R : ℝ, 1 ≤ R ∧ R₀ ≤ R ∧
      ∃ (n : ℕ) (K O : Fin n → Set (Point d)) (ext : Point d → ℝ),
        (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ K i ⊆ O i ∧ IsCompact (closure (O i))) ∧
        Metric.closedBall (0 : Point d) (R + 1) ⊆ ⋃ i, K i ∧
        (∀ i, (∃ m : Minimum U, closure (O i) ⊆ Metric.ball m.val (A.radius m)) ∨
          (∃ b : ℝ, 0 < b ∧ ∀ x ∈ closure (O i), b ≤ ‖gradient U.U x‖) ∨
          (∃ (e : Point d) (γ : ℝ), ‖e‖ = 1 ∧ 0 < γ ∧
            ∀ x ∈ closure (O i), directionalCurvature U e x ≤ -γ)) ∧
        ContDiff ℝ (⊤ : ℕ∞) ext ∧ (∀ x, ext x ∈ Icc 0 1) ∧
        tsupport ext ⊆ {x | R ≤ ‖x‖} ∧ EqOn ext 1 {x | R + 1 ≤ ‖x‖} := by
  classical
  obtain ⟨hd, hsmooth, _⟩ := standing_potential_and_noise U
  have hgrad : Continuous (fun x => ‖gradient U.U x‖) :=
    (hsmooth.continuous_gradient (by simp)).norm
  let IsPatch (S : Set (Point d)) : Prop :=
    (∃ m : Minimum U, S ⊆ ball m.val (A.radius m)) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ x ∈ S, b ≤ ‖gradient U.U x‖) ∨
      (∃ (e : Point d) (γ : ℝ), ‖e‖ = 1 ∧ 0 < γ ∧
        ∀ x ∈ S, directionalCurvature U e x ≤ -γ)
  have hpatch (x : Point d) : ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧ IsPatch V := by
    by_cases hm : x ∈ minima U
    · let m : Minimum U := ⟨x, hm⟩
      exact ⟨ball x (A.radius m), isOpen_ball, mem_ball_self (A.radius_pos m),
        Or.inl ⟨m, Subset.rfl⟩⟩
    by_cases hx : fderiv ℝ U.U x = 0
    · obtain ⟨e, γ, V, he, hγ, hV, hxV, hneg⟩ := nonminimum_negative_direction U x hx hm
      exact ⟨V, hV, hxV, Or.inr (Or.inr ⟨e, γ, he, hγ, hneg⟩)⟩
    have hpos : 0 < ‖gradient U.U x‖ :=
      norm_pos_iff.mpr (fun hz => hx (TauCeti.gradient_eq_zero_iff.mp hz))
    let b := ‖gradient U.U x‖ / 2
    refine ⟨{y | b < ‖gradient U.U y‖}, isOpen_lt continuous_const hgrad,
      half_lt_self hpos, Or.inr (Or.inl ⟨b, half_pos hpos, ?_⟩)⟩
    exact fun y hy => (show b < ‖gradient U.U y‖ from hy).le
  have hball (x : Point d) : ∃ r : ℝ, 0 < r ∧ IsPatch (closure (ball x r)) := by
    obtain ⟨V, hV, hxV, hPV⟩ := hpatch x
    obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hxV)
    have hsub : closure (ball x r) ⊆ V := closure_ball_subset_closedBall.trans hrV
    refine ⟨r, hr, ?_⟩
    rcases hPV with ⟨m, hm⟩ | ⟨b, hb, hgradV⟩ | ⟨e, γ, he, hγ, hneg⟩
    · exact Or.inl ⟨m, hsub.trans hm⟩
    · exact Or.inr (Or.inl ⟨b, hb, fun y hy => hgradV y (hsub hy)⟩)
    · exact Or.inr (Or.inr ⟨e, γ, he, hγ, fun y hy => hneg y (hsub hy)⟩)
  choose r hr hrpatch using hball
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  have hcover : closedBall (0 : Point d) (R + 1) ⊆ ⋃ x : Point d, ball x (r x / 2) :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hr x))⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Point d) (R + 1)).elim_finite_subcover
    (fun x => ball x (r x / 2)) (fun _ => isOpen_ball) hcover
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let center (i : Fin (Fintype.card s)) : Point d := (e.symm i).val
  let K (i : Fin (Fintype.card s)) := closedBall (center i) (r (center i) / 2)
  let O (i : Fin (Fintype.card s)) := ball (center i) (r (center i))
  obtain ⟨ext, hext, hrange, _, hzero, hone, _⟩ := Spectral.exists_smooth_radial_cutoff hd R hR
  refine ⟨R, hR, le_max_right _ _, Fintype.card s, K, O, ext, ?_, ?_,
    fun i => hrpatch (center i), hext, hrange, ?_, ?_⟩
  · intro i
    exact ⟨isCompact_closedBall _ _, isOpen_ball, closedBall_subset_ball (half_lt_self (hr _)),
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    simpa only [K, center, Equiv.symm_apply_apply] using ball_subset_closedBall hxy
  · intro x hx
    exact le_of_not_gt fun h => (notMem_tsupport_iff_eventuallyEq.mpr (hzero x h.le)) hx
  · exact fun x hx => (hone x hx).eq_of_nhds

end EyringKramer.Multiwell.Hierarchy

end
