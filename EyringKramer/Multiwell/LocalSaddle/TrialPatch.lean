/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.GaussianBounds
import EyringKramer.Multiwell.LocalSaddle.Profiles
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The compact saddle trial and its gradient

The product and chain rules below adapt the Apache-2.0 calculations in
`Correctors/Analysis/Admissibility.lean`, `GradientSplitting.lean` and `Local.lean`.
The correction to the lifting is a compactly supported whole-space H¹ variation.
The axial bound adapts the polynomial majorants in `Correctors/Analysis/Patch.lean`.
-/

public noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell.LocalSaddle

/-- The patched trial is an affine box variation, with the rescaled profile gradient and the
explicit lifting and cutoff correction terms. -/
theorem trial_variation_and_gradient {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ)
    (ε : Ioc (0 : ℝ) 1) :
    MemVariation N (fun x => (trial N F p χ n ε) x - lifting N x)
      (fun x => gradient (trial N F p χ n ε) x - gradient (lifting N) x) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), gradient (trial N F p χ n ε) x =
        (mainField F p χ n ε) x + (1 - χ x) • gradient (lifting N) x +
          (profileSum F.data p n (Real.sqrt (ε : ℝ))
            ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x) • gradient χ x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let δ : ℝ := Real.sqrt (ε : ℝ)
  let Q := profileSum F.data p n δ
  let R : E → ℝ := fun x => Q (δ⁻¹ • (x - z.val))
  let P := lifting N
  let u := trial N F p χ n ε
  obtain ⟨hprofile, _⟩ := profile_gradient F p hp
  have hQ : ContDiff ℝ 1 Q := by
    change ContDiff ℝ 1 (fun ξ => ∑ k ∈ Finset.range (n + 1), δ ^ k * profile F.data p k ξ)
    refine ContDiff.sum fun k _ => contDiff_const.mul ?_
    let G : E → E := fun ξ => profileDerivative z.lam ⟪ξ, z.axis⟫ •
      WithLp.toLp 2 (fun i => MvPolynomial.eval (WithLp.ofLp ξ) (correctorField F.data p k i))
    have hG : Continuous G := by
      have hs : Continuous (fun ξ : E => profileDerivative z.lam ⟪ξ, z.axis⟫) := by
        unfold profileDerivative
        fun_prop
      have hv : Continuous (fun ξ : E => WithLp.toLp 2
          (fun i => MvPolynomial.eval (WithLp.ofLp ξ) (correctorField F.data p k i))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
          (continuous_pi fun i =>
            (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1)
              (correctorField F.data p k i)).continuous)
      exact hs.smul hv
    exact contDiff_one_iff_hasFDerivAt.mpr
      ⟨fun ξ => InnerProductSpace.toDual ℝ E (G ξ),
        (InnerProductSpace.toDual ℝ E).continuous.comp hG,
        fun ξ => (hprofile k ξ).hasFDerivAt⟩
  have hP : ContDiff ℝ 1 P := lifting_contDiff_one N
  have hχdiff : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
  have hscale : ContDiff ℝ 1 (fun x : E => δ⁻¹ • (x - z.val)) := by fun_prop
  have hR : ContDiff ℝ 1 R := hQ.comp hscale
  have hu : u = P + χ * (R - P) := rfl
  have hudiff : ContDiff ℝ 1 u := hu ▸ hP.add (hχdiff.mul (hR.sub hP))
  have hcorr : u - P = χ * (R - P) := by rw [hu, add_sub_cancel_left]
  have hv : ContDiff ℝ 1 (u - P) := hudiff.sub hP
  have hvc : HasCompactSupport (u - P) := hcorr ▸ hχ.2.2.2.1.mul_right
  have hvgrad : gradient (u - P) = fun x => gradient u x - gradient P x := by
    funext x
    exact TauCeti.gradient_sub (hudiff.differentiable one_ne_zero x)
      (hP.differentiable one_ne_zero x)
  constructor
  · change MemSupportedH1 N.domain (u - P) (fun x => gradient u x - gradient P x)
    rw [← hvgrad]
    refine ⟨?_, hv.continuous.memLp_of_hasCompactSupport hvc, hvc.memLp_gradient hv, ?_⟩
    · exact Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hv.contDiffOn)
    · apply ae_of_all
      intro x hx
      have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2.1 h))
      rw [hcorr, Pi.mul_apply, hz, zero_mul]
  · intro x
    have hQgrad : HasGradientAt Q
        (∑ k ∈ Finset.range (n + 1), δ ^ k •
          gradient (profile F.data p k) (δ⁻¹ • (x - z.val))) (δ⁻¹ • (x - z.val)) := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sum]
      apply HasFDerivAt.fun_sum
      intro k _
      have hk := (hprofile k (δ⁻¹ • (x - z.val))).hasFDerivAt.differentiableAt
      simpa only [map_smul] using hk.hasGradientAt.hasFDerivAt.const_mul (δ ^ k)
    have hRgrad : gradient R x = δ⁻¹ •
        ∑ k ∈ Finset.range (n + 1), δ ^ k •
          gradient (profile F.data p k) (δ⁻¹ • (x - z.val)) := by
      have hlin : HasFDerivAt (fun y : E => δ⁻¹ • (y - z.val))
          (δ⁻¹ • ContinuousLinearMap.id ℝ E) x :=
        ((hasFDerivAt_id x).sub_const z.val).const_smul δ⁻¹
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hQgrad.hasFDerivAt.comp x hlin).congr_fderiv ?_
      ext v
      change ⟪_, δ⁻¹ • v⟫ = ⟪δ⁻¹ • _, v⟫
      rw [real_inner_smul_right, real_inner_smul_left]
    change gradient u x = mainField F p χ n ε x + (1 - χ x) • gradient P x +
      (R x - P x) • gradient χ x
    rw [hu]
    change gradient (P + fun y => χ y * (R y - P y)) x = _
    rw [TauCeti.gradient_add (hP.differentiable one_ne_zero x)
      ((hχdiff.mul (hR.sub hP)).differentiable one_ne_zero x)]
    change gradient P x + gradient (fun y => χ y * (R - P) y) x = _
    rw [TauCeti.gradient_fun_mul (g := R - P) (hχdiff.differentiable one_ne_zero x)
      ((hR.sub hP).differentiable one_ne_zero x),
      TauCeti.gradient_sub (hR.differentiable one_ne_zero x)
        (hP.differentiable one_ne_zero x), hRgrad]
    simp only [mainField, RCLike.conj_to_real, Pi.sub_apply, smul_sub, smul_smul,
      div_eq_mul_inv, sub_smul, one_smul]
    abel

-- One polynomial majorant serves both the axial tail and the general mismatch.
private theorem patch_polynomial_sum_bound {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (N : SaddleBox z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) :
    ∃ (C : ℝ) (a : ℕ), 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1, ∀ x ∈ N.domain,
      (∑ k ∈ Finset.range n, |(Real.sqrt (ε : ℝ)) ^ (k + 1) *
        MvPolynomial.eval (WithLp.ofLp ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)))
          (p (k + 1))|) ≤ C * (ε : ℝ) ^ (-(a : ℤ)) := by
  classical
  obtain ⟨B, hB⟩ := (Geometry.isCompact_sublevel U (L.H + 2 * N.r)).exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := z.val))).continuousOn
  let indices := Finset.range n
  let a := indices.sup fun k => (p (k + 1)).totalDegree
  let A (P : MvPolynomial (Fin d) ℝ) := P.l1Norm * max 1 B ^ P.totalDegree
  have hA (P : MvPolynomial (Fin d) ℝ) : 0 ≤ A P :=
    mul_nonneg P.l1Norm_nonneg (pow_nonneg (zero_le_one.trans (le_max_left 1 B)) _)
  let C := 1 + ∑ k ∈ indices, A (p (k + 1))
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ => hA (p (k + 1)))
  refine ⟨C, a, hC, fun ε x hx => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ξ := δ⁻¹ • (x - z.val)
  let M := (ε : ℝ) ^ (-(a : ℤ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδ₁ : δ ≤ 1 := Real.sqrt_le_one.mpr ε.property.2
  have hε_le_δ : (ε : ℝ) ≤ δ := by
    rw [← Real.mul_self_sqrt ε.property.1.le]
    exact mul_le_of_le_one_left hδ.le hδ₁
  have hεinv : 1 ≤ (ε : ℝ)⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ zero_lt_one ε.property.1).mpr ε.property.2
  have hM {k : ℕ} (hk : k ≤ a) : (ε : ℝ) ^ (-(k : ℤ)) ≤ M :=
    zpow_le_zpow_right_of_le_one₀ ε.property.1 ε.property.2
      (neg_le_neg (Int.ofNat_le.mpr hk))
  have hnorm : ‖WithLp.ofLp ξ‖ ≤ ‖ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr fun i => PiLp.norm_apply_le ξ i
  have hscaled : ‖ξ‖ ≤ max 1 B * (ε : ℝ)⁻¹ := by
    rw [show ξ = δ⁻¹ • (x - z.val) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_comm (max 1 B)]
    exact mul_le_mul ((inv_le_inv₀ hδ ε.property.1).mpr hε_le_δ)
      ((hB x (box_subset_potential_sublevel N hx)).trans (le_max_right 1 B)) (norm_nonneg _)
      (inv_nonneg.mpr ε.property.1.le)
  have hmax : max 1 ‖WithLp.ofLp ξ‖ ≤ max 1 B * (ε : ℝ)⁻¹ :=
    max_le (hεinv.trans (le_mul_of_one_le_left (inv_nonneg.mpr ε.property.1.le)
      (le_max_left 1 B))) (hnorm.trans hscaled)
  have heval (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ a) :
      |MvPolynomial.eval (WithLp.ofLp ξ) P| ≤ A P * M := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ P.l1Norm * max 1 ‖WithLp.ofLp ξ‖ ^ P.totalDegree :=
        P.norm_eval_le_l1Norm_mul_max_one_pow _
      _ ≤ P.l1Norm * (max 1 B * (ε : ℝ)⁻¹) ^ P.totalDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
          hmax _) P.l1Norm_nonneg
      _ = A P * (ε : ℝ) ^ (-(P.totalDegree : ℤ)) := by
        rw [mul_pow, inv_pow, zpow_neg, zpow_natCast, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM hP) (hA P)
  calc
    _ ≤ ∑ k ∈ indices, A (p (k + 1)) * M := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (pow_nonneg hδ.le _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hδ.le hδ₁)).trans
        (heval _ (Finset.le_sup (f := fun j => (p (j + 1)).totalDegree) hk))
    _ ≤ C * M := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (zpow_nonneg ε.property.1.le _)

-- Factor the shared Gaussian derivative out before applying the polynomial majorant.
private theorem patch_profile_sum_bound {d : ℕ} (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (q : ℝ) :
    |profileSum D p n δ ξ - q| ≤ |profile D p 0 ξ - q| +
      |profileDerivative D.lam ⟪ξ, D.e⟫| *
        ∑ k ∈ Finset.range n, |δ ^ (k + 1) * MvPolynomial.eval (WithLp.ofLp ξ) (p (k + 1))| := by
  classical
  rw [profileSum, Finset.sum_range_succ', pow_zero, one_mul, add_sub_assoc]
  calc
    _ ≤ |∑ k ∈ Finset.range n, δ ^ (k + 1) * profile D p (k + 1) ξ| +
        |profile D p 0 ξ - q| := abs_add_le _ _
    _ ≤ (∑ k ∈ Finset.range n, |δ ^ (k + 1) * profile D p (k + 1) ξ|) +
        |profile D p 0 ξ - q| := add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ = _ := by
      rw [add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [profile, ite_eq_right (Nat.succ_ne_zero k),
        show δ ^ (k + 1) * (profileDerivative D.lam ⟪ξ, D.e⟫ *
          MvPolynomial.eval (WithLp.ofLp ξ) (p (k + 1))) =
          profileDerivative D.lam ⟪ξ, D.e⟫ *
            (δ ^ (k + 1) * MvPolynomial.eval (WithLp.ofLp ξ) (p (k + 1))) by ring, abs_mul]

-- The statement retains `hp`; the pointwise estimate uses only polynomial growth.
set_option linter.unusedVariables false in
/-- Where the lifting is a step, the profile mismatch retains the full axial Gaussian decay.
Squaring and multiplying by the Gibbs density adds twice the axial quadratic to the phase. -/
theorem profile_sum_axial_tail {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p) (n : ℕ) :
    ∃ (C : ℝ) (a : ℕ), 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1, ∀ x ∈ N.domain,
      N.r / 256 ≤ (saddleQuadratics z x).1 →
      |profileSum F.data p n (Real.sqrt (ε : ℝ))
        ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x| ≤
        C * (ε : ℝ) ^ (-(a : ℤ)) * Real.exp (-(saddleQuadratics z x).1 / ε) ∧
      |profileSum F.data p n (Real.sqrt (ε : ℝ))
        ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x| ^ 2 * gibbsDensity U.U ε x ≤
        C ^ 2 * (ε : ℝ) ^ (-(2 * a : ℤ)) *
          Real.exp (-(U.U x + 2 * (saddleQuadratics z x).1) / ε) := by
  obtain ⟨B, a, hB, hpoly⟩ := patch_polynomial_sum_bound N p n
  let c := Real.sqrt (z.lam / (2 * Real.pi))
  let C := 1 + c * B
  have hC : 0 < C := by positivity
  refine ⟨C, a, hC, fun ε x hx haxial => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ξ := δ⁻¹ • (x - z.val)
  let s : ℝ := ⟪x - z.val, z.axis⟫
  let g := (saddleQuadratics z x).1
  let E := Real.exp (-g / (ε : ℝ))
  let M := (ε : ℝ) ^ (-(a : ℤ))
  have hM₁ : 1 ≤ M := by
    simpa only [zpow_zero] using zpow_le_zpow_right_of_le_one₀
      ε.property.1 ε.property.2 (show -(a : ℤ) ≤ 0 by omega)
  have hg : g = z.lam * s ^ 2 / 2 := rfl
  have hs : s ≠ 0 := by
    intro hs
    change N.r / 256 ≤ g at haxial
    rw [hg, hs, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at haxial
    exact (not_le_of_gt (div_pos N.radius_pos (by norm_num))) haxial
  have hstep : lifting N x = if 0 < s then 1 else 0 := N.step s haxial
  have hinner : ⟪ξ, F.data.e⟫ = s / δ := by
    change ⟪δ⁻¹ • (x - z.val), z.axis⟫ = s / δ
    rw [real_inner_smul_left, div_eq_mul_inv, mul_comm]
  have hphase : -z.lam * (s / δ) ^ 2 / 2 = -g / (ε : ℝ) := by
    rw [div_pow, Real.sq_sqrt ε.property.1.le, hg]
    ring
  have hleading : |profile F.data p 0 ξ - lifting N x| ≤ E := by
    rw [profile_zero, hinner, hstep]
    change |increasingProfile z.lam (s / δ) - _| ≤ E
    rw [(scaled_profile_identification F).2.1,
      ← eq_sub_of_add_eq (leadingProfile_reflect F.lam_pos (s / δ)), ← neg_div]
    have htail := ((gaussian_normalization_moments_tails z.precision F.posDef).2
      z.lam F.lam_pos).2 s hs ε
    have hphase' : -z.lam * s ^ 2 / (2 * (ε : ℝ)) = -g / (ε : ℝ) := by
      rw [hg]
      ring
    simpa only [hphase', E] using htail
  have hderiv : profileDerivative F.data.lam ⟪ξ, F.data.e⟫ = c * E := by
    rw [hinner]
    change c * Real.exp (-z.lam * (s / δ) ^ 2 / 2) = c * E
    rw [hphase]
  have hbound : |profileSum F.data p n δ ξ - lifting N x| ≤ C * M * E := by
    calc
      _ ≤ |profile F.data p 0 ξ - lifting N x| +
          |profileDerivative F.data.lam ⟪ξ, F.data.e⟫| *
            ∑ k ∈ Finset.range n, |δ ^ (k + 1) *
              MvPolynomial.eval (WithLp.ofLp ξ) (p (k + 1))| :=
        patch_profile_sum_bound F.data p n δ ξ (lifting N x)
      _ ≤ E + (c * E) * (B * M) := by
        rw [hderiv, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))]
        exact add_le_add hleading
          (mul_le_mul_of_nonneg_left (hpoly ε x hx) (by positivity))
      _ ≤ M * E + (c * E) * (B * M) :=
        add_le_add (le_mul_of_one_le_left (Real.exp_nonneg _) hM₁) le_rfl
      _ = C * M * E := by dsimp only [C]; ring
  refine ⟨hbound, ?_⟩
  calc
    _ ≤ (C * M * E) ^ 2 * gibbsDensity U.U ε x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbound 2)
        (gibbsDensity_pos U.U ε x).le
    _ = _ := by
      have hpower : M ^ 2 = (ε : ℝ) ^ (-(2 * a : ℤ)) := by
        change ((ε : ℝ) ^ (-(a : ℤ))) ^ 2 = _
        rw [← zpow_natCast ((ε : ℝ) ^ (-(a : ℤ))) 2, ← zpow_mul]
        congr 1
        ring
      have hweight : E ^ 2 * gibbsDensity U.U ε x =
          Real.exp (-(U.U x + 2 * g) / (ε : ℝ)) := by
        dsimp only [E, gibbsDensity]
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, mul_assoc, hpower, hweight]

private theorem patch_mismatch_polynomial_bound {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) :
    ∃ (C : ℝ) (a : ℕ), 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1, ∀ x ∈ N.domain,
      |profileSum F.data p n (Real.sqrt (ε : ℝ))
        ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x| ≤
        C * (ε : ℝ) ^ (-(a : ℤ)) := by
  obtain ⟨B, a, hB, hpoly⟩ := patch_polynomial_sum_bound N p n
  let c := Real.sqrt (z.lam / (2 * Real.pi))
  let C := 2 + c * B
  have hC : 0 < C := by positivity
  refine ⟨C, a, hC, fun ε x hx => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ξ := δ⁻¹ • (x - z.val)
  let M := (ε : ℝ) ^ (-(a : ℤ))
  have hM₁ : 1 ≤ M := by
    simpa only [zpow_zero] using zpow_le_zpow_right_of_le_one₀
      ε.property.1 ε.property.2 (show -(a : ℤ) ≤ 0 by omega)
  have hleading : |profile F.data p 0 ξ - lifting N x| ≤ 2 := by
    have hnonneg (s : ℝ) : 0 ≤ leadingProfile z.lam s :=
      mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
    have hle (s : ℝ) : leadingProfile z.lam s ≤ 1 := by
      rw [← profile_gaussian_mass F.lam_pos]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (profile_gaussian_integrable F.lam_pos)
          (ae_of_all _ fun _ => (Real.exp_pos _).le)) (Real.sqrt_nonneg _)
    rw [profile_zero]
    change |increasingProfile z.lam ⟪ξ, z.axis⟫ - lifting N x| ≤ 2
    rw [(scaled_profile_identification F).2.1]
    have hpbound := N.bounds ⟪x - z.val, z.axis⟫
    change N.p _ ∈ Icc (0 : ℝ) 1 at hpbound
    rw [abs_le]
    change -2 ≤ 1 - leadingProfile z.lam _ - N.p _ ∧
      1 - leadingProfile z.lam _ - N.p _ ≤ 2
    constructor <;> linarith only [hnonneg ⟪ξ, z.axis⟫, hle ⟪ξ, z.axis⟫,
      hpbound.1, hpbound.2]
  have hderiv : |profileDerivative F.data.lam ⟪ξ, F.data.e⟫| ≤ c := by
    change |c * Real.exp _| ≤ c
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.exp_le_one_iff.mpr (by
        change -z.lam * ⟪ξ, z.axis⟫ ^ 2 / 2 ≤ 0
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr F.lam_pos.le) (sq_nonneg _))
          (by norm_num)))
  calc
    _ ≤ |profile F.data p 0 ξ - lifting N x| +
        |profileDerivative F.data.lam ⟪ξ, F.data.e⟫| *
          ∑ k ∈ Finset.range n, |δ ^ (k + 1) *
            MvPolynomial.eval (WithLp.ofLp ξ) (p (k + 1))| :=
      patch_profile_sum_bound F.data p n δ ξ (lifting N x)
    _ ≤ 2 + c * (B * M) := add_le_add hleading
      (mul_le_mul hderiv (hpoly ε x hx) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.sqrt_nonneg _))
    _ ≤ 2 * M + c * (B * M) :=
      add_le_add (le_mul_of_one_le_right (by norm_num) hM₁) le_rfl
    _ = C * M := by dsimp only [C]; ring

/-- The box patch has an energy gap uniform over the noise interval. -/
theorem patch_energy_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (F : SaddleFrame z)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : IsBoxCutoff N χ) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      gibbsEnergyOn U.U ε N.domain (patchField N F p χ n ε) (patchField N F p χ n ε) ≤
        C * Real.exp (-(L.H + c) / ε) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K := {x : E | U.U x ≤ L.H + 2 * N.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hNK : N.domain ⊆ K := box_subset_potential_sublevel N
  have hN : IsOpen N.domain := (affine_trace_class N).choose
  have hfinite : volume N.domain ≠ ⊤ :=
    (measure_lt_top_of_subset hNK hK.measure_lt_top.ne).ne
  let : IsFiniteMeasure (volume.restrict N.domain) := isFiniteMeasure_restrict.mpr hfinite
  have hP : ContDiff ℝ 1 (lifting N) := lifting_contDiff_one N
  obtain ⟨P₀, hP₀⟩ := hK.exists_bound_of_continuousOn
    (hP.continuous_gradient one_ne_zero).continuousOn
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn
    (hχ.1.continuous_gradient (by simp)).continuousOn
  let P := |P₀| + 1
  let D := |D₀| + 1
  have hPpos : 0 < P := by positivity
  have hDpos : 0 < D := by positivity
  have hPbound (x : E) (hx : x ∈ N.domain) : ‖gradient (lifting N) x‖ ≤ P :=
    (hP₀ x (hNK hx)).trans ((le_abs_self P₀).trans (le_add_of_nonneg_right zero_le_one))
  have hDbound (x : E) (hx : x ∈ N.domain) : ‖gradient χ x‖ ≤ D :=
    (hD₀ x (hNK hx)).trans ((le_abs_self D₀).trans (le_add_of_nonneg_right zero_le_one))
  have hjnonneg (x : E) : 0 ≤ (saddleQuadratics z x).2 := by
    change 0 ≤ dotProduct _ (Matrix.mulVec z.precision _) / 2
    apply div_nonneg _ (by norm_num)
    simpa only [star_trivial] using F.posDef.posSemidef.dotProduct_mulVec_nonneg
      (WithLp.ofLp (x - z.val - ⟪x - z.val, z.axis⟫ • z.axis))
  have hcore (x : E) (hg : (saddleQuadratics z x).1 ≤ N.r / 256)
      (hne : χ x ≠ 1) : N.r / 2 < (saddleQuadratics z x).2 := by
    by_contra! hj
    exact hne (hχ.2.2.2.2.1 x (by linarith only [hg, N.radius_pos]) hj)
  let σ := N.r / 512
  have hσ : 0 < σ := div_pos N.radius_pos (by norm_num)
  have hlow (x : E) (hx : x ∈ N.domain)
      (hg : (saddleQuadratics z x).1 ≤ N.r / 256)
      (hj : N.r / 2 ≤ (saddleQuadratics z x).2) : L.H + σ ≤ U.U x := by
    have ht := (abs_le.mp (N.taylor x hx.1.le hx.2.le)).1
    dsimp only [σ]
    linarith only [ht, hg, hj, N.radius_pos]
  have hhigh (x : E) (hx : x ∈ N.domain)
      (hg : N.r / 256 ≤ (saddleQuadratics z x).1) :
      L.H + σ ≤ U.U x + 2 * (saddleQuadratics z x).1 := by
    have ht := (abs_le.mp (N.taylor x hx.1.le hx.2.le)).1
    dsimp only [σ]
    linarith only [ht, hg, hjnonneg x, N.radius_pos]
  obtain ⟨A, a, hA, htail⟩ := profile_sum_axial_tail N F p hp n
  obtain ⟨B, b, hB, hpoly⟩ := patch_mismatch_polynomial_bound N F p n
  let m := a + b
  let Q := 2 * (P ^ 2 + (A ^ 2 + B ^ 2) * D ^ 2)
  have hQpos : 0 < Q := by positivity
  obtain ⟨T, hT, hloss⟩ := Analytic.inv_rpow_mul_exp_le (2 * m : ℕ)
    (by positivity) (σ / 2) (by positivity)
  refine ⟨(volume.real N.domain + 1) * Q * T, σ / 2, by positivity, by positivity,
    fun ε => ?_⟩
  let M := (ε : ℝ) ^ (-(m : ℤ))
  let W := Real.exp (-(L.H + σ) / (ε : ℝ))
  have hM {k : ℕ} (hk : k ≤ m) : (ε : ℝ) ^ (-(k : ℤ)) ≤ M :=
    zpow_le_zpow_right_of_le_one₀ ε.property.1 ε.property.2
      (neg_le_neg (Int.ofNat_le.mpr hk))
  have hMone : 1 ≤ M := by
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using hM (Nat.zero_le m)
  have hMsq : 1 ≤ M ^ 2 := one_le_pow₀ hMone
  have hweight (x : E) (hgap : L.H + σ ≤ U.U x) : gibbsDensity U.U ε x ≤ W := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hgap) ε.property.1.le
  have hpoint (x : E) (hx : x ∈ N.domain) :
      ‖patchField N F p χ n ε x‖ ^ 2 * gibbsDensity U.U ε x ≤ Q * M ^ 2 * W := by
    let u := (1 - χ x) • gradient (lifting N) x
    let v := (profileSum F.data p n (Real.sqrt (ε : ℝ))
      ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x) • gradient χ x
    have hu : ‖u‖ ^ 2 * gibbsDensity U.U ε x ≤ P ^ 2 * M ^ 2 * W := by
      by_cases hg : N.r / 256 < (saddleQuadratics z x).1
      · simp only [u, lifting_gradient_eq_zero N hg, smul_zero, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
        positivity
      · by_cases hc : χ x = 1
        · simp only [u, hc, sub_self, zero_smul, norm_zero,
            zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
          positivity
        · have hgap := hlow x hx (le_of_not_gt hg)
            (hcore x (le_of_not_gt hg) hc).le
          have huNorm : ‖u‖ ≤ P := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ.2.1 x).2)]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (by linarith only [(hχ.2.1 x).1])).trans (hPbound x hx)
          calc
            _ ≤ P ^ 2 * W := mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _) huNorm 2) (hweight x hgap)
              (gibbsDensity_pos U.U ε x).le (sq_nonneg _)
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (sq_nonneg P) hMsq) (Real.exp_nonneg _)
    have hv : ‖v‖ ^ 2 * gibbsDensity U.U ε x ≤
        (A ^ 2 + B ^ 2) * D ^ 2 * M ^ 2 * W := by
      by_cases hc : gradient χ x = 0
      · simp only [v, hc, smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
        positivity
      have hmismatch : |profileSum F.data p n (Real.sqrt (ε : ℝ))
          ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x| ^ 2 *
          gibbsDensity U.U ε x ≤ (A ^ 2 + B ^ 2) * M ^ 2 * W := by
        by_cases hg : N.r / 256 ≤ (saddleQuadratics z x).1
        · have ht := (htail ε x hx hg).2
          have hpow : (ε : ℝ) ^ (-(2 * a : ℤ)) ≤ M ^ 2 := by
            rw [show -(2 * (a : ℤ)) = -(a : ℤ) * 2 by ring, zpow_mul]
            exact pow_le_pow_left₀ (zpow_nonneg ε.property.1.le _)
              (hM (Nat.le_add_right a b)) 2
          have hexp : Real.exp (-(U.U x + 2 * (saddleQuadratics z x).1) / ε) ≤ W :=
            Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (neg_le_neg (hhigh x hx hg)) ε.property.1.le)
          calc
            _ ≤ A ^ 2 * M ^ 2 * W := ht.trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hexp
                (Real.exp_nonneg _) (by positivity))
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B))
                (sq_nonneg M)) (Real.exp_nonneg _)
        · have hg' := (le_of_not_ge hg)
          have hne : χ x ≠ 1 := by
            intro he
            have hmax : IsMaxOn χ univ x := fun y _ => he ▸ (hχ.2.1 y).2
            exact hc (by rw [gradient, (hmax.isLocalMax univ_mem).fderiv_eq_zero, map_zero])
          have hgap := hlow x hx hg' (hcore x hg' hne).le
          have herr := (hpoly ε x hx).trans
            (mul_le_mul_of_nonneg_left (hM (Nat.le_add_left b a)) hB.le)
          calc
            _ ≤ (B * M) ^ 2 * W := mul_le_mul
              (pow_le_pow_left₀ (abs_nonneg _) herr 2) (hweight x hgap)
              (gibbsDensity_pos U.U ε x).le (sq_nonneg _)
            _ ≤ _ := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg A))
                  (sq_nonneg M)) (Real.exp_nonneg _)
      calc
        _ = (|profileSum F.data p n (Real.sqrt (ε : ℝ))
            ((Real.sqrt (ε : ℝ))⁻¹ • (x - z.val)) - lifting N x| ^ 2 *
            gibbsDensity U.U ε x) * ‖gradient χ x‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
          ring
        _ ≤ ((A ^ 2 + B ^ 2) * M ^ 2 * W) * D ^ 2 := mul_le_mul hmismatch
          (pow_le_pow_left₀ (norm_nonneg _) (hDbound x hx) 2) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hsplit : patchField N F p χ n ε x = u + v := by
      rw [patchField, (trial_variation_and_gradient N F p hp χ hχ n ε).2 x]
      dsimp only [u, v]
      abel
    rw [hsplit]
    calc
      _ ≤ (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) * gibbsDensity U.U ε x :=
        mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
            (by nlinarith only [sq_nonneg (‖u‖ - ‖v‖)])) (gibbsDensity_pos U.U ε x).le
      _ = 2 * (‖u‖ ^ 2 * gibbsDensity U.U ε x + ‖v‖ ^ 2 * gibbsDensity U.U ε x) := by ring
      _ ≤ 2 * (P ^ 2 * M ^ 2 * W + (A ^ 2 + B ^ 2) * D ^ 2 * M ^ 2 * W) :=
        mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num)
      _ = Q * M ^ 2 * W := by ring
  have hintegral : (∫ x in N.domain, ‖patchField N F p χ n ε x‖ ^ 2 *
      gibbsDensity U.U ε x) ≤ volume.real N.domain * (Q * M ^ 2 * W) := by
    calc
      _ ≤ ∫ _ in N.domain, Q * M ^ 2 * W := integral_mono_of_nonneg
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gibbsDensity_pos U.U ε x).le)
        (integrable_const _) ((ae_restrict_mem hN.measurableSet).mono fun x hx => hpoint x hx)
      _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have henergy : gibbsEnergyOn U.U ε N.domain
      (patchField N F p χ n ε) (patchField N F p χ n ε) ≤
      volume.real N.domain * Q * (M ^ 2 * W) := by
    rw [gibbsEnergyOn, gibbs_eq_withDensity, restrict_withDensity hN.measurableSet,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity U.smooth.continuous ε).aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
    simp only [smul_eq_mul, real_inner_self_eq_norm_sq]
    have heq : (∫ x in N.domain, gibbsDensity U.U ε x * ‖patchField N F p χ n ε x‖ ^ 2) =
        ∫ x in N.domain, ‖patchField N F p χ n ε x‖ ^ 2 * gibbsDensity U.U ε x := by
      congr 1
      funext x
      exact mul_comm _ _
    rw [heq]
    calc
      _ ≤ (ε : ℝ) * (volume.real N.domain * (Q * M ^ 2 * W)) :=
        mul_le_mul_of_nonneg_left hintegral ε.property.1.le
      _ ≤ volume.real N.domain * (Q * M ^ 2 * W) :=
        mul_le_of_le_one_left (by positivity) ε.property.2
      _ = _ := by ring
  have hloss' : M ^ 2 * W ≤ T * Real.exp (-(L.H + σ / 2) / ε) := by
    have hm : M ^ 2 = (ε : ℝ) ^ (-((2 * m : ℕ) : ℝ)) := by
      calc
        M ^ 2 = ((ε : ℝ) ^ (-(m : ℝ))) ^ 2 := by rw [Real.rpow_neg_natCast]
        _ = (ε : ℝ) ^ (-(m : ℝ) * 2) := by
          rw [Real.rpow_mul ε.property.1.le, Real.rpow_two]
        _ = _ := by congr 1; push_cast; ring
    rw [hm]
    exact (hloss ε).2 (L.H + σ) (L.H + σ / 2) (by ring)
  calc
    _ ≤ volume.real N.domain * Q * (T * Real.exp (-(L.H + σ / 2) / ε)) :=
      henergy.trans (mul_le_mul_of_nonneg_left hloss' (by positivity))
    _ ≤ (volume.real N.domain + 1) * Q * T * Real.exp (-(L.H + σ / 2) / ε) := by
      calc
        _ = volume.real N.domain * (Q * T * Real.exp (-(L.H + σ / 2) / ε)) := by ring
        _ ≤ (volume.real N.domain + 1) *
            (Q * T * Real.exp (-(L.H + σ / 2) / ε)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = _ := by ring

end EyringKramer.Multiwell.LocalSaddle

end
