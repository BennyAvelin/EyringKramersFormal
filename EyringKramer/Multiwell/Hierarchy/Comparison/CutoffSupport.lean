/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox

/-! # Smoothness and support of a prescribed physical box cutoff -/

public section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Spectral (Point)

/-- The closed support of a prescribed product cutoff lies in the smaller quadratic
rectangle, hence is compactly contained in the physical box. Only the two upper
thresholds and the value of the transverse factor at zero are needed. -/
theorem hierarchy_box_cutoff_support {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z) (χ : Point d → ℝ)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hαzero : ∀ s, 3 * N.r ≤ s → α s = 0) (hβone : β 0 = 1)
    (hβzero : ∀ s, 3 * N.r / 4 ≤ s → β s = 0)
    (hprod : ∀ x, χ x = α (localSaddleQuadratics z x).1 *
      (if d = 1 then 1 else β (localSaddleQuadratics z x).2)) :
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ N.domain ∧
      tsupport χ ⊆ {x | (localSaddleQuadratics z x).1 ≤ 3 * N.r ∧
        (localSaddleQuadratics z x).2 ≤ 3 * N.r / 4} := by
  let Q := localSaddleQuadratics z
  let u (x : Point d) := ⟪x - z.val, (saddleGeometry z).1⟫
  let y (x : Point d) := x - z.val - u x • (saddleGeometry z).1
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x => (Q x).1) :=
    (contDiff_const.mul (hu.pow 2)).div_const 2
  have hj : ContDiff ℝ (⊤ : ℕ∞) (fun x => (Q x).2) := by
    have hy : ContDiff ℝ (⊤ : ℕ∞) y :=
      (contDiff_id.sub contDiff_const).sub (hu.smul contDiff_const)
    have hphase : ContDiff ℝ (⊤ : ℕ∞) (quadraticPhase (saddleGeometry z).2.2) := by
      unfold quadraticPhase
      fun_prop
    have heq : (fun x => (Q x).2) = quadraticPhase (saddleGeometry z).2.2 ∘ y :=
      funext fun x => (quadraticPhase_eq_dotProduct _ (y x)).symm
    rw [heq]
    exact hphase.comp hy
  have hzero_dim_one (hd : d = 1) (x : Point d) : (Q x).2 = 0 := by
    subst d
    let e := (saddleGeometry z).1
    have he : ‖e‖ = 1 := (saddle_geometry_spec z).1
    let b := FiniteDimensional.orthonormalBasisSingleton (Fin 1) ℝ
      (by simp only [finrank_euclideanSpace_fin]) e he
    have hproj : ⟪x - z.val, e⟫ • e = x - z.val := by
      simpa only [b, Fin.sum_univ_one, FiniteDimensional.orthonormalBasisSingleton_apply,
        real_inner_comm] using b.sum_repr' (x - z.val)
    have hy : x - z.val - ⟪x - z.val, e⟫ • e = 0 := sub_eq_zero.mpr hproj.symm
    simp only [Q, localSaddleQuadratics, show
      x - z.val - ⟪x - z.val, (saddleGeometry z).1⟫ • (saddleGeometry z).1 = 0 from hy,
      WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, zero_div]
  -- In dimension one the transverse quadratic is zero, where β equals one.
  have hfactor (x : Point d) : χ x = α (Q x).1 * β (Q x).2 := by
    rw [hprod x]
    by_cases hd : d = 1
    · rw [ite_eq_left hd, hzero_dim_one hd x, hβone]
    · rw [ite_eq_right hd]
  -- Pull the one-dimensional support bounds back along the two coordinates.
  have upper {φ : ℝ → ℝ} {a : ℝ} (h : ∀ s, a ≤ s → φ s = 0) : tsupport φ ⊆ Iic a :=
    closure_minimal (fun s hs => le_of_not_gt fun ha => hs (h s ha.le)) isClosed_Iic
  have hrect : tsupport χ ⊆ {x | (Q x).1 ≤ 3 * N.r ∧ (Q x).2 ≤ 3 * N.r / 4} := by
    rw [funext hfactor]
    intro x hx
    exact ⟨upper hαzero (tsupport_comp_subset_preimage α hg.continuous
        (tsupport_mul_subset_left hx)),
      upper hβzero (tsupport_comp_subset_preimage β hj.continuous
        (tsupport_mul_subset_right hx))⟩
  have hsub : tsupport χ ⊆ N.domain := fun x hx =>
    ⟨(hrect hx).1.trans_lt (by linarith only [N.radius_pos]),
      (hrect hx).2.trans_lt (by linarith only [N.radius_pos])⟩
  have hcompact := (local_saddle_box_product_domain N).2.2.2.2.1
  refine ⟨?_, hcompact.of_isClosed_subset (isClosed_tsupport χ)
    (hsub.trans subset_closure), hsub, hrect⟩
  rw [funext hfactor]
  exact (hα.comp hg).mul (hβ.comp hj)

end EyringKramer.Multiwell.Hierarchy
