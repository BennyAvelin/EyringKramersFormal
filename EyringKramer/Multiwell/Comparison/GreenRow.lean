/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Multiwell.Foundations.GroundedEnergy

import EyringKramer.Lib.FunctionalAnalysis.DirichletOrthogonality
import EyringKramer.Multiwell.Network.GroundedForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # The grounded Green row for the exact network -/

public section

open Matrix

namespace EyringKramer.Multiwell.Comparison

open Classical in
/-- The grounded Laplacian sends the network committor to the starting coordinate
weighted by the capacity. The starting Green row is the committor divided by that capacity. -/
theorem green_row_eq_network_committor_div_capacity {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (κ : ↥G.E → ℝ) (hκ : ∀ e, 0 < κ e) (cstar : {v : ↥G.V // v.val ∉ P.D} → ℝ)
    (hu : cstar P.u = 1)
    (hmin : ∀ w : {v : ↥G.V // v.val ∉ P.D} → ℝ, w P.u = 1 →
      networkEnergy G P.D κ cstar ≤ networkEnergy G P.D κ w) :
    let kstar := networkEnergy G P.D κ cstar
    (groundedLaplacian G P.D κ *ᵥ cstar) =
        (fun v => kstar * (fun v : {v : ↥G.V // v.val ∉ P.D} =>
          if v = P.u then (1 : ℝ) else 0) v) ∧
      ∃ hd : IsUnit (groundedLaplacian G P.D κ).det,
        (groundedGreen G P.D κ hd *ᵥ (fun v : {v : ↥G.V // v.val ∉ P.D} =>
          if v = P.u then (1 : ℝ) else 0)) = (fun v => cstar v / kstar) ∧
        ∀ v, groundedGreen G P.D κ hd P.u v = cstar v / kstar := by
  classical
  intro kstar
  let I := {v : ↥G.V // v.val ∉ P.D}
  let C := groundedLaplacian G P.D κ
  let e : I → ℝ := Pi.single P.u 1
  obtain ⟨_, hC, hd⟩ :=
    Network.grounded_laplacian_posDef G P.D P.targets_subset P.targets_nonempty κ hκ
  have hCsymm := isHermitian_iff_isSymm.mp hC.isHermitian
  have henergy (c : I → ℝ) : networkEnergy G P.D κ c = dotProduct c (C *ᵥ c) :=
    groundedEdgeForm_eq_dotProduct_mulVec G P.D κ c c
  have hk : 0 < kstar := by
    change 0 < networkEnergy G P.D κ cstar
    rw [henergy]
    have hc : cstar ≠ 0 := by
      intro hz
      rw [hz] at hu
      exact zero_ne_one hu
    simpa only [star_trivial] using hC.dotProduct_mulVec_pos hc
  let a := C.toBilin'
  let S := (LinearMap.proj P.u : (I → ℝ) →ₗ[ℝ] ℝ).ker
  have ha : a.IsPosSemidef := by
    refine ⟨isSymm_toBilin'_iff_isSymm.mpr hCsymm, ⟨fun c => ?_⟩⟩
    change 0 ≤ C.toBilin' c c
    rw [toBilin'_apply']
    simpa only [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg c
  have hminBilin (w : I → ℝ) (hw : w - cstar ∈ S) : a cstar cstar ≤ a w w := by
    have hw' : w P.u - cstar P.u = 0 := LinearMap.mem_ker.mp hw
    change C.toBilin' cstar cstar ≤ C.toBilin' w w
    simpa only [toBilin'_apply', ← henergy] using hmin w ((sub_eq_zero.mp hw').trans hu)
  have hstationary := bilin_minimizer_stationary a ha S cstar cstar
    (by rw [sub_self]; exact S.zero_mem) hminBilin
  have hoff (v : I) (hv : v ≠ P.u) : (C *ᵥ cstar) v = 0 := by
    have htest : Pi.single v (1 : ℝ) ∈ S :=
      LinearMap.mem_ker.mpr (Pi.single_eq_of_ne hv.symm 1)
    have hz := hstationary (Pi.single v 1) htest
    have hz' : C.toBilin' (Pi.single v 1) cstar = 0 := (ha.isSymm.eq _ _).trans hz
    rwa [toBilin'_apply', single_one_dotProduct] at hz'
  have hsupport : C *ᵥ cstar = (C *ᵥ cstar) P.u • e := by
    funext v
    change (C *ᵥ cstar) v = (C *ᵥ cstar) P.u * e v
    by_cases hv : v = P.u
    · subst v
      simp only [e, Pi.single_eq_same, mul_one]
    · simp only [hoff v hv, e, Pi.single_eq_of_ne hv, mul_zero]
  have hcapacity : kstar = (C *ᵥ cstar) P.u := calc
    kstar = dotProduct cstar (C *ᵥ cstar) := henergy cstar
    _ = dotProduct cstar ((C *ᵥ cstar) P.u • e) := congrArg (dotProduct cstar) hsupport
    _ = (C *ᵥ cstar) P.u := by
      rw [dotProduct_smul]
      change (C *ᵥ cstar) P.u * dotProduct cstar (Pi.single P.u 1) = _
      rw [dotProduct_single_one, hu, mul_one]
  have hmul : C *ᵥ cstar = kstar • e := by
    rw [hcapacity]
    exact hsupport
  let K := groundedGreen G P.D κ hd
  have hKC : K * C = 1 := nonsing_inv_mul _ hd
  have hscaled : kstar • (K *ᵥ e) = cstar := calc
    kstar • (K *ᵥ e) = K *ᵥ (C *ᵥ cstar) := by rw [hmul, mulVec_smul]
    _ = cstar := by rw [mulVec_mulVec, hKC, one_mulVec]
  have hcol : K *ᵥ e = fun v => cstar v / kstar := by
    funext v
    apply (eq_div_iff hk.ne').2
    rw [mul_comm]
    exact congrFun hscaled v
  refine ⟨?_, hd, ?_, ?_⟩
  · funext v
    have hv := congrFun hmul v
    change (C *ᵥ cstar) v = kstar * e v at hv
    rw [hv]
    dsimp only
    split
    · rename_i h
      subst v
      simp only [e, Pi.single_eq_same]
    · rename_i h
      simp only [e, Pi.single_eq_of_ne h]
  · refine (congrArg (K *ᵥ ·) ?_).trans hcol
    funext v
    split
    · rename_i h
      subst v
      simp only [e, Pi.single_eq_same]
    · rename_i h
      simp only [e, Pi.single_eq_of_ne h]
  · have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian.inv
    intro v
    have hv := congrFun hcol v
    change (K *ᵥ Pi.single P.u 1) v = _ at hv
    rw [mulVec_single_one, col_apply, hKsymm.apply] at hv
    exact hv

end EyringKramer.Multiwell.Comparison

end
