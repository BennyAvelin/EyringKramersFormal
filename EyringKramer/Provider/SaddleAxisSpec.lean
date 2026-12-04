/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.SaddleLam
import EyringKramer.Setting.SaddleSpectrum

/-!
# The negative saddle eigenspace

The canonical saddle axis spans the negative eigenspace of the Hessian at the saddle.
-/

public section

namespace EyringKramer.Provider

open Matrix

/-- The saddle Hessian has exactly one negative characteristic root `-saddleLam V`.
The canonical saddle axis is a unit eigenvector for that root, unique up to sign, and
its outer product is the negative spectral projection. -/
theorem saddleAxis_spec {d : ℕ} (V : EKPotential d) :
    0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧
    hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V) =
      (-saddleLam V) • WithLp.ofLp (saddleAxis V) ∧
    (hessianMatrix V.U V.isEKPotential.smooth V.z).charpoly.roots.filter (fun r => r < 0) =
      {-saddleLam V} ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp v =
        (-saddleLam V) • WithLp.ofLp v → v = saddleAxis V ∨ v = -saddleAxis V) ∧
    saddleProj V = vecMulVec (WithLp.ofLp (saddleAxis V)) (WithLp.ofLp (saddleAxis V)) := by
  obtain ⟨_, _, _, _, _, hnorm, _, _, _, hpos, heig, hspan, hproj⟩ :=
    saddle_axis_canonical V
  obtain ⟨lam, _, _, _, _, hneg, _, _, _⟩ := saddle_negative_eigenpair V
  let H := hessianMatrix V.U V.isEKPotential.smooth V.z
  have haxis_ne : saddleAxis V ≠ 0 :=
    norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have heigenvector :
      Module.End.HasEigenvector H.toLin' (-saddleLam V) (WithLp.ofLp (saddleAxis V)) :=
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr heig, (WithLp.ofLp_eq_zero 2).not.mpr haxis_ne⟩
  have hroot : H.charpoly.IsRoot (-saddleLam V) := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector heigenvector
  have hmem : -saddleLam V ∈ H.charpoly.roots.filter (fun r => r < 0) :=
    Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr hroot,
      neg_neg_of_pos hpos⟩
  change H.charpoly.roots.filter (fun r => r < 0) = {-lam} at hneg
  rw [hneg, Multiset.mem_singleton] at hmem
  refine ⟨hpos, hnorm, heig, ?_, ?_, hproj⟩
  · rw [hmem]
    exact hneg
  · intro v hvnorm hvig
    obtain ⟨a, ha⟩ := hspan v hvig
    have habs : |a| = 1 := by
      rw [ha, norm_smul, hnorm, mul_one, Real.norm_eq_abs] at hvnorm
      exact hvnorm
    rcases (abs_eq zero_le_one).mp habs with h | h
    · exact Or.inl (by simpa only [h, one_smul] using ha)
    · exact Or.inr (by simpa only [h, neg_smul, one_smul] using ha)

end EyringKramer.Provider

end
