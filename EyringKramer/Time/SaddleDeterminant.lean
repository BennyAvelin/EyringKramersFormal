/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.FrameCoordinates
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# The signed saddle Hessian determinant in an orthogonal frame

In an orthogonal saddle frame, the Hessian determinant is `-saddleLam V` times
the determinant of the transverse Hessian.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

/-- In the saddle frame, the longitudinal column contributes the eigenvalue `-λ`
and the remaining minor is the transverse Hessian. -/
theorem det_saddle_hessian {d : ℕ} (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hO : IsSaddleFrame V O 1) :
    (hessianMatrix V.U V.isEKPotential.smooth V.z).det =
      -saddleLam V * (frameTransverseHessian V O).det := by
  have hd := V.isEKPotential.two_le_dim
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let H := hessianMatrix V.U V.isEKPotential.smooth V.z
  let b := (EuclideanSpace.basisFun (Fin n.succ) ℝ).map O
  let M := LinearMap.toMatrix b.toBasis b.toBasis H.toEuclideanLin
  have hdet : M.det = H.det := by
    dsimp only [M]
    rw [LinearMap.det_toMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
  have hb (i : Fin n.succ) : b i = O (EuclideanSpace.single i 1) := by
    dsimp only [b]
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  have hentry (i j : Fin n.succ) :
      M i j = WithLp.ofLp (b i) ⬝ᵥ H *ᵥ WithLp.ofLp (b j) := by
    dsimp only [M]
    rw [LinearMap.toMatrix_orthonormalBasis_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    rfl
  have hb0 : b 0 = saddleAxis V := by
    rw [hb]
    have hi : saddleIdx V = (0 : Fin n.succ) := Fin.ext rfl
    simpa only [hi, one_smul] using hO.2
  obtain ⟨_, _, heig, _⟩ := saddleAxis_spec V
  have hcol (i : Fin n.succ) : M i 0 = if i = 0 then -saddleLam V else 0 := by
    rw [hentry, hb0, show H *ᵥ WithLp.ofLp (saddleAxis V) = _ from heig,
      dotProduct_smul, ← hb0, dotProduct_comm, ← star_trivial (WithLp.ofLp (b i)),
      ← EuclideanSpace.inner_eq_star_dotProduct, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs <;> simp only [smul_eq_mul, mul_one, mul_zero]
  have hminor : M.submatrix Fin.succ Fin.succ = frameTransverseHessian V O := by
    ext i j
    rw [submatrix_apply, hentry, hb, hb, frameTransverseHessian, of_apply]
    rfl
  have hsigned : M.det = -saddleLam V * (frameTransverseHessian V O).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hcol, Fin.succ_ne_zero, ↓reduceIte, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero, hminor, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact hdet.symm.trans hsigned

end EyringKramer

end
