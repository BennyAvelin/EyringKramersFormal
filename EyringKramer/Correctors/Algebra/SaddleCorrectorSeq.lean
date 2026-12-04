/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Algebra.Parity
import EyringKramer.Correctors.Algebra.FrameTransfer
import EyringKramer.Setting.SaddleTaylor

/-!
# Existence, uniqueness and parity of the canonical saddle correctors

The canonical correctors solve the saddle recursion. Coordinate transfer gives
uniqueness by comparing solutions in a source saddle frame. At positive index `k`,
reflection multiplies the corrector by `(-1)^(k+1)`.
-/

public section

open MvPolynomial

namespace EyringKramer

/-- The canonical saddle recursion has a solution, and all solutions agree at each positive
index. For every solution and every `k ≥ 1`, reflection sends `p_k(ξ)` to
`p_k(-ξ) = (-1)^(k+1) p_k(ξ)`. -/
theorem saddleCorrectorSeq_existsUnique {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      (∃ p, IsCorrectorSeq (saddleCorrectorData V hS) p ∧
        ∀ q, IsCorrectorSeq (saddleCorrectorData V hS) q → ∀ k, 1 ≤ k → q k = p k) ∧
      ∀ p, IsCorrectorSeq (saddleCorrectorData V hS) p →
        ∀ k, 1 ≤ k → ∀ ξ : Fin d → ℝ, eval (-ξ) (p k) = (-1) ^ (k + 1) * eval ξ (p k) := by
  obtain ⟨hS, p, hp, _⟩ := existsUnique_correctorSeq V
  obtain ⟨_, O, hO, _, _⟩ := saddle_precision_posDef V
  obtain ⟨_, _, _, _, _, _, _, _, htransfer⟩ := sourceFrame_transfer V hS O 1 hO
  obtain ⟨_, hparity⟩ := saddleCorrectorSeq_parity V
  refine ⟨hS, ⟨p, hp, ?_⟩, hparity⟩
  intro q hq k hk
  have hcomp := ((htransfer p hp).2 _ (htransfer q hq).1).1 k hk
  simp only [map_one, one_mul] at hcomp
  apply MvPolynomial.funext
  intro ξ
  have heval := congrArg (eval (WithLp.ofLp (O.symm (WithLp.toLp 2 ξ)))) hcomp
  simpa only [eval_polyComp, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp] using
    heval

end EyringKramer
