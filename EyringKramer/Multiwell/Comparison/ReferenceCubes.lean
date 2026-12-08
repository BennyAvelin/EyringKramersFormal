/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Analytic.LowCubeChains

/-! # Cubes about reference minima

The construction is extracted from `Comparison/LoadComparison.lean` (Apache-2.0).
-/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

/-- Every positive height loss admits a cube centered at the reference minimum, with
closure inside its supplied minimum ball and supremum below the allowed height. -/
theorem exists_reference_cube {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {A : MinimumBalls L} (m : ↥A.minima)
    (η : ℝ) (hη : 0 < η) : Nonempty (ReferenceCube m η) := by
  let O := Metric.ball m.val (A.radius m) ∩ {x | U.U x < U.U m.val + η / 16}
  have hO : IsOpen O := Metric.isOpen_ball.inter (isOpen_lt U.smooth.continuous
    continuous_const)
  have hm : m.val ∈ O := ⟨Metric.mem_ball_self (A.radius_pos m), by dsimp; linarith⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO m.val hm
  let s := r / (2 * ((d : ℝ) + 1))
  have hs : 0 < s := by positivity
  let Q : Poisson.Cube d := ⟨m.val, s, hs⟩
  have hQr : ((d : ℝ) + 1) * s = r / 2 := by dsimp [s]; field_simp
  have hQ : closure Q.set ⊆ O := by
    apply (closure_minimal (Poisson.cube_subset_closedBall Q) Metric.isClosed_closedBall).trans
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    have hx' : dist x m.val ≤ r / 2 := by
      simpa only [Metric.mem_closedBall, Q, hQr] using hx
    linarith only [hx', hr]
  refine ⟨⟨Q, rfl, fun x hx => Metric.ball_subset_closedBall (hQ hx).1, ?_⟩⟩
  have hne : (U.U '' Q.set).Nonempty :=
    ⟨_, mem_image_of_mem U.U (Poisson.ball_subset_cube Q (Metric.mem_ball_self Q.radius_pos))⟩
  have hsup : sSup (U.U '' Q.set) ≤ U.U m.val + η / 16 := by
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    exact (hQ (subset_closure hx)).2.le
  exact hsup.trans_lt (by linarith only [hη])

end EyringKramer.Multiwell.Comparison
