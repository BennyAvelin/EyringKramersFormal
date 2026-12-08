/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
import EyringKramer.Coefficients.WeightPolynomials

/-! # Gaussian means of the minimum mass coefficients -/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Mass

/-- Each minimum mass coefficient is the Gaussian mean of its even-index Taylor weight. -/
theorem minimum_massCoeff_eq_gaussMean {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) (m : ↥A.minima)
    (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) (n : ℕ) :
    massCoeff (hessianMatrix U.U U.smooth m.val) hQ (jet U.U U.smooth m.val) n =
      gaussMean (hessianMatrix U.U U.smooth m.val) hQ
        (weightPoly (jet U.U U.smooth m.val) (2 * n)) := by
  rfl

/-- The zeroth cluster mass coefficient is its depth-filtered leading mass. -/
theorem clusterMassCoeff_zero {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (v : {v : ↥G.V // v.val ∉ P.D}) :
    clusterMassCoeff A P.h (G.vertex_cluster v.val.val v.val.property) Q 0 =
      clusterMassLeading A P.h (G.vertex_cluster v.val.val v.val.property) := by
  classical
  have hzero (m : ↥A.minima) :
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 0 =
        1 := by
    rw [minimum_massCoeff_eq_gaussMean A m (Q m) 0, Nat.mul_zero,
      (weightPoly_first_five _).1]
    simp only [gaussMean, map_one, integral_const, probReal_univ, one_smul]
  simp only [clusterMassCoeff, clusterMassLeading, hzero, mul_one]

end EyringKramer.Multiwell.Mass

end
