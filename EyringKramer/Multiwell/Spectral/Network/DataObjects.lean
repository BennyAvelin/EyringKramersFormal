/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading

/-! # Normalized data and named pencil constants -/

@[expose] public noncomputable section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The diagonal matrix of normalized cluster masses over the free vertices. -/
def normalizedMassMatrix (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (ε : Noise) : FreeMatrix G D := by
  classical
  exact Matrix.diagonal fun v =>
    Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε

/-- The diagonal matrix of the order-`n` cluster mass coefficients over the free vertices. -/
def massCoefficientMatrix (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (n : ℕ) : FreeMatrix G D := by
  classical
  exact Matrix.diagonal fun v =>
    clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n

/-- A finite real polynomial truncation; also used on the slow mass block. -/
def matrixTruncation {I : Type*} [Fintype I] (C : ℕ → Matrix I I ℝ)
    (N : ℕ) (t : ℝ) : Matrix I I ℝ :=
  ∑ n ∈ Finset.range (N + 1), t ^ n • C n

/-- The symmetric matrices whose quadratic forms on each vector `c` are bounded below
by `γ * ∑ i, c i ^ 2` and above by `Γ * ∑ i, c i ^ 2`. -/
def matrixBox {I : Type*} [Fintype I] (γ Γ : ℝ) : Set (Matrix I I ℝ) :=
  {X | X.IsSymm ∧ ∀ c : I → ℝ,
    γ * ∑ i, c i ^ 2 ≤ dotProduct c (X *ᵥ c) ∧
    dotProduct c (X *ᵥ c) ≤ Γ * ∑ i, c i ^ 2}

/-- The maximum of one and the suprema of normalized conductances and their reciprocals
over all edges and noise parameters. -/
def conductanceBound (G : ClusterGraph L) (κ : Noise → ↥G.E → ℝ) : ℝ :=
  max 1 (max (sSup {r | ∃ ε e, r = Network.normalizedConductance L ε (κ ε e)})
    (sSup {r | ∃ ε e, r = (Network.normalizedConductance L ε (κ ε e))⁻¹}))

/-- The least leading edge conductance, with value one for an empty edge set. -/
def leadingEdgeMin (G : ClusterGraph L) : ℝ :=
  if G.E.Nonempty then sInf (range fun e : ↥G.E => saddleLeading e.val) else 1

/-- The greatest leading edge conductance, with value zero for an empty edge set. -/
def leadingEdgeMax (G : ClusterGraph L) : ℝ :=
  sSup (range fun e : ↥G.E => saddleLeading e.val)

/-- The exact lower matrix constant from the unit-conductance Rayleigh minimum. -/
def pencilGamma (G : ClusterGraph L) (D : Finset (Set (Point d))) (Cκ : ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * min Cκ⁻¹ (leadingEdgeMin G) *
    pencilInf (groundedLaplacian G D (fun _ => 1)) (fun _ => 1) ⊤

/-- The exact upper matrix constant from the unit-conductance Rayleigh maximum. -/
def pencilBigGamma (G : ClusterGraph L) (D : Finset (Set (Point d))) (Cκ : ℝ) : ℝ := by
  classical
  exact 2 * max Cκ (leadingEdgeMax G) *
    pencilSup (groundedLaplacian G D (fun _ => 1)) (fun _ => 1) ⊤

/-- Half the least slow leading mass, used only with a nonempty slow carrier. -/
def pencilMassLower (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ)
    (_hslow : (slowVertices G A D h).Nonempty) : ℝ :=
  (1 / 2 : ℝ) * sInf (range fun v : SlowVertex G A D h =>
    clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property))

/-- Twice the largest slow leading mass, used only with a nonempty slow carrier. -/
def pencilMassUpper (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ)
    (_hslow : (slowVertices G A D h).Nonempty) : ℝ :=
  2 * sSup (range fun v : SlowVertex G A D h =>
    clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property))

/-- The ceiling for the slow eigenvalues of the full and reduced normalized pencils
on the small-noise window from `pencil_size_slow`. It is the upper energy constant divided
by the lower slow mass bound. -/
def pencilLambda (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h Cκ : ℝ)
    (hslow : (slowVertices G A D h).Nonempty) : ℝ :=
  pencilBigGamma G D Cκ / pencilMassLower G A D h hslow

/-- The set of minimum heights in relay clusters. -/
def relayHeights (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) : Set ℝ :=
  {t | ∃ v : RelayVertex G A D h, ∃ m : ↥A.minima,
    m.val ∈ v.val.val.val ∧ U.U m.val = t}

/-- Twice the largest total leading mass in a relay cluster; empty maximum zero. -/
def relayMassConstant (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) : ℝ := by
  classical
  exact 2 * sSup (range fun v : RelayVertex G A D h =>
    ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val.val),
      minimumMassLeading A m)

/-- The exponential envelope for normalized relay masses on the small-noise window from
`relay_mass_bound` under the depth and target hypotheses. It uses the least relay minimum
height and is zero when there are no relay vertices. -/
def relayMassEnvelope (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (ε : Noise) : ℝ :=
  if (relayVertices G A D h).Nonempty then
    relayMassConstant G A D h * Real.exp (-(sInf (relayHeights G A D h) - h) / ε)
  else 0

end EyringKramer.Multiwell.Spectral

end
