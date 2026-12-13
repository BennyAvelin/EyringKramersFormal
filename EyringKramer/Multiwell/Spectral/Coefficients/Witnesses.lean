/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronReduction
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Multiwell.Spectral.Network.Blocks

import EyringKramer.Frozen.Thm.Multiwell.FirstLocalCoefficients
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExpansion
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.LocalSaddle.PolynomialRecursion

/-! # Coefficient witnesses and the empty leading pencil -/

public section

namespace EyringKramer.Multiwell.Spectral

/-- Choose Hessian positivity certificates and the first mass identity for all minima. -/
theorem hessian_witnesses {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) :
    ∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      ∀ m, massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
        laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹ := by
  exact (EyringKramer.Multiwell.first_local_coefficients A).1

/-- Choose canonical frames and local conductances with expansions at every saddle. -/
theorem frame_witnesses {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) (N : SaddleNeighborhoods A h) :
    ∃ (F : ∀ z : HeightSaddle L, SaddleFrame z) (κ : Noise → HeightSaddle L → ℝ),
      (∀ ε z, IsSaddleConductance (N.box z) ε (κ ε z)) ∧
      ∀ z p (hp : IsCorrectorSeq (F z).data p) (K : ℕ),
        ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
          |Network.normalizedConductance L ε (κ ε z) - saddleLeading z *
            ∑ n ∈ Finset.range (K + 1), capCoeff (F z).data p hp n * (ε : ℝ) ^ n| ≤
              B * (ε : ℝ) ^ (K + 1) := by
  classical
  choose F κseries hκseries hseries using fun z : HeightSaddle L =>
    saddleConductance_expansion (N.box z) A (N.avoids_balls z)
  choose κ hκ using fun (ε : Noise) (z : HeightSaddle L) =>
    (saddleConductance_existsUnique (N.box z) ε).1.exists
  refine ⟨F, κ, hκ, ?_⟩
  intro z p hp K
  obtain ⟨B, ε₀, hε₀, hrem⟩ := hseries z p hp K
  refine ⟨B, ε₀, hε₀, ?_⟩
  intro ε hε
  have heq : κ ε z = κseries z ε :=
    (saddleConductance_existsUnique (N.box z) ε).1.unique (hκ ε z) (hκseries z ε)
  rw [heq]
  exact hrem ε hε

open Classical in
/-- The leading saddle conductance and cluster mass factors are given by Hessian determinants. -/
theorem leading_coefficient_identification {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ) :
    (∀ e : ↥G.E, saddleLeading e.val = (2 * Real.pi) ^ ((d : ℝ) / 2) * e.val.lam /
      (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth e.val.val).det|)) ∧
    ∀ v : FreeVertex G D,
      clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property) =
        ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = h),
          ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Choose one corrector sequence for each saddle frame, unique at every positive index. -/
theorem corrector_witnesses {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (F : ∀ z : HeightSaddle L, SaddleFrame z) :
    ∃ p : HeightSaddle L → ℕ → MvPolynomial (Fin d) ℝ,
      (∀ z, IsCorrectorSeq (F z).data (p z)) ∧
      ∀ z q, IsCorrectorSeq (F z).data q → ∀ n : ℕ, 1 ≤ n → q n = p z n := by
  classical
  choose p hp hunique using fun z : HeightSaddle L =>
    LocalSaddle.corrector_sequence_exists_unique (F z)
  exact ⟨p, hp, hunique⟩

/-- When every vertex is grounded, the leading reduced pencil is empty. -/
theorem empty_pencil {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hVD : G.V = D) :
    let C₀ := (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val))
    let M₀ := ((fun v : FreeVertex G D =>
      clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)))
    ∃ (hR : IsUnit (relayBlock G A D h C₀).det)
      (_hM : ∀ v : SlowVertex G A D h, 0 < M₀ v.val)
      (_hsym : (kronReduction G A D h C₀ hR).IsSymm)
      (_hroots : (pencilPolynomial (kronReduction G A D h C₀ hR)
        (fun v : SlowVertex G A D h => M₀ v.val)).roots.card =
          Fintype.card (SlowVertex G A D h)),
      (relayBlock G A D h C₀).det = 1 ∧ kronReduction G A D h C₀ hR = 0 ∧
        pencilPolynomial (kronReduction G A D h C₀ hR)
          (fun v : SlowVertex G A D h => M₀ v.val) = 1 ∧
        Fintype.card (SlowVertex G A D h) = 0 := by
  classical
  intro C₀ M₀
  let : IsEmpty (FreeVertex G D) := ⟨fun v => v.property (hVD ▸ v.val.property)⟩
  have hdet : (relayBlock G A D h C₀).det = 1 := Matrix.det_isEmpty
  have hR : IsUnit (relayBlock G A D h C₀).det := hdet ▸ isUnit_one
  have hM : ∀ v : SlowVertex G A D h, 0 < M₀ v.val := fun v => isEmptyElim v
  have hzero : kronReduction G A D h C₀ hR = 0 := Subsingleton.elim _ _
  have hsym : (kronReduction G A D h C₀ hR).IsSymm := by
    rw [hzero]
    exact Matrix.isSymm_zero
  have hpoly : pencilPolynomial (kronReduction G A D h C₀ hR)
      (fun v : SlowVertex G A D h => M₀ v.val) = 1 := by
    simp only [pencilPolynomial, Matrix.det_isEmpty]
  have hcard : Fintype.card (SlowVertex G A D h) = 0 := Fintype.card_of_isEmpty
  have hroots : (pencilPolynomial (kronReduction G A D h C₀ hR)
      (fun v : SlowVertex G A D h => M₀ v.val)).roots.card =
        Fintype.card (SlowVertex G A D h) := by
    rw [hpoly, Polynomial.roots_one, hcard]
    rfl
  exact ⟨hR, hM, hsym, hroots, hdet, hzero, hpoly, hcard⟩

end EyringKramer.Multiwell.Spectral
