/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Mass.Expansion
public import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Expansion
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MinimumBallRealization
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels

/-! # First local coefficients on the original minimum balls and saddle boxes -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Matrix

/-- At each order, one positive remainder bound and noise window serve all original
saddles, minimum balls, and merger children at their own bottoms. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.uniform_local_series_remainders
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ (ε : Spectral.Noise) (z : SeparatingSaddle U),
      ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z))
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z : SeparatingSaddle U, let g := saddleGeometry (separatingSaddlePoint z)
      (F z).e = g.1 ∧ (F z).lam = g.2.1 ∧ (F z).S = g.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) (K : ℕ) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        (∀ z : SeparatingSaddle U,
          |normalizedEdgeWeight d (U.U z.val) ε (κ ε z) -
            ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
              (((2 * Real.pi) ^ ((d : ℝ) / 2) *
                (saddleGeometry (separatingSaddlePoint z)).2.1 /
                (2 * Real.pi * Real.sqrt
                  |(hessianMatrix U.U U.smooth (separatingSaddlePoint z).val).det|)) *
                capCoeff (F z) (p z) (hp z) j)| ≤ M * (ε : ℝ) ^ (K + 1)) ∧
        (∀ m : Minimum U,
          |minimumBallMass A m ε / thermalScale d (U.U m.val) ε -
            ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
              (((2 * Real.pi) ^ ((d : ℝ) / 2) /
                Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
                massCoeff (hessianMatrix U.U U.smooth m.val) (Q m)
                  (jet U.U U.smooth m.val) j)| ≤ M * (ε : ℝ) ^ (K + 1)) ∧
        ∀ (P : Merger U) (v : Child P),
          |childMass A P v ε / thermalScale d (childBottom P v) ε -
            ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * childMassCoeff P v Q j| ≤
              M * (ε : ℝ) ^ (K + 1) := by
  classical
  obtain ⟨_, hSaddles, hMergers, _⟩ := finite_separatingLevels_edges_mergers U
  let := hSaddles
  let := hMergers
  choose Cs ηs hCs hηs hηs₁ hs using fun z =>
    original_saddle_conductance_expansion B z (F z) (hF z).1 (hF z).2.1
      (hF z).2.2.1 (hF z).2.2.2 (fun ε => κ ε z) (fun ε => hκ ε z) (p z) (hp z) K
  choose Cm ηm hCm hηm hηm₁ hm using fun m =>
    original_minimum_ball_mass_expansion A m (Q m) K
  choose Cc ηc hCc hηc hηc₁ hc using fun (P : Merger U) (v : Child P) =>
    (child_mass_expansion_at_own_bottom A P v Q).2.2 K
  let I := SeparatingSaddle U ⊕ Minimum U ⊕ (Σ P : Merger U, Child P)
  let : Fintype (Option I) := Fintype.ofFinite _
  let C : Option I → ℝ
    | none => 1
    | some (.inl z) => Cs z
    | some (.inr (.inl m)) => Cm m
    | some (.inr (.inr v)) => Cc v.1 v.2
  let η : Option I → ℝ
    | none => 1
    | some (.inl z) => ηs z
    | some (.inr (.inl m)) => ηm m
    | some (.inr (.inr v)) => ηc v.1 v.2
  have hη (i : Option I) : 0 < η i := by
    rcases i with _ | (z | (m | ⟨P, v⟩))
    · exact zero_lt_one
    · exact hηs z
    · exact hηm m
    · exact hηc P v
  let M := Finset.univ.sup' Finset.univ_nonempty C
  let δ := Finset.univ.inf' Finset.univ_nonempty η
  have hCbound (i : Option I) : C i ≤ M := Finset.le_sup' C (Finset.mem_univ i)
  have hηbound (i : Option I) : δ ≤ η i := Finset.inf'_le η (Finset.mem_univ i)
  refine ⟨M, δ, zero_lt_one.trans_le (hCbound none),
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun i _ => hη i),
    hηbound none, fun ε hε => ?_⟩
  have hpow : 0 ≤ (ε : ℝ) ^ (K + 1) := pow_nonneg ε.property.1.le _
  refine ⟨fun z => ?_, fun m => ?_, fun P v => ?_⟩
  · exact (hs z ε (hε.trans (hηbound (some (.inl z))))).trans
      (mul_le_mul_of_nonneg_right (hCbound (some (.inl z))) hpow)
  · exact (hm m ε (hε.trans (hηbound (some (.inr (.inl m)))))).trans
      (mul_le_mul_of_nonneg_right (hCbound (some (.inr (.inl m)))) hpow)
  · exact ((hc P v ε (hε.trans (hηbound (some (.inr (.inr ⟨P, v⟩)))))).1).trans
      (mul_le_mul_of_nonneg_right (hCbound (some (.inr (.inr ⟨P, v⟩)))) hpow)

/-- The simultaneous local saddle, minimum-ball, and child-mass series at every order. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_series
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ (ε : Spectral.Noise) (z : SeparatingSaddle U),
      ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z))
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z : SeparatingSaddle U, let g := saddleGeometry (separatingSaddlePoint z)
      (F z).e = g.1 ∧ (F z).lam = g.2.1 ∧ (F z).S = g.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    ∀ K : ℕ, ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        (∀ z : SeparatingSaddle U,
          |normalizedEdgeWeight d (U.U z.val) ε (κ ε z) -
            ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
              (((2 * Real.pi) ^ ((d : ℝ) / 2) *
                (saddleGeometry (separatingSaddlePoint z)).2.1 /
                (2 * Real.pi * Real.sqrt
                  |(hessianMatrix U.U U.smooth (separatingSaddlePoint z).val).det|)) *
                capCoeff (F z) (p z) (hp z) j)| ≤ M * (ε : ℝ) ^ (K + 1)) ∧
        (∀ m : Minimum U,
          |minimumBallMass A m ε / thermalScale d (U.U m.val) ε -
            ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
              (((2 * Real.pi) ^ ((d : ℝ) / 2) /
                Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
                massCoeff (hessianMatrix U.U U.smooth m.val) (Q m)
                  (jet U.U U.smooth m.val) j)| ≤ M * (ε : ℝ) ^ (K + 1)) ∧
        ∀ (P : Merger U) (v : Child P),
          |childMass A P v ε / thermalScale d (childBottom P v) ε -
            ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * childMassCoeff P v Q j| ≤
              M * (ε : ℝ) ^ (K + 1) := by
  exact fun K => uniform_local_series_remainders B κ hκ Q F hF p hp K

open MeasureTheory Set in
/-- The original boxes and balls supply attained local conductances and normalized series
with the canonical Taylor data. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_local_library_inputs
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A) :
    ∃ (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
      (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
      (F : SeparatingSaddle U → CorrectorData d),
      (∀ (ε : Spectral.Noise) (z : SeparatingSaddle U),
        ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z) ∧ 0 < κ ε z ∧
          (∀ᵐ x ∂(volume.restrict (B.boxes z).domain), q x ∈ Icc (0 : ℝ) 1) ∧
          ∀ q' κ', IsLocalSaddleConductance (B.boxes z) ε q' κ' →
            κ' = κ ε z ∧ q' =ᵐ[volume.restrict (B.boxes z).domain] q) ∧
      (∀ z : SeparatingSaddle U, let g := saddleGeometry (separatingSaddlePoint z)
        (F z).e = g.1 ∧ (F z).lam = g.2.1 ∧ (F z).S = g.2.2 ∧
          (F z).P = jet U.U U.smooth z.val) ∧
      (∃ p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ,
        ∀ z, IsCorrectorSeq (F z) (p z)) ∧
      (∀ m : Minimum U,
        massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 0 = 1) ∧
      (∀ (P : Merger U) (v : Child P), 0 < childMassCoeff P v Q 0) ∧
      ∀ (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z, IsCorrectorSeq (F z) (p z)),
        (∀ z, capCoeff (F z) (p z) (hp z) 0 = 1) ∧
        ∀ K : ℕ, ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
            (∀ z : SeparatingSaddle U,
              |normalizedEdgeWeight d (U.U z.val) ε (κ ε z) -
                ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
                  (((2 * Real.pi) ^ ((d : ℝ) / 2) *
                    (saddleGeometry (separatingSaddlePoint z)).2.1 /
                    (2 * Real.pi * Real.sqrt
                      |(hessianMatrix U.U U.smooth (separatingSaddlePoint z).val).det|)) *
                    capCoeff (F z) (p z) (hp z) j)| ≤ M * (ε : ℝ) ^ (K + 1)) ∧
            (∀ m : Minimum U,
              |minimumBallMass A m ε / thermalScale d (U.U m.val) ε -
                ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
                  (((2 * Real.pi) ^ ((d : ℝ) / 2) /
                    Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
                    massCoeff (hessianMatrix U.U U.smooth m.val) (Q m)
                      (jet U.U U.smooth m.val) j)| ≤ M * (ε : ℝ) ^ (K + 1)) ∧
            ∀ (P : Merger U) (v : Child P),
              |childMass A P v ε / thermalScale d (childBottom P v) ε -
                ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j * (childMassCoeff P v Q j)| ≤
                  M * (ε : ℝ) ^ (K + 1) := by
  classical
  choose q κ hmin using fun (ε : Spectral.Noise) (z : SeparatingSaddle U) =>
    (localSaddleConductance_existsUnique (B.boxes z) ε).2
  let Q (m : Minimum U) := (minimum_curvature_and_local_bound m).1
  let F (z : SeparatingSaddle U) : CorrectorData d :=
    let s := separatingSaddlePoint z
    let g := saddleGeometry s
    have hGeometry := saddle_geometry_spec s
    { lam := g.2.1
      e := g.1
      S := g.2.2
      P := jet U.U U.smooth z.val
      lam_pos := hGeometry.2.1
      norm_e := hGeometry.1
      posDef := by
        obtain ⟨_, _, _, _, _, hS, _⟩ := hGeometry
        exact hS }
  have hF (z : SeparatingSaddle U) : let g := saddleGeometry (separatingSaddlePoint z)
      (F z).e = g.1 ∧ (F z).lam = g.2.1 ∧ (F z).S = g.2.2 ∧
        (F z).P = jet U.U U.smooth z.val :=
    ⟨rfl, rfl, rfl, rfl⟩
  choose p₀ hrec using fun z => saddle_corrector_recursion (F z) 0
  refine ⟨κ, Q, F, ?_, hF, ⟨p₀, fun z => (hrec z).2.1⟩,
    fun m => (minimum_mass_coefficients_normal_moments m (Q m)).1,
    fun P v => (child_mass_expansion_at_own_bottom A P v Q).1, ?_⟩
  · intro ε z
    obtain ⟨hq, hpos, hrange, _, hunique⟩ := hmin ε z
    exact ⟨q ε z, hq, hpos, hrange, hunique⟩
  · intro p hp
    exact ⟨fun z => (saddle_coefficients_normal_moments (F z) (p z) (hp z)).1,
      local_series B κ (fun ε z => ⟨q ε z, (hmin ε z).1⟩) Q F hF p hp⟩

/-- The first local mass and capacity coefficients, with the nonnegative spectral correction. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.original_first_local_coefficients
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z : SeparatingSaddle U, let g := saddleGeometry (separatingSaddlePoint z)
      (F z).e = g.1 ∧ (F z).lam = g.2.1 ∧ (F z).S = g.2.2 ∧
        (F z).P = jet U.U U.smooth z.val) :
    (∀ m : Minimum U,
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
        laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
    ∀ (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
      (hp : ∀ z, IsCorrectorSeq (F z) (p z)) (s : SeparatingSaddle U),
      let z := separatingSaddlePoint s
      let g := saddleGeometry z
      let Basis := OrthonormalBasis (Fin d) ℝ (Spectral.Point d)
      let IsBasis := fun (w : Basis) (γ : Fin d → ℝ) =>
        ∀ i, g.2.2 *ᵥ WithLp.ofLp (w i) = γ i • WithLp.ofLp (w i)
      (∃ (w : Basis) (γ : Fin d → ℝ), IsBasis w γ ∧ ∀ i, 0 < γ i) ∧
        ∀ (w : Basis) (γ : Fin d → ℝ), IsBasis w γ → (∀ i, 0 < γ i) ∧
        let Fij : Fin d → Fin d → ℝ := fun i j =>
          (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![g.1, w i, w j]
        let f₀ := ∑ i, Fij i i / γ i
        let R := f₀ ^ 2 / g.2.1 +
          (∑ i, 2 * Fij i i ^ 2 / (γ i ^ 2 * (g.2.1 + 2 * γ i))) +
          (∑ i, ∑ j, if i < j then
            4 * Fij i j ^ 2 / (γ i * γ j * (g.2.1 + γ i + γ j)) else 0)
        0 ≤ R ∧ capCoeff (F s) (p s) (hp s) 1 =
          laplaceTerm U.U U.smooth z.val g.2.2⁻¹ - R := by
  constructor
  · obtain ⟨L, A', hMinima, _, _, hRadius, _, _⟩ := minimumBallRealization A
    exact fun m => (original_minimum_first_mass_coefficient A L A' hMinima hRadius Q m).1
  · intro p hp s
    obtain ⟨he, hl, hS, hP⟩ := hF s
    have hs := original_saddle_first_coefficient_spectral B s (F s) he hl hS hP
    exact ⟨hs.1, hs.2 (p s) (hp s)⟩

end EyringKramer.Multiwell.Hierarchy

end
