/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronReduction
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Spectral.Comparison
import EyringKramer.Multiwell.Spectral.Network.DefinitePencil
import EyringKramer.Multiwell.Spectral.Network.KronBounds

/-! # Conductance identification and exponential transfer to the reduced network -/

public section

namespace EyringKramer.Multiwell.Spectral

/-- Conductance families characterized on the same saddle boxes agree at every noise level. -/
theorem Network.conductance_identification {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (N : ∀ e : ↥G.E, SaddleBox e.val)
    (κ κ' : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N e) ε (κ ε e))
    (hκ' : ∀ ε e, IsSaddleConductance (N e) ε (κ' ε e)) : κ = κ' := by
  funext ε e
  exact (saddleConductance_existsUnique (N e) ε).1.unique (hκ ε e) (hκ' ε e)

/-- Convert the relative errors used in the network comparison to absolute errors. -/
private theorem transfer_absolute_error {x y r : ℝ} (hy : y ≠ 0)
    (hr : |x / y - 1| ≤ r) : |x - y| ≤ |y| * r := by
  calc
    |x - y| = |y| * |x / y - 1| := by
      rw [← abs_mul]
      congr 1
      field_simp
    _ ≤ |y| * r := mul_le_mul_of_nonneg_left hr (abs_nonneg y)

set_option linter.unusedVariables false in
/-- The rescaled continuum spectrum differs exponentially from the actual reduced pencil. -/
theorem Network.exponential_transfer {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V)
    (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    let I := FreeVertex G D
    let Vh := slowVertices G A D h
    let Vr := relayVertices G A D h
    let CX := fun ε : Noise => groundedLaplacian G D
      (fun e => EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε e))
    let mX := fun (ε : Noise) (v : I) =>
      EyringKramer.Multiwell.Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε
    let MH := fun ε : Noise => Matrix.diagonal fun v : ↥Vh => mX ε v.val
    ∃ (δ : Noise),
    ∃ (hRX : ∀ ε : Noise, (ε : ℝ) ≤ (δ : ℝ) →
      IsUnit ((CX ε).submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det),
    let SX := fun (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) =>
      kronReduction G A D h (CX ε) (hRX ε he)
    ∃ (hSX : ∀ ε he, (SX ε he).IsSymm)
      (hmX : ∀ (ε : Noise), (ε : ℝ) ≤ (δ : ℝ) → ∀ v : ↥Vh, 0 < mX ε v.val)
      (hrX : ∀ ε he, (pencilPolynomial (SX ε he)
        (fun v : ↥Vh => mX ε v.val)).roots.card = Fintype.card ↥Vh),
    let νX := fun (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) k =>
      pencilEigenvalue (SX ε he) (fun v : ↥Vh => mX ε v.val)
        (hSX ε he) (hmX ε he) (hrX ε he) k
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ (ε : Noise) (he : (ε : ℝ) ≤ (δ : ℝ)) (k : Fin (Fintype.card ↥Vh)),
        |Real.exp ((L.H - h) / (ε : ℝ)) *
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ - νX ε he k| ≤
            R * Real.exp (-c / (ε : ℝ)) := by
  classical
  intro I Vh Vr CX mX MH
  choose hm hc hr hR hs hrs hrest using
    fun ε => reduced_pencil G A D h hh hD hne N κ hκ ε
  let S := fun ε : Noise => kronReduction G A D h (CX ε) (hR ε)
  let ν := fun ε : Noise => pencilEigenvalue (CX ε) (mX ε) (hc ε) (hm ε) (hr ε)
  let νred := fun ε : Noise => pencilEigenvalue (S ε)
    (fun v : ↥Vh => mX ε v.val) (hs ε) (fun v => hm ε v.val) (hrs ε)
  suffices estimate : ∃ δ : Noise, ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ (ε : Noise), (ε : ℝ) ≤ (δ : ℝ) → ∀ k : Fin (Fintype.card ↥Vh),
        |Real.exp ((L.H - h) / (ε : ℝ)) *
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ - νred ε k| ≤
            R * Real.exp (-c / (ε : ℝ)) by
    obtain ⟨δ, R, c, hRpos, hcpos, hestimate⟩ := estimate
    exact ⟨δ, fun ε _ => hR ε, fun ε _ => hs ε, fun ε _ v => hm ε v.val,
      fun ε _ => hrs ε, R, c, hRpos, hcpos, fun ε he k => hestimate ε he k⟩
  by_cases hslow : Vh.Nonempty
  swap
  · refine ⟨⟨1, zero_lt_one, le_rfl⟩, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro ε he k
    exact (hslow (Finset.card_pos.mp (by
      simpa only [Fintype.card_coe] using Nat.zero_lt_of_lt k.isLt))).elim
  obtain ⟨κA, hmA, hcA, hrA, hκA, cA, CA, ηA, hcApos, hCA, hηA, hηAone, hA⟩ :=
    (Comparison.networkComparison G A D h hh hD hne hdepth hpath).2 N
  have hid := Network.conductance_identification G (fun e => N.box e.val) κA κ hκA hκ
  subst κA
  obtain ⟨ηs, hηs, _, hsize⟩ := pencil_size G A D h hh hD hne hdepth N κ hκ
  obtain ⟨ηk, hηk, _, hkron⟩ := kron_bound G A D h hh hD hne hdepth N κ hκ hslow
  let Λ := pencilLambda G A D h (conductanceBound G κ) hslow
  let γ := pencilGamma G D (conductanceBound G κ)
  obtain ⟨hrelay, hempty, _⟩ := relay_mass_bound G A D h hh hD hne hdepth
  have envelope : ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ ε : Noise,
      |Λ * relayMassEnvelope G A D h ε / γ| ≤ B * Real.exp (-b / (ε : ℝ)) := by
    by_cases hneRelay : Vr.Nonempty
    · refine ⟨|Λ * relayMassConstant G A D h / γ|,
        sInf (relayHeights G A D h) - h, abs_nonneg _,
        sub_pos.mpr (hrelay hneRelay).1, ?_⟩
      intro ε
      rw [relayMassEnvelope, ite_eq_left hneRelay]
      have heq : Λ * (relayMassConstant G A D h *
          Real.exp (-(sInf (relayHeights G A D h) - h) / (ε : ℝ))) / γ =
          (Λ * relayMassConstant G A D h / γ) *
            Real.exp (-(sInf (relayHeights G A D h) - h) / (ε : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    · refine ⟨0, cA, le_rfl, hcApos, ?_⟩
      intro ε
      rw [(hempty hneRelay).2 ε, mul_zero, zero_div, abs_zero, zero_mul]
  obtain ⟨B, b, hB, hb, henv⟩ := envelope
  let δ : Noise := ⟨min ηA (min ηs ηk), lt_min hηA (lt_min hηs hηk),
    (min_le_left _ _).trans hηAone⟩
  refine ⟨δ, CA ^ 2 + |Λ| * B + 1, min cA b, ?_, lt_min hcApos hb, ?_⟩
  · positivity
  intro ε he k
  have heA : (ε : ℝ) ≤ ηA := he.trans (min_le_left _ _)
  have hes : (ε : ℝ) ≤ ηs :=
    (he.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hek : (ε : ℝ) ≤ ηk :=
    (he.trans (min_le_right _ _)).trans (min_le_right _ _)
  let kA : Fin Vh.card := ⟨k.val, by simpa only [Fintype.card_coe] using k.isLt⟩
  let kf : Fin (Fintype.card I) := ⟨k.val, lt_of_lt_of_le kA.isLt
    (by simpa only [Finset.card_univ] using
      Finset.card_le_card (Finset.subset_univ Vh))⟩
  obtain ⟨hrelA, hlowA, huppA⟩ := hA ε heA kA
  obtain ⟨hx, hmx, hrx, hn, hmn, hrn, hscale, _⟩ :=
    network_eigenvalue_scale G A D h hh hD hne N κ hκ ε
  let raw := pencilEigenvalue (groundedLaplacian G D (κ ε))
    (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    (hcA ε) (hmA ε) (hrA ε) kf
  have hscale' : raw = Real.exp (-(L.H - h) / (ε : ℝ)) * ν ε kf := hscale kf
  have hraw : 0 < raw :=
    (mul_pos (inv_pos.mpr hCA) (Real.exp_pos _)).trans_le hlowA
  have hν : 0 < ν ε kf :=
    (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hscale' ▸ hraw)
  have hcancel : Real.exp ((L.H - h) / (ε : ℝ)) *
      Real.exp (-(L.H - h) / (ε : ℝ)) = 1 := by
    rw [← Real.exp_add, ← add_div]
    simp only [add_neg_cancel, zero_div, Real.exp_zero]
  have hnorm : Real.exp ((L.H - h) / (ε : ℝ)) * raw = ν ε kf := by
    rw [hscale', ← mul_assoc, hcancel, one_mul]
  have hνCA : ν ε kf ≤ CA := by
    change raw ≤ CA * Real.exp (-(L.H - h) / (ε : ℝ)) at huppA
    calc
      ν ε kf = Real.exp ((L.H - h) / (ε : ℝ)) * raw := hnorm.symm
      _ ≤ Real.exp ((L.H - h) / (ε : ℝ)) *
          (CA * Real.exp (-(L.H - h) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left huppA (Real.exp_pos _).le
      _ = CA * (Real.exp ((L.H - h) / (ε : ℝ)) *
          Real.exp (-(L.H - h) / (ε : ℝ))) := by ring
      _ = CA := by rw [hcancel, mul_one]
  have hcontinuum : |Real.exp ((L.H - h) / (ε : ℝ)) *
      minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ - ν ε kf| ≤
        CA ^ 2 * Real.exp (-cA / (ε : ℝ)) := by
    have habs := transfer_absolute_error hraw.ne' hrelA
    have hiderr : Real.exp ((L.H - h) / (ε : ℝ)) *
        minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ - ν ε kf =
        Real.exp ((L.H - h) / (ε : ℝ)) *
          (minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ - raw) := by
      rw [mul_sub, hnorm]
    rw [hiderr, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp ((L.H - h) / (ε : ℝ)) *
          (|raw| * (CA * Real.exp (-cA / (ε : ℝ)))) :=
        mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
      _ = ν ε kf * (CA * Real.exp (-cA / (ε : ℝ))) := by
        rw [abs_of_pos hraw, ← mul_assoc, hnorm]
      _ ≤ CA * (CA * Real.exp (-cA / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_right hνCA (mul_pos hCA (Real.exp_pos _)).le
      _ = _ := by ring
  obtain ⟨_, _, _, _, _, _, hsizeε, _⟩ := hsize ε hes
  obtain ⟨_, hcompare, hceiling⟩ := (hsizeε hslow).1 k kf rfl
  have hred : 0 < νred ε k := hν.trans_le hcompare
  have habsred : |νred ε k| ≤ |Λ| := by
    rw [abs_of_pos hred]
    exact hceiling.trans (le_abs_self Λ)
  obtain ⟨_, _, _, _, _, _, hkronε⟩ := hkron ε hek
  obtain ⟨_, _, hrelK, _⟩ := hkronε k kf rfl
  have hK : |ν ε kf - νred ε k| ≤ |Λ| * B * Real.exp (-b / (ε : ℝ)) := by
    have hrelative : |ν ε kf / νred ε k - 1| ≤
        B * Real.exp (-b / (ε : ℝ)) :=
      hrelK.trans ((le_abs_self _).trans (henv ε))
    calc
      _ ≤ |νred ε k| * (B * Real.exp (-b / (ε : ℝ))) :=
        transfer_absolute_error hred.ne' hrelative
      _ ≤ |Λ| * (B * Real.exp (-b / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_right habsred (mul_nonneg hB (Real.exp_pos _).le)
      _ = _ := (mul_assoc _ _ _).symm
  have hrateA : Real.exp (-cA / (ε : ℝ)) ≤
      Real.exp (-min cA b / (ε : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _))
      ε.property.1.le)
  have hrateK : Real.exp (-b / (ε : ℝ)) ≤
      Real.exp (-min cA b / (ε : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _))
      ε.property.1.le)
  calc
    _ ≤ |Real.exp ((L.H - h) / (ε : ℝ)) *
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ - ν ε kf| +
          |ν ε kf - νred ε k| := abs_sub_le _ _ _
    _ ≤ CA ^ 2 * Real.exp (-cA / (ε : ℝ)) +
          |Λ| * B * Real.exp (-b / (ε : ℝ)) := add_le_add hcontinuum hK
    _ ≤ CA ^ 2 * Real.exp (-min cA b / (ε : ℝ)) +
          |Λ| * B * Real.exp (-min cA b / (ε : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hrateA (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hrateK (mul_nonneg (abs_nonneg _) hB))
    _ ≤ (CA ^ 2 + |Λ| * B + 1) * Real.exp (-min cA b / (ε : ℝ)) := by
      nlinarith only [Real.exp_pos (-min cA b / (ε : ℝ))]

end EyringKramer.Multiwell.Spectral

end
