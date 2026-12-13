/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Normalization.Conductance
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import EyringKramer.Multiwell.Spectral.Normalization.GroundedTransport
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import Mathlib.Algebra.Polynomial.Roots

/-! # The finite pencil under a constant potential shift -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- Reindexing and scaling the matrix and diagonal mass by the same scalar multiply the
pencil polynomial by that scalar raised to the dimension. -/
private theorem pencil_shift_scaling {I J : Type*} [Fintype I] [Fintype J]
    (C : Matrix I I ℝ) (Chat : Matrix J J ℝ) (m : I → ℝ) (mhat : J → ℝ)
    (eI : I ≃ J) (a : ℝ) (hmatrix : Chat.submatrix eI eI = a • C)
    (hdiag : ∀ [DecidableEq I] [DecidableEq J],
      (diagonal mhat).submatrix eI eI = a • diagonal m) :
    pencilPolynomial Chat mhat = Polynomial.C (a ^ Fintype.card I) *
      pencilPolynomial C m := by
  classical
  have hscaled :
      (Chat.map Polynomial.C - (Polynomial.X : Polynomial ℝ) •
        diagonal (fun v => Polynomial.C (mhat v))).submatrix eI eI =
      Polynomial.C a • (C.map Polynomial.C - (Polynomial.X : Polynomial ℝ) •
        diagonal (fun v => Polynomial.C (m v))) := by
    rw [← Matrix.diagonal_map Polynomial.C_0, ← Matrix.diagonal_map Polynomial.C_0]
    let reindexP := Matrix.reindexLinearEquiv (Polynomial ℝ) (Polynomial ℝ) eI.symm eI.symm
    change reindexP (Chat.map Polynomial.C - Polynomial.X • (diagonal mhat).map Polynomial.C) = _
    rw [map_sub, map_smul]
    simp only [reindexP, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_map, hmatrix, hdiag, Matrix.map_smul' _ _ _ (map_mul Polynomial.C),
      smul_sub, smul_comm Polynomial.X (Polynomial.C a)]
  have hdet := det_submatrix_equiv_self (R := Polynomial ℝ) eI
    (Chat.map (Polynomial.C (R := ℝ)) - (Polynomial.X : Polynomial ℝ) •
      diagonal (fun v => Polynomial.C (mhat v)))
  unfold pencilPolynomial
  rw [← hdet, hscaled, det_smul, ← map_pow]

-- Incidence depends on the head and tail of each edge.
set_option linter.unusedVariables false in
/-- A potential shift scales the actual pencil and preserves its ordered roots and ratios. -/
theorem shifted_pencil {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (c : ℝ) (Uhat :
    MorsePotential d) (hU : Uhat.U = fun x => U.U x - c) (Lhat : CommonHeight Uhat) (hL : Lhat.H =
    L.H - c) (G : ClusterGraph L) (Ghat : ClusterGraph Lhat) (A : MinimumBalls L) (Ahat :
    MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima) (hm : ∀ m, (em m).val = m.val) (hr : ∀ m,
    Ahat.radius (em m) = A.radius m) (D : Finset (Set (Point d))) (eI : FreeVertex G D ≃
    FreeVertex Ghat D) (hI : ∀ v, (eI v).val.val = v.val.val) (eE : ↥G.E ≃ ↥Ghat.E) (hE : ∀ e, (eE
    e).val.val = e.val.val) (htail : ∀ e, Ghat.tail (eE e).val = G.tail e.val) (hhead : ∀ e,
    Ghat.head (eE e).val = G.head e.val) (horient : ∀ e, Ghat.orientation (eE e).val =
    G.orientation e.val) (N : SaddleNeighborhoods A c) (Nhat : SaddleNeighborhoods Ahat 0) (hbox :
    ∀ e, (Nhat.box (eE e).val).r = (N.box e.val).r ∧ (Nhat.box (eE e).val).p = (N.box e.val).p) (ε
    : Noise) (κ : ↥G.E → ℝ) (κhat : ↥Ghat.E → ℝ) (hκ : ∀ e, IsSaddleConductance (N.box e.val) ε (κ
    e)) (hκhat : ∀ e, IsSaddleConductance (Nhat.box e.val) ε (κhat e)) :
    let a := Real.exp (c / ε);
    let C := groundedLaplacian G D κ;
    let Chat := groundedLaplacian Ghat D κhat;
    let m :=
      fun v : FreeVertex G D => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε;
    let mhat :=
      fun v : FreeVertex Ghat D => clusterMass Ahat (Ghat.vertex_cluster v.val.val v.val.property)
        ε;
    (∀ e, κhat (eE e) = a * κ e) ∧ Chat.submatrix eI eI = a • C ∧ (∀ v, mhat (eI v) = a * m v) ∧
      (Matrix.diagonal mhat).submatrix eI eI = a • Matrix.diagonal m ∧ pencilPolynomial Chat mhat
      = Polynomial.C (a ^ Fintype.card (FreeVertex G D)) * pencilPolynomial C m ∧
      (pencilPolynomial Chat mhat).roots = (pencilPolynomial C m).roots ∧ (∀ (hC : C.IsSymm) (hM :
      ∀ v, 0 < m v) (hroots : (pencilPolynomial C m).roots.card = Fintype.card (FreeVertex G D)),
      ∃ (hChat : Chat.IsSymm) (hMhat : ∀ v, 0 < mhat v) (hrhat : (pencilPolynomial Chat
      mhat).roots.card = Fintype.card (FreeVertex Ghat D)), ∀ (k : Fin (Fintype.card (FreeVertex G
      D))) (khat : Fin (Fintype.card (FreeVertex Ghat D))), k.val = khat.val → pencilEigenvalue
      Chat mhat hChat hMhat hrhat khat = pencilEigenvalue C m hC hM hroots k) ∧ (∀ (hChat :
      Chat.IsSymm) (hMhat : ∀ v, 0 < mhat v) (hrhat : (pencilPolynomial Chat mhat).roots.card =
      Fintype.card (FreeVertex Ghat D)), ∃ (hC : C.IsSymm) (hM : ∀ v, 0 < m v) (hroots :
      (pencilPolynomial C m).roots.card = Fintype.card (FreeVertex G D)), ∀ (k : Fin (Fintype.card
      (FreeVertex G D))) (khat : Fin (Fintype.card (FreeVertex Ghat D))), k.val = khat.val →
      pencilEigenvalue Chat mhat hChat hMhat hrhat khat = pencilEigenvalue C m hC hM hroots k) ∧
      (LocalSaddle.energyScale d Lhat.H ε)⁻¹ • Chat.submatrix eI eI = (LocalSaddle.energyScale d
      L.H ε)⁻¹ • C ∧ ∀ v, mhat (eI v) / LocalSaddle.energyScale d 0 ε = m v /
      LocalSaddle.energyScale d c ε := by
  classical
  dsimp only
  let a := Real.exp (c / ε)
  let C : Matrix (FreeVertex G D) (FreeVertex G D) ℝ := groundedLaplacian G D κ
  let Chat : Matrix (FreeVertex Ghat D) (FreeVertex Ghat D) ℝ :=
    groundedLaplacian Ghat D κhat
  let m := fun v : FreeVertex G D =>
    clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
  let mhat := fun v : FreeVertex Ghat D =>
    clusterMass Ahat (Ghat.vertex_cluster v.val.val v.val.property) ε
  change (∀ e, κhat (eE e) = a * κ e) ∧
    Chat.submatrix eI eI = a • C ∧ (∀ v, mhat (eI v) = a * m v) ∧
    (diagonal mhat).submatrix eI eI = a • diagonal m ∧ _
  have ha : 0 < a := Real.exp_pos _
  have hconductance (e : ↥G.E) :
      κhat (eE e) = a * κ e ∧
        κhat (eE e) / LocalSaddle.energyScale d Lhat.H ε =
          κ e / LocalSaddle.energyScale d L.H ε :=
    (shifted_conductance c Uhat hU Lhat hL e.val (eE e).val (hE e)
      (N.box e.val) (Nhat.box (eE e).val) (hbox e).1 (hbox e).2 ε).2.1
      (κ e) (κhat (eE e)) (hκ e) (hκhat (eE e))
  have hmatrix : Chat.submatrix eI eI = a • C := by
    rw [← Interfaces.groundedLaplacian_smul G D κ a]
    exact groundedLaplacian_transport G Ghat D eI eE hI htail hhead _ _
      (fun e => (hconductance e).1)
  have hmassData (v : FreeVertex G D) :
      mhat (eI v) = a * m v ∧
        mhat (eI v) / LocalSaddle.energyScale d 0 ε =
          m v / LocalSaddle.energyScale d c ε := by
    have hvhat : IsCluster Lhat v.val.val := by
      rw [← hI v]
      exact Ghat.vertex_cluster (eI v).val.val (eI v).val.property
    simpa only [mhat, m, hI, a, Network.normalizedClusterMass, LocalSaddle.energyScale] using
      (shifted_mass c Uhat hU Lhat hL A Ahat em hm hr ε).2
        v.val.val (G.vertex_cluster v.val.val v.val.property) hvhat
  have hmass (v : FreeVertex G D) : mhat (eI v) = a * m v := (hmassData v).1
  have hdiagonal [DecidableEq (FreeVertex G D)] [DecidableEq (FreeVertex Ghat D)] :
      (diagonal mhat).submatrix eI eI = a • diagonal m := by
    rw [Matrix.submatrix_diagonal_equiv, ← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext hmass)
  have hpoly : pencilPolynomial Chat mhat =
      Polynomial.C (a ^ Fintype.card (FreeVertex G D)) * pencilPolynomial C m := by
    exact pencil_shift_scaling C Chat m mhat eI a hmatrix @hdiagonal
  have hroots : (pencilPolynomial Chat mhat).roots = (pencilPolynomial C m).roots := by
    rw [hpoly, Polynomial.roots_C_mul _ (pow_ne_zero _ ha.ne')]
  have hcard : Fintype.card (FreeVertex G D) = Fintype.card (FreeVertex Ghat D) :=
    Fintype.card_congr eI
  have hreader (hC : C.IsSymm) (hM : ∀ v, 0 < m v)
      (hr : (pencilPolynomial C m).roots.card = Fintype.card (FreeVertex G D))
      (hChat : Chat.IsSymm) (hMhat : ∀ v, 0 < mhat v)
      (hrhat : (pencilPolynomial Chat mhat).roots.card =
        Fintype.card (FreeVertex Ghat D))
      (k : Fin (Fintype.card (FreeVertex G D)))
      (khat : Fin (Fintype.card (FreeVertex Ghat D))) (hk : k.val = khat.val) :
      pencilEigenvalue Chat mhat hChat hMhat hrhat khat =
        pencilEigenvalue C m hC hM hr k := by
    simp only [pencilEigenvalue, hroots, List.get_eq_getElem]
    congr 1
    exact hk.symm
  refine ⟨fun e => (hconductance e).1, hmatrix, hmass, hdiagonal, hpoly, hroots, ?_, ?_, ?_, ?_⟩
  · intro hC hM hr
    have hsymmhat : Chat.IsSymm := by
      apply (Matrix.isSymm_reindex_iff eI.symm).mp
      rw [Matrix.reindex_apply, Equiv.symm_symm, hmatrix]
      exact hC.smul a
    have hMhat (v : FreeVertex Ghat D) : 0 < mhat v := by
      obtain ⟨v, rfl⟩ := eI.surjective v
      rw [hmass]
      exact mul_pos ha (hM v)
    have hrhat : (pencilPolynomial Chat mhat).roots.card =
        Fintype.card (FreeVertex Ghat D) := by rw [hroots, hr, hcard]
    exact ⟨hsymmhat, hMhat, hrhat, hreader hC hM hr hsymmhat hMhat hrhat⟩
  · intro hChat hMhat hrhat
    have hsymm : C.IsSymm := by
      rw [← inv_smul_smul₀ ha.ne' C, ← hmatrix]
      exact (hChat.submatrix eI).smul a⁻¹
    have hM (v : FreeVertex G D) : 0 < m v :=
      (mul_pos_iff_of_pos_left ha).mp (hmass v ▸ hMhat (eI v))
    have hr : (pencilPolynomial C m).roots.card =
        Fintype.card (FreeVertex G D) := by rw [← hroots, hrhat, hcard]
    exact ⟨hsymm, hM, hr, hreader hsymm hM hr hChat hMhat hrhat⟩
  · have hn := groundedLaplacian_transport G Ghat D eI eE hI htail hhead
      (fun e => (LocalSaddle.energyScale d L.H ε)⁻¹ * κ e)
      (fun e => (LocalSaddle.energyScale d Lhat.H ε)⁻¹ * κhat e)
      (fun e => by simpa only [div_eq_inv_mul] using (hconductance e).2)
    rw [Interfaces.groundedLaplacian_smul, Interfaces.groundedLaplacian_smul] at hn
    exact hn
  · exact fun v => (hmassData v).2

end EyringKramer.Multiwell.Spectral.Normalization

end
