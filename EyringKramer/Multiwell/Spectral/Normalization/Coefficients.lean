/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Normalization.Conductance
public import EyringKramer.Multiwell.Spectral.Coefficients.Identifications
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronExtension
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.EnergyShare
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MassShare
import EyringKramer.Multiwell.Spectral.Normalization.Barriers
import EyringKramer.Multiwell.Spectral.Foundations.Indexing
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-! # Transport of a fixed coefficient family under potential normalization -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Spectral.Normalization

private theorem shifted_weight {d : ℕ} (P R : ℕ → MvPolynomial (Fin d) ℝ)
    (hP : ∀ n, 2 ≤ n → R n = P n) (n : ℕ) : weightPoly R n = weightPoly P n := by
  unfold weightPoly
  have heq : (∑ l ∈ Finset.Icc 1 n, PowerSeries.monomial l (R (l + 2))) =
      ∑ l ∈ Finset.Icc 1 n, PowerSeries.monomial l (P (l + 2)) := by
    exact Finset.sum_congr rfl fun l _ => congrArg (PowerSeries.monomial l)
      (hP (l + 2) (by omega))
  rw [heq]

private theorem shifted_corrector {d : ℕ} (B C : CorrectorData d)
    (hl : C.lam = B.lam) (he : C.e = B.e) (hS : C.S = B.S)
    (hP : ∀ n, 2 ≤ n → C.P n = B.P n) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq B p) : IsCorrectorSeq C p := by
  have hP' (k : ℕ) : C.P (k + 2) = B.P (k + 2) := hP _ (by omega)
  intro k hk
  simpa only [hl, he, hS, hP'] using hp k hk

private theorem shifted_cap {d : ℕ} (B C : CorrectorData d)
    (hl : C.lam = B.lam) (he : C.e = B.e) (hS : C.S = B.S)
    (hP : ∀ n, 2 ≤ n → C.P n = B.P n) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq B p) (hq : IsCorrectorSeq C p) (n : ℕ) :
    capCoeff C p hq n = capCoeff B p hp n := by
  have hfield (k : ℕ) : correctorField C p k = correctorField B p k := by
    simp only [correctorField, hl, he]
  simp only [capCoeff, shifted_weight B.P C.P hP, hfield, gaussMean, hS]

private theorem shifted_cluster_coefficients {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (h : ℝ) (Uhat : MorsePotential d)
    (hU : Uhat.U = fun x => U.U x - h) (Lhat : CommonHeight Uhat)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val)
    (hH : ∀ x, hessianMatrix Uhat.U Uhat.smooth x = hessianMatrix U.U U.smooth x)
    (hJ : ∀ x n, 2 ≤ n → jet Uhat.U Uhat.smooth x n = jet U.U U.smooth x n)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (Qhat : ∀ m : ↥Ahat.minima, (hessianMatrix Uhat.U Uhat.smooth m.val).PosDef)
    (v : Set (Point d)) (hv : IsCluster L v) (hvhat : IsCluster Lhat v) :
    clusterMassLeading Ahat 0 hvhat = clusterMassLeading A h hv ∧
      (∀ n, clusterMassCoeff Ahat 0 hvhat Qhat n = clusterMassCoeff A h hv Q n) ∧
      clusterMassFirst Ahat 0 hvhat Qhat = clusterMassFirst A h hv Q := by
  classical
  have hlead (m : ↥A.minima) : minimumMassLeading Ahat (em m) = minimumMassLeading A m := by
    simp only [minimumMassLeading, hm, hH]
  have hweight (m : ↥A.minima) (n : ℕ) :
      weightPoly (jet Uhat.U Uhat.smooth (em m).val) n =
        weightPoly (jet U.U U.smooth m.val) n := by
    rw [hm]
    exact shifted_weight _ _ (hJ m.val) n
  have hleading : clusterMassLeading Ahat 0 hvhat = clusterMassLeading A h hv := by
    simp only [clusterMassLeading, Finset.sum_filter]
    rw [← em.sum_comp]
    simp only [hm, hU, sub_eq_zero, hlead]
  have hcoeff (n : ℕ) :
      clusterMassCoeff Ahat 0 hvhat Qhat n = clusterMassCoeff A h hv Q n := by
    simp only [clusterMassCoeff, Finset.sum_filter]
    rw [← em.sum_comp]
    simp only [massCoeff, hweight]
    simp only [gaussMean, hm, hU, sub_eq_zero, hlead, hH]
  refine ⟨hleading, hcoeff, ?_⟩
  simp only [clusterMassFirst, hleading, hcoeff]

private theorem shifted_kron {d : ℕ} {U Uh : MorsePotential d}
    {L : CommonHeight U} {Lh : CommonHeight Uh}
    (G : ClusterGraph L) (Gh : ClusterGraph Lh) (A : MinimumBalls L)
    (Ah : MinimumBalls Lh) (D : Finset (Set (Point d))) (h : ℝ)
    (eI : FreeVertex G D ≃ FreeVertex Gh D)
    (eS : SlowVertex G A D h ≃ SlowVertex Gh Ah D 0)
    (eR : RelayVertex G A D h ≃ RelayVertex Gh Ah D 0)
    (hs : ∀ v, (eS v).val = eI v.val) (hr : ∀ v, (eR v).val = eI v.val)
    (hslow : ∀ v, eI v ∈ slowVertices Gh Ah D 0 ↔ v ∈ slowVertices G A D h)
    (X : FreeMatrix G D)
    (hR : IsUnit (X.submatrix (fun v : RelayVertex G A D h => v.val)
      (fun v : RelayVertex G A D h => v.val)).det) :
    let Xh := X.submatrix eI.symm eI.symm
    ∃ hRh : IsUnit (Xh.submatrix (fun v : RelayVertex Gh Ah D 0 => v.val)
      (fun v : RelayVertex Gh Ah D 0 => v.val)).det,
      (kronReduction Gh Ah D 0 Xh hRh).submatrix eS eS =
        kronReduction G A D h X hR ∧
      ∀ φ : SlowVertex G A D h → ℝ,
        (fun v => kronExtension Gh Ah D 0 Xh hRh (fun j => φ (eS.symm j)) (eI v)) =
          kronExtension G A D h X hR φ := by
  classical
  dsimp only
  let Xh := X.submatrix eI.symm eI.symm
  let ss := X.submatrix (fun v : SlowVertex G A D h => v.val) (fun v : SlowVertex G A D h => v.val)
  let sr := X.submatrix (fun v : SlowVertex G A D h => v.val)
    (fun v : RelayVertex G A D h => v.val)
  let rs := X.submatrix (fun v : RelayVertex G A D h => v.val)
    (fun v : SlowVertex G A D h => v.val)
  let rr := X.submatrix (fun v : RelayVertex G A D h => v.val)
    (fun v : RelayVertex G A D h => v.val)
  let ssh := Xh.submatrix (fun v : SlowVertex Gh Ah D 0 => v.val)
    (fun v : SlowVertex Gh Ah D 0 => v.val)
  let srh := Xh.submatrix (fun v : SlowVertex Gh Ah D 0 => v.val)
    (fun v : RelayVertex Gh Ah D 0 => v.val)
  let rsh := Xh.submatrix (fun v : RelayVertex Gh Ah D 0 => v.val)
    (fun v : SlowVertex Gh Ah D 0 => v.val)
  let rrh := Xh.submatrix (fun v : RelayVertex Gh Ah D 0 => v.val)
    (fun v : RelayVertex Gh Ah D 0 => v.val)
  have hss : ssh.submatrix eS eS = ss := by
    ext i j
    simp only [ssh, ss, Xh, Matrix.submatrix_apply, hs, Equiv.symm_apply_apply]
  have hsr : srh.submatrix eS eR = sr := by
    ext i j
    simp only [srh, sr, Xh, Matrix.submatrix_apply, hs, hr, Equiv.symm_apply_apply]
  have hrs : rsh.submatrix eR eS = rs := by
    ext i j
    simp only [rsh, rs, Xh, Matrix.submatrix_apply, hs, hr, Equiv.symm_apply_apply]
  have hrr : rrh.submatrix eR eR = rr := by
    ext i j
    simp only [rrh, rr, Xh, Matrix.submatrix_apply, hr, Equiv.symm_apply_apply]
  have hRh : IsUnit rrh.det := by
    rw [← Matrix.det_submatrix_equiv_self eR rrh, hrr]
    exact hR
  have hinv : rrh⁻¹.submatrix eR eR = rr⁻¹ := by
    rw [← hrr, Matrix.inv_submatrix_equiv]
  refine ⟨hRh, ?_, ?_⟩
  · change (ssh - srh * rrh⁻¹ * rsh).submatrix eS eS = ss - sr * rr⁻¹ * rs
    simp only [Matrix.submatrix_sub, Pi.sub_apply]
    rw [← Matrix.submatrix_mul_equiv _ _ eS eR eS,
      ← Matrix.submatrix_mul_equiv _ _ eS eR eR, hss, hsr, hinv, hrs]
  · intro φ
    have hvec : (rsh *ᵥ (fun j => φ (eS.symm j))) ∘ eR = rs *ᵥ φ := by
      simpa only [hrs, Function.comp_def] using
        (Matrix.submatrix_mulVec_equiv rsh φ eR eS).symm
    have hext : (rrh⁻¹ *ᵥ (rsh *ᵥ (fun j => φ (eS.symm j)))) ∘ eR =
        rr⁻¹ *ᵥ (rs *ᵥ φ) := by
      rw [← hvec, ← hinv, Matrix.submatrix_mulVec_equiv]
      simp only [Function.comp_def, Equiv.apply_symm_apply]
    funext v
    unfold kronExtension
    split_ifs with hvh hv hv
    · change φ (eS.symm ⟨eI v, hvh⟩) = φ ⟨v, hv⟩
      apply congrArg φ
      apply eS.injective
      rw [eS.apply_symm_apply]
      apply Subtype.ext
      exact (hs ⟨v, hv⟩).symm
    · exact (hv ((hslow v).mp hvh)).elim
    · exact (hvh ((hslow v).mpr hv)).elim
    · have hindex :
          (⟨eI v, (mem_relayVertices_iff Gh Ah D 0 (eI v)).mpr hvh⟩ :
            RelayVertex Gh Ah D 0) =
          eR ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩ :=
        Subtype.ext (hr ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩).symm
      change -(rrh⁻¹ *ᵥ (rsh *ᵥ (fun j => φ (eS.symm j)))) _ =
        -(rr⁻¹ *ᵥ (rs *ᵥ φ)) _
      rw [hindex]
      exact congrArg Neg.neg (congrFun hext _)

set_option linter.unusedVariables false in
/-- A single potential shift transports the supplied coefficient family, Kron maps,
shares and normalized conductances and masses. -/
theorem coefficient_data_shift {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    ∃ (Û : MorsePotential d) (Ĺ : CommonHeight Û) (Ĝ : ClusterGraph Ĺ) (Â : MinimumBalls Ĺ),
      (∀ x, Û.U x = U.U x - h) ∧ Ĺ.H = L.H - h ∧ Ĝ.V = G.V ∧ Â.minima = A.minima ∧
      ∃ (eI : FreeVertex G D ≃ FreeVertex Ĝ D)
        (eS : SlowVertex G A D h ≃ SlowVertex Ĝ Â D 0)
        (eR : RelayVertex G A D h ≃ RelayVertex Ĝ Â D 0)
        (eE : ↥G.E ≃ ↥Ĝ.E) (eM : ↥A.minima ≃ ↥Â.minima),
        (∀ v, (eI v).val.val = v.val.val) ∧
        (∀ v, (eS v).val = eI v.val) ∧ (∀ v, (eR v).val = eI v.val) ∧
        (∀ e, (eE e).val.val = e.val.val ∧ Ĝ.tail (eE e).val = G.tail e.val ∧
          Ĝ.head (eE e).val = G.head e.val ∧ Ĝ.orientation (eE e).val = G.orientation e.val) ∧
        (∀ m, (eM m).val = m.val ∧ Â.radius (eM m) = A.radius m) ∧
        ∃ (Qhat : ∀ m : ↥Â.minima, (hessianMatrix Û.U Û.smooth m.val).PosDef)
          (Fhat : ∀ e : ↥Ĝ.E, SaddleFrame e.val) (phat : ↥Ĝ.E → ℕ → MvPolynomial (Fin d) ℝ)
          (hphat : ∀ e : ↥Ĝ.E, IsCorrectorSeq (Fhat e).data (phat e)),
          (∀ e, phat (eE e) = p e) ∧
          (∀ x, hessianMatrix Û.U Û.smooth x = hessianMatrix U.U U.smooth x) ∧
          (∀ x n, 2 ≤ n → jet Û.U Û.smooth x n = jet U.U U.smooth x n) ∧
          (∀ e n, capCoeff (Fhat (eE e)).data (phat (eE e)) (hphat (eE e)) n =
            capCoeff (F e).data (p e) (hp e) n) ∧
          (∀ e, saddleLeading (eE e).val = saddleLeading e.val) ∧
          (∀ v : FreeVertex G D,
            clusterMassLeading Â 0 (Ĝ.vertex_cluster (eI v).val.val (eI v).val.property) =
              clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)) ∧
          (∀ v : FreeVertex G D, ∀ n,
            clusterMassCoeff Â 0 (Ĝ.vertex_cluster (eI v).val.val (eI v).val.property) Qhat n =
              clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n) ∧
          (∀ v : SlowVertex G A D h,
            clusterMassFirst Â 0
              (Ĝ.vertex_cluster (eS v).val.val.val (eS v).val.val.property) Qhat =
              clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q) ∧
          ((∀ (X : FreeMatrix G D)
              (hR : IsUnit (X.submatrix (fun v : RelayVertex G A D h => v.val)
                (fun v : RelayVertex G A D h => v.val)).det),
              let Xhat := X.submatrix eI.symm eI.symm;
              ∃ hRhat : IsUnit (Xhat.submatrix (fun v : RelayVertex Ĝ Â D 0 => v.val)
                (fun v : RelayVertex Ĝ Â D 0 => v.val)).det,
                (kronReduction Ĝ Â D 0 Xhat hRhat).submatrix eS eS =
                  kronReduction G A D h X hR ∧
                ∀ φ : SlowVertex G A D h → ℝ,
                  (fun v => kronExtension Ĝ Â D 0 Xhat hRhat
                    (fun j => φ (eS.symm j)) (eI v)) = kronExtension G A D h X hR φ) ∧
            (∀ (ν : {a : ℝ // 0 < a}) (ψ : FreeVertex G D → ℝ) (e : ↥G.E),
              energyShare Ĝ D ν (fun v => ψ (eI.symm v)) (eE e) = energyShare G D ν ψ e) ∧
            (∀ (φ : SlowVertex G A D h → ℝ) (v : SlowVertex G A D h),
              massShare Ĝ Â D 0 (fun j => φ (eS.symm j)) (eS v) = massShare G A D h φ v)) ∧
          ∃ (Nhat : SaddleNeighborhoods Â 0) (κhat : Noise → ↥Ĝ.E → ℝ),
            (∀ e, (Nhat.box (eE e).val).r = (N.box e.val).r ∧
              (Nhat.box (eE e).val).p = (N.box e.val).p) ∧
            (∀ ε e, IsSaddleConductance (Nhat.box e.val) ε (κhat ε e)) ∧
            (∀ ε e,
              EyringKramer.Multiwell.Network.normalizedConductance Ĺ ε (κhat ε (eE e)) =
                EyringKramer.Multiwell.Network.normalizedConductance L ε (κ ε e)) ∧
            ∀ (ε : Noise) (v : FreeVertex G D),
              EyringKramer.Multiwell.Network.normalizedClusterMass Â 0
                (Ĝ.vertex_cluster (eI v).val.val (eI v).val.property) ε =
                EyringKramer.Multiwell.Network.normalizedClusterMass A h
                  (G.vertex_cluster v.val.val v.val.property) ε := by
  classical
  obtain ⟨Uh, hU, _, _, _, hH, _⟩ := exists_shifted_potential U h
  obtain ⟨Lh, hL, ez, hz⟩ := exists_shifted_height (L := L) h Uh hU
  obtain ⟨Ah, em, hmin, hm, hr, _, _⟩ := exists_shifted_minimum_balls h Uh hU Lh hL A
  obtain ⟨Gh, hV, hE, htail, hhead, horient⟩ :=
    exists_shifted_graph h Uh hU Lh hL ez hz G
  let eV : ↥G.V ≃ ↥Gh.V := Equiv.subtypeEquivRight fun v => by rw [hV]
  let eI : FreeVertex G D ≃ FreeVertex Gh D :=
    eV.subtypeEquiv fun _ => Iff.rfl
  have hI (v : FreeVertex G D) : (eI v).val.val = v.val.val := rfl
  have hDhat : D ⊆ Gh.V := by simpa only [hV] using hD
  obtain ⟨_, _, hslow, hrelay, _, _⟩ :=
    shifted_conditions h Uh hU Lh hL A Ah em hm hr G Gh hV D hD hne hDhat eI hI
  let eS : SlowVertex G A D h ≃ SlowVertex Gh Ah D 0 :=
    eI.subtypeEquiv fun v => (hslow v).symm
  let eR : RelayVertex G A D h ≃ RelayVertex Gh Ah D 0 :=
    eI.subtypeEquiv fun v => (hrelay v).symm
  have hS (v : SlowVertex G A D h) : (eS v).val = eI v.val := rfl
  have hR (v : RelayVertex G A D h) : (eR v).val = eI v.val := rfl
  let eE : ↥G.E ≃ ↥Gh.E := ez.subtypeEquiv fun z => by
    rw [hE, Finset.mem_image]
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ => ez.injective hwz ▸ hw⟩
  have heE (e : ↥G.E) : (eE e).val = ez e.val := rfl
  have hpoint (e : ↥G.E) : (eE e).val.val = e.val.val := hz e.val
  have hJh (x : Point d) (n : ℕ) (hn : 2 ≤ n) :
      jet Uh.U Uh.smooth x n = jet U.U U.smooth x n := by
    cases n with
    | zero => omega
    | succ n =>
      simp only [jet, hU, sub_eq_add_neg, TauCeti.iteratedFDeriv_succ_add_const]
  have hQ : ∀ m : ↥Ah.minima, (hessianMatrix Uh.U Uh.smooth m.val).PosDef := by
    intro m
    rw [hH]
    have hms : (em.symm m).val = m.val := by
      simpa only [em.apply_symm_apply] using (hm (em.symm m)).symm
    exact hms ▸ Q (em.symm m)
  have hframe (e : ↥Gh.E) := exists_shifted_frame h Uh hU Lh hL
    (eE.symm e).val e.val (by
      simpa only [eE.apply_symm_apply] using hpoint (eE.symm e)) (F (eE.symm e))
  choose Fh hf using hframe
  let ph : ↥Gh.E → ℕ → MvPolynomial (Fin d) ℝ := fun e => p (eE.symm e)
  have hph : ∀ e : ↥Gh.E, IsCorrectorSeq (Fh e).data (ph e) := by
    intro e
    exact shifted_corrector _ _ (hf e).2.2.2.1 (hf e).2.2.2.2.1
      (hf e).2.2.2.2.2.1 (hf e).2.2.2.2.2.2 _ (hp (eE.symm e))
  have hcap (e : ↥G.E) (n : ℕ) :
      capCoeff (Fh (eE e)).data (ph (eE e)) (hph (eE e)) n =
        capCoeff (F e).data (p e) (hp e) n := by
    have hc := shifted_cap _ _ (hf (eE e)).2.2.2.1 (hf (eE e)).2.2.2.2.1
      (hf (eE e)).2.2.2.2.2.1 (hf (eE e)).2.2.2.2.2.2 _
      (hp (eE.symm (eE e))) (hph (eE e)) n
    simpa only [ph, eE.symm_apply_apply] using hc
  have hlead (e : ↥G.E) : saddleLeading (eE e).val = saddleLeading e.val := by
    have hlam := (hf (eE e)).2.1
    simp only [eE.symm_apply_apply] at hlam
    simp only [saddleLeading, hpoint, hH, hlam]
  have hmass (v : Set (Point d)) (hv : IsCluster L v) (hvh : IsCluster Lh v) :=
    shifted_cluster_coefficients h Uh hU Lh A Ah em hm hH hJh Q hQ v hv hvh
  have hmassI (v : FreeVertex G D) :
      clusterMassLeading Ah 0 (Gh.vertex_cluster (eI v).val.val (eI v).val.property) =
        clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property) :=
    (hmass _ (G.vertex_cluster v.val.val v.val.property)
      (Gh.vertex_cluster (eI v).val.val (eI v).val.property)).1
  have hmassCoeff (v : FreeVertex G D) (n : ℕ) :
      clusterMassCoeff Ah 0 (Gh.vertex_cluster (eI v).val.val (eI v).val.property) hQ n =
        clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n :=
    (hmass _ (G.vertex_cluster v.val.val v.val.property)
      (Gh.vertex_cluster (eI v).val.val (eI v).val.property)).2.1 n
  have hfirst (v : SlowVertex G A D h) :
      clusterMassFirst Ah 0
        (Gh.vertex_cluster (eS v).val.val.val (eS v).val.val.property) hQ =
      clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q :=
    (hmass _ (G.vertex_cluster v.val.val.val v.val.val.property)
      (Gh.vertex_cluster (eS v).val.val.val (eS v).val.val.property)).2.2
  obtain ⟨Nh, _, hbox⟩ := exists_shifted_neighborhoods h Uh hU Lh hL A Ah em hm hr ez hz N
  let kh : Noise → ↥Gh.E → ℝ := fun ε e => Real.exp (h / ε) * κ ε (eE.symm e)
  have hk (ε : Noise) (e : ↥Gh.E) : IsSaddleConductance (Nh.box e.val) ε (kh ε e) := by
    obtain ⟨e, rfl⟩ := eE.surjective e
    exact ((shifted_conductance h Uh hU Lh hL e.val (eE e).val (hpoint e)
      (N.box e.val) (Nh.box (eE e).val) (hbox e.val).1 (hbox e.val).2.1 ε).1 _).mpr
        (by simpa only [eE.symm_apply_apply] using hκ ε e)
  refine ⟨Uh, Lh, Gh, Ah, fun x => congrFun hU x, hL, hV, hmin,
    eI, eS, eR, eE, em, hI, hS, hR, ?_, ?_, hQ, Fh, ph, hph, ?_, hH, hJh,
    hcap, hlead, hmassI, hmassCoeff, hfirst, ?_, Nh, kh, ?_, hk, ?_, ?_⟩
  · intro e
    exact ⟨hpoint e, htail e.val, hhead e.val, horient e.val⟩
  · exact fun m => ⟨hm m, hr m⟩
  · exact fun e => congrArg p (eE.symm_apply_apply e)
  · refine ⟨shifted_kron G Gh A Ah D h eI eS eR hS hR hslow, ?_, ?_⟩
    · intro ν ψ e
      have hedge : edgeDifference Gh D (eE e) (fun v => ψ (eI.symm v)) =
          edgeDifference G D e ψ := by
        unfold edgeDifference
        rw [← eI.sum_comp (fun v =>
          if v.val.val = Gh.head (eE e).val then ψ (eI.symm v) else 0),
          ← eI.sum_comp (fun v =>
          if v.val.val = Gh.tail (eE e).val then ψ (eI.symm v) else 0)]
        simp only [hI, heE, hhead, htail, eI.symm_apply_apply]
      simp only [energyShare, hlead, hedge]
    · intro φ v
      simp only [massShare, eS.symm_apply_apply]
      exact congrArg (· * φ v ^ 2) (hmassI v.val)
  · exact fun e => ⟨(hbox e.val).1, (hbox e.val).2.1⟩
  · intro ε e
    exact ((shifted_conductance h Uh hU Lh hL e.val (eE e).val (hpoint e)
      (N.box e.val) (Nh.box (eE e).val) (hbox e.val).1 (hbox e.val).2.1 ε).2.1
        _ _ (hκ ε e) (hk ε (eE e))).2
  · intro ε v
    exact (shifted_mass h Uh hU Lh hL A Ah em hm hr ε).2 _
      (G.vertex_cluster v.val.val v.val.property)
      (Gh.vertex_cluster (eI v).val.val (eI v).val.property) |>.2

end EyringKramer.Multiwell.Spectral.Normalization
