/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Network.Blocks
public import EyringKramer.Multiwell.Spectral.Network.DataObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronReduction
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Multiwell.Spectral.Network.Schur
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import EyringKramer.Multiwell.Spectral.Coefficients.Witnesses
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Spectral.Local.Objects
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-! # Slow spectral subspaces -/

@[expose] public noncomputable section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral

/-- The span of the first `k` vectors of an ordered basis. -/
def slowSpectralSpan {I : Type*} [Fintype I]
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ)) (k : ℕ) :
    Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ (x '' {j : Fin (Fintype.card I) | j.val < k})

set_option linter.unusedVariables false in
/-- The normalized pencil has an increasing mass-orthonormal eigenbasis whose first `k` vectors
span a subspace of dimension `k`. -/
theorem slow_span_exists {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) (ε : Noise) :
    let Cε := (groundedLaplacian G D (fun e => Network.normalizedConductance L ε (κ ε e)))
    let mε := ((fun v : FreeVertex G D =>
      Network.normalizedClusterMass A h (G.vertex_cluster v.val.val v.val.property) ε))
    ∃ (ν : Fin (Fintype.card (FreeVertex G D)) → ℝ)
      (x : Module.Basis (Fin (Fintype.card (FreeVertex G D))) ℝ (FreeVertex G D → ℝ)),
      Monotone ν ∧ (∀ j, Cε *ᵥ x j = ν j • (fun v => mε v * x j v)) ∧
      (∀ j l, (∑ v, mε v * x j v * x l v) = if j = l then 1 else 0) ∧
      ∀ k : ℕ, k ≤ Fintype.card (FreeVertex G D) →
        Module.finrank ℝ (slowSpectralSpan x k) = k := by
  classical
  intro Cε mε
  have hC : Cε.IsSymm := (Interfaces.groundedLaplacian_quadratic G D _).1
  have hm (v : FreeVertex G D) : 0 < mε v := by
    change 0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε /
      ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-h / ε))
    exact div_pos (Interfaces.clusterMass_pos A _ (G.vertex_cluster _ v.val.property) ε)
      (energy_scale_pos d h ε)
  obtain ⟨ν, x, hν, heigen, horth, _⟩ := generalized_spectral_basis Cε mε hC hm
  refine ⟨ν, x, hν, heigen, horth, ?_⟩
  intro k hk
  rw [slowSpectralSpan, Set.image_eq_range]
  refine (finrank_span_eq_card (x.linearIndependent.comp _ Subtype.val_injective)).trans ?_
  calc
    _ = min (Fintype.card (FreeVertex G D)) k := by
      simp only [Fintype.card_subtype, Set.mem_ofPred_eq, Fin.card_filter_val_lt]
    _ = k := min_eq_right hk

set_option linter.unusedVariables false in
/-- The first eigenvalue above the slow sector is bounded below by the inverse relay mass. -/
theorem pencil_size_relay {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hrelay : (relayVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ∀ kr : Fin (Fintype.card (FreeVertex G D)),
            kr.val = Fintype.card (SlowVertex G A D h) →
              γ / (relayMassEnvelope G A D h ε) ≤ ν kr := by
  classical
  intro Cκ γ Γ
  obtain ⟨vr, hvr⟩ := hrelay
  have hfree : Nonempty (FreeVertex G D) := ⟨vr⟩
  obtain ⟨_, hγ, _, _, _, _, hbox, _⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨_, _, η, hη, hmass⟩ := relay_mass_bound G A D h hh hD hne hdepth
  refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hm, hc, hr, hR, hs, hrs, _⟩ := reduced_pencil G A D h hh hD hne N κ hκ ε
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  dsimp only
  intro kr hkr
  have hkrlt := kr.isLt
  obtain ⟨hr', hmaxmin⟩ := courant_fischer_maxmin Cε mε hc hm
  rw [hmaxmin kr]
  let ρ := relayMassEnvelope G A D h ε
  have hmass' := hmass ε (hε.trans (min_le_left _ _))
  have hρ : 0 < ρ := (hmass' ⟨vr, hvr⟩).1.trans_le (hmass' ⟨vr, hvr⟩).2
  let r := slowCoordinateRestriction G A D h
  let W := LinearMap.ker r
  have hsurj : Function.Surjective r := by
    intro f
    refine ⟨fun v => if hv : v ∈ slowVertices G A D h then f ⟨v, hv⟩ else 0, ?_⟩
    funext v
    exact dite_eq_left v.property
  have hdim : Module.finrank ℝ W + kr.val = Fintype.card (FreeVertex G D) := by
    have hd := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Module.finrank_pi] at hd
    change Fintype.card (SlowVertex G A D h) + Module.finrank ℝ W =
      Fintype.card (FreeVertex G D) at hd
    omega
  have hWne : W ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot, zero_add] at hdim
    omega
  obtain ⟨c₀, hc₀, hc₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hnonempty : (pencilRayleigh Cε mε '' {c | c ∈ W ∧ c ≠ 0}).Nonempty :=
    ⟨pencilRayleigh Cε mε c₀, c₀, ⟨hc₀, hc₀ne⟩, rfl⟩
  have hInf : γ / ρ ≤ pencilInf Cε mε W := by
    apply le_csInf hnonempty
    rintro _ ⟨c, ⟨hcW, hcne⟩, rfl⟩
    have hden : 0 < ∑ v, mε v * c v ^ 2 := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hcne
      exact Finset.sum_pos' (fun v _ => mul_nonneg (hm v).le (sq_nonneg _))
        ⟨v, Finset.mem_univ _, mul_pos (hm v) (sq_pos_of_ne_zero hv)⟩
    have hsmall : (∑ v, mε v * c v ^ 2) ≤ ρ * ∑ v, c v ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v ∈ slowVertices G A D h
      · have hz : c v = 0 := congrFun (LinearMap.mem_ker.mp hcW) ⟨v, hv⟩
        simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
      · exact mul_le_mul_of_nonneg_right
          (hmass' ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩).2 (sq_nonneg _)
    apply (le_div_iff₀ hden).mpr
    calc
      γ / ρ * (∑ v, mε v * c v ^ 2) ≤ γ / ρ * (ρ * ∑ v, c v ^ 2) :=
        mul_le_mul_of_nonneg_left hsmall (div_pos hγ hρ).le
      _ = γ * ∑ v, c v ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ hρ.ne']
      _ ≤ dotProduct c (Cε *ᵥ c) := ((hbox ε).2 c).1
  exact hInf.trans (le_csSup (pencilMaxmin_bddAbove Cε mε hc hm kr)
    ⟨W, hdim, rfl⟩)

/-- A lower mass bound and an upper energy bound give a common Rayleigh ceiling. -/
private theorem slow_size_rayleigh_le {I : Type*} [Fintype I]
    (C : Matrix I I ℝ) (m : I → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hm : ∀ i, a ≤ m i) (hC : ∀ c, dotProduct c (C *ᵥ c) ≤ b * ∑ i, c i ^ 2)
    (c : I → ℝ) (hc : c ≠ 0) : pencilRayleigh C m c ≤ b / a := by
  have hsq : 0 < ∑ i, c i ^ 2 := by
    simpa only [star_trivial, dotProduct, pow_two] using
      dotProduct_star_self_pos_iff.mpr hc
  have hmass : a * (∑ i, c i ^ 2) ≤ ∑ i, m i * c i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)
  apply (div_le_iff₀ ((mul_pos ha hsq).trans_le hmass)).mpr
  calc
    dotProduct c (C *ᵥ c) ≤ b * ∑ i, c i ^ 2 := hC c
    _ = b / a * (a * ∑ i, c i ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
    _ ≤ b / a * (∑ i, m i * c i ^ 2) := mul_le_mul_of_nonneg_left hmass (div_nonneg hb ha.le)

set_option linter.unusedVariables false in
/-- There is an `ε₀ ∈ (0, 1]` such that for every `0 < ε ≤ ε₀`, the slow eigenvalues of
the full and reduced normalized pencils have a common lower bound `γ / mu` and ceiling
`Λ`. At each matching slow index the full value is at most the reduced value. -/
theorem pencil_size_slow {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    let Λ := (pencilLambda G A D h Cκ hslow)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
            (kf : Fin (Fintype.card (FreeVertex G D))),
            k.val = kf.val → γ / mu ≤ ν kf ∧ ν kf ≤ νred k ∧ νred k ≤ Λ := by
  classical
  intro Cκ γ Γ ml mu Λ
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  obtain ⟨_, hγ, hΓ, _, _, _, hbox, _⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨hml, horder, _, hΛ, _⟩ := pencil_constants G A D h hh hD hne N κ hκ hslow
  obtain ⟨Q, _⟩ := hessian_witnesses A
  obtain ⟨F, _, _, _⟩ := frame_witnesses A h N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  obtain ⟨ε₀, hwindow, _⟩ :=
    network_windows G A D h hh hD hne hdepth N κ hκ hslow Q
      (fun e => F e.val) (fun e => p e.val) (fun e => hp e.val)
  refine ⟨ε₀, ε₀.property.1, ε₀.property.2, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hslowMass, hρ, _, hrelayMass⟩ := hwindow ε hε
  obtain ⟨hm, hc, hr, hR, hs, hrs, hSpos, _⟩ := reduced_pencil G A D h hh hD hne N κ hκ ε
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  intro ν νred
  let Sε := kronReduction G A D h Cε hR
  let ms (v : SlowVertex G A D h) := mε v.val
  obtain ⟨_, _, hform, _, hSbox, _⟩ := schur G A D h γ Γ hγ Cε (hbox ε)
  obtain ⟨_, hmin⟩ := courant_fischer_minmax Cε mε hc hm
  obtain ⟨_, hminRed⟩ := courant_fischer_minmax Sε ms hs (fun v => hm v.val)
  -- Slow coordinate restriction is a left inverse of the Kron extension.
  let E : (SlowVertex G A D h → ℝ) →ₗ[ℝ] (FreeVertex G D → ℝ) :=
    { toFun := kronExtension G A D h Cε hR
      map_add' := fun x y => by
        funext v
        by_cases hv : v ∈ slowVertices G A D h
        · simp only [kronExtension, dite_eq_left hv, Pi.add_apply]
        · simp only [kronExtension, dite_eq_right hv, Pi.add_apply, mulVec_add, neg_add]
      map_smul' := fun a x => by
        funext v
        by_cases hv : v ∈ slowVertices G A D h
        · simp only [kronExtension, dite_eq_left hv, Pi.smul_apply, RingHom.id_apply]
        · simp only [kronExtension, dite_eq_right hv, Pi.smul_apply, RingHom.id_apply,
            mulVec_smul, smul_neg] }
  have hE (φ : SlowVertex G A D h → ℝ) (v : SlowVertex G A D h) : E φ v.val = φ v :=
    kronExtension_apply_slow G A D h Cε hR φ v
  have hEinj : Function.Injective E :=
    (show Function.LeftInverse (slowCoordinateRestriction G A D h) E from
      fun φ => funext (hE φ)).injective
  have hmassLe (v : FreeVertex G D) : mε v ≤ mu := by
    by_cases hv : v ∈ slowVertices G A D h
    · exact (hslowMass ⟨v, hv⟩).2
    · exact (hrelayMass ⟨v, (mem_relayVertices_iff G A D h v).mpr hv⟩).2.trans hρ
  have mass_pos {I : Type} [Fintype I] (m : I → ℝ) (hm : ∀ i, 0 < m i)
      (c : I → ℝ) (hc : c ≠ 0) : 0 < ∑ i, m i * c i ^ 2 := by
    simpa only [star_trivial, mulVec_diagonal, dotProduct, pow_two, mul_left_comm] using
      (posDef_diagonal_iff.mpr hm).dotProduct_mulVec_pos hc
  have hlower (c : FreeVertex G D → ℝ) (hc₀ : c ≠ 0) :
      γ / mu ≤ pencilRayleigh Cε mε c := by
    have hmu : 0 < mu := hml.trans_le horder
    have hmass : (∑ v, mε v * c v ^ 2) ≤ mu * ∑ v, c v ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hmassLe v) (sq_nonneg _)
    apply (le_div_iff₀ (mass_pos mε hm c hc₀)).mpr
    calc
      γ / mu * (∑ v, mε v * c v ^ 2) ≤ γ / mu * (mu * ∑ v, c v ^ 2) :=
        mul_le_mul_of_nonneg_left hmass (div_nonneg hγ.le hmu.le)
      _ = γ * ∑ v, c v ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ hmu.ne']
      _ ≤ dotProduct c (Cε *ᵥ c) := ((hbox ε).2 c).1
  have hcompare (φ : SlowVertex G A D h → ℝ) (hφ : φ ≠ 0) :
      pencilRayleigh Cε mε (E φ) ≤ pencilRayleigh Sε ms φ := by
    have hmass : (∑ v, ms v * φ v ^ 2) ≤ ∑ v, mε v * E φ v ^ 2 := by
      rw [Fintype.sum_equiv (freeSplit G A D h) _ (fun v =>
        mε ((freeSplit G A D h).symm v) * E φ ((freeSplit G A D h).symm v) ^ 2)
        (fun v => by rw [Equiv.symm_apply_apply]), Fintype.sum_sum_type]
      simp only [freeSplit_symm_inl, freeSplit_symm_inr, hE]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ =>
        mul_nonneg (hm v.val).le (sq_nonneg _))
    have henergy : 0 < dotProduct φ (Sε *ᵥ φ) := by
      simpa only [star_trivial] using hSpos.dotProduct_mulVec_pos hφ
    unfold pencilRayleigh
    rw [show dotProduct (E φ) (Cε *ᵥ E φ) = dotProduct φ (Sε *ᵥ φ) from hform φ φ]
    exact div_le_div_of_nonneg_left henergy.le (mass_pos ms (fun v => hm v.val) φ hφ) hmass
  obtain ⟨v₀⟩ := hfree
  obtain ⟨vmin, _, hminMass⟩ :=
    Set.exists_min_image Set.univ mε Set.finite_univ ⟨v₀, mem_univ v₀⟩
  have htrial {I : Type} [Fintype I] (C : Matrix I I ℝ) (m : I → ℝ)
      (W : Submodule ℝ (I → ℝ)) (hW : 0 < Module.finrank ℝ W) :
      (pencilRayleigh C m '' {c | c ∈ W ∧ c ≠ 0}).Nonempty := by
    obtain ⟨c, hc⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hW
    exact ⟨_, c.val, ⟨c.property, fun hz => hc (Subtype.ext hz)⟩, rfl⟩
  have hfullLower (W : Submodule ℝ (FreeVertex G D → ℝ)) (hW : 0 < Module.finrank ℝ W) :
      γ / mu ≤ pencilSup Cε mε W := by
    have hbdd : BddAbove (pencilRayleigh Cε mε '' {c | c ∈ W ∧ c ≠ 0}) := by
      refine ⟨Γ / mε vmin, ?_⟩
      rintro _ ⟨c, ⟨_, hc₀⟩, rfl⟩
      exact slow_size_rayleigh_le Cε mε (hm vmin) hΓ.le (fun v => hminMass v (mem_univ v))
        (fun c => ((hbox ε).2 c).2) c hc₀
    obtain ⟨_, c, ⟨hcW, hc₀⟩, rfl⟩ := htrial Cε mε W hW
    exact (hlower c hc₀).trans (le_csSup hbdd ⟨c, ⟨hcW, hc₀⟩, rfl⟩)
  have hredUpper (φ : SlowVertex G A D h → ℝ) (hφ : φ ≠ 0) :
      pencilRayleigh Sε ms φ ≤ Λ :=
    (slow_size_rayleigh_le Sε ms hml hΓ.le (fun v => (hslowMass v).1)
      (fun c => (hSbox.2 c).2) φ hφ).trans_eq hΛ.symm
  obtain ⟨_, x, _, _, _, _⟩ := generalized_spectral_basis Sε ms hs (fun v => hm v.val)
  intro k kf hk
  dsimp only [ν, νred]
  rw [hmin kf, hminRed k, ← hk]
  -- The initial reduced spectral span supplies a trial space of the required dimension.
  let V := Submodule.span ℝ (x '' Set.Iic k)
  have hV : Module.finrank ℝ V = k.val + 1 := by
    change Module.finrank ℝ (Submodule.span ℝ (x '' Set.Iic k)) = _
    rw [x.linearIndependent.finrank_span_image]
    simpa only [← Finset.coe_Iic, Set.ncard_coe_finset] using Fin.card_Iic k
  have hmap (W : Submodule ℝ (SlowVertex G A D h → ℝ)) :
      Module.finrank ℝ (W.map E) = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective E hEinj W).finrank_eq.symm
  have hredBdd (W : Submodule ℝ (SlowVertex G A D h → ℝ)) :
      BddAbove (pencilRayleigh Sε ms '' {φ | φ ∈ W ∧ φ ≠ 0}) := by
    refine ⟨Λ, ?_⟩
    rintro _ ⟨φ, ⟨_, hφ⟩, rfl⟩
    exact hredUpper φ hφ
  have hsupCompare (W : Submodule ℝ (SlowVertex G A D h → ℝ))
      (hW : 0 < Module.finrank ℝ W) : pencilSup Cε mε (W.map E) ≤ pencilSup Sε ms W := by
    apply csSup_le (htrial Cε mε (W.map E) ((hmap W).symm ▸ hW))
    rintro _ ⟨c, ⟨hcW, hc₀⟩, rfl⟩
    obtain ⟨φ, hφW, rfl⟩ := Submodule.mem_map.mp hcW
    have hφ : φ ≠ 0 := fun hz => hc₀ (hz ▸ E.map_zero)
    exact (hcompare φ hφ).trans (le_csSup (hredBdd W) ⟨φ, ⟨hφW, hφ⟩, rfl⟩)
  have hfullLower' (W : Submodule ℝ (FreeVertex G D → ℝ))
      (hW : Module.finrank ℝ W = k.val + 1) : γ / mu ≤ pencilSup Cε mε W :=
    hfullLower W (hW.symm ▸ Nat.zero_lt_succ _)
  have hbelow : BddBelow (pencilSup Cε mε '' {W | Module.finrank ℝ W = k.val + 1}) :=
    ⟨γ / mu, by
      rintro _ ⟨W, hW, rfl⟩
      exact hfullLower' W hW⟩
  have hfullTrials : (pencilSup Cε mε '' {W | Module.finrank ℝ W = k.val + 1}).Nonempty :=
    ⟨_, V.map E, (hmap V).trans hV, rfl⟩
  have hredTrial : pencilSup Sε ms V ∈
      pencilSup Sε ms '' {W | Module.finrank ℝ W = k.val + 1} :=
    ⟨V, hV, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · apply le_csInf hfullTrials
    rintro _ ⟨W, hW, rfl⟩
    exact hfullLower' W hW
  · apply le_csInf ⟨_, hredTrial⟩
    rintro _ ⟨W, hW, rfl⟩
    exact (csInf_le hbelow ⟨W.map E, (hmap W).trans hW, rfl⟩).trans
      (hsupCompare W (hW.symm ▸ Nat.zero_lt_succ _))
  · have hbelowRed : BddBelow (pencilSup Sε ms '' {W | Module.finrank ℝ W = k.val + 1}) :=
      ⟨γ / mu, by
        rintro _ ⟨W, hW, rfl⟩
        exact (hfullLower' (W.map E) ((hmap W).trans hW)).trans
          (hsupCompare W (hW.symm ▸ Nat.zero_lt_succ _))⟩
    refine (csInf_le hbelowRed hredTrial).trans ?_
    apply csSup_le (htrial Sε ms V (hV.symm ▸ Nat.zero_lt_succ _))
    rintro _ ⟨φ, ⟨_, hφ⟩, rfl⟩
    exact hredUpper φ hφ

set_option linter.unusedVariables false in
/-- The slow pencil sizes and the relay gap hold on one common noise window,
including their exponential rescalings. -/
theorem pencil_size {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ((∀ hslow : (slowVertices G A D h).Nonempty,
            let ml := (pencilMassLower G A D h hslow)
            let mu := (pencilMassUpper G A D h hslow)
            let Λ := (pencilLambda G A D h Cκ hslow)
            (∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
              (kf : Fin (Fintype.card (FreeVertex G D))),
              k.val = kf.val → γ / mu ≤ ν kf ∧ ν kf ≤ νred k ∧ νred k ≤ Λ) ∧
            (∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
              (kf : Fin (Fintype.card (FreeVertex G D))), k.val = kf.val →
              let netVal := (Real.exp (-(L.H - h) / ε) * ν kf)
              γ / mu * Real.exp (-(L.H - h) / ε) ≤ netVal ∧
                netVal ≤ Λ * Real.exp (-(L.H - h) / ε)))) ∧
          (∀ kr : Fin (Fintype.card (FreeVertex G D)),
            kr.val = Fintype.card (SlowVertex G A D h) →
              γ / (relayMassEnvelope G A D h ε) ≤ ν kr) ∧
          (∀ kr : Fin (Fintype.card (FreeVertex G D)),
            kr.val = Fintype.card (SlowVertex G A D h) →
              Real.exp (-(L.H - h) / ε) * γ / (relayMassEnvelope G A D h ε) ≤
                Real.exp (-(L.H - h) / ε) * ν kr) := by
  classical
  intro Cκ γ Γ
  let slow := fun hs => pencil_size_slow G A D h hh hD hne hdepth N κ hκ hs
  let relay := fun hr => pencil_size_relay G A D h hh hD hne hdepth N κ hκ hr
  let εs : ℝ := if hs : (slowVertices G A D h).Nonempty then (slow hs).choose else 1
  let εr : ℝ := if hr : (relayVertices G A D h).Nonempty then (relay hr).choose else 1
  have hεs : 0 < εs ∧ εs ≤ 1 := by
    dsimp only [εs]
    split
    · rename_i hs
      exact ⟨(slow hs).choose_spec.1, (slow hs).choose_spec.2.1⟩
    · exact ⟨one_pos, le_refl 1⟩
  have hεr : 0 < εr ∧ εr ≤ 1 := by
    dsimp only [εr]
    split
    · rename_i hr
      exact ⟨(relay hr).choose_spec.1, (relay hr).choose_spec.2.1⟩
    · exact ⟨one_pos, le_refl 1⟩
  refine ⟨min εs εr, lt_min hεs.1 hεr.1, (min_le_left _ _).trans hεs.2, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hm, hc, hr, hR, hs, hrs, _⟩ := reduced_pencil G A D h hh hD hne N κ hκ ε
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  intro ν νred
  have hrelay : ∀ kr : Fin (Fintype.card (FreeVertex G D)),
      kr.val = Fintype.card (SlowVertex G A D h) →
        γ / relayMassEnvelope G A D h ε ≤ ν kr := by
    intro kr hkr
    by_cases hneRelay : (relayVertices G A D h).Nonempty
    · have hεr' : (ε : ℝ) ≤ (relay hneRelay).choose := by
        simpa only [εr, dite_eq_left hneRelay] using hε.trans (min_le_right _ _)
      obtain ⟨_, _, _, _, _, _, hbound⟩ :=
        (relay hneRelay).choose_spec.2.2 ε hεr'
      exact hbound kr hkr
    · let : IsEmpty (RelayVertex G A D h) :=
        ⟨fun v => hneRelay ⟨v.val, v.property⟩⟩
      have hcard := Fintype.card_congr (freeSplit G A D h)
      simp only [Fintype.card_sum, Fintype.card_eq_zero, add_zero] at hcard
      exact False.elim (Nat.ne_of_lt kr.isLt (hkr.trans hcard.symm))
  refine ⟨?_, hrelay, ?_⟩
  · intro hslow ml mu Λ
    have hεs' : (ε : ℝ) ≤ (slow hslow).choose := by
      simpa only [εs, dite_eq_left hslow] using hε.trans (min_le_left _ _)
    obtain ⟨_, _, _, _, _, _, hbound⟩ := (slow hslow).choose_spec.2.2 ε hεs'
    refine ⟨hbound, ?_⟩
    intro k kf hk netVal
    obtain ⟨hlower, hcompare, hupper⟩ := hbound k kf hk
    constructor
    · exact (mul_le_mul_of_nonneg_right hlower (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    · exact (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_right (hcompare.trans hupper) (Real.exp_pos _).le)
  · intro kr hkr
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hrelay kr hkr) (Real.exp_pos _).le

set_option linter.unusedVariables false in
/-- On the slow spectral span, the energy and slow coordinates control the full vector. -/
theorem slow_span_bounds {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    let Λ := (pencilLambda G A D h Cκ hslow)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ∀ (νb : Fin (Fintype.card (FreeVertex G D)) → ℝ)
            (x : Module.Basis (Fin (Fintype.card (FreeVertex G D))) ℝ (FreeVertex G D → ℝ)),
            Monotone νb →
            (∀ j, Cε *ᵥ x j = νb j • (fun v => mε v * x j v)) →
            (∀ j l, (∑ v, mε v * x j v * x l v) = if j = l then 1 else 0) →
            (∀ j, νb j = ν j) →
            ∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
              (kf : Fin (Fintype.card (FreeVertex G D))), k.val = kf.val →
              ∀ c : FreeVertex G D → ℝ, c ∈ slowSpectralSpan x (k.val + 1) →
              γ * (∑ v : FreeVertex G D, c v ^ 2) ≤ dotProduct c (Cε *ᵥ c) ∧
              dotProduct c (Cε *ᵥ c) ≤ ν kf * (∑ v, mε v * c v ^ 2) ∧
              (∑ v : FreeVertex G D, c v ^ 2) ≤ Λ / γ * (∑ v, mε v * c v ^ 2) ∧
              Λ / γ * (∑ v, mε v * c v ^ 2) = Λ / γ / LocalSaddle.energyScale d h ε *
                (∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v ^ 2) ∧
              (∑ v : FreeVertex G D, c v ^ 2) ≤
                2 * Λ * mu / γ * (∑ v : SlowVertex G A D h, c v.val ^ 2) := by
  classical
  intro Cκ γ Γ ml mu Λ
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  obtain ⟨_, hγ, _, _, _, _, hbox, _⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨_, _, _, _, hΛ⟩ := pencil_constants G A D h hh hD hne N κ hκ hslow
  obtain ⟨η, hη, hηle, hsize⟩ := pencil_size G A D h hh hD hne hdepth N κ hκ
  obtain ⟨Q, _⟩ := hessian_witnesses A
  obtain ⟨F, _, _, _⟩ := frame_witnesses A h N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  obtain ⟨εnet, hwindow, _⟩ :=
    network_windows G A D h hh hD hne hdepth N κ hκ hslow Q
      (fun e => F e.val) (fun e => p e.val) (fun e => hp e.val)
  refine ⟨min η εnet, lt_min hη εnet.property.1, (min_le_left _ _).trans hηle, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hc, hm, hr, hR, hs, hrs, hslowSize, _, _⟩ :=
    hsize ε (hε.trans (min_le_left _ _))
  obtain ⟨hslowMass, _, hhalf, hrelayMass⟩ := hwindow ε (hε.trans (min_le_right _ _))
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  intro ν νred νb x hmon heig horth hν k kf hk c hspan
  have hlower := ((hbox ε).2 c).1
  have hupper : dotProduct c (Cε *ᵥ c) ≤ ν kf * ∑ v, mε v * c v ^ 2 := by
    rw [← hν kf]
    apply spectral_span_bound Cε mε hc hm νb x hmon heig horth kf c
    have hindices : {j : Fin (Fintype.card (FreeVertex G D)) | j.val < k.val + 1} =
        {j | j ≤ kf} := by
      ext j
      change (j.val < k.val + 1) ↔ j.val ≤ kf.val
      rw [hk, Nat.lt_succ_iff]
    simpa only [slowSpectralSpan, hindices] using hspan
  obtain ⟨_, hcompare, hceiling⟩ := (hslowSize hslow).1 k kf hk
  have hνΛ : ν kf ≤ Λ := hcompare.trans hceiling
  let sq := ∑ v : FreeVertex G D, c v ^ 2
  let mass := ∑ v, mε v * c v ^ 2
  let slowSq := ∑ v : SlowVertex G A D h, c v.val ^ 2
  have hmass : 0 ≤ mass := Finset.sum_nonneg fun v _ => mul_nonneg (hm v).le (sq_nonneg _)
  have hnorm : sq ≤ Λ / γ * mass := by
    rw [div_mul_eq_mul_div₀]
    exact (le_div_iff₀ hγ).mpr
      ((mul_comm sq γ).le.trans (hlower.trans (hupper.trans
        (mul_le_mul_of_nonneg_right hνΛ hmass))))
  refine ⟨hlower, hupper, hnorm, ?_, ?_⟩
  · have hscale := (normalized_data_eq G A D h (κ ε) ε).2.1
    rw [div_mul_eq_mul_div₀ (Λ / γ) _ (LocalSaddle.energyScale d h ε), mul_div_assoc,
      Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    calc
      mε v * c v ^ 2 = (_ / LocalSaddle.energyScale d h ε) * c v ^ 2 :=
        congrArg (· * c v ^ 2) (hscale v)
      _ = _ := div_mul_eq_mul_div₀ _ _ _
  · have hsplit (f : FreeVertex G D → ℝ) :
        (∑ v, f v) = (∑ v : SlowVertex G A D h, f v.val) +
          ∑ v : RelayVertex G A D h, f v.val := by
      rw [Fintype.sum_equiv (freeSplit G A D h) f (f ∘ (freeSplit G A D h).symm)
        (fun v => by rw [Function.comp_apply, Equiv.symm_apply_apply]), Fintype.sum_sum_type]
      simp only [Function.comp_apply, freeSplit_symm_inl, freeSplit_symm_inr]
    have hrelaySq : (∑ v : RelayVertex G A D h, c v.val ^ 2) ≤ sq := by
      dsimp only [sq]
      rw [hsplit (fun v => c v ^ 2)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hratio := div_nonneg hΛ.le hγ.le
    have hslowLe : Λ / γ * (∑ v : SlowVertex G A D h, mε v.val * c v.val ^ 2) ≤
        (Λ / γ * mu) * slowSq := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hratio
      dsimp only [slowSq]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (hslowMass v).2 (sq_nonneg _)
    have hrelayLe : Λ / γ * (∑ v : RelayVertex G A D h, mε v.val * c v.val ^ 2) ≤
        (1 / 2) * ∑ v : RelayVertex G A D h, c v.val ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        Λ / γ * mε v.val ≤ Λ / γ * relayMassEnvelope G A D h ε :=
          mul_le_mul_of_nonneg_left (hrelayMass v).2 hratio
        _ = relayMassEnvelope G A D h ε * Λ / γ := by rw [div_mul_eq_mul_div₀, mul_comm Λ]
        _ ≤ 1 / 2 := hhalf
    have hbound : sq ≤ (Λ / γ * mu) * slowSq + (1 / 2) * sq := by
      apply hnorm.trans
      dsimp only [mass]
      rw [hsplit (fun v => mε v * c v ^ 2), mul_add]
      exact add_le_add hslowLe
        (hrelayLe.trans (mul_le_mul_of_nonneg_left hrelaySq (by norm_num)))
    have hhalfSq := sub_le_iff_le_add.mpr hbound
    rw [one_div, inv_mul_eq_div, sub_half] at hhalfSq
    change sq ≤ 2 * Λ * mu / γ * slowSq
    calc
      sq ≤ ((Λ / γ * mu) * slowSq) * 2 :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hhalfSq
      _ = 2 * Λ * mu / γ * slowSq := by
        rw [mul_comm _ (2 : ℝ), ← mul_assoc, ← mul_assoc, ← mul_div_assoc,
          div_mul_eq_mul_div₀ (2 * Λ) mu γ]

set_option linter.unusedVariables false in
/-- Slow coordinate restriction retains the stated mass fraction and preserves dimension. -/
theorem kron_mass_injectivity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    let Λ := (pencilLambda G A D h Cκ hslow)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ∀ (νb : Fin (Fintype.card (FreeVertex G D)) → ℝ)
            (x : Module.Basis (Fin (Fintype.card (FreeVertex G D))) ℝ (FreeVertex G D → ℝ)),
            Monotone νb →
            (∀ j, Cε *ᵥ x j = νb j • (fun v => mε v * x j v)) →
            (∀ j l, (∑ v, mε v * x j v * x l v) = if j = l then 1 else 0) →
            (∀ j, νb j = ν j) →
            (∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
              (kf : Fin (Fintype.card (FreeVertex G D))), k.val = kf.val →
              ∀ c : FreeVertex G D → ℝ, c ∈ slowSpectralSpan x (k.val + 1) →
                (∑ v : SlowVertex G A D h, mε v.val * c v.val ^ 2) ≥
                  (1 - relayMassEnvelope G A D h ε * ν kf / γ) * (∑ v, mε v * c v ^ 2) ∧
                (1 - relayMassEnvelope G A D h ε * ν kf / γ) * (∑ v, mε v * c v ^ 2) ≥
                  (1 / 2 : ℝ) * (∑ v, mε v * c v ^ 2)) ∧
            (∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
              (kf : Fin (Fintype.card (FreeVertex G D))), k.val = kf.val →
              let W := (slowSpectralSpan x (k.val + 1))
              let r := (slowCoordinateRestriction G A D h)
              Function.Injective (fun c : W => r c.val) ∧
                Module.finrank ℝ (W.map r) = k.val + 1) := by
  classical
  intro Cκ γ Γ ml mu Λ
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  obtain ⟨_, hγ, _, _, _, _, _, _⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨ηs, hηs, hηsle, hspan⟩ := slow_span_bounds G A D h hh hD hne hdepth N κ hκ hslow
  obtain ⟨ηp, hηp, _, hsize⟩ := pencil_size_slow G A D h hh hD hne hdepth N κ hκ hslow
  obtain ⟨_, hnoRelays, ηr, hηr, hrelay⟩ := relay_mass_bound G A D h hh hD hne hdepth
  obtain ⟨Q, _⟩ := hessian_witnesses A
  obtain ⟨F, _, _, _⟩ := frame_witnesses A h N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  obtain ⟨εnet, hwindow, _⟩ :=
    network_windows G A D h hh hD hne hdepth N κ hκ hslow Q
      (fun e => F e.val) (fun e => p e.val) (fun e => hp e.val)
  refine ⟨min ηs (min ηp (min ηr (εnet : ℝ))), lt_min hηs (lt_min hηp
    (lt_min hηr εnet.property.1)), (min_le_left _ _).trans hηsle, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hεs, hεp, hεr, hεnet⟩ := by simpa only [le_min_iff] using hε
  obtain ⟨hc, hm, hr, hR, hs, hrs, hspanε⟩ := hspan ε hεs
  obtain ⟨_, _, _, _, _, _, hsizeε⟩ := hsize ε hεp
  have hrelayε := hrelay ε hεr
  let ρ := relayMassEnvelope G A D h ε
  have hρ : 0 ≤ ρ := by
    by_cases hrel : (relayVertices G A D h).Nonempty
    · obtain ⟨v, hv⟩ := hrel
      exact (hrelayε ⟨v, hv⟩).1.le.trans (hrelayε ⟨v, hv⟩).2
    · exact ((hnoRelays hrel).2 ε).ge
  have hwindowε : ρ * Λ / γ ≤ 1 / 2 := (hwindow ε hεnet).2.2.1
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  intro ν νred νb x hmon heig horth hν
  have hmassNonneg (c : FreeVertex G D → ℝ) : 0 ≤ ∑ v, mε v * c v ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hm v).le (sq_nonneg _)
  have hsplit (f : FreeVertex G D → ℝ) :
      (∑ v, f v) = (∑ v : SlowVertex G A D h, f v.val) +
        ∑ v : RelayVertex G A D h, f v.val := by
    rw [Fintype.sum_equiv (freeSplit G A D h) f (f ∘ (freeSplit G A D h).symm)
      (fun v => by rw [Function.comp_apply, Equiv.symm_apply_apply]), Fintype.sum_sum_type]
    simp only [Function.comp_apply, freeSplit_symm_inl, freeSplit_symm_inr]
  have hretainMass (k : Fin (Fintype.card (SlowVertex G A D h)))
      (kf : Fin (Fintype.card (FreeVertex G D))) (hk : k.val = kf.val)
      (c : FreeVertex G D → ℝ) (hmem : c ∈ slowSpectralSpan x (k.val + 1)) :
      (1 - ρ * ν kf / γ) * (∑ v, mε v * c v ^ 2) ≤
        (∑ v : SlowVertex G A D h, mε v.val * c v.val ^ 2) ∧
      (1 / 2 : ℝ) * (∑ v, mε v * c v ^ 2) ≤
        (1 - ρ * ν kf / γ) * (∑ v, mε v * c v ^ 2) := by
    let mass := ∑ v, mε v * c v ^ 2
    let slowMass := ∑ v : SlowVertex G A D h, mε v.val * c v.val ^ 2
    let squares := ∑ v : FreeVertex G D, c v ^ 2
    obtain ⟨hlower, hupper, _⟩ := hspanε νb x hmon heig horth hν k kf hk c hmem
    have hloss : ρ * squares ≤ (ρ * ν kf / γ) * mass := calc
      ρ * squares = ρ / γ * (γ * squares) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hγ.ne']
      _ ≤ ρ / γ * (ν kf * mass) :=
        mul_le_mul_of_nonneg_left (hlower.trans hupper) (div_nonneg hρ hγ.le)
      _ = _ := by rw [← mul_assoc, div_mul_eq_mul_div₀]
    have hrelaySquares : (∑ v : RelayVertex G A D h, c v.val ^ 2) ≤ squares := by
      change _ ≤ ∑ v : FreeVertex G D, c v ^ 2
      rw [hsplit (fun v => c v ^ 2)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hrelayMass : (∑ v : RelayVertex G A D h, mε v.val * c v.val ^ 2) ≤
        ρ * ∑ v : RelayVertex G A D h, c v.val ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (hrelayε v).2 (sq_nonneg _)
    have hmass : mass ≤ slowMass + (ρ * ν kf / γ) * mass := calc
      mass = slowMass + ∑ v : RelayVertex G A D h, mε v.val * c v.val ^ 2 :=
        hsplit (fun v => mε v * c v ^ 2)
      _ ≤ _ := add_le_add_right
        (hrelayMass.trans ((mul_le_mul_of_nonneg_left hrelaySquares hρ).trans hloss)) _
    have hνΛ : ν kf ≤ Λ := (hsizeε k kf hk).2.1.trans (hsizeε k kf hk).2.2
    have hhalf : ρ * ν kf / γ ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hνΛ hρ) hγ.le).trans hwindowε
    refine ⟨?_, mul_le_mul_of_nonneg_right ?_ (hmassNonneg c)⟩
    · change (1 - ρ * ν kf / γ) * mass ≤ slowMass
      rw [sub_mul, one_mul]
      exact sub_le_iff_le_add.mpr hmass
    · exact (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2).trans (sub_le_sub_left hhalf 1)
  refine ⟨hretainMass, ?_⟩
  intro k kf hk W r
  let f := r.comp W.subtype
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun c hc₀ => by
    have hslowZero (v : SlowVertex G A D h) : c.val v.val = 0 := congrFun hc₀ v
    obtain ⟨hretain, hhalf⟩ := hretainMass k kf hk c.val c.property
    rw [show (∑ v : SlowVertex G A D h, mε v.val * c.val v.val ^ 2) = 0 by
      simp only [hslowZero, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]]
      at hretain
    have hmassZero : (∑ v, mε v * c.val v ^ 2) = 0 :=
      (nonpos_of_mul_nonpos_right (hhalf.trans hretain) (by norm_num)).antisymm
        (hmassNonneg c.val)
    apply Subtype.ext
    funext v
    exact (mul_eq_zero.mp (Finset.mul_eq_zero_of_sum_mul_sq_eq_zero
      (fun i _ => (hm i).le) hmassZero v (Finset.mem_univ _))).resolve_left (hm v).ne'
  refine ⟨hinj, ?_⟩
  have hdim := LinearMap.finrank_range_of_inj hinj
  change Module.finrank ℝ (LinearMap.range (r.comp W.subtype)) = _ at hdim
  rw [LinearMap.range_comp, Submodule.range_subtype] at hdim
  rw [hdim]
  change Module.finrank ℝ (slowSpectralSpan x (k.val + 1)) = k.val + 1
  rw [slowSpectralSpan, Set.image_eq_range]
  refine (finrank_span_eq_card (x.linearIndependent.comp _ Subtype.val_injective)).trans ?_
  calc
    _ = min (Fintype.card (FreeVertex G D)) (k.val + 1) := by
      simp only [Fintype.card_subtype, Set.mem_ofPred_eq, Fin.card_filter_val_lt]
    _ = _ := min_eq_right (Nat.succ_le_of_lt (hk.symm ▸ kf.isLt))

set_option linter.unusedVariables false in
/-- The projected slow spectral span bounds the reduced pencil by finite min–max. -/
theorem kron_minmax {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    let Λ := (pencilLambda G A D h Cκ hslow)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
            (kf : Fin (Fintype.card (FreeVertex G D))), k.val = kf.val →
            0 < 1 - relayMassEnvelope G A D h ε * ν kf / γ ∧
              νred k ≤ ν kf / (1 - relayMassEnvelope G A D h ε * ν kf / γ) := by
  classical
  intro Cκ γ Γ ml mu Λ
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  obtain ⟨_, hγ, _, _, _, _, hbox, _⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
  obtain ⟨ηm, hηm, hηmle, hmass⟩ :=
    kron_mass_injectivity G A D h hh hD hne hdepth N κ hκ hslow
  obtain ⟨ηs, hηs, _, hspan⟩ := slow_span_bounds G A D h hh hD hne hdepth N κ hκ hslow
  refine ⟨min ηm ηs, lt_min hηm hηs, (min_le_left _ _).trans hηmle, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hc, hm, hr, hR, hs, hrs, hmassε⟩ := hmass ε (hε.trans (min_le_left _ _))
  obtain ⟨_, _, _, _, _, _, hspanε⟩ := hspan ε (hε.trans (min_le_right _ _))
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  intro ν νred
  let Sε := kronReduction G A D h Cε hR
  let ms (v : SlowVertex G A D h) := mε v.val
  let r := slowCoordinateRestriction G A D h
  obtain ⟨νb, x, hmon, heig, horth, _⟩ := generalized_spectral_basis Cε mε hc hm
  have hν (j : Fin (Fintype.card (FreeVertex G D))) : νb j = ν j :=
    (ordered_root_identification Cε mε hc hm hr νb x hmon heig horth j).symm
  obtain ⟨hretain, hdim⟩ := hmassε νb x hmon heig horth hν
  obtain ⟨_, _, _, hSchur, hSbox, _⟩ := schur G A D h γ Γ hγ Cε (hbox ε)
  have hCpos : Cε.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr hc) fun c => by
      rw [star_trivial]
      exact (mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        ((hbox ε).2 c).1
  have hRpos : (relayBlock G A D h Cε).PosSemidef := hCpos.submatrix Subtype.val
  have hMassPos (c : FreeVertex G D → ℝ) (hc₀ : c ≠ 0) : 0 < ∑ v, mε v * c v ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hc₀
    exact Finset.sum_pos' (fun v _ => mul_nonneg (hm v).le (sq_nonneg _))
      ⟨v, Finset.mem_univ _, mul_pos (hm v) (sq_pos_of_ne_zero hv)⟩
  obtain ⟨_, hmin⟩ := courant_fischer_minmax Sε ms hs (fun v => hm v.val)
  intro k kf hk
  let W := slowSpectralSpan x (k.val + 1)
  let V := W.map r
  let δ := 1 - relayMassEnvelope G A D h ε * ν kf / γ
  have hkf : x kf ∈ W := by
    apply Submodule.subset_span
    refine ⟨kf, ?_, rfl⟩
    change kf.val < k.val + 1
    rw [← hk]
    exact Nat.lt_succ_self _
  have hδ : 0 < δ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (le_of_mul_le_mul_right (hretain k kf hk (x kf) hkf).2 (hMassPos _ (x.ne_zero kf)))
  have hν₀ : 0 ≤ ν kf := by
    have hpos : 0 ≤ dotProduct (x kf) (Cε *ᵥ x kf) := by
      simpa only [star_trivial] using hCpos.dotProduct_mulVec_nonneg (x kf)
    exact nonneg_of_mul_nonneg_left
      (hpos.trans (hspanε νb x hmon heig horth hν k kf hk (x kf) hkf).2.1)
      (hMassPos _ (x.ne_zero kf))
  refine ⟨hδ, ?_⟩
  change pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs k ≤ ν kf / δ
  rw [hmin k]
  have hbelow : BddBelow (pencilSup Sε ms '' {T | Module.finrank ℝ T = k.val + 1}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨z, _, rfl⟩
    exact div_nonneg
      ((mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hSbox.2 z).1)
      (Finset.sum_nonneg fun v _ => mul_nonneg (hm v.val).le (sq_nonneg _))
  have hV : Module.finrank ℝ V = k.val + 1 := (hdim k kf hk).2
  refine (csInf_le hbelow ⟨V, hV, rfl⟩).trans ?_
  have hVpos : 0 < Module.finrank ℝ V := hV.symm ▸ Nat.zero_lt_succ k.val
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hVpos
  unfold pencilSup
  refine csSup_le ⟨pencilRayleigh Sε ms y.val, y.val,
    ⟨y.property, fun hz => hy (Subtype.ext hz)⟩, rfl⟩ ?_
  rintro _ ⟨φ, ⟨hφV, hφ⟩, rfl⟩
  obtain ⟨c, hcW, rfl⟩ := Submodule.mem_map.mp hφV
  have hc₀ : c ≠ 0 := fun hz => hφ (hz ▸ r.map_zero)
  have hmassLe := (hretain k kf hk c hcW).1
  have hredPos : 0 < ∑ v, ms v * r c v ^ 2 := (mul_pos hδ (hMassPos c hc₀)).trans_le hmassLe
  have henergy : dotProduct (r c) (Sε *ᵥ r c) ≤ dotProduct c (Cε *ᵥ c) := by
    let z := (fun v : RelayVertex G A D h => c v.val) - relayExtension G A D h Cε (r c)
    calc
      _ ≤ dotProduct (r c) (Sε *ᵥ r c) + dotProduct z (relayBlock G A D h Cε *ᵥ z) :=
        le_add_of_nonneg_right (by simpa only [star_trivial] using hRpos.dotProduct_mulVec_nonneg z)
      _ = _ := (hSchur c).symm
  apply (div_le_iff₀ hredPos).mpr
  calc
    _ ≤ dotProduct c (Cε *ᵥ c) := henergy
    _ ≤ ν kf * (∑ v, mε v * c v ^ 2) := (hspanε νb x hmon heig horth hν k kf hk c hcW).2.1
    _ = ν kf / δ * (δ * ∑ v, mε v * c v ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hmassLe (div_nonneg hν₀ hδ.le)

set_option linter.unusedVariables false in
/-- Kron reduction bounds every slow eigenvalue and its relative error, with exact equality
when the relay set is empty. -/
theorem kron_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (hslow : (slowVertices G A D h).Nonempty) :
    let Cκ := (conductanceBound G κ)
    let γ := (pencilGamma G D Cκ)
    let Γ := (pencilBigGamma G D Cκ)
    let ml := (pencilMassLower G A D h hslow)
    let mu := (pencilMassUpper G A D h hslow)
    let Λ := (pencilLambda G A D h Cκ hslow)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      let Cε := (groundedLaplacian G D
        (fun e => Network.normalizedConductance L ε (κ ε e)))
      let mε := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
        (G.vertex_cluster v.val.val v.val.property) ε))
      ∃ (hc : Cε.IsSymm) (hm : ∀ v, 0 < mε v)
        (hr : (pencilPolynomial Cε mε).roots.card = Fintype.card (FreeVertex G D))
        (hR : IsUnit (relayBlock G A D h Cε).det),
        let Sε := (kronReduction G A D h Cε hR)
        let ms := ((fun v : SlowVertex G A D h => mε v.val))
        ∃ (hs : Sε.IsSymm)
          (hrs : (pencilPolynomial Sε ms).roots.card = Fintype.card (SlowVertex G A D h)),
          let ν := (pencilEigenvalue Cε mε hc hm hr)
          let νred := (pencilEigenvalue Sε ms hs (fun v => hm v.val) hrs)
          ∀ (k : Fin (Fintype.card (SlowVertex G A D h)))
            (kf : Fin (Fintype.card (FreeVertex G D))), k.val = kf.val →
            νred k * (1 - relayMassEnvelope G A D h ε * νred k / γ) ≤ ν kf ∧
              ν kf ≤ νred k ∧
              |ν kf / νred k - 1| ≤ Λ * relayMassEnvelope G A D h ε / γ ∧
              (¬ (relayVertices G A D h).Nonempty → ν kf = νred k) := by
  classical
  intro Cκ γ Γ ml mu Λ
  have hfree : Nonempty (FreeVertex G D) := hslow.coe_sort.map Subtype.val
  have hγ : 0 < γ := (matrix_bounds G A D h hh hD hne N κ hκ hfree).2.1
  obtain ⟨hml, horder, _⟩ := pencil_constants G A D h hh hD hne N κ hκ hslow
  have hmu : 0 < mu := hml.trans_le horder
  obtain ⟨hmass, hempty, _⟩ := relay_mass_bound G A D h hh hD hne hdepth
  obtain ⟨ηk, hηk, hηkle, hkron⟩ := kron_minmax G A D h hh hD hne hdepth N κ hκ hslow
  obtain ⟨ηs, hηs, _, hsize⟩ := pencil_size G A D h hh hD hne hdepth N κ hκ
  refine ⟨min ηk ηs, lt_min hηk hηs, (min_le_left _ _).trans hηkle, ?_⟩
  intro ε hε Cε mε
  obtain ⟨hc, hm, hr, hR, hs, hrs, hkronε⟩ := hkron ε (hε.trans (min_le_left _ _))
  obtain ⟨_, _, _, _, _, _, hsizeε, _⟩ := hsize ε (hε.trans (min_le_right _ _))
  refine ⟨hc, hm, hr, hR, hs, hrs, ?_⟩
  intro ν νred k kf hk
  obtain ⟨hlow, hupper, hceiling⟩ := (hsizeε hslow).1 k kf hk
  have hν : 0 < ν kf := (div_pos hγ hmu).trans_le hlow
  have hred : 0 < νred k := hν.trans_le hupper
  have hρ : 0 ≤ relayMassEnvelope G A D h ε := by
    by_cases hrelay : (relayVertices G A D h).Nonempty
    · rw [relayMassEnvelope, ite_eq_left hrelay]
      exact (mul_pos (hmass hrelay).2.2.1 (Real.exp_pos _)).le
    · rw [(hempty hrelay).2 ε]
  obtain ⟨hδ, hminmax⟩ := hkronε k kf hk
  have hretain := (le_div_iff₀ hδ).mp hminmax
  have hρν : relayMassEnvelope G A D h ε * ν kf / γ ≤
      relayMassEnvelope G A D h ε * νred k / γ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hρ) hγ.le
  have hlower : νred k * (1 - relayMassEnvelope G A D h ε * νred k / γ) ≤ ν kf :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hρν 1) hred.le).trans hretain
  refine ⟨hlower, hupper, ?_, ?_⟩
  · have hrelative : 1 - relayMassEnvelope G A D h ε * νred k / γ ≤ ν kf / νred k :=
      (le_div_iff₀ hred).mpr (by simpa only [mul_comm] using hlower)
    have hbound : relayMassEnvelope G A D h ε * νred k / γ ≤
        Λ * relayMassEnvelope G A D h ε / γ := by
      apply div_le_div_of_nonneg_right _ hγ.le
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hceiling hρ
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hred).mpr hupper))]
    linarith only [hrelative, hbound]
  · intro hrelay
    exact le_antisymm hupper (by
      simpa only [(hempty hrelay).2 ε, zero_mul, zero_div, sub_zero, mul_one] using hlower)

end EyringKramer.Multiwell.Spectral

end
