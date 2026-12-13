/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Network.Blocks
public import EyringKramer.Multiwell.Spectral.Network.DataObjects
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronExtension
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.KronReduction
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
import EyringKramer.Multiwell.Geometry.Neighborhoods
import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Multiwell.Spectral.Coefficients.Objects
import EyringKramer.Multiwell.Spectral.Coefficients.Witnesses
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Spectral.Network.EigenvalueScale
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Spectral.Network.PencilFactorization
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import EyringKramer.Multiwell.Spectral.Network.Schur
import EyringKramer.Multiwell.Network.GroundedForm

/-! # Definiteness and exact rescaling of the network pencil -/

public noncomputable section

open Set Matrix

namespace EyringKramer.Multiwell.Spectral

set_option linter.unusedVariables false in
/-- The actual network pencil has positive masses, a positive definite grounded matrix,
and one real determinant root per free vertex, counted with multiplicity. -/
theorem network_pencil_interface {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A h) :
    ∃ (κ : Noise → ↥G.E → ℝ)
      (hm : ∀ ε : Noise, ∀ v : FreeVertex G D,
        0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
      (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
      (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε))
        (fun v : FreeVertex G D =>
          clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)).roots.card =
            Fintype.card (FreeVertex G D)),
      (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
        ∀ ε, (groundedLaplacian G D (κ ε)).PosDef := by
  classical
  have hconductance (ε : Noise) (e : ↥G.E) :
      ∃ k : ℝ, 0 < k ∧ IsSaddleConductance (N.box e.val) ε k := by
    obtain ⟨hex, hpos⟩ := saddleConductance_existsUnique (N.box e.val) ε
    obtain ⟨k, hk⟩ := hex.exists
    exact ⟨k, hpos k hk, hk⟩
  choose κ hκpos hκ using hconductance
  let m (ε : Noise) (v : FreeVertex G D) :=
    clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
  have hm (ε : Noise) (v : FreeVertex G D) : 0 < m ε v :=
    Interfaces.clusterMass_pos A _ (G.vertex_cluster _ v.val.property) ε
  have hsym (ε : Noise) : (groundedLaplacian G D (κ ε)).IsSymm :=
    (Interfaces.groundedLaplacian_quadratic G D (κ ε)).1
  refine ⟨κ, hm, hsym, ?_, hκ, ?_⟩
  · intro ε
    let C := groundedLaplacian G D (κ ε)
    obtain ⟨ν, x, _, hx, _, _⟩ := generalized_spectral_basis C (m ε) (hsym ε) (hm ε)
    exact (pencil_factorization_of_basis C (m ε) (hm ε) ν x hx).2.2
  · intro ε
    exact (Network.grounded_laplacian_posDef G D hD hne (κ ε) (hκpos ε)).2.1

/-- The ordered roots of the actual network pencil are the min–max values of network energy
divided by the Gibbs mass quadratic form. -/
theorem network_pencil_minmax {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A h)
    (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) (ε : Noise) :
    let Cx := (groundedLaplacian G D (κ ε));
    let mx := ((fun v : FreeVertex G D =>
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε));
    ∃ (hx : Cx.IsSymm) (hmx : ∀ v, 0 < mx v)
      (hrx : (pencilPolynomial Cx mx).roots.card = Fintype.card (FreeVertex G D)),
      ∀ k, pencilEigenvalue Cx mx hx hmx hrx k =
        sInf ((fun W : Submodule ℝ (FreeVertex G D → ℝ) =>
          sSup ((fun c => networkEnergy G D (κ ε) c / ∑ v, mx v * c v ^ 2) ''
            {c | c ∈ W ∧ c ≠ 0})) '' {W | Module.finrank ℝ W = k.val + 1}) := by
  intro Cx mx
  obtain ⟨κ', hm, hsym, _, hκ', _⟩ := network_pencil_interface G A D h hh hD hne N
  have hconductance : κ' ε = κ ε :=
    funext fun e => (saddleConductance_existsUnique (N.box e.val) ε).1.unique (hκ' ε e) (hκ ε e)
  have hx : Cx.IsSymm := by
    simpa only [hconductance] using hsym ε
  have hmx : ∀ v, 0 < mx v := hm ε
  obtain ⟨hrx, hminmax⟩ := courant_fischer_minmax Cx mx hx hmx
  refine ⟨hx, hmx, hrx, fun k => ?_⟩
  have henergy (c : FreeVertex G D → ℝ) :
      dotProduct c (Cx *ᵥ c) = networkEnergy G D (κ ε) c :=
    ((Interfaces.groundedLaplacian_quadratic G D (κ ε)).2 c).trans
      (networkEnergy_eq_sum G D (κ ε) c).symm
  rw [hminmax k]
  unfold pencilMinmax pencilSup pencilRayleigh
  simp only [henergy]

set_option linter.unusedVariables false in
/-- The two positive normalization scales rescale every ordered pencil root and preserve
all generalized eigenvectors. -/
theorem network_eigenvalue_scale {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (G :
    ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ) (hh : h < L.H) (hD :
    D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ) (hκ : ∀ ε e,
    IsSaddleConductance (N.box e.val) ε (κ ε e)) (ε : Noise) : let Cx := (groundedLaplacian G D (κ
    ε)); let mx := ((fun v : FreeVertex G D => clusterMass A (G.vertex_cluster v.val.val
    v.val.property) ε)); let Cn := (groundedLaplacian G D (fun e => Network.normalizedConductance
    L ε (κ ε e))); let mn := ((fun v : FreeVertex G D => Network.normalizedClusterMass A h
    (G.vertex_cluster v.val.val v.val.property) ε)); ∃ (hx : Cx.IsSymm) (hmx : ∀ v, 0 < mx v) (hrx
    : (pencilPolynomial Cx mx).roots.card = Fintype.card (FreeVertex G D)) (hn : Cn.IsSymm) (hmn :
    ∀ v, 0 < mn v) (hrn : (pencilPolynomial Cn mn).roots.card = Fintype.card (FreeVertex G D)), (∀
    k, pencilEigenvalue Cx mx hx hmx hrx k = Real.exp (-(L.H - h) / ε) * pencilEigenvalue Cn mn hn
    hmn hrn k) ∧ ∀ (ν : ℝ) (c : FreeVertex G D → ℝ), (Cn *ᵥ c = ν • (fun v => mn v * c v)) ↔ Cx *ᵥ
    c = (Real.exp (-(L.H - h) / ε) * ν) • (fun v => mx v * c v) := by
  classical
  intro Cx mx Cn mn
  let a := LocalSaddle.energyScale d L.H ε
  let b := LocalSaddle.energyScale d h ε
  have ha : 0 < a := energy_scale_pos d L.H ε
  have hb : 0 < b := energy_scale_pos d h ε
  have hCn : Cn = a⁻¹ • Cx := by
    simpa only [Cn, Cx, Network.normalizedConductance, a, LocalSaddle.energyScale,
      div_eq_inv_mul] using Interfaces.groundedLaplacian_smul G D (κ ε) a⁻¹
  have hmn : mn = b⁻¹ • mx := by
    funext v
    exact div_eq_inv_mul _ _
  have hratio : a / b = Real.exp (-(L.H - h) / ε) := by
    dsimp only [a, b, LocalSaddle.energyScale]
    rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne', ← Real.exp_sub]
    congr 1
    ring
  have hmx : ∀ v, 0 < mx v :=
    fun v => Interfaces.clusterMass_pos A _ (G.vertex_cluster _ v.val.property) ε
  have hx : Cx.IsSymm := (Interfaces.groundedLaplacian_quadratic G D (κ ε)).1
  obtain ⟨hrx, _⟩ := courant_fischer_minmax Cx mx hx hmx
  obtain ⟨hrn, hvalues, hvectors⟩ :=
    network_pencil_rescale_spectrum Cx mx hx hmx hrx a b ha hb
  rw [hCn, hmn, ← hratio]
  exact ⟨hx, hmx, hrx, hx.smul a⁻¹,
    fun v => mul_pos (inv_pos.mpr hb) (hmx v), hrn, hvalues, hvectors⟩

set_option linter.unusedVariables false in
/-- The leading Kron pencil is positive definite with one real root per slow vertex,
counted with multiplicity. -/
theorem leading_pencil_interface {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h) :
    let C₀ := groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)
    let M₀ := fun v : FreeVertex G D =>
      clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    ∃ (hR : IsUnit (relayBlock G A D h C₀).det)
      (hM : ∀ v : SlowVertex G A D h, 0 < M₀ v.val)
      (hsym : (kronReduction G A D h C₀ hR).IsSymm)
      (hroots : (pencilPolynomial (kronReduction G A D h C₀ hR)
        (fun v : SlowVertex G A D h => M₀ v.val)).roots.card =
          Fintype.card (SlowVertex G A D h)),
      (kronReduction G A D h C₀ hR).PosDef ∧
      ((∀ v : FreeVertex G D, False) → (relayBlock G A D h C₀).det = 1) ∧
      (Nonempty (FreeVertex G D) → ∃ γ Γ : ℝ, 0 < γ ∧ C₀ ∈ matrixBox γ Γ) ∧
      (Nonempty (FreeVertex G D) → ∀ (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ),
        (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) →
        C₀ ∈ matrixBox (pencilGamma G D (conductanceBound G κ))
          (pencilBigGamma G D (conductanceBound G κ))) := by
  classical
  intro C₀ M₀
  by_cases hVD : G.V = D
  · let : IsEmpty (FreeVertex G D) := ⟨fun v => v.property (hVD ▸ v.val.property)⟩
    obtain ⟨hR, hM, hsym, hroots, hdet, _, _, _⟩ := empty_pencil G A D h hVD
    refine ⟨hR, hM, hsym, hroots, ?_, fun _ => hdet,
      fun ⟨v⟩ => isEmptyElim v, fun ⟨v⟩ => isEmptyElim v⟩
    rw [show kronReduction G A D h C₀ hR = 1 from Subsingleton.elim _ _]
    exact Matrix.PosDef.one
  have hfree : Nonempty (FreeVertex G D) := by
    obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp fun hV => hVD (Finset.Subset.antisymm hV hD)
    exact ⟨⟨⟨v, hv⟩, hvD⟩⟩
  have hbox : ∃ γ Γ : ℝ, 0 < γ ∧ C₀ ∈ matrixBox γ Γ := by
    obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A h hh
    choose κ hκ using fun (ε : Noise) (e : ↥G.E) =>
      (saddleConductance_existsUnique (N.box e.val) ε).1.exists
    obtain ⟨_, hγ, _, _, _, _, _, hC⟩ := matrix_bounds G A D h hh hD hne N κ hκ hfree
    exact ⟨_, _, mul_pos two_pos hγ, hC⟩
  obtain ⟨γ, Γ, hγ, hC⟩ := hbox
  obtain ⟨hR, _, _, _, hS, _, _, _⟩ := schur G A D h γ Γ hγ C₀ hC
  let S := kronReduction G A D h C₀ hR
  have hsym : S.IsSymm := hS.1
  have hpos : S.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym)
    intro c hc
    have hsq : 0 < ∑ i, c i ^ 2 := by
      simpa only [star_trivial, dotProduct, pow_two] using dotProduct_star_self_pos_iff.mpr hc
    rw [star_trivial]
    exact (mul_pos hγ hsq).trans_le (hS.2 c).1
  obtain ⟨Q, _⟩ := hessian_witnesses A
  have hM : ∀ v : SlowVertex G A D h, 0 < M₀ v.val :=
    (leading_factors_eq G A D h Q).2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, hroots⟩ :=
    pencil_determinant_factorization S (fun v => M₀ v.val) hsym hM
  refine ⟨hR, hM, hsym, hroots, hpos, fun hempty => ?_, fun _ => ⟨γ, Γ, hγ, hC⟩, ?_⟩
  · obtain ⟨v⟩ := hfree
    exact (hempty v).elim
  · intro hnonempty N κ hκ
    obtain ⟨_, hlo, hhi, _, _, _, _, hbounds⟩ := matrix_bounds G A D h hh hD hne N κ hκ hnonempty
    refine ⟨hbounds.1, fun c => ?_⟩
    have hsq : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlow := le_mul_of_one_le_left hlo.le (one_le_two : (1 : ℝ) ≤ 2)
    have hhigh := half_le_self hhi.le
    exact ⟨(mul_le_mul_of_nonneg_right hlow hsq).trans (hbounds.2 c).1,
      (hbounds.2 c).2.trans (mul_le_mul_of_nonneg_right hhigh hsq)⟩

/-- Each ordered leading pencil root has a normalized slow eigenvector whose Kron extension
solves the full leading pencil. -/
theorem leading_eigenpair {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (hR : IsUnit (relayBlock G A D h
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val))).det)
    (hM : ∀ v : SlowVertex G A D h, 0 < clusterMassLeading A h
      (G.vertex_cluster v.val.val.val v.val.val.property))
    (hsym : (kronReduction G A D h
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) hR).IsSymm)
    (hroots : (pencilPolynomial (kronReduction G A D h
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) hR)
      (fun v : SlowVertex G A D h => clusterMassLeading A h
        (G.vertex_cluster v.val.val.val v.val.val.property))).roots.card =
          Fintype.card (SlowVertex G A D h))
    (k : Fin (Fintype.card (SlowVertex G A D h))) :
    let C₀ := groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)
    let M₀ := fun v : FreeVertex G D =>
      clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let S₀ := kronReduction G A D h C₀ hR
    let m₀ := fun v : SlowVertex G A D h => M₀ v.val
    let ν₀ := pencilEigenvalue S₀ m₀ hsym hM hroots
    ∃ φ : SlowVertex G A D h → ℝ, (∑ v, m₀ v * φ v ^ 2) = 1 ∧
      S₀ *ᵥ φ = ν₀ k • (fun v => m₀ v * φ v) ∧ 0 < ν₀ k ∧
      let ψ₀ := kronExtension G A D h C₀ hR φ
      C₀ *ᵥ ψ₀ = ν₀ k • (fun v => M₀ v * ψ₀ v) := by
  classical
  intro C₀ M₀ S₀ m₀ ν₀
  obtain ⟨ν, x, hν, hx, horth, _⟩ := generalized_spectral_basis S₀ m₀ hsym hM
  have hread : ν₀ k = ν k :=
    ordered_root_identification S₀ m₀ hsym hM hroots ν x hν hx horth k
  have hnorm : (∑ v, m₀ v * x k v ^ 2) = 1 := by
    have hself := horth k k
    rw [ite_eq_left rfl] at hself
    simpa only [pow_two, mul_assoc] using hself
  have heig : S₀ *ᵥ x k = ν₀ k • (fun v => m₀ v * x k v) := by
    rw [hread]
    exact hx k
  obtain ⟨_, _, _, _, hpos, _, hbox, _⟩ :=
    leading_pencil_interface G A D h hh hD hne hdepth hpath
  have hmass : dotProduct (x k) (fun v => m₀ v * x k v) = 1 := by
    simpa only [dotProduct, pow_two, mul_assoc, mul_left_comm] using hnorm
  have hνpos : 0 < ν₀ k := by
    have henergy : 0 < star (x k) ⬝ᵥ (S₀ *ᵥ x k) :=
      hpos.dotProduct_mulVec_pos (x.ne_zero k)
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hmass, mul_one] using henergy
  refine ⟨x k, hnorm, heig, hνpos, ?_⟩
  obtain ⟨v⟩ : Nonempty (SlowVertex G A D h) :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  obtain ⟨γ, Γ, hγ, hC⟩ := hbox ⟨v.val⟩
  obtain ⟨_, hrows, _⟩ := schur G A D h γ Γ hγ C₀ hC
  obtain ⟨Q, _⟩ := hessian_witnesses A
  obtain ⟨⟨hzero, hrelay, _, _⟩, _⟩ :=
    mass_expansion G A D h hh hD hne hdepth ⟨v.val, v.property⟩ Q
  intro ψ₀
  funext w
  by_cases hw : w ∈ slowVertices G A D h
  · let ws : SlowVertex G A D h := ⟨w, hw⟩
    change (C₀ *ᵥ ψ₀) ws.val = ν₀ k * (M₀ ws.val * ψ₀ ws.val)
    have hψ : ψ₀ ws.val = x k ws :=
      kronExtension_apply_slow G A D h C₀ hR (x k) ws
    rw [(hrows (x k)).1 ws, hψ]
    exact congrFun heig ws
  · let wr : RelayVertex G A D h := ⟨w, (mem_relayVertices_iff G A D h w).mpr hw⟩
    change (C₀ *ᵥ ψ₀) wr.val = ν₀ k * (M₀ wr.val * ψ₀ wr.val)
    have hMrelay : M₀ wr.val = 0 := (hzero wr.val).symm.trans (hrelay wr 0)
    rw [(hrows (x k)).2 wr, hMrelay, zero_mul, mul_zero]

set_option linter.unusedVariables false in
/-- A unique ordered index gives a simple leading root and a one-dimensional eigenspace. -/
theorem leading_simplicity {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h)
    (hR : IsUnit (relayBlock G A D h
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val))).det)
    (hM : ∀ v : SlowVertex G A D h, 0 < clusterMassLeading A h
      (G.vertex_cluster v.val.val.val v.val.val.property))
    (hsym : (kronReduction G A D h
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) hR).IsSymm)
    (hroots : (pencilPolynomial (kronReduction G A D h
      (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) hR)
      (fun v : SlowVertex G A D h => clusterMassLeading A h
        (G.vertex_cluster v.val.val.val v.val.val.property))).roots.card =
          Fintype.card (SlowVertex G A D h))
    (k : Fin (Fintype.card (SlowVertex G A D h)))
    (hsimple : ∀ j : Fin (Fintype.card (SlowVertex G A D h)),
      pencilEigenvalue (kronReduction G A D h
        (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) hR)
        (fun v : SlowVertex G A D h => clusterMassLeading A h
          (G.vertex_cluster v.val.val.val v.val.val.property)) hsym hM hroots j =
      pencilEigenvalue (kronReduction G A D h
        (groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)) hR)
        (fun v : SlowVertex G A D h => clusterMassLeading A h
          (G.vertex_cluster v.val.val.val v.val.val.property)) hsym hM hroots k → j = k) :
    let C₀ := groundedLaplacian G D (fun e : ↥G.E => saddleLeading e.val)
    let M₀ := fun v : FreeVertex G D =>
      clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
    let S₀ := kronReduction G A D h C₀ hR
    let m₀ := fun v : SlowVertex G A D h => M₀ v.val
    let ν₀ := pencilEigenvalue S₀ m₀ hsym hM hroots
    (pencilPolynomial S₀ m₀).rootMultiplicity (ν₀ k) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (S₀ - ν₀ k • Matrix.diagonal m₀))) = 1 := by
  intro C₀ M₀ S₀ m₀ ν₀
  have hindex := pencil_simple_index S₀ m₀ hsym hM hroots k
  have hmult := hindex.1.mp hsimple
  exact ⟨hmult, hindex.2.mp hmult⟩

end EyringKramer.Multiwell.Spectral

end
