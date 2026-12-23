module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.FirstSplitting
public import EyringKramer.Multiwell.Hierarchy.Perturbation.ReducedExpansion
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrderedPencils
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import TauCeti.Data.Fin.Tuple.Basic

/-! # Common-depth coordinates and splitting data -/

set_option autoImplicit false

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

open Classical in
/-- The fixed collection of merger-bottom pairs at a common depth. -/
def depthGroups (D : Pins U) (ps : Finset (Merger U)) (s : ℝ) :
    Finset (Σ P : ↥ps, Bottom D P.val) :=
  (ps.attach.sigma fun P => (availableBottoms D P.val).attach).filter
    fun g => g.1.val.val.1 - g.2.val = s

/-- The full direct-sum carrier retains every active child, including zero modes. -/
abbrev DepthCoordinate (D : Pins U) (ps : Finset (Merger U)) (s : ℝ) :=
  Σ g : ↥(depthGroups D ps s), ActiveChild D g.val.1.val g.val.2

open Classical in
/-- Fixed depth, leading-root and first-coefficient data, with all multiplicities. -/
def depthSplittingTriples (D : Pins U) (ps : Finset (Merger U))
    (β : SeparatingSaddle U → ℕ → ℝ)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (hR₀ : ∀ (P : Merger U) (b : Bottom D P), IsUnit ((mergerStiffnessCoeff P β 0).submatrix
      (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (V : ∀ (P : Merger U) (b : Bottom D P)
      (μ : ↥(leadingReducedRoots D P b β Q (hR₀ P b)).toFinset),
      Matrix (ActiveChild D P b) (Fin ((leadingReducedRoots D P b β Q
        (hR₀ P b)).count μ.val)) ℝ) : Multiset (ℝ × ℝ × ℝ) :=
  ps.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
    (leadingReducedRoots D P b β Q (hR₀ P b)).toFinset.attach.val.bind fun μ =>
      let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ P b)
      let S₁ := firstSplitting T₀ (mergerStiffnessCoeff P β 1)
        (fun v => childMassCoeff P v.val Q 1) μ.val (V P b μ)
      (Spectral.pencilPolynomial S₁ (fun _ => 1)).roots.map
        fun τ => (P.val.1 - b.val, μ.val, τ)

open scoped Matrix.Norms.L2Operator

open Classical in
/-- The sorted list of nonnegative roots starts with its zero multiplicity. -/
theorem sort_eq_replicate_zero_append_of_nonneg (s : Multiset ℝ)
    (hnonneg : ∀ x ∈ s, 0 ≤ x) :
    s.sort = List.replicate (s.count 0) 0 ++ (s.filter (0 < ·)).sort := by
  have hsplit := Multiset.filter_add_not (fun x : ℝ => x = 0) s
  have hfilter : s.filter (fun x => ¬x = 0) = s.filter (0 < ·) := by
    exact Multiset.filter_congr fun x hx =>
      ⟨fun h => lt_of_le_of_ne (hnonneg x hx) (Ne.symm h), fun h => h.ne'⟩
  rw [Multiset.filter_eq', hfilter] at hsplit
  conv_lhs => rw [← hsplit]
  exact sort_replicate_zero_add _ _ fun x hx => (Multiset.mem_filter.mp hx).2.le

private theorem splitting_pencil_roots_nonneg {I : Type*} [Fintype I]
    (S : Matrix I I ℝ) (m : I → ℝ) (hS : S.PosSemidef) (hm : ∀ i, 0 < m i) :
    ∀ x ∈ (Spectral.pencilPolynomial S m).roots, 0 ≤ x := by
  classical
  let W := diagonal fun i : I => (Real.sqrt (m i))⁻¹
  obtain ⟨_, _, _, _, hroots, _⟩ :=
    symmetric_pencil_roots S m (isHermitian_iff_isSymm.mp hS.isHermitian) hm
  have hroots' : (W * S * W).charpoly.roots = (Spectral.pencilPolynomial S m).roots := hroots
  have hW : Wᴴ = W := (isHermitian_diagonal _).eq
  have hpos : (W * S * W).PosSemidef := by
    simpa only [hW] using hS.conjTranspose_mul_mul_same W
  intro x hx
  rw [← hroots', hpos.isHermitian.roots_charpoly_eq_eigenvalues] at hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
    hpos.eigenvalues_nonneg i

open Classical in
/-- The positive ordered slots of each reduced pencil expand about its positive leading roots. -/
theorem leading_positive_group_pencils {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
    let lead : Multiset ℝ := leadingReducedRoots D P b β Q (hR₀ D P b)
    let n := Fintype.card (ActiveChild D P b) - (if groundChildren D P b = ∅ then 1 else 0)
    ∃ (r : Spectral.Noise → Fin n → ℝ) (v : Fin n → ℕ → ℝ),
      @List.ofFn ℝ n (fun k => v k 0) = lead.sort ∧
      (∀ k : Fin n,
        0 < v k 0 ∧ HasNoiseExpansion (fun (ε : Spectral.Noise) => r ε k) (v k) 0) ∧
      ∀ ε : Spectral.Noise, ε.val ≤ δ →
        (exactReducedRoots A D ε (κ ε) P b (hR ε D)).sort =
          List.replicate (if groundChildren D P b = ∅ then 1 else 0) 0 ++
            @List.ofFn ℝ n (r ε) ∧
        @List.ofFn ℝ n (r ε) = (positiveReducedRoots A D ε (κ ε) P b (hR ε D)).sort := by
  intro β C hR hR₀
  obtain ⟨s, _, hdata, hrem⟩ := reduced_pencil_expansions A B κ hκ Q F hF p hp hR hR₀
  obtain ⟨K, δ, hK, hδ, hδ₁, hbound⟩ := hrem 0
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro D P b lead n
  let I := ActiveChild D P b
  let S (t : Spectral.Noise) := reducedStiffness D P b (C t P) (hR t D P b)
  let m (t : Spectral.Noise) (i : I) := normalizedChildMass A P b i.val t
  let mCoeff (j : ℕ) (i : I) := childMassCoeff P i.val Q j
  have expand (f : Spectral.Noise → Matrix I I ℝ) (a : ℕ → Matrix I I ℝ)
      (hf : ∀ t : Spectral.Noise, t.val ≤ δ →
        ‖f t - ∑ j ∈ Finset.range 1, t.val ^ j • a j‖ ≤ K * t.val ^ 1) :
      HasNoiseExpansion f a 0 := by
    let g (t : ℝ) := if ht : t ∈ Set.Ioc (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
    have hg (t : Spectral.Noise) : g t.val = f t := dite_eq_left t.property
    exact ⟨g, hg, (hasOneSidedExpansion_iff_noise g a 0).mpr
      ⟨K, δ, hK, hδ, hδ₁, fun t ht => by rw [hg]; exact hf t ht⟩⟩
  have hS := expand S (s D P b) fun t ht => (hbound D P b t ht).1
  have hm := expand (fun t => diagonal (m t)) (fun j => diagonal (mCoeff j)) fun t ht => by
    simpa only [activeMassCoeff, mCoeff, m] using (hbound D P b t ht).2.2
  obtain ⟨hs₀, _, _, hm₀, hdata⟩ := hdata D P b
  obtain ⟨r, v, hr, hv, he, _, _⟩ :=
    ordered_symmetric_pencils.{0, 0} S m (s D P b) mCoeff (fun t => (hdata t).1)
      (fun t => (hdata t).2) hm₀ 0 hS hm
  let k₀ : ℕ := if groundChildren D P b = ∅ then 1 else 0
  let idx (i : Fin n) : Fin (Fintype.card I) := ⟨k₀ + i.val, by
    have hi := i.isLt
    change i.val < Fintype.card I - k₀ at hi
    omega⟩
  let S₀ := reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
  let R₀ := (Spectral.pencilPolynomial S₀ (mCoeff 0)).roots
  have hlead : lead = R₀.filter (0 < ·) := rfl
  have hβ (P' : Merger U) (z : MergerEdge P') :
      0 < leadingEdgeWeight z.val * β z.val 0 :=
    ((merger_leading_edge_weights_pos P' z).2 F hF p hp).2
  obtain ⟨hpos₀, _, _, _, hcount₀⟩ := leading_reduced_pencil_kernel Q β hβ hR₀ D P b
  have hcount₀' : R₀.count 0 = k₀ := by
    simpa only [R₀, S₀, mCoeff, k₀, ne_eq, ite_not] using hcount₀
  have hprefix₀ : List.ofFn (fun k => v k 0) = List.replicate k₀ 0 ++ lead.sort := by
    rw [hv, hs₀]
    change R₀.sort = _
    rw [sort_eq_replicate_zero_append_of_nonneg R₀
      (splitting_pencil_roots_nonneg S₀ _ hpos₀ hm₀),
      hcount₀', hlead]
  have hv₀ : List.ofFn (fun i => v (idx i) 0) = lead.sort := by
    rw [Fin.ofFn_drop_eq_drop_ofFn k₀ (fun i => v i 0), hprefix₀]
    exact List.drop_left' (List.length_replicate ..)
  refine ⟨fun t i => r t (idx i), fun i => v (idx i), hv₀, ?_, ?_⟩
  · intro i
    have hi : v (idx i) 0 ∈ lead.sort := hv₀ ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    exact ⟨(Multiset.mem_filter.mp (hlead ▸ (Multiset.mem_sort _).mp hi)).2, he (idx i)⟩
  · intro t _
    let roots := exactReducedRoots A D t (κ t) P b (hR t D)
    let positive := positiveReducedRoots A D t (κ t) P b (hR t D)
    obtain ⟨_, _, _, hnonneg, hcount, _⟩ := exact_reduced_root_count A B κ hκ hR t D P b
    have hprefix : roots.sort = List.replicate k₀ 0 ++ positive.sort := by
      rw [sort_eq_replicate_zero_append_of_nonneg roots hnonneg,
        show roots.count 0 = k₀ from hcount]
      rfl
    have htail : List.ofFn (fun i => r t (idx i)) = positive.sort := by
      rw [Fin.ofFn_drop_eq_drop_ofFn k₀ (r t), hr]
      change roots.sort.drop k₀ = _
      rw [hprefix]
      exact List.drop_left' (List.length_replicate ..)
    exact ⟨htail ▸ hprefix, htail⟩

-- On a tied leading value, pointwise order survives division by positive noise.
private theorem splitting_first_coeff_le {f g : Spectral.Noise → ℝ} {a b : ℕ → ℝ}
    (hf : HasNoiseExpansion f a 1) (hg : HasNoiseExpansion g b 1)
    (hle : ∀ t, f t ≤ g t) (hzero : a 0 = b 0) : a 1 ≤ b 1 := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  obtain ⟨K, δ, hK, hδ, hδ₁, hf⟩ := (hasOneSidedExpansion_iff_noise F a 1).mp hf
  obtain ⟨L, η, hL, hη, _, hg⟩ := (hasOneSidedExpansion_iff_noise G b 1).mp hg
  by_contra! h
  let u := min δ (min η ((a 1 - b 1) / (2 * (K + L))))
  have hpos : 0 < u := lt_min hδ (lt_min hη (div_pos (sub_pos.mpr h) (by positivity)))
  let t : Spectral.Noise := ⟨u, hpos, (min_le_left _ _).trans hδ₁⟩
  have ha := hf t (min_le_left _ _)
  have hb := hg t ((min_le_right _ _).trans (min_le_left _ _))
  simp only [hF, hG, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    pow_zero, pow_one, zero_add, smul_eq_mul, one_mul, Real.norm_eq_abs] at ha hb
  have hdiff : u * (a 1 - b 1) ≤ u * ((K + L) * u) := by
    have hl := (abs_le.mp ha).1
    have hr := (abs_le.mp hb).2
    have horder := hle t
    change -(K * u ^ 2) ≤ f t - (a 0 + u * a 1) at hl
    change g t - (b 0 + u * b 1) ≤ L * u ^ 2 at hr
    nlinarith only [hl, hr, horder, hzero]
  have hsmall : u * (2 * (K + L)) ≤ a 1 - b 1 :=
    (le_div_iff₀ (by positivity)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcoeff := le_of_mul_le_mul_left hdiff hpos
  nlinarith only [hsmall, hcoeff, h]

open Classical in
-- Membership identifies the leading root whose multiplicity fixes the basis size.
set_option linter.unusedVariables false in
/-- Each merger group has ordered first corrections given by the harmonic splitting matrix. -/
theorem merger_group_first_splitting {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
    let S₀ := reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let m₀ := fun v : ActiveChild D P b => childMassCoeff P v.val Q 0
    let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let lead : Multiset ℝ := leadingReducedRoots D P b β Q (hR₀ D P b)
    let n := Fintype.card (ActiveChild D P b) - (if groundChildren D P b = ∅ then 1 else 0)
    ∃ (r : Spectral.Noise → Fin n → ℝ) (v : Fin n → ℕ → ℝ),
      (∀ ε : Spectral.Noise, ε.val ≤ δ →
        @List.ofFn ℝ n (r ε) = (positiveReducedRoots A D ε (κ ε) P b (hR ε D)).sort) ∧
      @List.ofFn ℝ n (fun k => v k 0) = lead.sort ∧
      (∀ k : Fin n, HasNoiseExpansion (fun (ε : Spectral.Noise) => r ε k) (v k) 1) ∧
      (∀ i j : Fin n, i ≤ j → v i 0 = v j 0 → v i 1 ≤ v j 1) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (μ : ℝ) (hμ : μ ∈ lead)
        (V : Matrix (ActiveChild D P b) J ℝ), IsPencilEigenbasis S₀ m₀ μ V →
        let B₁ := firstSplitting T₀ (mergerStiffnessCoeff P β 1)
          (fun v => childMassCoeff P v.val Q 1) μ V
        let ψ : Matrix (Child P) J ℝ := T₀ * V
        B₁.IsSymm ∧ (∀ (ends : MergerEndpoints P) (a c : J),
          B₁ a c = (∑ z : MergerEdge P, leadingEdgeWeight z.val * β z.val 1 *
            edgeDifference ends.tail ends.head (fun w => ψ w a) z *
            edgeDifference ends.tail ends.head (fun w => ψ w c) z) -
            μ * ∑ w : ActiveChild D P b, childMassCoeff P w.val Q 1 * V w a * V w c) ∧
        ∀ τ : ℝ,
          ((@List.ofFn (ℕ → ℝ) n v).filter (fun c => c 0 = μ ∧ c 1 = τ)).length =
            (Spectral.pencilPolynomial B₁ (fun (_ : J) => (1 : ℝ))).roots.count τ := by
  intro β C hR hR₀
  obtain ⟨_, _, hdata, hrem⟩ := reduced_pencil_expansions A B κ hκ Q F hF p hp hR hR₀
  obtain ⟨K, δ, hK, hδ, hδ₁, hbound⟩ := hrem 1
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro D P b S₀ m₀ T₀ lead n
  let I := ActiveChild D P b
  let S (ε : Spectral.Noise) := reducedStiffness D P b (C ε P) (hR ε D P b)
  let m (ε : Spectral.Noise) (i : I) := normalizedChildMass A P b i.val ε
  let C₁ := mergerStiffnessCoeff P β 1
  let a (j : ℕ) := if j = 0 then S₀ else T₀ᵀ * C₁ * T₀
  let mCoeff (j : ℕ) (i : I) := childMassCoeff P i.val Q j
  obtain ⟨hS₀, _, _, _, _, _, hexp⟩ := reduced_stiffness_first_coefficients
    A B κ hκ Q F hF p hp hR hR₀ D P b
  have ha : HasNoiseExpansion S a 1 := by
    change S₀ = T₀ᵀ * mergerStiffnessCoeff P β 0 * T₀ at hS₀
    simpa only [a, hS₀] using hexp
  have hm : HasNoiseExpansion (fun ε => diagonal (m ε)) (fun j => diagonal (mCoeff j)) 1 := by
    let g (t : ℝ) := if ht : t ∈ Set.Ioc (0 : ℝ) 1 then diagonal (m ⟨t, ht⟩) else 0
    have hg (t : Spectral.Noise) : g t.val = diagonal (m t) := dite_eq_left t.property
    refine ⟨g, hg, (hasOneSidedExpansion_iff_noise _ _ _).mpr
      ⟨K, δ, hK, hδ, hδ₁, fun t ht => ?_⟩⟩
    simpa only [hg, activeMassCoeff, mCoeff, m] using (hbound D P b t ht).2.2
  obtain ⟨_, _, _, hm₀, hdata⟩ := hdata D P b
  obtain ⟨r, v, hr, hv, he, hfirst, _⟩ :=
    ordered_symmetric_pencils S m a mCoeff (fun t => (hdata t).1)
      (fun t => (hdata t).2) hm₀ 1 ha hm
  -- Both the exact and the leading spectra have this many zero slots.
  let k₀ : ℕ := if groundChildren D P b = ∅ then 1 else 0
  let idx (i : Fin n) : Fin (Fintype.card I) := ⟨k₀ + i.val, by
    have hi := i.isLt
    change i.val < Fintype.card I - k₀ at hi
    omega⟩
  let R₀ := (Spectral.pencilPolynomial S₀ m₀).roots
  have hlead : lead = R₀.filter (0 < ·) := rfl
  have hv₀ : List.ofFn (fun k => v k 0) = R₀.sort := by
    simpa only [a, ite_eq_left rfl, mCoeff, R₀, m₀] using hv
  have hβ (P' : Merger U) (z : MergerEdge P') :
      0 < leadingEdgeWeight z.val * β z.val 0 :=
    ((merger_leading_edge_weights_pos P' z).2 F hF p hp).2
  obtain ⟨hpos₀, _, _, _, hcount₀⟩ := leading_reduced_pencil_kernel Q β hβ hR₀ D P b
  have hcount₀' : R₀.count 0 = k₀ := by
    simpa only [R₀, k₀, ne_eq, ite_not] using hcount₀
  have hnonneg₀ : ∀ x ∈ R₀, 0 ≤ x := splitting_pencil_roots_nonneg S₀ m₀ hpos₀ hm₀
  have hprefix₀ : List.ofFn (fun k => v k 0) = List.replicate k₀ 0 ++ lead.sort := by
    rw [hv₀, sort_eq_replicate_zero_append_of_nonneg R₀ hnonneg₀, hcount₀', hlead]
  have hprefix (t : Spectral.Noise) :
      List.ofFn (r t) = List.replicate k₀ 0 ++
        (positiveReducedRoots A D t (κ t) P b (hR t D)).sort := by
    obtain ⟨_, _, _, hnonneg, hcount, _⟩ := exact_reduced_root_count A B κ hκ hR t D P b
    change _ = _ ++ ((exactReducedRoots A D t (κ t) P b (hR t D)).filter (0 < ·)).sort
    rw [hr, ← show exactReducedRoots A D t (κ t) P b (hR t D) =
      (Spectral.pencilPolynomial (S t) (m t)).roots from rfl,
      sort_eq_replicate_zero_append_of_nonneg _ hnonneg, hcount]
  refine ⟨fun t i => r t (idx i), fun i => v (idx i), ?_, ?_, fun i => he (idx i), ?_, ?_⟩
  · intro t _
    rw [Fin.ofFn_drop_eq_drop_ofFn k₀ (r t), hprefix t]
    exact List.drop_left' (List.length_replicate ..)
  · rw [Fin.ofFn_drop_eq_drop_ofFn k₀ (fun i => v i 0), hprefix₀]
    exact List.drop_left' (List.length_replicate ..)
  · intro i j hij hzero
    refine splitting_first_coeff_le (he (idx i)) (he (idx j)) (fun t => ?_) hzero
    have hsorted : (List.ofFn (r t)).SortedLE := by
      rw [hr]
      exact (Multiset.pairwise_sort _ _).sortedLE
    exact hsorted.monotone (show idx i ≤ idx j from Nat.add_le_add_left hij k₀)
  · intro J _ _ μ hμ V hV B₁ ψ
    let w (z : MergerEdge P) := leadingEdgeWeight z.val * β z.val 1
    have hC₁ : mergerStiffnessCoeff P β 1 = mergerLaplacian P w :=
      (merger_pencil_coefficients Q F hF p hp D P b 1).1
    have hcomp : Vᵀ * (a 1 - μ • diagonal (mCoeff 1)) * V = B₁ := by
      have hdiag : diagonal (mCoeff 1) =
          @diagonal I ℝ (fun i j => Classical.propDecidable (i = j)) _ (mCoeff 1) :=
        congrArg (fun dec => @diagonal I ℝ dec _ (mCoeff 1)) (Subsingleton.elim _ _)
      simp only [a, ite_eq_right one_ne_zero, B₁, firstSplitting,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.transpose_mul, Matrix.mul_assoc, C₁]
      exact congrArg (fun M =>
        Vᵀ * (T₀ᵀ * (mergerStiffnessCoeff P β 1 * (T₀ * V))) -
          μ • (Vᵀ * (M * V))) hdiag
    have hsymm : (mergerStiffnessCoeff P β 1).IsSymm :=
      hC₁.symm ▸ (merger_stiffness_form P (MergerEndpoints.canonical P) w).1
    refine ⟨?_, ?_, ?_⟩
    · change B₁ᵀ = B₁
      simp only [B₁, firstSplitting, transpose_sub, transpose_smul, transpose_mul,
        transpose_transpose, diagonal_transpose, hsymm.eq, Matrix.mul_assoc]
    · intro ends i j
      have hedge := (merger_stiffness_form P ends w).2.1 (fun k => ψ k i) (fun k => ψ k j)
      simp only [B₁, firstSplitting, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      · rw [Matrix.mul_assoc, Matrix.mul_apply, hC₁]
        exact hedge
      · congr 1
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.transpose_apply, diagonal_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
    · intro τ
      have hμ₀ : μ ∈ R₀ ∧ 0 < μ := Multiset.mem_filter.mp (hlead ▸ hμ)
      have hV' : IsPencilEigenbasis (a 0) (mCoeff 0) μ V := by
        simpa only [a, ite_eq_left rfl, mCoeff, m₀] using hV
      have hsorted := hfirst (by decide) μ (show μ ∈
        (Spectral.pencilPolynomial (a 0) (mCoeff 0)).roots by
          simpa only [a, ite_eq_left rfl, mCoeff, R₀, m₀] using hμ₀.1) J V hV'
      rw [hcomp] at hsorted
      -- Removing the zero prefix preserves every group with positive leading value.
      have hremoved : ((List.ofFn v).take k₀).filter (fun c => c 0 = μ) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc h
        have hmem := List.mem_map_of_mem (f := fun c : ℕ → ℝ => c 0) hc
        rw [List.map_take, List.map_ofFn, Function.comp_def, hprefix₀,
          List.take_left' (List.length_replicate ..)] at hmem
        exact hμ₀.2.ne' ((of_decide_eq_true h).symm.trans (List.eq_of_mem_replicate hmem))
      have hkeep : ((List.ofFn v).drop k₀).filter (fun c => c 0 = μ) =
          (List.ofFn v).filter (fun c => c 0 = μ) := by
        conv_rhs => rw [← List.take_append_drop k₀ (List.ofFn v)]
        rw [List.filter_append, hremoved, List.nil_append]
      rw [Fin.ofFn_drop_eq_drop_ofFn k₀ v]
      have htest : (fun c : ℕ → ℝ => decide (c 0 = μ ∧ c 1 = τ)) =
          (fun c => decide (c 1 = τ) && decide (c 0 = μ)) := by
        funext c
        rw [Bool.decide_and, Bool.and_comm]
      rw [htest, ← List.filter_filter, hkeep]
      have hc := congrArg (List.count τ) hsorted
      let roots := (Spectral.pencilPolynomial B₁ (fun _ => 1)).roots
      have hcount : (roots.sort (· ≤ ·)).count τ = roots.count τ := by
        rw [← Multiset.coe_count, Multiset.sort_eq]
      change _ = roots.count τ
      rw [← hcount, ← hc, List.count_eq_length_filter, List.filter_map, List.length_map]
      rfl

open Classical in
-- The relay invertibility hypothesis supplies the exact pencils in the splitting argument.
set_option linter.unusedVariables false in
/-- The first splitting spectrum of each leading root is independent of its eigenbasis. -/
theorem merger_splitting_basis_independence {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z);
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    let C := fun (ε : Spectral.Noise) (P : Merger U) => normalizedMergerStiffness P ε (κ ε)
    ∀ (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((C ε P).submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∀ (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det),
    ∃ (V : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P)
        (μ : ↥(leadingReducedRoots D P b β Q (hR₀ D P b)).toFinset),
        Matrix (ActiveChild D P b) (Fin ((leadingReducedRoots D P b β Q
          (hR₀ D P b)).count μ.val)) ℝ),
    ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
    let S₀ := reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let m₀ := fun v : ActiveChild D P b => childMassCoeff P v.val Q 0
    let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let lead : Multiset ℝ := leadingReducedRoots D P b β Q (hR₀ D P b)
    ∀ μ : ↥lead.toFinset, IsPencilEigenbasis S₀ m₀ μ.val (V D P b μ) ∧
      ∀ W : Matrix (ActiveChild D P b) (Fin (lead.count μ.val)) ℝ,
        IsPencilEigenbasis S₀ m₀ μ.val W →
        (Spectral.pencilPolynomial (firstSplitting T₀ (mergerStiffnessCoeff P β 1)
          (fun v => childMassCoeff P v.val Q 1) μ.val W) (fun _ => 1)).roots =
        (Spectral.pencilPolynomial (firstSplitting T₀ (mergerStiffnessCoeff P β 1)
          (fun v => childMassCoeff P v.val Q 1) μ.val (V D P b μ)) (fun _ => 1)).roots := by
  intro β C hR hR₀
  have hβ (P : Merger U) (z : MergerEdge P) : 0 < leadingEdgeWeight z.val * β z.val 0 :=
    ((merger_leading_edge_weights_pos P z).2 F hF p hp).2
  have hbases := leading_reduced_eigenbases Q β hβ hR₀
  refine ⟨fun D P b μ => Classical.choose (hbases D P b μ), ?_⟩
  obtain ⟨_, _, _, hsplit⟩ := merger_group_first_splitting A B κ hκ Q F hF p hp hR hR₀
  intro D P b S₀ m₀ T₀ lead μ
  have hV := Classical.choose_spec (hbases D P b μ)
  refine ⟨hV, fun W hW => Multiset.ext' fun τ => ?_⟩
  obtain ⟨_, _, _, _, _, _, hcount⟩ := hsplit D P b
  have hμ : μ.val ∈ lead := Multiset.mem_toFinset.mp μ.property
  exact ((hcount _ μ.val hμ W hW).2.2 τ).symm.trans
    ((hcount _ μ.val hμ _ hV).2.2 τ)

open Classical in
/-- The first compression at a common depth is the sum of the group splittings at `μ`. -/
theorem common_depth_first_compression {d : ℕ} {U : MorsePotential d}
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (β : SeparatingSaddle U → ℕ → ℝ)
    (hβ : ∀ (P : Merger U) (z : MergerEdge P), 0 < leadingEdgeWeight z.val * β z.val 0)
    (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (D : Pins U) (ps : Finset (Merger U)) (s : ℝ) (μ : ℝ) (hμ : 0 < μ) :
    let S := fun g : ↥(depthGroups D ps s) => reducedStiffness D g.val.1.val g.val.2
      (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2)
    let m := fun (i : DepthCoordinate D ps s) => childMassCoeff i.1.val.1.val i.2.val Q 0
    let lead := fun g : ↥(depthGroups D ps s) => leadingReducedRoots D g.val.1.val g.val.2 β Q
      (hR₀ D g.val.1.val g.val.2)
    let T := fun g : ↥(depthGroups D ps s) => harmonicExtension D g.val.1.val g.val.2
      (mergerStiffnessCoeff g.val.1.val β 0) (hR₀ D g.val.1.val g.val.2)
    let S₁ := blockDiagonal' fun g : ↥(depthGroups D ps s) =>
      (T g)ᵀ * mergerStiffnessCoeff g.val.1.val β 1 * T g
    let M₁ := activeMassCoeff D
    let K := blockDiagonal' S
    let B₁ := S₁ - μ • blockDiagonal' (fun g : ↥(depthGroups D ps s) => M₁ g.val.1.val g.val.2 Q 1)
    ∃ (V : ∀ g : ↥(depthGroups D ps s),
        Matrix (ActiveChild D g.val.1.val g.val.2) (Fin ((lead g).count μ)) ℝ),
      (∀ g, IsPencilEigenbasis (S g) (fun v => childMassCoeff g.val.1.val v.val Q 0) μ (V g)) ∧
      ∀ W : ∀ g : ↥(depthGroups D ps s),
          Matrix (ActiveChild D g.val.1.val g.val.2) (Fin ((lead g).count μ)) ℝ,
        (∀ g, IsPencilEigenbasis (S g) (fun v => childMassCoeff g.val.1.val v.val Q 0) μ (W g)) →
        let X := blockDiagonal' W
        let split := fun g : ↥(depthGroups D ps s) => firstSplitting (T g)
          (mergerStiffnessCoeff g.val.1.val β 1) (fun v => childMassCoeff g.val.1.val v.val Q 1)
          μ (W g)
        IsPencilEigenbasis K m μ X ∧
          (∀ x : DepthCoordinate D ps s → ℝ, K *ᵥ x = μ • (diagonal m *ᵥ x) ↔
            ∀ g, S g *ᵥ (fun v => x ⟨g, v⟩) =
              μ • (diagonal (fun v => childMassCoeff g.val.1.val v.val Q 0) *ᵥ
                (fun v => x ⟨g, v⟩))) ∧
          Xᵀ * B₁ * X = blockDiagonal' split ∧
          (Spectral.pencilPolynomial (Xᵀ * B₁ * X) (fun _ => 1)).roots =
            (depthGroups D ps s).attach.val.bind
              (fun g => (Spectral.pencilPolynomial (split g) (fun _ => 1)).roots) := by
  intro S m lead T S₁ M₁ K B₁
  let G := ↥(depthGroups D ps s)
  let I (g : G) := ActiveChild D g.val.1.val g.val.2
  let J (g : G) := Fin ((lead g).count μ)
  let m₀ (g : G) (v : I g) := childMassCoeff g.val.1.val v.val Q 0
  have hexists (g : G) : ∃ V : Matrix (I g) (J g) ℝ, IsPencilEigenbasis (S g) (m₀ g) μ V := by
    by_cases hmem : μ ∈ lead g
    · exact leading_reduced_eigenbases Q β hβ hR₀ D g.val.1.val g.val.2
        ⟨μ, Multiset.mem_toFinset.mpr hmem⟩
    -- If the positive value is absent, the shifted pencil is invertible.
    have hcount : (lead g).count μ = 0 := Multiset.count_eq_zero_of_notMem hmem
    have : IsEmpty (J g) := by
      change IsEmpty (Fin ((lead g).count μ))
      rw [hcount]
      infer_instance
    obtain ⟨hpos, _, _, hm, _⟩ := leading_reduced_pencil_kernel Q β hβ hR₀ D g.val.1.val g.val.2
    let p := Spectral.pencilPolynomial (S g) (m₀ g)
    obtain ⟨ν, _, _, _, _, hpoly, hdet, _⟩ :=
      Spectral.pencil_determinant_factorization (S g) (m₀ g)
        (isHermitian_iff_isSymm.mp hpos.isHermitian) hm
    change p = _ at hpoly
    have hp : p ≠ 0 := by
      rw [hpoly]
      refine mul_ne_zero (Polynomial.C_ne_zero.mpr ?_) (Finset.prod_ne_zero_iff.mpr ?_)
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'
      · intro j _
        rw [← neg_sub, neg_ne_zero]
        exact Polynomial.X_sub_C_ne_zero _
    have hshift : (S g - μ • diagonal (m₀ g)).det ≠ 0 := by
      intro hz
      apply hmem
      change μ ∈ p.roots.filter (0 < ·)
      refine Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hp).mpr ?_, hμ⟩
      change p.eval μ = 0
      rw [hpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      exact (hdet μ).symm.trans hz
    refine ⟨0, Matrix.ext fun j _ => isEmptyElim j, fun j => isEmptyElim j, ?_⟩
    intro x hx
    have hzero : (S g - μ • diagonal (m₀ g)) *ᵥ x = 0 := by
      rw [sub_mulVec, smul_mulVec, hx, sub_self]
    rw [eq_zero_of_mulVec_eq_zero hshift hzero]
    exact Submodule.zero_mem _
  choose V hV using hexists
  refine ⟨V, hV, ?_⟩
  intro W hW X split
  have block_mulVec {A H : G → Type} [∀ g, Fintype (H g)]
      (F : ∀ g, Matrix (A g) (H g) ℝ) (x : (Σ g, H g) → ℝ) (g : G) (i : A g) :
      (blockDiagonal' F *ᵥ x) ⟨g, i⟩ = (F g *ᵥ (fun j => x ⟨g, j⟩)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single g]
    · simp only [blockDiagonal'_apply_eq]
    · intro k _ hkg
      simp only [blockDiagonal'_apply_ne F _ _ hkg.symm, zero_mul, Finset.sum_const_zero]
    · exact fun hg => (hg (Finset.mem_univ _)).elim
  have hmass : blockDiagonal' (fun g => diagonal (m₀ g)) = diagonal m :=
    blockDiagonal'_diagonal m₀
  have hblock (x : DepthCoordinate D ps s → ℝ) :
      K *ᵥ x = μ • (diagonal m *ᵥ x) ↔ ∀ g,
        S g *ᵥ (fun i => x ⟨g, i⟩) = μ • (diagonal (m₀ g) *ᵥ (fun i => x ⟨g, i⟩)) := by
    change blockDiagonal' S *ᵥ x = μ • (diagonal m *ᵥ x) ↔ _
    rw [← hmass]
    constructor
    · intro hx g
      funext i
      simpa only [Pi.smul_apply, block_mulVec] using congrFun hx ⟨g, i⟩
    · intro hx
      funext ⟨g, i⟩
      simpa only [Pi.smul_apply, block_mulVec] using congrFun (hx g) i
  have hbasis : IsPencilEigenbasis K m μ X := by
    refine ⟨?_, ?_, ?_⟩
    · change (blockDiagonal' W)ᵀ * diagonal m * blockDiagonal' W = 1
      rw [← hmass, blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul,
        ← blockDiagonal'_one]
      exact congrArg blockDiagonal' (funext fun g => (hW g).1)
    · have hcols (g : G) : S g * W g = μ • (diagonal (m₀ g) * W g) := by
        ext i j
        simpa only [Matrix.mul_apply, Matrix.smul_apply, mulVec, dotProduct, Pi.smul_apply]
          using congrFun ((hW g).2.1 j) i
      have hcols' : K * X = μ • (diagonal m * X) := by
        change blockDiagonal' S * blockDiagonal' W = μ • (diagonal m * blockDiagonal' W)
        rw [← hmass, ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_smul]
        exact congrArg blockDiagonal' (funext hcols)
      intro j
      funext i
      simpa only [Matrix.mul_apply, Matrix.smul_apply, mulVec, dotProduct, Pi.smul_apply]
        using congrArg (fun M => M i j) hcols'
    · intro x hx
      -- Assemble the coefficient vectors of the local basis expansions.
      have hlocal (g : G) : ∃ c : J g → ℝ, W g *ᵥ c = fun i => x ⟨g, i⟩ := by
        have hs := (hW g).2.2 _ ((hblock x).mp hx g)
        change (fun i => x ⟨g, i⟩) ∈ Submodule.span ℝ (Set.range (W g).col) at hs
        rw [← Matrix.range_mulVecLin] at hs
        exact hs
      choose c hc using hlocal
      change x ∈ Submodule.span ℝ (Set.range X.col)
      rw [← Matrix.range_mulVecLin]
      refine ⟨fun j : Sigma J => c j.1 j.2, ?_⟩
      change blockDiagonal' W *ᵥ (fun j : Sigma J => c j.1 j.2) = x
      funext ⟨g, i⟩
      rw [block_mulVec]
      exact congrFun (hc g) i
  have hcomp : Xᵀ * B₁ * X = blockDiagonal' split := by
    let A₁ (g : G) : Matrix (I g) (I g) ℝ :=
      (T g)ᵀ * mergerStiffnessCoeff g.val.1.val β 1 * T g
    let mass₁ (g : G) : Matrix (I g) (I g) ℝ := M₁ g.val.1.val g.val.2 Q 1
    change (blockDiagonal' W)ᵀ *
        (blockDiagonal' A₁ - μ • blockDiagonal' mass₁) * blockDiagonal' W = _
    rw [blockDiagonal'_transpose, ← blockDiagonal'_smul, ← blockDiagonal'_sub,
      ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    congr 1
    funext g
    have hdiag : mass₁ g =
        @diagonal (I g) ℝ (fun i j => Classical.propDecidable (i = j)) _
          (fun v => childMassCoeff g.val.1.val v.val Q 1) :=
      congrArg (fun dec => @diagonal (I g) ℝ dec _
        (fun v => childMassCoeff g.val.1.val v.val Q 1)) (Subsingleton.elim _ _)
    change (W g)ᵀ * (A₁ g - μ • mass₁ g) * W g = split g
    simp only [split, A₁, hdiag, firstSplitting, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, transpose_mul, Matrix.mul_assoc]
    rfl
  refine ⟨hbasis, hblock, hcomp, ?_⟩
  have hsplit (g : G) : (split g).IsSymm := by
    have hC : (mergerStiffnessCoeff g.val.1.val β 1).IsSymm :=
      (merger_stiffness_form g.val.1.val (MergerEndpoints.canonical g.val.1.val)
        (fun z => leadingEdgeWeight z.val * β z.val 1)).1
    change (split g)ᵀ = split g
    simp only [split, firstSplitting, transpose_sub, transpose_smul, transpose_mul,
      transpose_transpose, diagonal_transpose, hC.eq, Matrix.mul_assoc]
  rw [hcomp]
  have huniv : (Finset.univ : Finset G) = (depthGroups D ps s).attach := Finset.univ_eq_attach _
  rw [← huniv]
  exact (direct_sum_pencil_roots J split (fun _ _ => 1) hsplit (fun _ _ => zero_lt_one)).2.2

end EyringKramer.Multiwell.Hierarchy

end
