/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Network.GroupCoordinateSpace
import EyringKramer.Multiwell.Hierarchy.Network.LeafPencils
import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Spectral.Local.Objects

/-! # Exact mass-orthonormal group coordinates and their physical pencil roots -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The positive group space has mass-orthonormal coordinates, with the exact physical
pencil obtained by the thermal ratio of the merger and bottom scales. -/
theorem exact_group_coordinates {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (D : Pins U) (P : Merger U) (b : Bottom D P)
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (hκ : ∀ z, 0 < κ z) :
    let X := ExactGroupSpace A D P b ε
    let I := Fin (Module.finrank ℝ X)
    let m := (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)
    let S := reducedStiffness D P b (normalizedMergerStiffness P ε κ) (hR P b)
    let W := Matrix.diagonal (fun v => Real.sqrt (m v))
    (groundChildren D P b = ∅ →
      (∀ x ∈ X, (fun v => (S *ᵥ x) v / m v) ∈ X) ∧
        (fun x => W *ᵥ x) '' (↑X : Set (ActiveChild D P b → ℝ)) =
          {y | dotProduct (fun v => Real.sqrt (m v)) y = 0}) ∧
      ∃ (e : (I → ℝ) ≃ₗ[ℝ] X) (C : Matrix I I ℝ), C.IsSymm ∧
        (∀ x y : I → ℝ,
          (∑ v, m v * (e x).val v * (e y).val v) = dotProduct x y) ∧
        (∀ x : I → ℝ,
          groupMass A D P b ε (e x).val = thermalScale d b.val ε * dotProduct x x ∧
          groupEnergy D P b ε κ (hR P b) (e x).val =
            thermalScale d P.val.1 ε * dotProduct x (C *ᵥ x)) ∧
        (Spectral.pencilPolynomial (thermalScale d P.val.1 ε • C)
          (fun _ => thermalScale d b.val ε)).roots =
          (positiveReducedRoots A D ε κ P b hR).map
            (fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν) := by
  intro X I m S W
  let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ z.val)
  have hw (z : MergerEdge P) : 0 < w z := by
    dsimp only [w]
    rw [normalizedEdgeWeight_eq_div]
    exact div_pos (hκ z.val) (Spectral.energy_scale_pos d P.val.1 ε)
  have hReduced : S.PosSemidef ∧ (∀ x, S *ᵥ x = 0 ↔
      if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0) :=
    reduced_stiffness_kernel D P b w hw (hR P b)
  obtain ⟨hS, hkernel⟩ := hReduced
  have hm (v : ActiveChild D P b) : 0 < m v :=
    ((positive_exact_group_masses A P).2 D b v ε).2
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  constructor
  · intro hG
    have hone : S *ᵥ (fun _ => 1) = 0 := (hkernel _).mpr (by
      rw [ite_eq_left hG]
      exact ⟨1, fun _ => rfl⟩)
    exact exact_group_complement D P b ε κ hR m hm hsymm hG hone
  · obtain ⟨e, C, hC, horth, henergy, hroots⟩ := exact_group_scaled_coordinate_basis
      D P b m hm S hS hkernel (thermalScale d P.val.1 ε) (thermalScale d b.val ε)
      (Spectral.energy_scale_pos d P.val.1 ε) (Spectral.energy_scale_pos d b.val ε)
    have hratio : thermalScale d P.val.1 ε / thermalScale d b.val ε =
        Real.exp (-(P.val.1 - b.val) / ε) := by
      dsimp only [thermalScale]
      rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne', ← Real.exp_sub]
      congr 1
      ring
    refine ⟨e, C, hC, horth, fun x => ?_, ?_⟩
    · obtain ⟨hmass, hform⟩ := (exact_group_space_forms A D P b ε κ hR).2 (e x)
      constructor
      · rw [hmass]
        congr 1
        simpa only [pow_two, ← mul_assoc] using horth x x
      · exact hform.trans (congrArg (fun t => thermalScale d P.val.1 ε * t) (henergy x))
    · simp only [hratio] at hroots
      exact hroots

open Classical in
/-- The positive normalized roots have uniform bounds and their group eigenspace multiplicities. -/
theorem positive_group_spectrum_bounds {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ l C δ : ℝ, 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        ∀ (P : Merger U) (b : Bottom D P),
          let R := positiveReducedRoots A D ε (κ ε) P b (hR ε D)
          let X := ExactGroupSpace A D P b ε
          let M := Matrix.diagonal (fun v : ActiveChild D P b =>
            normalizedChildMass A P b v.val ε)
          let S := reducedStiffness D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b)
          R.card = Module.finrank ℝ X ∧ (∀ ν ∈ R, l ≤ ν ∧ ν ≤ C) ∧
            ∀ ν : ℝ, 0 < ν →
              R.count ν =
                Module.finrank ℝ ↥(X ⊓ LinearMap.ker (S.mulVecLin - ν • M.mulVecLin)) := by
  obtain ⟨a, K, δ, ha, hK, hδ, hδ₁, hbounds⟩ := exact_group_form_bounds A B κ hκ hR ends
  refine ⟨a / K, K / a, δ, div_pos ha hK, div_pos hK ha, hδ, hδ₁, ?_⟩
  intro D ε hεδ P b R X M S
  have hb : 0 < thermalScale d b.val ε := Spectral.energy_scale_pos d b.val ε
  have hP : 0 < thermalScale d P.val.1 ε := Spectral.energy_scale_pos d P.val.1 ε
  obtain ⟨_, _, C, hC, _, _, hroots⟩ :=
    exact_group_coordinates A D P b ε (κ ε) (hR ε D) (fun z => (hκ ε z).2)
  have hcard := (symmetric_pencil_roots (thermalScale d P.val.1 ε • C)
    (fun _ => thermalScale d b.val ε) (hC.smul _) (fun _ => hb)).2.1
  rw [hroots, Multiset.card_map, Fintype.card_fin] at hcard
  have hfilter : R = (exactReducedRoots A D ε (κ ε) P b (hR ε D)).filter (0 < ·) :=
    positiveReducedRoots_eq_filter A D ε (κ ε) P b (hR ε D)
  have hcount (ν : ℝ) (hν : 0 < ν) :
      R.count ν =
        Module.finrank ℝ ↥(X ⊓ LinearMap.ker (S.mulVecLin - ν • M.mulVecLin)) := by
    rw [hfilter, Multiset.count_filter_of_pos hν]
    exact (exact_reduced_root_count A B κ hκ hR ε D P b).2.2.2.2.2 ν hν
  refine ⟨hcard, ?_, hcount⟩
  intro ν hν
  have hνpos : 0 < ν := (Multiset.mem_filter.mp (hfilter ▸ hν)).2
  have hdim := Multiset.count_pos.mpr hν
  rw [hcount ν hνpos] at hdim
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  let x : X := ⟨y.val, y.property.1⟩
  let n := ∑ v, x.val v ^ 2
  have hn : 0 < n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e => hy (Subtype.ext e))
    exact Finset.sum_pos' (fun v _ => sq_nonneg (x.val v))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let m := ∑ v, normalizedChildMass A P b v.val ε * x.val v ^ 2
  have heig : S *ᵥ x.val = ν • (M *ᵥ x.val) := by
    have hyker : y.val ∈ LinearMap.ker (S.mulVecLin - ν • M.mulVecLin) := y.property.2
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, mulVecLin_apply,
      sub_eq_zero] using hyker
  have hdot : dotProduct x.val (M *ᵥ x.val) = m := by
    apply Finset.sum_congr rfl
    intro v _
    rw [show (M *ᵥ x.val) v = _ from mulVec_diagonal _ _ _]
    ring
  obtain ⟨hmass, henergy⟩ := (exact_group_space_forms A D P b ε (κ ε) (hR ε D)).2 x
  change groupMass A D P b ε x.val = thermalScale d b.val ε * m at hmass
  change groupEnergy D P b ε (κ ε) (hR ε D P b) x.val =
    thermalScale d P.val.1 ε * dotProduct x.val (S *ᵥ x.val) at henergy
  rw [heig, dotProduct_smul, hdot, smul_eq_mul] at henergy
  obtain ⟨_, hmlo, hmhi, helo, hehi⟩ := hbounds D ε hεδ P b x
  rw [hmass, mul_comm a (thermalScale d b.val ε), mul_assoc,
    mul_le_mul_iff_of_pos_left hb] at hmlo
  rw [hmass, mul_comm K (thermalScale d b.val ε), mul_assoc,
    mul_le_mul_iff_of_pos_left hb] at hmhi
  rw [henergy, mul_comm a (thermalScale d P.val.1 ε), mul_assoc,
    mul_le_mul_iff_of_pos_left hP] at helo
  rw [henergy, mul_comm K (thermalScale d P.val.1 ε), mul_assoc,
    mul_le_mul_iff_of_pos_left hP] at hehi
  constructor
  · apply (div_le_iff₀ hK).2
    apply (mul_le_mul_iff_of_pos_right hn).mp
    exact helo.trans ((mul_le_mul_of_nonneg_left hmhi hνpos.le).trans_eq
      (mul_assoc _ _ _).symm)
  · apply (le_div_iff₀ ha).2
    apply (mul_le_mul_iff_of_pos_right hn).mp
    rw [mul_assoc ν a n]
    exact (mul_le_mul_of_nonneg_left hmlo hνpos.le).trans hehi

open Classical in
/-- The optional zero-stiffness block contributes a separate determinant factor. -/
private theorem group_sum_pencil_factor {ι Z : Type*} [Fintype ι] [Fintype Z]
    (T : Matrix ι ι ℝ) (m : ι → ℝ) (a : ℝ) :
    Spectral.pencilPolynomial (fromBlocks T 0 0 (0 : Matrix Z Z ℝ))
      (Sum.elim m (fun _ => a)) =
      Spectral.pencilPolynomial T m * Spectral.pencilPolynomial
        (0 : Matrix Z Z ℝ) (fun _ => a) := by
  simp only [Spectral.pencilPolynomial]
  rw [← det_fromBlocks_zero₂₁ _ 0 _]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.diagonal_apply]

open Classical in
/-- The finite group sum has a block pencil with the pooled physical roots and min–max slots. -/
theorem group_sum_pencil_coordinates {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (D : Pins U) (ε : Spectral.Noise) :
    let X := GroupSum A D ps ε
    let I := (Σ i : GroupIndex D ps, Fin (Module.finrank ℝ
      (ExactGroupSpace A D i.1.val i.2 ε))) ⊕ Fin (zeroSlot D)
    let m : I → ℝ := Sum.elim (fun i => thermalScale d i.1.2.val ε)
      (fun _ => ∑ v : Minimum U, minimumBallMass A v ε)
    let block : I → Option (GroupIndex D ps) := Sum.elim (fun i => some i.1) (fun _ => none)
    let L := List.replicate (zeroSlot D) (0 : ℝ) ++
      ((taggedPositiveRoots A D ε (κ ε) ps (hR ε D)).map
        (fun p => Real.exp (-p.1 / ε) * p.2)).sort
    ∃ (e : (I → ℝ) ≃ₗ[ℝ] X) (C : Matrix I I ℝ), C.IsSymm ∧ (∀ i, 0 < m i) ∧
      (∀ i j, block i ≠ block j → C i j = 0) ∧
      (∀ i : Fin (zeroSlot D), ∀ j, C (.inr i) j = 0) ∧
      (∀ x : I → ℝ, sumGroupMass A D ps ε (e x) = ∑ i, m i * x i ^ 2) ∧
      (∀ x : I → ℝ,
        sumGroupEnergy A D ps ε (κ ε) (hR ε D) (e x) = dotProduct x (C *ᵥ x)) ∧
      (Spectral.pencilPolynomial C m).roots.sort = L ∧ L.length = Fintype.card I ∧
      ∀ k : Fin L.length, Spectral.pencilMinmax C m (k.val + 1) = L.get k := by
  intro X I m block L
  let J := GroupIndex D ps
  let K (i : J) := Fin (Module.finrank ℝ (ExactGroupSpace A D i.1.val i.2 ε))
  let Z := Fin (zeroSlot D)
  have hgroup (i : J) :=
    (exact_group_coordinates A D i.1.val i.2 ε (κ ε) (hR ε D) (fun z => (hκ ε z).2)).2
  choose eGroup CGroup hCGroup horth hforms hroots using hgroup
  let S (i : J) : Matrix (K i) (K i) ℝ := thermalScale d i.1.val.val.1 ε • CGroup i
  let s (i : J) (_ : K i) := thermalScale d i.2.val ε
  let a := ∑ v : Minimum U, minimumBallMass A v ε
  let T := Matrix.blockDiagonal' S
  let C : Matrix I I ℝ := Matrix.fromBlocks T 0 0 (0 : Matrix Z Z ℝ)
  let e : (I → ℝ) ≃ₗ[ℝ] X :=
    (LinearEquiv.sumArrowLequivProdArrow (Sigma K) Z ℝ ℝ).trans
      (((LinearEquiv.piCurry ℝ (fun _ _ => ℝ)).trans
        (LinearEquiv.piCongrRight eGroup)).prodCongr (LinearEquiv.refl ℝ (Z → ℝ)))
  have he (x : I → ℝ) (i : J) : (e x).1 i = eGroup i (fun j => x (.inl ⟨i, j⟩)) := rfl
  have he₀ (x : I → ℝ) (j : Z) : (e x).2 j = x (.inr j) := rfl
  have hS (i : J) : (S i).IsSymm := (hCGroup i).smul _
  have hT : T.IsSymm := by
    change (blockDiagonal' S)ᵀ = blockDiagonal' S
    rw [blockDiagonal'_transpose]
    exact congrArg blockDiagonal' (funext fun i => hS i)
  have hC : C.IsSymm := by
    change (fromBlocks T 0 0 (0 : Matrix Z Z ℝ))ᵀ = _
    simp only [C, fromBlocks_transpose, transpose_zero, hT.eq]
  have hs (i : J) (j : K i) : 0 < s i j := Spectral.energy_scale_pos d i.2.val ε
  have ha : 0 < a := by
    obtain ⟨v, _⟩ := exists_global_minimum U
    exact Finset.sum_pos (fun w _ => (minimum_ball_volume_mass_pos A w ε).2)
      ⟨v, Finset.mem_univ _⟩
  have hm (i : I) : 0 < m i := by
    rcases i with ⟨i, j⟩ | j
    · exact hs i j
    · exact ha
  have hzero (i : Z) (j : I) : C (.inr i) j = 0 := by
    cases j <;> rfl
  refine ⟨e, C, hC, hm, ?_, hzero, ?_, ?_, ?_⟩
  · rintro (⟨i, k⟩ | k)
    · rintro (⟨j, l⟩ | l) hij
      · exact blockDiagonal'_apply_ne S k l (fun h => hij (congrArg some h))
      · rfl
    · exact fun j _ => hzero k j
  · intro x
    rw [sumGroupMass]
    conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [he, (hforms i _).1, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_two]; rfl
    · exact Finset.sum_congr rfl fun j _ => by
        rw [he₀, scalarLeafMass, mul_comm]
        rfl
  · intro x
    have hmul (i : J) (j : K i) :
        (T *ᵥ (x ∘ Sum.inl)) ⟨i, j⟩ = (S i *ᵥ (fun k => x (.inl ⟨i, k⟩))) j := by
      simp only [T, mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp only [blockDiagonal'_apply_eq, Function.comp_apply]
      · intro l _ hli
        simp only [blockDiagonal'_apply_ne S _ _ (Ne.symm hli), zero_mul,
          Finset.sum_const_zero]
      · exact fun hi => (hi (Finset.mem_univ _)).elim
    rw [sumGroupEnergy, show C = fromBlocks T 0 0 (0 : Matrix Z Z ℝ) from rfl,
      fromBlocks_mulVec, dotProduct_block]
    simp only [zero_mulVec, add_zero, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, dotProduct_zero']
    conv_rhs => rw [dotProduct, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    let v : K i → ℝ := fun j => x (.inl ⟨i, j⟩)
    rw [he, (hforms i _).2]
    change thermalScale d i.1.val.val.1 ε • dotProduct v (CGroup i *ᵥ v) = _
    rw [← dotProduct_smul, ← smul_mulVec]
    change dotProduct v (S i *ᵥ v) = _
    rw [dotProduct]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun y => v j * y) (hmul i j).symm
  · let mp (i : Sigma K) := s i.1 i.2
    let q := Spectral.pencilPolynomial T mp
    let q₀ := Spectral.pencilPolynomial (0 : Matrix Z Z ℝ) (fun _ => a)
    let R := (taggedPositiveRoots A D ε (κ ε) ps (hR ε D)).map
      (fun p => Real.exp (-p.1 / ε) * p.2)
    obtain ⟨hnz, hprod, hq⟩ := direct_sum_pencil_roots K S s hS hs
    have hpool : q.roots = R := by
      dsimp only [R]
      rw [show q.roots = _ from hq]
      erw [taggedPositiveRoots_eq_bind]
      have hidx : (Finset.univ : Finset J).val =
          ps.val.attach.bind (fun P => (availableBottoms D P).attach.val.map
            (fun b => ⟨P, b⟩)) := rfl
      rw [hidx]
      simp only [Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map,
        Function.comp_def]
      have hattach := Multiset.attach_bind_coe ps.val
        (fun P => (availableBottoms D P).attach.val.bind
          (fun b => (positiveReducedRoots A D ε (κ ε) P b (hR ε D)).map
            (fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν)))
      erw [← hattach]
      exact Multiset.bind_congr fun P _ => Multiset.bind_congr fun b _ => hroots ⟨P, b⟩
    have hscalar : q₀ = (-(Polynomial.X * Polynomial.C a)) ^ zeroSlot D := by
      simp only [q₀, Spectral.pencilPolynomial, Matrix.map_zero, Polynomial.C_0,
        zero_sub, ← diagonal_smul, diagonal_neg, det_diagonal, Pi.smul_apply,
        smul_eq_mul, Finset.prod_const, Finset.card_univ, Z, Fintype.card_fin]
    have hfactor : Spectral.pencilPolynomial C m = q * q₀ :=
      group_sum_pencil_factor (Z := Z) T mp a
    have hq₀ : q₀.roots = Multiset.replicate (zeroSlot D) 0 := by
      rw [hscalar, Polynomial.roots_pow]
      simp only [Polynomial.roots_neg, Polynomial.roots_mul
        (mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr ha.ne')),
        Polynomial.roots_X, Polynomial.roots_C, add_zero, Multiset.nsmul_singleton]
    have hfull : (Spectral.pencilPolynomial C m).roots =
        Multiset.replicate (zeroSlot D) 0 + R := by
      rw [hfactor, Polynomial.roots_mul, hpool, hq₀, add_comm]
      rw [show q = _ from hprod, hscalar]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hnz i)
        (pow_ne_zero _ (neg_ne_zero.mpr
          (mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr ha.ne'))))
    have hsort : (Spectral.pencilPolynomial C m).roots.sort = L := by
      rw [hfull, show L = List.replicate (zeroSlot D) 0 ++ R.sort from rfl]
      apply sort_replicate_zero_add
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hy
      exact (mul_pos (Real.exp_pos _)
        (snd_pos_of_mem_taggedPositiveRoots A D ε (κ ε) ps (hR ε D) hp)).le
    obtain ⟨hcard, hminmax⟩ := Spectral.courant_fischer_minmax C m hC hm
    have hlen : L.length = Fintype.card I := by
      rw [← hsort, Multiset.length_sort, hcard]
    refine ⟨hsort, hlen, fun k => ?_⟩
    have hk := (hminmax (Fin.cast hlen k)).symm
    simp only [Spectral.pencilEigenvalue, List.get_eq_getElem, Fin.val_cast] at hk
    simpa only [List.get_eq_getElem] using hk.trans (getElem_congr_coll hsort)

end EyringKramer.Multiwell.Hierarchy

end
