/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleGeometry
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import EyringKramer.Multiwell.Hierarchy.Foundations.Coordinates
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Correctors.Algebra.Recursion
import EyringKramer.Coefficients.CorrectedField
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Lib.Gaussian.Wick
import EyringKramer.Frozen.Thm.Multiwell.FirstLocalCoefficients
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.LocalSaddleConductanceExistsUnique
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.SaddleBoxRealization
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExpansion
import EyringKramer.Frozen.Thm.Multiwell.SaddleCorrectionSpectral
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ModifiedPotential
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Realization
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.RealizedFrame
import EyringKramer.Coefficients.LaplaceCorrection
import EyringKramer.Correctors.Algebra.Eigenbasis

/-! # Saddle corrector recursion and Gaussian coefficient formulas -/

public section

namespace EyringKramer.Multiwell.Hierarchy

-- The corrector coefficients depend on the axis, eigenvalue magnitude, precision and Taylor jet.
set_option linter.unusedVariables false in
/-- Every frame at a realized saddle has the original signed geometry and Taylor jets. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_saddle_corrector_data_fields
    {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) {V : MorsePotential d}
    {L : CommonHeight V} (a : HeightSaddle L) (hpos : a.val = z.val)
    (he : a.axis = (saddleGeometry z).1) (hl : a.lam = (saddleGeometry z).2.1)
    (hS : a.precision = (saddleGeometry z).2.2)
    (hj : jet V.U V.smooth a.val = jet U.U U.smooth z.val) :
    ∀ F : SaddleFrame a, F.data.e = (saddleGeometry z).1 ∧
      F.data.lam = (saddleGeometry z).2.1 ∧ F.data.S = (saddleGeometry z).2.2 ∧
      F.data.P = jet U.U U.smooth z.val := by
  intro F
  exact ⟨he, hl, hS, hj⟩

/-- Realized saddle data preserve every corrector sequence and its Gaussian coefficients. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.corrector_coefficients_eq_of_realized_data
    {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) {V : MorsePotential d}
    {L : CommonHeight V} (a : HeightSaddle L) (hpos : a.val = z.val)
    (ha_axis : a.axis = (saddleGeometry z).1)
    (ha_lam : a.lam = (saddleGeometry z).2.1)
    (ha_prec : a.precision = (saddleGeometry z).2.2)
    (hj : jet V.U V.smooth a.val = jet U.U U.smooth z.val) (C : CorrectorData d)
    (he : C.e = (saddleGeometry z).1) (hl : C.lam = (saddleGeometry z).2.1)
    (hS : C.S = (saddleGeometry z).2.2) (hP : C.P = jet U.U U.smooth z.val)
    (F : SaddleFrame a) :
    F.data = C ∧ ∀ p : ℕ → MvPolynomial (Fin d) ℝ,
      (IsCorrectorSeq F.data p ↔ IsCorrectorSeq C p) ∧
      ∀ (hp : IsCorrectorSeq C p) (hFp : IsCorrectorSeq F.data p) (k : ℕ),
        capCoeff F.data p hFp k = capCoeff C p hp k ∧
        capCoeff F.data p hFp k = gaussMean C.S C.posDef
          (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            weightPoly C.P (2 * k - i - j) *
              ∑ l, correctorField C p i l * correctorField C p j l) := by
  obtain ⟨hFe, hFl, hFS, hFP⟩ :=
    realized_saddle_corrector_data_fields z a hpos ha_axis ha_lam ha_prec hj F
  have hdata : F.data = C := by
    cases hframe : F.data
    rw [hframe] at hFe hFl hFS hFP
    cases C
    congr 1
    · exact hFl.trans hl.symm
    · exact hFe.trans he.symm
    · exact hFS.trans hS.symm
    · exact hFP.trans hP.symm
  refine ⟨hdata, ?_⟩
  rw [hdata]
  exact fun _ => ⟨Iff.rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Frames at the same realized saddle give the same first coefficient and Gaussian correction. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.first_coefficient_frames_agree
    {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) {V : MorsePotential d}
    {L : CommonHeight V} (a : HeightSaddle L) (hpos : a.val = z.val)
    (ha_axis : a.axis = (saddleGeometry z).1)
    (ha_lam : a.lam = (saddleGeometry z).2.1)
    (ha_prec : a.precision = (saddleGeometry z).2.2)
    (hj : jet V.U V.smooth a.val = jet U.U U.smooth z.val) (C : CorrectorData d)
    (he : C.e = (saddleGeometry z).1) (hl : C.lam = (saddleGeometry z).2.1)
    (hS : C.S = (saddleGeometry z).2.2) (hP : C.P = jet U.U U.smooth z.val)
    (F₁ F₂ : SaddleFrame a) :
    F₁ = F₂ ∧ F₁.data = C ∧ F₂.data = C ∧ ∀ p : ℕ → MvPolynomial (Fin d) ℝ,
      (IsCorrectorSeq F₁.data p ↔ IsCorrectorSeq C p) ∧
      (IsCorrectorSeq F₂.data p ↔ IsCorrectorSeq C p) ∧
      ∀ (hp : IsCorrectorSeq C p) (h₁ : IsCorrectorSeq F₁.data p)
        (h₂ : IsCorrectorSeq F₂.data p),
        capCoeff F₁.data p h₁ 1 = capCoeff C p hp 1 ∧
        capCoeff F₂.data p h₂ 1 = capCoeff C p hp 1 ∧
        saddleCorrection F₁ p h₁ = gaussMean C.S C.posDef
          ((∑ i, MvPolynomial.C (C.e i) * MvPolynomial.pderiv i (C.P 3)) * (-p 1)) ∧
        saddleCorrection F₂ p h₂ = gaussMean C.S C.posDef
          ((∑ i, MvPolynomial.C (C.e i) * MvPolynomial.pderiv i (C.P 3)) * (-p 1)) := by
  obtain ⟨hdata, htransport⟩ :=
    corrector_coefficients_eq_of_realized_data z a hpos ha_axis ha_lam ha_prec hj C he hl hS hP F₁
  refine ⟨Subsingleton.elim F₁ F₂, hdata, hdata, ?_⟩
  intro p
  obtain ⟨hseq, hcoeff⟩ := htransport p
  refine ⟨hseq, hseq, ?_⟩
  intro hp h₁ h₂
  have hcap := (hcoeff hp h₁ 1).1
  have hcorrection := congrArg (fun D : CorrectorData d =>
    gaussMean D.S D.posDef
      ((∑ i, MvPolynomial.C (D.e i) * MvPolynomial.pderiv i (D.P 3)) * (-p 1))) hdata
  exact ⟨hcap, hcap, hcorrection, hcorrection⟩

/-- The saddle corrector recursion admits an arbitrary zeroth polynomial and determines every
positive-index polynomial uniquely. -/
theorem saddle_corrector_recursion {d : ℕ} (C : CorrectorData d) :
    ∀ p₀ : MvPolynomial (Fin d) ℝ, ∃ p : ℕ → MvPolynomial (Fin d) ℝ,
      p 0 = p₀ ∧ IsCorrectorSeq C p ∧ ∀ q : ℕ → MvPolynomial (Fin d) ℝ,
        IsCorrectorSeq C q → ∀ k ≥ 1, q k = p k := by
  intro p₀
  obtain ⟨p, hp, hunique⟩ :=
    (EyringKramer.ouOperator_triangular_existsUnique_correctorSeq C).2.2
  have hpositive (k : ℕ) (hk : 0 < k) : Function.update p 0 p₀ k = p k :=
    Function.update_of_ne (Nat.ne_of_gt hk) _ _
  refine ⟨Function.update p 0 p₀, Function.update_self 0 p₀ p, ?_, ?_⟩
  · intro k hk
    rw [hpositive k hk, hp k hk]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpositive (k - j) (Nat.sub_pos_of_lt (Finset.mem_Ico.mp hj).2)]
  · intro q hq k hk
    exact (hunique q hq k hk).trans (hpositive k hk).symm

/-- The saddle coefficients are Gaussian moments of the weighted corrector convolution,
with zeroth coefficient one. -/
theorem saddle_coefficients_normal_moments {d : ℕ} (C : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq C p) :
    capCoeff C p hp 0 = 1 ∧ ∀ k : ℕ,
      capCoeff C p hp k = gaussMean C.S C.posDef
        (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          weightPoly C.P (2 * k - i - j) *
            ∑ l, correctorField C p i l * correctorField C p j l) := by
  refine ⟨?_, fun _ => rfl⟩
  have hfield (l : Fin d) : correctorField C p 0 l = MvPolynomial.C (C.e l) := rfl
  simp only [capCoeff, Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero,
    (weightPoly_first_five C.P).1, hfield, C.sum_axis_mul_self, one_mul,
    ← gaussMeanLinear_apply, gaussMeanLinear_one]

open Set Matrix
open scoped RealInnerProductSpace Topology

/-- A realized box and its original box have equal attained conductance at every noise. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.realized_box_attained_conductance_eq
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    {V : MorsePotential d} {L : CommonHeight V} (a : HeightSaddle L) (N' : SaddleBox a)
    (hd : N'.domain = N.domain)
    (hp : EyringKramer.Multiwell.LocalSaddle.lifting N' =
      (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)))
    (hagree : EqOn V.U U.U (closure N.domain))
    (κ : Spectral.Noise → ℝ) (hκ : ∀ ε, ∃ q, IsLocalSaddleConductance N ε q (κ ε))
    (κ' : Spectral.Noise → ℝ) (hκ' : ∀ ε, IsSaddleConductance N' ε (κ' ε)) :
    ∀ ε, κ' ε = κ ε := by
  intro ε
  obtain ⟨q, hq⟩ := hκ ε
  obtain ⟨q', hq'⟩ :=
    (realized_saddle_box_attainment_iff N a N' hd hp hagree ε (κ' ε)).mpr (hκ' ε)
  obtain ⟨_, _, _, _, _, _, _, hunique⟩ := localSaddleConductance_existsUnique N ε
  exact (hunique q' (κ' ε) hq').1.trans (hunique q (κ ε) hq).1.symm

-- The quantified field identities match the corrector data to the saddle geometry and jet.
set_option linter.unusedVariables false in
/-- The attained conductance of the original saddle box has its all-orders expansion. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.original_saddle_conductance_expansion
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (s : SeparatingSaddle U) :
    let z := separatingSaddlePoint s;
    let N := B.boxes s;
    ∀ (C : CorrectorData d) (he : C.e = (saddleGeometry z).1)
      (hl : C.lam = (saddleGeometry z).2.1) (hS : C.S = (saddleGeometry z).2.2)
      (hP : C.P = jet U.U U.smooth z.val) (κ : Spectral.Noise → ℝ)
      (hκ : ∀ ε, ∃ q, IsLocalSaddleConductance N ε q (κ ε))
      (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq C p) (K : ℕ),
      ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧
        ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        |normalizedEdgeWeight d (U.U s.val) ε (κ ε) -
          ∑ j ∈ Finset.range (K + 1), (ε : ℝ) ^ j *
            (((2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry (z)).2.1 /
              (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth (z).val).det|)) *
                capCoeff (C) (p) (hp) j)| ≤ M * (ε : ℝ) ^ (K + 1) := by
  intro z N C he hl hS hP κ hκ p hp K
  let H : {H : ℝ // ∃ x, IsSeparatingSaddle U x ∧ U.U x = H} :=
    ⟨U.U s.val, s.val, s.property, rfl⟩
  obtain ⟨V, L, A', _, _, hH, _, hagree, _, _, _, hhess, _, hboxes⟩ :=
    saddleBoxRealization B H
  obtain ⟨hsub, havoid, a, N', F₀, hpos, haxis, hlam, hprec, hF₀jet, _, _, hd, _,
    hprofile, _, _⟩ := hboxes s rfl
  obtain ⟨F, κ', hκ', hseries⟩ := EyringKramer.Multiwell.saddleConductance_expansion N' A'
    (fun m => hd.symm ▸ havoid m)
  have hjet : jet V.U V.smooth a.val = jet U.U U.smooth z.val := hF₀jet
  have hseq := (corrector_coefficients_eq_of_realized_data z a hpos haxis hlam hprec hjet
    C he hl hS hP F).2 p
  have hp' : IsCorrectorSeq F.data p := hseq.1.mpr hp
  have hCoeff (j : ℕ) : capCoeff F.data p hp' j = capCoeff C p hp j :=
    (hseq.2 hp hp' j).1
  have hlift : LocalSaddle.lifting N' = (fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)) := by
    funext x
    exact (LocalSaddle.lifting_apply N' x).trans (hprofile x)
  have hκEq := realized_box_attained_conductance_eq N a N' hd hlift (hagree.mono hsub)
    κ hκ κ' hκ'
  have hLeading : saddleLeading a = (2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry z).2.1 /
      (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|) := by
    rw [saddleLeading, hlam, hpos, hhess s.val z.property.1]
    rfl
  have hheight : L.H = U.U s.val := hH
  obtain ⟨M, η, hη, hBound⟩ := hseries p hp' K
  refine ⟨max M 1, min η 1, lt_max_of_lt_right zero_lt_one, lt_min hη zero_lt_one,
    min_le_right _ _, fun ε hε => ?_⟩
  rw [← hκEq ε, normalizedEdgeWeight_eq_div, ← hheight, ← hLeading]
  simp_rw [mul_rotate' ((ε : ℝ) ^ _), ← Finset.mul_sum]
  have hrem := hBound ε (hε.trans (min_le_left _ _))
  simp only [hCoeff] at hrem
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ε.property.1.le _))

-- The statement identifies the geometry and Taylor jet at each original saddle.
set_option linter.unusedVariables false in
/-- The first saddle coefficient in the original geometry, in every precision eigenbasis. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.original_saddle_first_coefficient_spectral
    {d : ℕ} {U : MorsePotential d} {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (s : SeparatingSaddle U) :
    let z := separatingSaddlePoint s
    ∀ (C : CorrectorData d) (he : C.e = (saddleGeometry z).1)
      (hl : C.lam = (saddleGeometry z).2.1) (hS : C.S = (saddleGeometry z).2.2)
      (hP : C.P = jet U.U U.smooth z.val),
    let g := saddleGeometry z
    let Basis := OrthonormalBasis (Fin d) ℝ (Spectral.Point d)
    let IsBasis := fun (w : Basis) (γ : Fin d → ℝ) =>
      ∀ i, g.2.2 *ᵥ WithLp.ofLp (w i) = γ i • WithLp.ofLp (w i)
    (∃ (w : Basis) (γ : Fin d → ℝ), IsBasis w γ ∧ ∀ i, 0 < γ i) ∧
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq C p),
      ∀ (w : Basis) (γ : Fin d → ℝ), IsBasis w γ → (∀ i, 0 < γ i) ∧
      let Fij : Fin d → Fin d → ℝ := fun i j =>
        (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![g.1, w i, w j]
      let f₀ := ∑ i, Fij i i / γ i
      let R := f₀ ^ 2 / g.2.1 +
        (∑ i, 2 * Fij i i ^ 2 / (γ i ^ 2 * (g.2.1 + 2 * γ i))) +
        (∑ i, ∑ j, if i < j then
          4 * Fij i j ^ 2 / (γ i * γ j * (g.2.1 + γ i + γ j)) else 0)
      0 ≤ R ∧ capCoeff C p hp 1 = laplaceTerm U.U U.smooth z.val g.2.2⁻¹ - R := by
  classical
  intro z C he hl hS hP g Basis IsBasis
  have hpositive (w : Basis) (γ : Fin d → ℝ) (hw : IsBasis w γ) : ∀ i, 0 < γ i :=
    C.eigenvalues_pos w γ (by simpa only [hS] using hw)
  constructor
  · obtain ⟨w, γ, hw, hγ⟩ := exists_orthonormal_eigenbasis_of_posDef C.posDef
    exact ⟨w, γ, by simpa only [hS] using hw, hγ⟩
  · intro p hp w γ hw
    have hγ := hpositive w γ hw
    refine ⟨hγ, ?_⟩
    dsimp only
    let H : {H : ℝ // ∃ z, IsSeparatingSaddle U z ∧ U.U z = H} :=
      ⟨U.U s.val, s.val, s.property, rfl⟩
    obtain ⟨V, L, W, K, hH, hW, hboxes, hagree, _, _, hcrit, hhess⟩ :=
      exists_modified_common_height B H
    have hsub : closure (B.boxes s).domain ⊆ W := by
      intro x hx
      apply hboxes
      exact mem_iUnion.mpr ⟨⟨s, rfl⟩, hx⟩
    obtain ⟨a, F, hpos, ha, hlam, hprec, hjet, _⟩ :=
      exists_realized_saddle_frame (B.boxes s) L hH W hW hsub hagree
    obtain ⟨A', _, _, _⟩ :=
      exists_fresh_minimum_balls_avoiding_boxes B H L hH hcrit hhess
    obtain ⟨F₁, hfirst⟩ := (EyringKramer.Multiwell.first_local_coefficients A').2 a
    obtain ⟨F₂, _, hspectral⟩ := EyringKramer.Multiwell.saddleCorrection_eq_spectral a
    have hj : jet V.U V.smooth a.val = jet U.U U.smooth z.val := hjet
    obtain ⟨hframes, _, _, hseq⟩ :=
      first_coefficient_frames_agree z a hpos ha hlam hprec hj C he hl hS hP F₁ F₂
    have hp₁ : IsCorrectorSeq F₁.data p := ((hseq p).1).mpr hp
    have hp₂ : IsCorrectorSeq F₂.data p := ((hseq p).2.1).mpr hp
    have hcoeff := hfirst p hp₁
    have hspec := hspectral p hp₂ w γ (by simpa only [hprec] using hw)
    have hlamPos : 0 < g.2.1 := hl ▸ C.lam_pos
    have hcenter := (B.boxes s).center_mem_domain
    have hnear := hagree.eventuallyEq_of_mem (hW.mem_nhds (hsub (subset_closure hcenter)))
    have hD : iteratedFDeriv ℝ 3 V.U a.val = iteratedFDeriv ℝ 3 U.U z.val := by
      rw [hpos]
      exact (hnear.iteratedFDeriv ℝ 3).eq_of_nhds
    have hG : laplaceTerm V.U V.smooth a.val a.precision⁻¹ =
        laplaceTerm U.U U.smooth z.val g.2.2⁻¹ := by
      rw [← gaussMean_first_weight_eq_laplaceTerm V.U V.smooth a.val a.precision F.posDef]
      simp only [hj, hprec]
      exact gaussMean_first_weight_eq_laplaceTerm U.U U.smooth z.val g.2.2
        (hprec ▸ F.posDef)
    rw [hframes] at hcoeff
    rw [hG, hspec] at hcoeff
    simp only [ha, hlam, hD] at hcoeff
    constructor
    · apply add_nonneg
      · apply add_nonneg
        · exact div_nonneg (sq_nonneg _) hlamPos.le
        · apply Finset.sum_nonneg
          intro i _
          exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_pos (sq_pos_of_pos (hγ i))
              (add_pos hlamPos (mul_pos (by norm_num) (hγ i)))).le
      · apply Finset.sum_nonneg
        intro i _
        apply Finset.sum_nonneg
        intro j _
        split_ifs
        · exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_pos (mul_pos (hγ i) (hγ j)) (add_pos (add_pos hlamPos (hγ i)) (hγ j))).le
        · exact le_rfl
    · exact ((hseq p).2.2 hp hp₁ hp₂).1.symm.trans hcoeff

end EyringKramer.Multiwell.Hierarchy
