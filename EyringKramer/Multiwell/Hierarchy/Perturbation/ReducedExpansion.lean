module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.HarmonicExtension
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleGeometry
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Perturbation.JetCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix

import EyringKramer.Multiwell.Hierarchy.Geometry.MinimumBalls
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.Expansion
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Mass.Expansion
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import EyringKramer.Multiwell.Hierarchy.Perturbation.ReducedPencilKernel
import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import EyringKramer.Multiwell.Spectral.Network.PencilRoots
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Local coefficients of the reduced merger pencils -/

set_option autoImplicit false

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- Leading normalized conductance from the canonical saddle geometry. -/
def leadingEdgeWeight (z : SeparatingSaddle U) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry (separatingSaddlePoint z)).2.1 /
    (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)

/-- Merger stiffness coefficient from the saddle conductance coefficients. -/
def mergerStiffnessCoeff (P : Merger U) (β : SeparatingSaddle U → ℕ → ℝ)
    (j : ℕ) : Matrix (Child P) (Child P) ℝ :=
  mergerLaplacian P fun z => leadingEdgeWeight z.val * β z.val j

/-- Coefficient matrix of active mass at the common bottom of the active children. -/
def activeMassCoeff (D : Pins U) (P : Merger U) (b : Bottom D P)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef) (j : ℕ) :
    Matrix (ActiveChild D P b) (ActiveChild D P b) ℝ :=
  Matrix.diagonal fun v => childMassCoeff P v.val Q j

open Classical in
/-- The merger pencil coefficients are the edge Laplacian and the active mass diagonal. -/
theorem merger_pencil_coefficients {d : ℕ} {U : MorsePotential d}
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z))
    (D : Pins U) (P : Merger U) (b : Bottom D P) (j : ℕ) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    mergerStiffnessCoeff P β j =
        mergerLaplacian P (fun z => leadingEdgeWeight z.val * β z.val j) ∧
      activeMassCoeff D P b Q j =
        diagonal (fun v : ActiveChild D P b => childMassCoeff P v.val Q j) := by
  have _ := hF
  exact ⟨rfl, rfl⟩

open Classical in
-- The frame identification certifies the data used to form the normalized conductance coefficients.
set_option linter.unusedVariables false in
/-- Every original merger edge has positive leading weight and normalized zeroth coefficient. -/
theorem merger_leading_edge_weights_pos {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    ∀ z : MergerEdge P, 0 < leadingEdgeWeight z.val ∧
      ∀ (F : SeparatingSaddle U → CorrectorData d)
        (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z);
          (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
            (F z).P = jet U.U U.smooth z.val)
        (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z, IsCorrectorSeq (F z) (p z)),
        let β := fun z j => capCoeff (F z) (p z) (hp z) j;
        β z.val 0 = 1 ∧ 0 < leadingEdgeWeight z.val * β z.val 0 := by
  intro z
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hlam := (saddle_geometry_spec (separatingSaddlePoint z.val)).2.1
  have hdet : 0 < |(hessianMatrix U.U U.smooth z.val.val).det| :=
    abs_pos.mpr (U.morse z.val.val (separatingSaddlePoint z.val).property.1)
  have hweight : 0 < leadingEdgeWeight z.val :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hpi _) hlam)
      (mul_pos hpi (Real.sqrt_pos.mpr hdet))
  refine ⟨hweight, ?_⟩
  intro F hF p hp
  have _ := hF
  have hzero := (saddle_coefficients_normal_moments (F z.val) (p z.val) (hp z.val)).1
  refine ⟨hzero, ?_⟩
  change 0 < leadingEdgeWeight z.val * capCoeff (F z.val) (p z.val) (hp z.val) 0
  rw [hzero, mul_one]
  exact hweight

open Classical in
/-- The leading relay block is positive definite, with determinant one on the empty carrier. -/
theorem leading_relay_block_posDef {d : ℕ} {U : MorsePotential d}
    (β : SeparatingSaddle U → ℕ → ℝ)
    (hβ : ∀ (P : Merger U) (z : MergerEdge P), 0 < leadingEdgeWeight z.val * β z.val 0) :
    ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      let R := (mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val
      R.PosDef ∧ IsUnit R.det ∧ (IsEmpty (RelayChild D P b) → R.det = 1) := by
  intro D P b R
  have hpos : R.PosDef :=
    relay_block_posDef D P b (fun z => leadingEdgeWeight z.val * β z.val 0) (hβ P)
  refine ⟨hpos, (Matrix.isUnit_iff_isUnit_det R).mp hpos.isUnit, ?_⟩
  intro hEmpty
  let _ := hEmpty
  exact Matrix.det_isEmpty

open Classical in
/-- Positive leading pencil roots on one active carrier, including multiplicity. -/
def leadingReducedRoots (D : Pins U) (P : Merger U) (b : Bottom D P)
    (β : SeparatingSaddle U → ℕ → ℝ)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (hR₀ : IsUnit ((mergerStiffnessCoeff P β 0).submatrix
      (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) : Multiset ℝ :=
  ((Spectral.pencilPolynomial (reducedStiffness D P b (mergerStiffnessCoeff P β 0) hR₀)
    (fun v => childMassCoeff P v.val Q 0)).roots).filter (0 < ·)

open Classical in
-- The root count is stated directly for the reduced pencil polynomial.
set_option linter.unusedVariables false in
/-- The leading reduced pencil has the grounded or constant kernel and its exact zero count. -/
theorem leading_reduced_pencil_kernel {d : ℕ} {U : MorsePotential d}
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (β : SeparatingSaddle U → ℕ → ℝ)
    (hβ : ∀ (P : Merger U) (z : MergerEdge P), 0 < leadingEdgeWeight z.val * β z.val 0)
    (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
    let S₀ := reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let m₀ := fun v : ActiveChild D P b => childMassCoeff P v.val Q 0
    let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let lead : Multiset ℝ := leadingReducedRoots D P b β Q (hR₀ D P b)
    let ground := groundChildren D P b ≠ ∅
    let C₀ := mergerStiffnessCoeff P β 0
    S₀.PosSemidef ∧
      (∀ a : ActiveChild D P b → ℝ,
        (T₀ *ᵥ a) ⬝ᵥ (C₀ *ᵥ (T₀ *ᵥ a)) = a ⬝ᵥ (S₀ *ᵥ a) ∧
        ∀ x : Child P → ℝ, (∀ v : ActiveChild D P b, x v.val = a v) →
          (∀ v ∈ groundChildren D P b, x v = 0) →
          a ⬝ᵥ (S₀ *ᵥ a) ≤ x ⬝ᵥ (C₀ *ᵥ x)) ∧
      (∀ a : ActiveChild D P b → ℝ, S₀ *ᵥ a = 0 ↔
        (if ground then a = 0 else ∃ r : ℝ, ∀ v, a v = r)) ∧
      (∀ v, 0 < m₀ v) ∧
      (Spectral.pencilPolynomial S₀ m₀).roots.count 0 = (if ground then 0 else 1) := by
  intro D P b S₀ m₀ T₀ _lead ground C₀
  let w (z : MergerEdge P) := leadingEdgeWeight z.val * β z.val 0
  obtain ⟨hS, hkernel⟩ := reduced_stiffness_kernel D P b w (hβ P) (hR₀ D P b)
  change ∀ x, S₀ *ᵥ x = 0 ↔
    if groundChildren D P b = ∅ then ∃ t : ℝ, ∀ v, x v = t else x = 0 at hkernel
  have hsymm : S₀.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨A⟩ := exists_minimumBallFamily U
  have hm (v : ActiveChild D P b) : 0 < m₀ v :=
    (child_mass_expansion_at_own_bottom A P v.val Q).1
  refine ⟨hS, ?_, ?_, hm, ?_⟩
  · have hC : C₀.IsSymm := (merger_stiffness_form P (MergerEndpoints.canonical P) w).1
    obtain ⟨_, hmin⟩ := harmonic_extension_minimizes D P b C₀ hC
      (leading_relay_block_posDef β hβ D P b).1
    intro a
    obtain ⟨_, _, _, henergy, hbound⟩ := hmin a
    exact ⟨henergy, fun x hx hg => (hbound x hx hg).1⟩
  · intro a
    simpa only [ground, ne_eq, ite_not] using hkernel a
  · simpa only [ground, ne_eq, ite_not] using
      reduced_pencil_count_zero D P b S₀ m₀ hsymm hm hkernel

open Classical in
-- The eigenspace is expressed on active coordinates. The harmonic extension is not used.
set_option linter.unusedVariables false in
/-- Each positive leading root has a mass-orthonormal eigenbasis of its root multiplicity. -/
theorem leading_reduced_eigenbases {d : ℕ} {U : MorsePotential d}
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (β : SeparatingSaddle U → ℕ → ℝ)
    (hβ : ∀ (P : Merger U) (z : MergerEdge P), 0 < leadingEdgeWeight z.val * β z.val 0)
    (hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
    let S₀ := reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let m₀ := fun v : ActiveChild D P b => childMassCoeff P v.val Q 0
    let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
    let lead : Multiset ℝ := leadingReducedRoots D P b β Q (hR₀ D P b)
    ∀ μ : ↥lead.toFinset, ∃ V : Matrix (ActiveChild D P b) (Fin (lead.count μ.val)) ℝ,
      IsPencilEigenbasis S₀ m₀ μ.val V := by
  intro D P b S₀ m₀ _T₀ lead μ
  obtain ⟨hS, _, _, hm, _⟩ := leading_reduced_pencil_kernel Q β hβ hR₀ D P b
  have hsymm : S₀.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨ν, x, hν, heig, horth, _⟩ := Spectral.generalized_spectral_basis S₀ m₀ hsymm hm
  obtain ⟨hroots, horder⟩ :=
    Spectral.pencil_eigenvalue_eq_of_basis S₀ m₀ hsymm hm ν x hν heig
  let roots := (Spectral.pencilPolynomial S₀ m₀).roots
  have hsort : roots.sort (· ≤ ·) = List.ofFn ν := by
    refine List.ext_getElem (by rw [Multiset.length_sort, List.length_ofFn]; exact hroots) ?_
    intro j _ hj
    rw [List.getElem_ofFn]
    exact horder ⟨j, by simpa only [List.length_ofFn] using hj⟩
  have hmap : roots = Finset.univ.val.map ν := by
    rw [Fin.univ_val_map, ← hsort, Multiset.sort_eq]
  have hμ : 0 < μ.val := by
    have hmem : μ.val ∈ lead := Multiset.mem_toFinset.mp μ.property
    exact (Multiset.mem_filter.mp (show μ.val ∈ roots.filter (0 < ·) from hmem)).2
  have hcount : lead.count μ.val = roots.count μ.val :=
    Multiset.count_filter_of_pos hμ
  let J := {k // ν k = μ.val}
  have hcard : Fintype.card J = lead.count μ.val := by
    rw [hcount, hmap, Fintype.card_subtype, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map]
    simp only [Finset.card, Finset.filter_val, Function.comp_apply, eq_comm]
  let e : Fin (lead.count μ.val) ≃ J := (Fintype.equivFinOfCardEq hcard).symm
  let V : Matrix (ActiveChild D P b) (Fin (lead.count μ.val)) ℝ :=
    Matrix.of fun i j => x (e j).val i
  have hcol j : (fun i => V i j) = x (e j).val := rfl
  have hmass (w : ActiveChild D P b → ℝ) :
      diagonal m₀ *ᵥ w = fun i => m₀ i * w i :=
    funext (mulVec_diagonal m₀ w)
  have heig' {w : ActiveChild D P b → ℝ} {a : ℝ}
      (hw : S₀ *ᵥ w = a • (fun i => m₀ i * w i)) :
      (diagonal (fun i => (m₀ i)⁻¹) * S₀).mulVecLin w = a • w := by
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, hw]
    funext i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_right_comm (m₀ i)⁻¹ a (m₀ i)]
    rw [inv_mul_cancel₀ (hm i).ne', one_mul]
  refine ⟨V, ?_, ?_, ?_⟩
  · change Vᵀ * diagonal m₀ * V = 1
    have hinj : Function.Injective (fun j => (e j).val) :=
      Subtype.val_injective.comp e.injective
    ext j k
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = ∑ i, m₀ i * x (e j).val i * x (e k).val i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.transpose_apply, diagonal_mul, V, Matrix.of_apply,
          ← mul_assoc, mul_comm (x (e j).val i) (m₀ i)]
      _ = _ := by simpa only [hinj.eq_iff] using horth (e j).val (e k).val
  · intro j
    rw [hcol]
    simpa only [hmass, (e j).property] using heig (e j).val
  · intro w hw
    change S₀ *ᵥ w = μ.val • (diagonal m₀ *ᵥ w) at hw
    rw [hmass] at hw
    have hmem := Module.End.mem_eigenspace_iff.mpr
      (heig' hw)
    rw [x.eigenspace_eq_span_image (fun k => heig' (heig k)) μ.val] at hmem
    change w ∈ Submodule.span ℝ (Set.range ((fun j : J => x j.val) ∘ e))
    rw [EquivLike.range_comp, Set.range_comp', Subtype.range_coe_subtype]
    exact hmem

open Filter Asymptotics
open scoped Topology PowerSeries

-- The lower tails of the ordered noise subtype are precisely the allowed windows.
private theorem reduced_noise_tendsto :
    Tendsto (Subtype.val : Spectral.Noise → ℝ) atBot (𝓝 0) := by
  refine tendsto_atBot_isGLB ?_ ?_
  · exact fun _ _ h => h
  rw [Subtype.range_coe]
  exact isGLB_Ioc zero_lt_one

private def reducedSeriesRing : Subring ((Spectral.Noise → ℝ) × ℝ⟦X⟧) where
  carrier := {x | ∀ N : ℕ, (fun t : Spectral.Noise =>
      x.1 t - (PowerSeries.trunc (N + 1) x.2).eval t.val)
        =O[atBot] (fun t => t.val ^ (N + 1))}
  zero_mem' := by
    intro N
    simpa using isBigO_zero (fun t : Spectral.Noise => t.val ^ (N + 1)) atBot
  one_mem' := by
    intro N
    simpa [PowerSeries.trunc_one] using
      isBigO_zero (fun t : Spectral.Noise => t.val ^ (N + 1)) atBot
  add_mem' := fun hx hy N => PowerSeries.isBigO_add_sub_eval_trunc_add (hx N) (hy N)
  neg_mem' := by
    intro x hx N
    exact (hx N).neg_left.congr_left fun t => by simp [sub_eq_add_neg, add_comm]
  mul_mem' := fun hx hy N =>
    PowerSeries.isBigO_mul_sub_eval_trunc_mul reduced_noise_tendsto (hx N) (hy N)

private def reducedSeriesOfBounds (f : Spectral.Noise → ℝ) (a : ℕ → ℝ)
    (h : ∀ N : ℕ, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : Spectral.Noise, t.val ≤ δ →
        |f t - ∑ j ∈ Finset.range (N + 1), t.val ^ j * a j| ≤ K * t.val ^ (N + 1)) :
    reducedSeriesRing := by
  refine ⟨(f, PowerSeries.mk a), fun N => ?_⟩
  obtain ⟨K, δ, _, hδ, hδ₁, hb⟩ := h N
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_le_atBot (⟨δ, hδ, hδ₁⟩ : Spectral.Noise)] with t ht
  simpa only [PowerSeries.eval_trunc, PowerSeries.coeff_mk, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg t.property.1.le _), mul_comm] using! hb t ht

private def reducedSeriesFormal : reducedSeriesRing →+* ℝ⟦X⟧ :=
  (RingHom.snd _ _).comp reducedSeriesRing.subtype

private def reducedSeriesValue (t : Spectral.Noise) : reducedSeriesRing →+* ℝ :=
  (Pi.evalRingHom _ t).comp ((RingHom.fst _ _).comp reducedSeriesRing.subtype)

private def reducedSeriesLeading : reducedSeriesRing →+* ℝ :=
  PowerSeries.constantCoeff.comp reducedSeriesFormal

-- The formal inverse fixes all coefficients. The geometric bound controls the exact
-- inverse multiplying the residual of each truncation, including for empty relay sets.
private theorem reduced_relay_series {I : Type*} [Fintype I] [DecidableEq I]
    (R : Matrix I I reducedSeriesRing)
    (h₀ : IsUnit (R.map reducedSeriesLeading).det)
    (h : ∀ t, IsUnit (R.map (reducedSeriesValue t)).det) :
    ∃ V : Matrix I I reducedSeriesRing,
      V.map reducedSeriesLeading = (R.map reducedSeriesLeading)⁻¹ ∧
      ∀ t, V.map (reducedSeriesValue t) = (R.map (reducedSeriesValue t))⁻¹ := by
  let A := fun t => R.map (reducedSeriesValue t)
  let A₀ := R.map reducedSeriesLeading
  let P := R.map reducedSeriesFormal
  have hp : IsUnit P.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    exact h₀
  have hlim : Tendsto A atBot (𝓝 A₀) := by
    change Tendsto (fun t i j => A t i j) atBot (𝓝 (fun i j => A₀ i j))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have he := (R i j).property 0
    simp only [Nat.zero_add, pow_one, PowerSeries.trunc_one_left, Polynomial.eval_C,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at he
    exact tendsto_sub_nhds_zero_iff.mp (he.trans_tendsto reduced_noise_tendsto)
  let Y := fun t => A₀⁻¹ * A t - 1
  have hy : Tendsto Y atBot (𝓝 0) := by
    simpa only [Matrix.nonsing_inv_mul A₀ h₀, sub_self] using!
      (hlim.const_mul A₀⁻¹).sub_const 1
  have hbound (i k : I) :
      (fun t => (A t)⁻¹ i k) =O[atBot] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound (2 * ‖A₀⁻¹‖) ?_
    have hsmall : ∀ᶠ t in atBot, ‖Y t‖ ≤ 1 / 2 :=
      hy.norm.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [hsmall] with t ht
    obtain ⟨hu, _, hb, _⟩ := matrix_inverse_geometric_remainder (Y t) ht
    have hi : (A t)⁻¹ = (1 + Y t)⁻¹ * A₀⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.mul_assoc, show A₀⁻¹ * A t = 1 + Y t by simp [Y]]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    rw [norm_one, mul_one, hi]
    exact (Matrix.norm_apply_le_l2_opNorm _ _ _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  have he (i j : I) (N : ℕ) :
      (fun t => (A t)⁻¹ i j - (PowerSeries.trunc (N + 1) (P⁻¹ i j)).eval t.val)
        =O[atBot] (fun t => t.val ^ (N + 1)) := by
    let B := fun t : Spectral.Noise =>
      (P⁻¹).map (fun p => (PowerSeries.trunc (N + 1) p).eval t.val)
    have hres (k : I) : (fun t => (A t * B t - 1) k j)
        =O[atBot] (fun t => t.val ^ (N + 1)) := by
      have hh := PowerSeries.isBigO_sum_sub_eval_trunc_sum
        (w := (Subtype.val : Spectral.Noise → ℝ)) (l := atBot) (N := N + 1)
        (F := fun m t => A t k m * B t m j) (P := fun m => P k m * P⁻¹ m j)
        Finset.univ (fun m _ => PowerSeries.isBigO_mul_sub_eval_trunc_mul reduced_noise_tendsto
          (F := fun t => A t k m) (P := P k m) (G := fun t => B t m j) (Q := P⁻¹ m j)
          ((R k m).property N) (by
            simp only [B, Matrix.map_apply, sub_self]
            exact isBigO_zero _ _))
      refine hh.congr_left fun t => ?_
      rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hp, Matrix.sub_apply]
      simp only [Matrix.one_apply]
      split <;> simp [PowerSeries.trunc_one]
    have hs : (fun t => ((A t)⁻¹ * (A t * B t - 1)) i j)
        =O[atBot] (fun t => t.val ^ (N + 1)) := by
      exact IsBigO.fun_sum (s := Finset.univ)
        (A := fun k t => (A t)⁻¹ i k * (A t * B t - 1) k j)
        (fun k _ => ((hbound i k).mul (hres k)).congr_right fun _ => one_mul _)
    refine hs.neg_left.congr_left fun t => ?_
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left _ _ (h t), Matrix.mul_one,
      Matrix.sub_apply, neg_sub]
    rfl
  let V : Matrix I I reducedSeriesRing :=
    Matrix.of fun i j => ⟨(fun t => (A t)⁻¹ i j, P⁻¹ i j), he i j⟩
  refine ⟨V, ?_, fun _ => rfl⟩
  change PowerSeries.constantCoeff.mapMatrix (P⁻¹) = (PowerSeries.constantCoeff.mapMatrix P)⁻¹
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using
    ((Matrix.isUnit_iff_isUnit_det P).2 hp).map_ringInverse
      (PowerSeries.constantCoeff.mapMatrix (m := I))

-- The total algebraic Schur and extension formulas, computed in the series ring.
private theorem reduced_group_series (D : Pins U) (P : Merger U) (b : Bottom D P)
    (C : Matrix (Child P) (Child P) reducedSeriesRing)
    (hR₀ : IsUnit ((C.map reducedSeriesLeading).submatrix
      (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (hR : ∀ t : Spectral.Noise, IsUnit ((C.map (reducedSeriesValue t)).submatrix
      (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∃ (s : Matrix (ActiveChild D P b) (ActiveChild D P b) reducedSeriesRing)
      (τ : Matrix (Child P) (ActiveChild D P b) reducedSeriesRing),
      s.map reducedSeriesLeading = reducedStiffness D P b (C.map reducedSeriesLeading) hR₀ ∧
      τ.map reducedSeriesLeading = harmonicExtension D P b (C.map reducedSeriesLeading) hR₀ ∧
      ∀ t : Spectral.Noise,
        s.map (reducedSeriesValue t) =
          reducedStiffness D P b (C.map (reducedSeriesValue t)) (hR t) ∧
        τ.map (reducedSeriesValue t) =
          harmonicExtension D P b (C.map (reducedSeriesValue t)) (hR t) := by
  classical
  let a : ActiveChild D P b → Child P := Subtype.val
  let r : RelayChild D P b → Child P := Subtype.val
  let R := C.submatrix r r
  obtain ⟨V, hV₀, hV⟩ := reduced_relay_series R hR₀ hR
  let s := C.submatrix a a - C.submatrix a r * V * C.submatrix r a
  let τ : Matrix (Child P) (ActiveChild D P b) reducedSeriesRing :=
    Matrix.of fun v w => if v = w.val then 1
      else if hv : v ∈ relayChildren D P b then -(V * C.submatrix r a) ⟨v, hv⟩ w else 0
  have schur (f : reducedSeriesRing →+* ℝ)
      (hV : V.map f = ((C.map f).submatrix r r)⁻¹)
      (h : IsUnit ((C.map f).submatrix r r).det) :
      s.map f = reducedStiffness D P b (C.map f) h := by
    change f.mapMatrix (C.submatrix a a - C.submatrix a r * V * C.submatrix r a) = _
    rw [map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_mul,
      Matrix.map_mul, hV]
    rfl
  have extension (f : reducedSeriesRing →+* ℝ)
      (hV : V.map f = ((C.map f).submatrix r r)⁻¹)
      (h : IsUnit ((C.map f).submatrix r r).det) :
      τ.map f = harmonicExtension D P b (C.map f) h := by
    have hprod : (V * C.submatrix r a).map f =
        ((C.map f).submatrix r r)⁻¹ * (C.map f).submatrix r a := by
      rw [Matrix.map_mul, hV]
      rfl
    ext v w
    simp only [τ, harmonicExtension, Matrix.map_apply, Matrix.of_apply, Matrix.neg_apply]
    split_ifs <;> simp only [map_one, map_zero, map_neg]
    rename_i hv
    exact congrArg (fun M => -M ⟨v, hv⟩ w) hprod
  exact ⟨s, τ, schur _ hV₀ hR₀, extension _ hV₀ hR₀,
    fun t => ⟨schur _ (hV t) (hR t), extension _ (hV t) (hR t)⟩⟩

private def reducedSeriesCoefficient {I J : Type*}
    (X : Matrix I J reducedSeriesRing) (j : ℕ) : Matrix I J ℝ :=
  X.map fun x => PowerSeries.coeff j (reducedSeriesFormal x)

private def reducedRemainder {I J : Type*} (X : Matrix I J reducedSeriesRing)
    (N : ℕ) (t : Spectral.Noise) : Matrix I J ℝ :=
  X.map (reducedSeriesValue t) -
    ∑ j ∈ Finset.range (N + 1), t.val ^ j • reducedSeriesCoefficient X j

-- Sum the entry remainders along the matrix units in the operator norm.
open Classical in
private theorem reducedRemainder_isBigO {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J reducedSeriesRing) (N : ℕ) :
    reducedRemainder X N =O[atBot] (fun t => t.val ^ (N + 1)) := by
  let R := reducedRemainder X N
  have he (i : I) (j : J) : (fun t => R t i j) =O[atBot] (fun t => t.val ^ (N + 1)) := by
    refine ((X i j).property N).congr_left fun t => ?_
    simp only [R, reducedRemainder, reducedSeriesCoefficient, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, PowerSeries.eval_trunc,
      smul_eq_mul, mul_comm]
    rfl
  have hs (i : I) (j : J) : (fun t => Matrix.single i j (R t i j))
      =O[atBot] (fun t => t.val ^ (N + 1)) :=
    ((Matrix.singleLinearMap ℝ i j (α := ℝ)).toContinuousLinearMap.isBigO_comp _ _).trans
      (he i j)
  refine (IsBigO.fun_sum (s := Finset.univ)
    (A := fun i t => ∑ j, Matrix.single i j (R t i j))
    (fun i _ => IsBigO.fun_sum (s := Finset.univ)
      (A := fun j t => Matrix.single i j (R t i j)) (fun j _ => hs i j))).congr_left ?_
  exact fun t => (Matrix.matrix_eq_sum_single (R t)).symm

private theorem reducedStiffness_symm (D : Pins U) (P : Merger U) (b : Bottom D P)
    (C : Matrix (Child P) (Child P) ℝ) (hC : C.IsSymm)
    (hR : IsUnit (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    (reducedStiffness D P b C hR).IsSymm := by
  let a : ActiveChild D P b → Child P := Subtype.val
  let r : RelayChild D P b → Child P := Subtype.val
  change (C.submatrix a a - C.submatrix a r * (C.submatrix r r)⁻¹ *
    C.submatrix r a).IsSymm
  have hc : (C.submatrix a r)ᵀ = C.submatrix r a := by
    rw [transpose_submatrix, hC.eq]
  rw [← hc]
  exact (hC.submatrix a).sub ((hC.submatrix r).inv.mul_mul_transpose (C.submatrix a r))

private def reducedSeriesConst (x : ℝ) : reducedSeriesRing :=
  ⟨(fun _ => x, PowerSeries.C x), fun N => by
    simpa only [PowerSeries.trunc_C, Polynomial.eval_C, sub_self] using
      isBigO_zero (fun t : Spectral.Noise => t.val ^ (N + 1)) atBot⟩

open Classical in
private def reducedMergerSeries (P : Merger U) (w : MergerEdge P → reducedSeriesRing) :
    Matrix (Child P) (Child P) reducedSeriesRing :=
  Matrix.of fun v u => ∑ z : MergerEdge P,
    w z * reducedSeriesConst (mergerLaplacian P (Pi.single z 1) v u)

private theorem reducedMergerSeries_map (P : Merger U) (w : MergerEdge P → reducedSeriesRing)
    (f : reducedSeriesRing →+ ℝ) (hf : ∀ x a, f (x * reducedSeriesConst a) = f x * a) :
    (reducedMergerSeries P w).map f = mergerLaplacian P (fun z => f (w z)) := by
  classical
  ext v u
  simp only [reducedMergerSeries, Matrix.map_apply, Matrix.of_apply, map_sum, hf]
  rw [mergerLaplacian, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp only [mergerLaplacian, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

-- Lift the normalized edge expansions once for both the Schur and bilinear formulas.
open Classical in
private theorem normalized_merger_stiffness_series {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ z, let geom := saddleGeometry (separatingSaddlePoint z)
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z, IsCorrectorSeq (F z) (p z)) (P : Merger U) :
    let β := fun z j => capCoeff (F z) (p z) (hp z) j
    ∃ X : Matrix (Child P) (Child P) reducedSeriesRing,
      (∀ t, X.map (reducedSeriesValue t) = normalizedMergerStiffness P t (κ t)) ∧
      ∀ j, reducedSeriesCoefficient X j = mergerStiffnessCoeff P β j := by
  intro β
  have hw (z : MergerEdge P) : ∀ N : ℕ,
      ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        |normalizedEdgeWeight d P.val.1 t (κ t z.val) -
          ∑ j ∈ Finset.range (N + 1), t.val ^ j *
            (leadingEdgeWeight z.val * β z.val j)| ≤ K * t.val ^ (N + 1) := by
    intro N
    obtain ⟨K, δ, hK, hδ, hδ₁, hb⟩ :=
      local_series B κ (fun t z => (hκ t z).1) Q F hF p hp N
    have hz : U.U z.val.val = P.val.1 := height_eq_of_mem_merger_edges z.property
    refine ⟨K, δ, hK, hδ, hδ₁, fun t ht => ?_⟩
    simpa only [leadingEdgeWeight, β, hz, separatingSaddlePoint] using (hb t ht).1 z.val
  let w (z : MergerEdge P) :=
    reducedSeriesOfBounds (fun t => normalizedEdgeWeight d P.val.1 t (κ t z.val))
      (fun j => leadingEdgeWeight z.val * β z.val j) (hw z)
  refine ⟨reducedMergerSeries P w, fun t => ?_, fun j => ?_⟩
  · exact reducedMergerSeries_map P w (reducedSeriesValue t).toAddMonoidHom
      (fun x a => map_mul (reducedSeriesValue t) x (reducedSeriesConst a))
  · let f := (PowerSeries.coeff (R := ℝ) j).toAddMonoidHom.comp
      reducedSeriesFormal.toAddMonoidHom
    have hf (x : reducedSeriesRing) (a : ℝ) : f (x * reducedSeriesConst a) = f x * a := by
      change PowerSeries.coeff j (reducedSeriesFormal (x * reducedSeriesConst a)) = _
      rw [map_mul]
      exact PowerSeries.coeff_mul_C j (reducedSeriesFormal x) a
    change (reducedMergerSeries P w).map f = _
    rw [reducedMergerSeries_map P w f hf]
    apply congrArg (mergerLaplacian P)
    funext z
    exact PowerSeries.coeff_mk j (fun k => leadingEdgeWeight z.val * β z.val k)

open Classical in
/-- The exact reduced pencils have consistent all-orders operator-norm expansions. -/
theorem reduced_pencil_expansions {d : ℕ} {U : MorsePotential d}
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
    let S := fun ε (D : Pins U) (P : Merger U) (b : Bottom D P) =>
      reducedStiffness D P b (C ε P) (hR ε D P b)
    let T := fun ε (D : Pins U) (P : Merger U) (b : Bottom D P) =>
      harmonicExtension D P b (C ε P) (hR ε D P b)
    let M := fun ε (D : Pins U) (P : Merger U) (b : Bottom D P) =>
      diagonal (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)
    ∃ (s : (D : Pins U) → (P : Merger U) → (b : Bottom D P) → ℕ →
        Matrix (ActiveChild D P b) (ActiveChild D P b) ℝ)
      (τ : (D : Pins U) → (P : Merger U) → (b : Bottom D P) → ℕ →
        Matrix (Child P) (ActiveChild D P b) ℝ),
      (∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
        s D P b 0 = reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b) ∧
        (s D P b 0).IsSymm ∧
        τ D P b 0 = harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b) ∧
        (∀ v : ActiveChild D P b, 0 < childMassCoeff P v.val Q 0) ∧
        ∀ ε : Spectral.Noise, (S ε D P b).IsSymm ∧
          ∀ v : ActiveChild D P b, 0 < normalizedChildMass A P b v.val ε) ∧
      ∀ N : ℕ, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
        ∀ (D : Pins U) (P : Merger U) (b : Bottom D P) (ε : Spectral.Noise), ε.val ≤ δ →
          ‖S ε D P b - ∑ j ∈ Finset.range (N + 1), ε.val ^ j • s D P b j‖ ≤
            K * ε.val ^ (N + 1) ∧
          ‖T ε D P b - ∑ j ∈ Finset.range (N + 1), ε.val ^ j • τ D P b j‖ ≤
            K * ε.val ^ (N + 1) ∧
          ‖M ε D P b - ∑ j ∈ Finset.range (N + 1), ε.val ^ j • activeMassCoeff D P b Q j‖ ≤
            K * ε.val ^ (N + 1) := by
  classical
  intro β C hR hR₀ S T M
  choose X hX hXcoeff using normalized_merger_stiffness_series A B κ hκ Q F hF p hp
  have hX₀ (P : Merger U) :
      (X P).map reducedSeriesLeading = mergerStiffnessCoeff P β 0 := by
    simpa only [reducedSeriesCoefficient, PowerSeries.coeff_zero_eq_constantCoeff] using!
      hXcoeff P 0
  have hxR (D : Pins U) (P : Merger U) (b : Bottom D P) (t : Spectral.Noise) :
      IsUnit (((X P).map (reducedSeriesValue t)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det := by
    rw [hX]
    exact hR t D P b
  have hxR₀ (D : Pins U) (P : Merger U) (b : Bottom D P) :
      IsUnit (((X P).map reducedSeriesLeading).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det := by
    rw [hX₀]
    exact hR₀ D P b
  choose sX tX hs₀ ht₀ hst using fun (D : Pins U) (P : Merger U) (b : Bottom D P) =>
    reduced_group_series D P b (X P) (hxR₀ D P b) (hxR D P b)
  let s := fun D P b => reducedSeriesCoefficient (sX D P b)
  let τ := fun D P b => reducedSeriesCoefficient (tX D P b)
  have hsval (D : Pins U) (P : Merger U) (b : Bottom D P) (t : Spectral.Noise) :
      (sX D P b).map (reducedSeriesValue t) = S t D P b := by
    simpa only [S, reducedStiffness, hX] using (hst D P b t).1
  have htval (D : Pins U) (P : Merger U) (b : Bottom D P) (t : Spectral.Noise) :
      (tX D P b).map (reducedSeriesValue t) = T t D P b := by
    simpa only [T, harmonicExtension, hX] using (hst D P b t).2
  have hslead (D : Pins U) (P : Merger U) (b : Bottom D P) :
      s D P b 0 = reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b) := by
    simpa only [s, reducedSeriesCoefficient, PowerSeries.coeff_zero_eq_constantCoeff,
      reducedStiffness, hX₀] using! hs₀ D P b
  have htlead (D : Pins U) (P : Merger U) (b : Bottom D P) :
      τ D P b 0 = harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b) := by
    simpa only [τ, reducedSeriesCoefficient, PowerSeries.coeff_zero_eq_constantCoeff,
      harmonicExtension, hX₀] using! ht₀ D P b
  have hlap (P : Merger U) (g : MergerEdge P → ℝ) : (mergerLaplacian P g).IsSymm :=
    (merger_stiffness_form P (MergerEndpoints.canonical P) g).1
  have hm (D : Pins U) (P : Merger U) (b : Bottom D P) (v : ActiveChild D P b) :
      ∀ N : ℕ, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
        ∀ t : Spectral.Noise, t.val ≤ δ →
          |normalizedChildMass A P b v.val t -
            ∑ j ∈ Finset.range (N + 1), t.val ^ j * childMassCoeff P v.val Q j| ≤
              K * t.val ^ (N + 1) := by
    intro N
    obtain ⟨K, δ, hK, hδ, hδ₁, hb⟩ :=
      (child_mass_expansion_at_own_bottom A P v.val Q).2.2 N
    refine ⟨K, δ, hK, hδ, hδ₁, fun t ht => ?_⟩
    have hv : childBottom P v.val = b.val := ((Finset.mem_filter.mp v.property).2).1
    rw [normalizedChildMass_eq_div]
    simpa only [hv] using (hb t ht).1
  let mX (D : Pins U) (P : Merger U) (b : Bottom D P) :=
    diagonal fun v : ActiveChild D P b =>
      reducedSeriesOfBounds (fun t => normalizedChildMass A P b v.val t)
        (fun j => childMassCoeff P v.val Q j) (hm D P b v)
  have hmval (D : Pins U) (P : Merger U) (b : Bottom D P) (t : Spectral.Noise) :
      (mX D P b).map (reducedSeriesValue t) = M t D P b := by
    dsimp only [mX]
    rw [Matrix.diagonal_map (map_zero (reducedSeriesValue t))]
    rfl
  have hmcoeff (D : Pins U) (P : Merger U) (b : Bottom D P) (j : ℕ) :
      reducedSeriesCoefficient (mX D P b) j = activeMassCoeff D P b Q j := by
    rw [(merger_pencil_coefficients Q F hF p hp D P b j).2]
    dsimp only [reducedSeriesCoefficient, mX]
    rw [Matrix.diagonal_map (f := fun x => PowerSeries.coeff j (reducedSeriesFormal x))
      (by simp only [map_zero])]
    congr 1
    funext v
    exact PowerSeries.coeff_mk j (fun k => childMassCoeff P v.val Q k)
  refine ⟨s, τ, ?_, ?_⟩
  · intro D P b
    refine ⟨hslead D P b, ?_, htlead D P b,
      fun v => (child_mass_expansion_at_own_bottom A P v.val Q).1, fun t => ?_⟩
    · rw [hslead]
      exact reducedStiffness_symm D P b _ (hlap P _) _
    · exact ⟨reducedStiffness_symm D P b _ (hlap P _) _,
        fun v => ((positive_exact_group_masses A P).2 D b v t).2⟩
  · intro N
    obtain ⟨_, _, hMergers, _⟩ := finite_separatingLevels_edges_mergers U
    let := hMergers
    let I := Σ D : Pins U, Σ P : Merger U, Bottom D P
    let : Fintype I := Fintype.ofFinite _
    -- The sup norm on the finite family of triples gives one window even if I is empty.
    let errors := fun (t : Spectral.Noise) (i : I) =>
      (reducedRemainder (sX i.1 i.2.1 i.2.2) N t,
       reducedRemainder (tX i.1 i.2.1 i.2.2) N t,
       reducedRemainder (mX i.1 i.2.1 i.2.2) N t)
    have he : errors =O[atBot] (fun t => t.val ^ (N + 1)) := by
      refine isBigO_pi.mpr fun i => ?_
      exact (reducedRemainder_isBigO (sX i.1 i.2.1 i.2.2) N).prod_left
        ((reducedRemainder_isBigO (tX i.1 i.2.1 i.2.2) N).prod_left
          (reducedRemainder_isBigO (mX i.1 i.2.1 i.2.2) N))
    obtain ⟨K, hK, hb⟩ := he.exists_pos
    obtain ⟨δ, hδ⟩ := eventually_atBot.mp hb.bound
    refine ⟨K, δ.val, hK, δ.property.1, δ.property.2, fun D P b t ht => ?_⟩
    have hg := (norm_le_pi_norm (errors t) (⟨D, P, b⟩ : I)).trans (hδ t ht)
    simpa only [errors, Prod.norm_def, max_le_iff, reducedRemainder, hsval, htval, hmval,
      hmcoeff, s, τ, Real.norm_of_nonneg (pow_nonneg t.property.1.le _)] using hg

-- Polarize the harmonic minimum to identify the whole reduced matrix.
open Classical in
private theorem reduced_stiffness_eq_pullback (D : Pins U) (P : Merger U) (b : Bottom D P)
    (C : Matrix (Child P) (Child P) ℝ) (hC : C.IsSymm)
    (hR : IsUnit (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (hpos : (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).PosDef) :
    let T := harmonicExtension D P b C hR
    reducedStiffness D P b C hR = Tᵀ * C * T := by
  intro T
  let S := reducedStiffness D P b C hR
  let Y := Tᵀ * C * T
  obtain ⟨_, hmin⟩ := harmonic_extension_minimizes D P b C hC hpos
  have hquad (x : ActiveChild D P b → ℝ) : x ⬝ᵥ S *ᵥ x = x ⬝ᵥ Y *ᵥ x := by
    change x ⬝ᵥ S *ᵥ x = x ⬝ᵥ (Tᵀ * C * T) *ᵥ x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm (C *ᵥ T *ᵥ x)]
    exact (hmin x).2.2.2.1.symm
  have hS : S.IsSymm := reducedStiffness_symm D P b C hC hR
  have hY : Y.IsSymm := by
    simpa only [transpose_transpose] using hC.mul_mul_transpose Tᵀ
  have hbilin (x y : ActiveChild D P b → ℝ) : x ⬝ᵥ S *ᵥ y = x ⬝ᵥ Y *ᵥ y := by
    have h := hquad (x + y)
    rw [hS.add_dotProduct_mulVec_add, hY.add_dotProduct_mulVec_add, hquad x, hquad y] at h
    linarith only [h]
  ext i j
  simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using
    hbilin (Pi.single i 1) (Pi.single j 1)

-- Read the first jet of a matrix represented in the reduced series ring.
open Classical in
private theorem reduced_series_first_expansion {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J reducedSeriesRing) (f : Spectral.Noise → Matrix I J ℝ)
    (hf : ∀ t, X.map (reducedSeriesValue t) = f t)
    (a₀ a₁ : Matrix I J ℝ) (h₀ : reducedSeriesCoefficient X 0 = a₀)
    (h₁ : reducedSeriesCoefficient X 1 = a₁) :
    HasNoiseExpansion f (fun j => if j = 0 then a₀ else a₁) 1 := by
  let g (t : ℝ) := if ht : t ∈ Set.Ioc (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
  have hg (t : Spectral.Noise) : g t.val = f t := dite_eq_left t.property
  refine ⟨g, hg, (hasOneSidedExpansion_iff_noise _ _ _).mpr ?_⟩
  obtain ⟨K, hK, hb⟩ := (reducedRemainder_isBigO X 1).exists_pos
  obtain ⟨δ, hδ⟩ := eventually_atBot.mp hb.bound
  refine ⟨K, δ.val, hK, δ.property.1, δ.property.2, fun t ht => ?_⟩
  simpa only [reducedRemainder, hf, hg, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, pow_zero, pow_one, one_smul, zero_add, ite_true, ite_false, one_ne_zero,
    h₀, h₁, Real.norm_of_nonneg (pow_nonneg t.property.1.le _)] using hδ t ht

open Classical in
/-- The linear variation of the harmonic extension cancels from the reduced stiffness. -/
theorem reduced_stiffness_first_coefficients {d : ℕ} {U : MorsePotential d}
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
    ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
      let S₀ := reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
      let C₀ := mergerStiffnessCoeff P β 0
      let C₁ := mergerStiffnessCoeff P β 1
      S₀ = T₀ᵀ * C₀ * T₀ ∧ ∃ τ₁ : Matrix (Child P) (ActiveChild D P b) ℝ,
        HasNoiseExpansion (fun ε => harmonicExtension D P b (C ε P) (hR ε D P b))
          (fun j => if j = 0 then T₀ else τ₁) 1 ∧
        (∀ v : Child P, v ∉ relayChildren D P b → ∀ w, τ₁ v w = 0) ∧
        (∀ (v : RelayChild D P b) w, (C₀ * T₀) v.val w = 0) ∧
        τ₁ᵀ * C₀ * T₀ + T₀ᵀ * C₀ * τ₁ = 0 ∧
        HasNoiseExpansion (fun ε => reducedStiffness D P b (C ε P) (hR ε D P b))
          (fun j => if j = 0 then T₀ᵀ * C₀ * T₀ else T₀ᵀ * C₁ * T₀) 1 := by
  classical
  intro β C hR hR₀ D P b T₀ S₀ C₀ C₁
  let T (t : Spectral.Noise) := harmonicExtension D P b (C t P) (hR t D P b)
  let S (t : Spectral.Noise) := reducedStiffness D P b (C t P) (hR t D P b)
  have hlap (g : MergerEdge P → ℝ) : (mergerLaplacian P g).IsSymm :=
    (merger_stiffness_form P (MergerEndpoints.canonical P) g).1
  have hC₀ : C₀.IsSymm := hlap _
  have hpos₀ := (leading_relay_block_posDef β
    (fun P z => ((merger_leading_edge_weights_pos P z).2 F hF p hp).2) D P b).1
  have hS₀ : S₀ = T₀ᵀ * C₀ * T₀ :=
    reduced_stiffness_eq_pullback D P b C₀ hC₀ (hR₀ D P b) hpos₀
  have hS (t : Spectral.Noise) : S t = (T t)ᵀ * C t P * T t :=
    reduced_stiffness_eq_pullback D P b (C t P) (hlap _) (hR t D P b)
      (exact_relay_certificate A B κ hκ t D P b).1
  obtain ⟨_, hrelay⟩ := relay_block_completion D P b C₀ hC₀ hpos₀
  have hrows (v : RelayChild D P b) (w : ActiveChild D P b) : (C₀ * T₀) v.val w = 0 := by
    have h := (hrelay (Pi.single w 1) 0).2 v
    rw [mulVec_mulVec, mulVec_single_one] at h
    exact h
  obtain ⟨_, τ, hlead, hbound⟩ := reduced_pencil_expansions A B κ hκ Q F hF p hp hR hR₀
  let τ₁ := τ D P b 1
  have hτ₀ : τ D P b 0 = T₀ := (hlead D P b).2.2.1
  have hentry (v : Child P) (w : ActiveChild D P b) (N : ℕ) :
      ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
        |T t v w - ∑ j ∈ Finset.range (N + 1), t.val ^ j * τ D P b j v w| ≤
          K * t.val ^ (N + 1) := by
    obtain ⟨K, δ, hK, hδ, hδ₁, hb⟩ := hbound N
    refine ⟨K, δ, hK, hδ, hδ₁, fun t ht => ?_⟩
    simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, T] using
      (norm_apply_le_l2_opNorm (T t - ∑ j ∈ Finset.range (N + 1), t.val ^ j • τ D P b j)
        v w).trans (hb D P b t ht).2.1
  let Y := Matrix.of fun v w => reducedSeriesOfBounds (fun t => T t v w)
    (fun j => τ D P b j v w) (hentry v w)
  have hY (t : Spectral.Noise) : Y.map (reducedSeriesValue t) = T t := rfl
  have hYcoeff (j : ℕ) : reducedSeriesCoefficient Y j = τ D P b j := by
    ext v w
    exact PowerSeries.coeff_mk j (fun k => τ D P b k v w)
  have hT := reduced_series_first_expansion Y T hY T₀ τ₁ ((hYcoeff 0).trans hτ₀) (hYcoeff 1)
  have hsupp (v : Child P) (hv : v ∉ relayChildren D P b) (w : ActiveChild D P b) :
      τ₁ v w = 0 := by
    have hfixed (t : Spectral.Noise) : T t v w = T₀ v w := by
      simp only [T, T₀, harmonicExtension, Matrix.of_apply, dite_eq_right hv]
    obtain ⟨K, δ, hK, hδ, hδ₁, hb⟩ := hentry v w 1
    have he : HasOneSidedExpansion (fun _ => T₀ v w) (fun j => τ D P b j v w) 1 := by
      refine (hasOneSidedExpansion_iff_noise _ _ _).mpr
        ⟨K, δ, hK, hδ, hδ₁, fun t ht => ?_⟩
      simpa only [Real.norm_eq_abs, smul_eq_mul, hfixed] using hb t ht
    have hc : HasOneSidedExpansion (fun _ => T₀ v w)
        (fun j => if j = 0 then T₀ v w else 0) 1 := by
      refine ⟨K, δ, hK, hδ, hδ₁, fun t ht _ => ?_⟩
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
        one_smul, zero_add, ite_true, one_ne_zero, ite_false, smul_zero, add_zero, sub_self,
        norm_zero]
      exact mul_nonneg hK.le (pow_nonneg ht.le _)
    exact (one_sided_coefficients_agree _ _ _ 1 1 he hc 1 (by decide)).trans
      (ite_eq_right one_ne_zero)
  have hleft : τ₁ᵀ * C₀ * T₀ = 0 := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ relayChildren D P b
    · rw [hrows ⟨v, hv⟩ j, mul_zero]
    · rw [Matrix.transpose_apply, hsupp v hv i, zero_mul]
  have hright : T₀ᵀ * C₀ * τ₁ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hC₀.eq, Matrix.mul_assoc]
      using congrArg Matrix.transpose hleft
  refine ⟨hS₀, τ₁, hT, hsupp, hrows, by rw [hleft, hright, add_zero], ?_⟩
  obtain ⟨X, hX, hXcoeff⟩ := normalized_merger_stiffness_series A B κ hκ Q F hF p hp P
  have hmap {I J : Type} (M : Matrix I J reducedSeriesRing) :
      M.map reducedSeriesLeading = reducedSeriesCoefficient M 0 := by
    ext i j
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm
  have hprod {I J H : Type} [Fintype J] (M : Matrix I J reducedSeriesRing)
      (N : Matrix J H reducedSeriesRing) :
      reducedSeriesCoefficient (M * N) 1 =
        reducedSeriesCoefficient M 1 * N.map reducedSeriesLeading +
          M.map reducedSeriesLeading * reducedSeriesCoefficient N 1 := by
    ext i j
    simp only [reducedSeriesCoefficient, Matrix.map_apply, Matrix.mul_apply, map_sum,
      map_mul, PowerSeries.coeff_one_mul, Matrix.add_apply, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  apply reduced_series_first_expansion (Yᵀ * X * Y) S
  · intro t
    rw [Matrix.map_mul, Matrix.map_mul, show Yᵀ.map (reducedSeriesValue t) =
      (Y.map (reducedSeriesValue t))ᵀ from rfl, hY, hX]
    exact (hS t).symm
  · rw [← hmap, Matrix.map_mul, Matrix.map_mul, show Yᵀ.map reducedSeriesLeading =
      (Y.map reducedSeriesLeading)ᵀ from rfl, hmap, hmap, hYcoeff, hτ₀, hXcoeff]
  · rw [hprod, hprod, Matrix.map_mul, Matrix.add_mul]
    rw [show reducedSeriesCoefficient Yᵀ 1 = (reducedSeriesCoefficient Y 1)ᵀ from rfl,
      show Yᵀ.map reducedSeriesLeading = (Y.map reducedSeriesLeading)ᵀ from rfl]
    simp only [hmap, hYcoeff, hXcoeff, hτ₀]
    change τ₁ᵀ * C₀ * T₀ + T₀ᵀ * C₁ * T₀ + T₀ᵀ * C₀ * τ₁ = _
    rw [hleft, hright, zero_add, add_zero]

end EyringKramer.Multiwell.Hierarchy

end
