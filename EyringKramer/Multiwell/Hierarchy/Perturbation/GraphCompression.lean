module

public import EyringKramer.Multiwell.Hierarchy.Perturbation.InvariantGraph
public import Mathlib.Analysis.Matrix.Order
import EyringKramer.Lib.LinearAlgebra.Spectral
import EyringKramer.Multiwell.Hierarchy.Perturbation.SpectralBlocks
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.RingTheory.PowerSeries.Trunc

/-! # Positive normalization of an invariant graph -/

set_option autoImplicit false

@[expose] public noncomputable section

open Asymptotics Filter Matrix

namespace EyringKramer.Multiwell.Hierarchy

open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- The inverse positive square root of the graph inclusion's inner-product matrix. -/
def graphNormalizer {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    (X : Matrix F E ℝ) : Matrix E E ℝ :=
  (CFC.sqrt (1 + Xᵀ * X))⁻¹

/-- The isometry obtained by normalizing the graph inclusion. -/
def graphIsometry {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    (X : Matrix F E ℝ) : Matrix (E ⊕ F) E ℝ :=
  graphInclusion X * graphNormalizer X

private theorem graph_gram_spectrum {E : Type*} [Fintype E] [DecidableEq E]
    {B : Matrix E E ℝ} (hB : 0 ≤ B) :
    spectrum ℝ (1 + B) ⊆ Set.Icc 1 (1 + ‖B‖) := by
  intro y hy
  rw [← map_one (algebraMap ℝ (Matrix E E ℝ)), ← spectrum.vadd_eq] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨le_add_of_nonneg_right (spectrum_nonneg_of_nonneg hB hx),
    add_le_add_right ((Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hx)) 1⟩

private theorem graphNormalizer_spec {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    (X : Matrix F E ℝ) :
    IsUnit (graphNormalizer X).det ∧
      (graphNormalizer X)ᵀ * (1 + Xᵀ * X) * graphNormalizer X = 1 := by
  let B := 1 + Xᵀ * X
  have hB : B.PosDef := PosDef.one.add_posSemidef (by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self X)
  let S := CFC.sqrt B
  have hS : IsUnit S := (CFC.isUnit_sqrt_iff B hB.posSemidef.nonneg).2 hB.isUnit
  have hdet := (isUnit_iff_isUnit_det S).mp hS
  have hSt : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg B).posSemidef.isHermitian
  change IsUnit S⁻¹.det ∧ S⁻¹ᵀ * B * S⁻¹ = 1
  refine ⟨isUnit_nonsing_inv_det _ hdet, ?_⟩
  rw [transpose_nonsing_inv, hSt, ← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  change S⁻¹ * (S * S) * S⁻¹ = 1
  rw [← Matrix.mul_assoc S⁻¹ S S, nonsing_inv_mul _ hdet, one_mul, mul_nonsing_inv _ hdet]

private def graphTaylorCoeff (j : ℕ) : ℝ :=
  iteratedDeriv j (fun y : ℝ => (Real.sqrt y)⁻¹) 1 / (j.factorial : ℝ)

private theorem graphTaylorCoeff_zero : graphTaylorCoeff 0 = 1 := by
  simp [graphTaylorCoeff]

private theorem graphNormalizer_taylor {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Matrix F E ℝ, ‖Xᵀ * X‖ ≤ 1 →
      ‖graphNormalizer X - ∑ j ∈ Finset.range (N + 1), graphTaylorCoeff j • (Xᵀ * X) ^ j‖ ≤
        C * ‖Xᵀ * X‖ ^ (N + 1) := by
  obtain ⟨C, hC, hTaylor⟩ := inverse_sqrt_polynomial_remainder 1 2 1 one_pos (by norm_num) N
  refine ⟨C, hC, fun X hX => ?_⟩
  let B := Xᵀ * X
  have hB : 0 ≤ B := by
    change 0 ≤ Xᵀ * X
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self X).nonneg
  let A : Matrix E E ℝ := 1 + B
  have hA : 0 ≤ A := add_nonneg zero_le_one hB
  have hspec : spectrum ℝ A ⊆ Set.Icc 1 (1 + ‖B‖) := graph_gram_spectrum hB
  let f : ℝ → ℝ := fun y => (Real.sqrt y)⁻¹
  let p : ℝ → ℝ := fun y =>
    ∑ j ∈ Finset.range (N + 1), graphTaylorCoeff j * (y - 1) ^ j
  have hf : ContinuousOn f (spectrum ℝ A) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun y hy =>
      (Real.sqrt_pos.2 (zero_lt_one.trans_le (hspec hy).1)).ne'
  have hp : Continuous p := by
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).pow j)
  have hself := hA.posSemidef.isHermitian.isSelfAdjoint
  have hsqrt : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA]
    refine cfc_congr fun y hy => ?_
    rw [Real.coe_sqrt, Real.coe_toNNReal _ (spectrum_nonneg_of_nonneg hA hy)]
  have hcfc : graphNormalizer X = cfc f A := by
    rw [graphNormalizer, show 1 + Xᵀ * X = A from rfl, hsqrt, nonsing_inv_eq_ringInverse]
    exact (cfc_inv Real.sqrt A (fun y hy => (Real.sqrt_pos.2
      (zero_lt_one.trans_le (hspec hy).1)).ne') Real.continuous_sqrt.continuousOn hself).symm
  have hshift : cfc (fun y : ℝ => y - 1) A = B := by
    have hc := cfc_sub (id : ℝ → ℝ) (fun _ => 1) A
      continuous_id.continuousOn continuousOn_const
    change cfc (fun y : ℝ => y - 1) A = cfc id A - cfc (fun _ : ℝ => 1) A at hc
    rw [hc, cfc_id ℝ A hself, cfc_const_one ℝ A, show A = 1 + B from rfl,
      add_comm (1 : Matrix E E ℝ) B, add_sub_cancel_right]
  have hpoly : cfc p A =
      ∑ j ∈ Finset.range (N + 1), graphTaylorCoeff j • B ^ j := by
    have hp' : p = ∑ j ∈ Finset.range (N + 1),
        (fun y : ℝ => graphTaylorCoeff j * (y - 1) ^ j) := by
      funext y
      simp only [p, Finset.sum_apply]
    rw [hp', cfc_sum (fun j y => graphTaylorCoeff j * (y - 1) ^ j) A _
      (fun j _ => (continuous_const.mul ((continuous_id.sub continuous_const).pow j)).continuousOn)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cfc_const_mul _ (fun y : ℝ => (y - 1) ^ j),
      cfc_pow (fun y : ℝ => y - 1) j A
        (continuous_id.sub continuous_const).continuousOn hself, hshift]
  change ‖graphNormalizer X - ∑ j ∈ Finset.range (N + 1), graphTaylorCoeff j • B ^ j‖ ≤ _
  rw [hcfc, ← hpoly, ← cfc_sub (hf := hf) (hg := hp.continuousOn)]
  -- Reindex the Gram matrix to use the real orthogonal spectral decomposition.
  let e := Fintype.equivFin E
  let A' := reindex e e A
  obtain ⟨O, ν, _, hOO, _, hdiag, hroots, _⟩ :=
    symmetric_matrix_spectral_decomposition A'
      ((isHermitian_reindex_iff e).2 hA.posSemidef.isHermitian)
  have hreindex (M : Matrix E E ℝ) : ‖M‖ ≤ ‖reindex e e M‖ := by
    simpa only [reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using
      (l2_opNorm_submatrix_le (reindex e e M) e.injective e.injective)
  refine (hreindex _).trans ?_
  let φ := reindexStarAlgEquiv ℝ ℝ e
  have hφ : Continuous φ := φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hA' : IsSelfAdjoint A' :=
    ((isHermitian_reindex_iff e).2 hA.posSemidef.isHermitian).isSelfAdjoint
  change ‖φ (cfc (fun y => f y - p y) A)‖ ≤ _
  have hdiff : ContinuousOn (fun y => f y - p y) (spectrum ℝ A) := hf.sub hp.continuousOn
  rw [StarAlgHomClass.map_cfc φ (fun y => f y - p y) A hdiff hφ hself hA']
  change ‖cfc (fun y => f y - p y) A'‖ ≤ _
  rw [hdiag]
  have hO : O ∈ unitary (Matrix (Fin (Fintype.card E)) (Fin (Fintype.card E)) ℝ) :=
    mem_unitaryGroup_iff.mpr (by rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial])
  have hOt : Oᵀ ∈ unitary (Matrix (Fin (Fintype.card E)) (Fin (Fintype.card E)) ℝ) := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mem hO
  rw [CStarRing.norm_mul_mem_unitary _ hOt, CStarRing.norm_mem_unitary_mul _ hO,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (pow_nonneg (norm_nonneg _) _))).2 ?_
  intro i
  have hi : ν i ∈ spectrum ℝ A' := by
    apply mem_spectrum_iff_isRoot_charpoly.mpr
    apply (Polynomial.mem_roots A'.charpoly_monic.ne_zero).mp
    rw [hroots]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hi' : ν i ∈ spectrum ℝ A := by
    rwa [show A' = reindexAlgEquiv ℝ ℝ e A from rfl, AlgEquiv.spectrum_eq] at hi
  have hν := hspec hi'
  have hν' : ν i ∈ Set.Icc (1 : ℝ) 2 := ⟨hν.1, hν.2.trans (by linarith)⟩
  change ‖f (ν i) - p (ν i)‖ ≤ C * ‖B‖ ^ (N + 1)
  rw [Real.norm_eq_abs]
  exact (hTaylor (ν i) hν').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (sub_nonneg.mpr hν.1)]
      exact sub_le_iff_le_add'.2 hν.2) _) hC.le)

-- The row type carries decidable equality although the matrix operations here can use classical
-- instances.
set_option linter.unusedDecidableInType false in
open Classical in
/-- The positive graph normalizer preserves the expansion order and has zero linear term. -/
theorem graph_normalizer_expansion {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (X : Spectral.Noise → Matrix F E ℝ)
    (x : ℕ → Matrix F E ℝ) (hx₀ : x 0 = 0) (N : ℕ) (hx : HasNoiseExpansion X x N) :
    let R := fun t => graphNormalizer (X t)
    ∃ r : ℕ → Matrix E E ℝ, HasNoiseExpansion R r N ∧ r 0 = 1 ∧
      HasNoiseExpansion R (fun j => if j = 0 then 1 else 0) 1 ∧
      ∀ t : Spectral.Noise, IsUnit (R t).det ∧ (R t)ᵀ * (1 + (X t)ᵀ * X t) * R t = 1 := by
  intro R
  obtain ⟨g, hg, C, δ, _, hδ, _, hrem⟩ := hx
  let l := 𝓝[>] (0 : ℝ)
  have hl : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  let p := fun t : ℝ => ∑ j ∈ Finset.range (N + 1), t ^ j • x j
  have he : (fun t => g t - p t) =O[l] (fun t => t ^ (N + 1)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [(nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem hδ] with t ht
    simpa only [Real.norm_of_nonneg (pow_nonneg ht.1.le _)] using hrem t ht.1 ht.2
  have hp₀ : p 0 = 0 := by
    simp [p, Finset.sum_range_succ', zero_pow, hx₀]
  have hp : ContDiff ℝ ⊤ p := by
    exact ContDiff.sum fun j _ => (contDiff_id.pow j).smul contDiff_const
  have hpow {m n : ℕ} (hmn : m ≤ n) : (fun t : ℝ => t ^ n) =O[l] (fun t => t ^ m) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [(nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem one_pos] with t ht
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _),
      Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    exact pow_le_pow_of_le_one ht.1.le ht.2 hmn
  have hpbig : p =O[l] (fun t => t) := by
    have h := (hp.differentiable (by simp) 0).isBigO_sub.mono hl
    simpa only [hp₀, sub_zero] using h
  have hgbig : g =O[l] (fun t => t) := by
    have he' : (fun t => g t - p t) =O[l] (fun t => t) :=
      he.trans (by simpa only [pow_one] using hpow (m := 1) (n := N + 1) (by omega))
    exact (he'.add hpbig).congr_left fun t => sub_add_cancel (g t) (p t)
  let B := fun t => (g t)ᵀ * g t
  have hB : (fun t => ‖B t‖) =O[l] (fun t => t ^ 2) := by
    refine (hgbig.norm_left.pow 2).congr_left fun t => ?_
    change ‖g t‖ ^ 2 = ‖(g t)ᵀ * g t‖
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self, pow_two]
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) := continuousAt_id.tendsto.mono_left hl
  have hsmall : ∀ᶠ t in l, ‖B t‖ ≤ 1 := by
    have hb := hB.trans_tendsto (by simpa only [zero_pow (by decide : 2 ≠ 0)] using ht.pow 2)
    filter_upwards [hb (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with t ht
    exact le_of_lt ht
  let Φ := fun M : Matrix F E ℝ =>
    ∑ j ∈ Finset.range (N + 1), graphTaylorCoeff j • (Mᵀ * M) ^ j
  let P := fun t => Φ (p t)
  have hΦ : ContDiff ℝ ⊤ Φ := by
    have hm : IsBoundedBilinearMap ℝ
        (fun z : Matrix F E ℝ × Matrix F E ℝ => z.1ᵀ * z.2) := by
      refine ⟨fun _ _ _ => by simp only [transpose_add, Matrix.add_mul],
        fun _ _ _ => by simp only [transpose_smul, Matrix.smul_mul],
        fun _ _ _ => Matrix.mul_add _ _ _, fun _ _ _ => Matrix.mul_smul _ _ _,
        ⟨1, one_pos, ?_⟩⟩
      intro A D
      rw [one_mul, ← conjTranspose_eq_transpose_of_trivial]
      exact (l2_opNorm_mul _ _).trans_eq (by rw [l2_opNorm_conjTranspose])
    have hgram : ContDiff ℝ ⊤ (fun M : Matrix F E ℝ => Mᵀ * M) :=
      hm.contDiff.comp (contDiff_id.prodMk contDiff_id)
    exact ContDiff.sum fun j _ => (hgram.pow j).const_smul _
  have hP : ContDiff ℝ ⊤ P := hΦ.comp hp
  have hsub : (fun t => Φ (g t) - P t) =O[l] (fun t => t ^ (N + 1)) := by
    have hΦ₀ : ContDiffAt ℝ 1 Φ 0 := (hΦ.of_le le_top).contDiffAt
    obtain ⟨K, U, hU, hK⟩ := hΦ₀.exists_lipschitzOnWith
    have hglim := hgbig.trans_tendsto ht
    have hplim := hpbig.trans_tendsto ht
    refine (IsBigO.of_bound (K : ℝ) ?_).trans he
    filter_upwards [hglim hU, hplim hU] with t hgt hpt using hK.norm_sub_le hgt hpt
  obtain ⟨D, _, hD⟩ := graphNormalizer_taylor (E := E) (F := F) N
  have happrox : (fun t => graphNormalizer (g t) - Φ (g t)) =O[l] (fun t => t ^ (N + 1)) := by
    have hBlinear : (fun t => ‖B t‖) =O[l] (fun t => t) :=
      hB.trans (by simpa only [pow_one] using hpow (m := 1) (n := 2) (by decide))
    refine (IsBigO.of_bound D ?_).trans (hBlinear.pow (N + 1))
    filter_upwards [hsmall] with t ht
    simpa only [Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hD (g t) ht
  let r := fun j => (j.factorial : ℝ)⁻¹ • iteratedDeriv j P 0
  have hjet : (fun t => P t - ∑ j ∈ Finset.range (N + 1), t ^ j • r j)
      =O[l] (fun t => t ^ (N + 1)) := by
    have hP₀ : ContDiffAt ℝ (N + 1) P 0 := (hP.of_le le_top).contDiffAt
    have h := hP₀.isBigO_sub_sum_iteratedFDeriv (n := N) |>.mono hl
    simp only [sub_zero, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← norm_pow] at h
    simpa only [r, smul_smul, mul_comm] using h.of_norm_right
  have hext (a : ℕ → Matrix E E ℝ) (n : ℕ)
      (h : (fun t => graphNormalizer (g t) - ∑ j ∈ Finset.range (n + 1), t ^ j • a j)
        =O[l] (fun t => t ^ (n + 1))) : HasNoiseExpansion R a n := by
    obtain ⟨K, hK, hbound⟩ := h.exists_pos
    obtain ⟨ρ, hρ, hb⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hbound.bound
    refine ⟨fun t => graphNormalizer (g t), fun t => congrArg graphNormalizer (hg t),
      K, min ρ 1, hK, lt_min hρ one_pos, min_le_right _ _, ?_⟩
    intro t ht htρ
    simpa only [Real.norm_of_nonneg (pow_nonneg ht.le _)] using
      @hb t ⟨ht, htρ.trans (min_le_left _ _)⟩
  refine ⟨r, hext r N ?_, ?_, hext _ 1 ?_, fun t => graphNormalizer_spec (X t)⟩
  · exact ((happrox.add hsub).add hjet).congr_left fun t => by
      rw [sub_add_sub_cancel, sub_add_sub_cancel]
  · simp [r, P, hp₀, Φ, Finset.sum_range_succ', zero_pow, graphTaylorCoeff_zero]
  · obtain ⟨D₀, _, hD₀⟩ := graphNormalizer_taylor (E := E) (F := F) 0
    simp only [Nat.zero_add, Finset.sum_range_one, graphTaylorCoeff_zero, pow_zero,
      one_smul, pow_one] at hD₀
    have hfirst : (fun t => graphNormalizer (g t) - 1) =O[l] (fun t => t ^ 2) :=
      (IsBigO.of_bound D₀ (hsmall.mono fun t ht => by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hD₀ (g t) ht)).trans hB
    simpa [Finset.sum_range_succ] using hfirst

open scoped PowerSeries

-- Scalar product jets use ordinary real extensions. The coordinate equivalence
-- transports their finite family of entrywise remainders to the operator norm.
open Classical in
private theorem graph_isometry_series_iff {I J : Type*} [Fintype I] [Fintype J]
    (A : ℝ → Matrix I J ℝ) (P : Matrix I J ℝ⟦X⟧) (n : ℕ) :
    HasOneSidedExpansion A (fun j => P.map (PowerSeries.coeff j)) n ↔
      ∀ i j, (fun t => A t i j - (PowerSeries.trunc (n + 1) (P i j)).eval t)
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (n + 1)) := by
  let l := 𝓝[>] (0 : ℝ)
  let e : Matrix I J ℝ ≃L[ℝ] (I → J → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  let R := fun t : ℝ => A t - ∑ j ∈ Finset.range (n + 1), t ^ j • P.map (PowerSeries.coeff j)
  have he (t : ℝ) (i : I) (j : J) :
      e (R t) i j = A t i j - (PowerSeries.trunc (n + 1) (P i j)).eval t := by
    change R t i j = _
    simp only [R, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, PowerSeries.eval_trunc, mul_comm]
  constructor
  · rintro ⟨C, δ, _, hδ, _, h⟩
    have hR : R =O[l] (fun t => t ^ (n + 1)) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [(nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem hδ] with t ht
      simpa only [Real.norm_of_nonneg (pow_nonneg ht.1.le _)] using h t ht.1 ht.2
    have hE := (e.isBigO_comp R l).trans hR
    exact fun i j => ((isBigO_pi.mp (isBigO_pi.mp hE i)) j).congr_left fun t => he t i j
  · intro h
    have hE : (fun t => e (R t)) =O[l] (fun t => t ^ (n + 1)) :=
      isBigO_pi.mpr fun i => isBigO_pi.mpr fun j => (h i j).congr_left fun t => (he t i j).symm
    obtain ⟨C, hC, hbound⟩ := ((e.isBigO_comp_rev R l).trans hE).exists_pos
    obtain ⟨δ, hδ, hb⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hbound.bound
    refine ⟨C, min δ 1, hC, lt_min hδ one_pos, min_le_right _ _, fun t ht htd => ?_⟩
    simpa only [Real.norm_of_nonneg (pow_nonneg ht.le _)] using
      @hb t ⟨ht, htd.trans (min_le_left _ _)⟩

open Classical in
private theorem graph_isometry_series_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {N : ℕ}
    {A : ℝ → Matrix I J ℝ} {B : ℝ → Matrix J K ℝ}
    {P : Matrix I J ℝ⟦X⟧} {S : Matrix J K ℝ⟦X⟧}
    (ha : HasOneSidedExpansion A (fun n => P.map (PowerSeries.coeff n)) N)
    (hb : HasOneSidedExpansion B (fun n => S.map (PowerSeries.coeff n)) N) :
    HasOneSidedExpansion (fun t => A t * B t)
      (fun n => (P * S).map (PowerSeries.coeff n)) N := by
  have hp := (graph_isometry_series_iff A P N).mp ha
  have hs := (graph_isometry_series_iff B S N).mp hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  apply (graph_isometry_series_iff _ _ N).mpr
  intro i k
  simp only [Matrix.mul_apply]
  exact PowerSeries.isBigO_sum_sub_eval_trunc_sum Finset.univ fun j _ =>
    PowerSeries.isBigO_mul_sub_eval_trunc_mul ht (hp i j) (hs j k)

set_option linter.unusedDecidableInType false in
open Classical in
/-- The normalized graph inclusion is an isometry with the same range and expansion order. -/
theorem invariant_graph_isometry_expansion {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (X : Spectral.Noise → Matrix F E ℝ)
    (x : ℕ → Matrix F E ℝ) (hx₀ : x 0 = 0) (N : ℕ) (hx : HasNoiseExpansion X x N) :
    let Q := fun t => graphIsometry (X t)
    (∀ t, (Q t)ᵀ * Q t = 1 ∧
      LinearMap.range (Q t).toLin' = LinearMap.range (graphInclusion (X t)).toLin') ∧
    ∃ q : ℕ → Matrix (E ⊕ F) E ℝ, HasNoiseExpansion Q q N ∧
      HasNoiseExpansion (fun t => graphNormalizer (X t)) (fun j => if j = 0 then 1 else 0) 1 ∧
      HasNoiseExpansion (fun t => X t * graphNormalizer (X t)) (fun _ => 0) 0 := by
  intro Q
  obtain ⟨r, hr, _, hr₁, hspec⟩ := graph_normalizer_expansion X x hx₀ N hx
  have hrows (A : Matrix F E ℝ) : graphInclusion A = fromRows (1 : Matrix E E ℝ) A := by
    ext (i | i) j <;> rfl
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨hunit, hgram⟩ := hspec t
    constructor
    · have hG : (graphInclusion (X t))ᵀ * graphInclusion (X t) = 1 + (X t)ᵀ * X t := by
        rw [hrows, transpose_fromRows, fromCols_mul_fromRows, transpose_one, Matrix.one_mul]
      change (graphInclusion (X t) * graphNormalizer (X t))ᵀ *
        (graphInclusion (X t) * graphNormalizer (X t)) = 1
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (graphInclusion (X t)), hG]
      exact hgram
    · change LinearMap.range (graphInclusion (X t) * graphNormalizer (X t)).toLin' = _
      rw [Matrix.toLin'_mul]
      apply LinearMap.range_comp_of_range_eq_top
      simpa only [Matrix.toLin_eq_toLin'] using
        Matrix.range_toLin_eq_top (Pi.basisFun ℝ E) (graphNormalizer (X t)) hunit
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨g, hg, hgr⟩ := hr
  let l := 𝓝[>] (0 : ℝ)
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  let P : Matrix F E ℝ⟦X⟧ := Matrix.of fun i j => PowerSeries.mk fun n => x n i j
  let S : Matrix E E ℝ⟦X⟧ := Matrix.of fun i j => PowerSeries.mk fun n => r n i j
  have hP : (fun j => P.map (PowerSeries.coeff j)) = x := by
    funext j
    ext i k
    simp only [P, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_mk]
  have hS : (fun j => S.map (PowerSeries.coeff j)) = r := by
    funext j
    ext i k
    simp only [S, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_mk]
  have hf' : HasOneSidedExpansion f (fun j => P.map (PowerSeries.coeff j)) N :=
    hP.symm ▸ hfx
  have hg' : HasOneSidedExpansion g (fun j => S.map (PowerSeries.coeff j)) N :=
    hS.symm ▸ hgr
  have hs := (graph_isometry_series_iff g S N).mp hg'
  have hprod := (graph_isometry_series_iff _ (P * S) N).mp
    (graph_isometry_series_mul hf' hg')
  let T := fromRows S (P * S)
  refine ⟨fun j => T.map (PowerSeries.coeff j), ⟨fun t => fromRows (g t) (f t * g t), ?_, ?_⟩,
    hr₁, ⟨fun t => f t * g t, fun t => congrArg₂ (· * ·) (hf t) (hg t), ?_⟩⟩
  · intro t
    change fromRows (g t.val) (f t.val * g t.val) = graphIsometry (X t)
    rw [hf, hg, graphIsometry, hrows, fromRows_mul, Matrix.one_mul]
  · apply (graph_isometry_series_iff _ T N).mpr
    rintro (i | i) j
    · exact hs i j
    · exact hprod i j
  · have hzero (i : F) (j : E) : PowerSeries.coeff 0 ((P * S) i j) = 0 := by
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply (P i k)]
      simp only [P, Matrix.of_apply, PowerSeries.coeff_mk, hx₀, Matrix.zero_apply, zero_mul]
    have hpow : (fun t : ℝ => t ^ (N + 1)) =O[l] (fun t => t ^ 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [(nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem one_pos] with t ht
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _),
        Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
      exact pow_le_pow_of_le_one ht.1.le ht.2 (Nat.succ_le_succ (Nat.zero_le N))
    have hcoeff : (fun j => (0 : Matrix F E ℝ⟦X⟧).map (PowerSeries.coeff j)) =
        fun _ => (0 : Matrix F E ℝ) := by
      funext j
      ext i k
      simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
    rw [← hcoeff]
    apply (graph_isometry_series_iff _ (0 : Matrix F E ℝ⟦X⟧) 0).mpr
    intro i j
    have htail := (PowerSeries.trunc (N + 1) ((P * S) i j)).isBigO_eval_pow_of_coeff_eq_zero
      (N := 1) ht (fun k hk => by
        rw [Nat.lt_one_iff.mp hk, PowerSeries.coeff_trunc, ite_eq_left (Nat.succ_pos N), hzero])
    have hlow := (((hprod i j).trans hpow).add htail).congr_left fun t => sub_add_cancel _ _
    simpa only [Matrix.zero_apply, map_zero, Polynomial.eval_zero, sub_zero] using hlow

-- Compare entries on their common positive-noise window, independently of the real extensions.
open Classical in
private theorem compression_entry_coefficients {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {A : Spectral.Noise → Matrix I J ℝ} {a : ℕ → Matrix I J ℝ} {M : ℕ}
    {B : Spectral.Noise → Matrix K L ℝ} {b : ℕ → Matrix K L ℝ} {N : ℕ}
    (ha : HasNoiseExpansion A a M) (hb : HasNoiseExpansion B b N)
    (i : I) (j : J) (k : K) (l : L) (hAB : ∀ t, A t i j = B t k l)
    (d : ℕ) (hd : d ≤ min M N) : a d i j = b d k l := by
  obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hrem⟩ := ha
  obtain ⟨g, hg, D, ρ, hD, hρ, hρ₁, hrem'⟩ := hb
  have hfa : HasOneSidedExpansion (fun t => f t i j) (fun n => a n i j) M := by
    refine ⟨C, δ, hC, hδ, hδ₁, fun t ht htd => ?_⟩
    simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply] using
      (norm_apply_le_l2_opNorm (f t - ∑ n ∈ Finset.range (M + 1), t ^ n • a n) i j).trans
        (hrem t ht htd)
  have hfb : HasOneSidedExpansion (fun t => f t i j) (fun n => b n k l) N := by
    refine ⟨D, ρ, hD, hρ, hρ₁, fun t ht htd => ?_⟩
    have he : f t i j = g t k l := by
      let u : Spectral.Noise := ⟨t, ht, htd.trans hρ₁⟩
      exact (congrArg (fun Z => Z i j) (hf u)).trans
        ((hAB u).trans (congrArg (fun Z => Z k l) (hg u)).symm)
    change ‖f t i j - ∑ n ∈ Finset.range (N + 1), t ^ n • b n k l‖ ≤ _
    calc
      _ = ‖g t k l - ∑ n ∈ Finset.range (N + 1), t ^ n • b n k l‖ :=
        congrArg (fun y : ℝ => ‖y - ∑ n ∈ Finset.range (N + 1), t ^ n • b n k l‖) he
      _ ≤ _ := by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply] using
          (norm_apply_le_l2_opNorm (g t - ∑ n ∈ Finset.range (N + 1), t ^ n • b n) k l).trans
            (hrem' t ht htd)
  exact one_sided_coefficients_agree _ _ _ M N hfa hfb d hd

private theorem compression_coeff_one_mul {I J K : Type*} [Fintype J]
    (P : Matrix I J ℝ⟦X⟧) (S : Matrix J K ℝ⟦X⟧) :
    (P * S).map (PowerSeries.coeff 1) =
      P.map (PowerSeries.coeff 1) * S.map PowerSeries.constantCoeff +
      P.map PowerSeries.constantCoeff * S.map (PowerSeries.coeff 1) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_one_mul,
    Matrix.add_apply, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

open Classical in
/-- Compression by the normalized graph preserves jets and their leading upper block. -/
theorem invariant_graph_compressed_expansion {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]
    (G : Spectral.Noise → Matrix (E ⊕ F) (E ⊕ F) ℝ)
    (g : ℕ → Matrix (E ⊕ F) (E ⊕ F) ℝ) (hG : ∀ t, (G t).IsSymm)
    (μ : ℝ) (h₀ : (g 0).IsSymm) (hJ : (g 0).toBlocks₁₁ = μ • 1)
    (hK : (g 0).toBlocks₂₁ = 0) (X : Spectral.Noise → Matrix F E ℝ)
    (hx : HasNoiseExpansion X (fun _ => 0) 0) (N : ℕ) (he : HasNoiseExpansion G g N)
    (x : ℕ → Matrix F E ℝ) (heX : HasNoiseExpansion X x N) :
    let H := fun t => (graphIsometry (X t))ᵀ * G t * graphIsometry (X t)
    (∀ t, (H t).IsSymm) ∧ ∃ c : ℕ → Matrix E E ℝ,
      HasNoiseExpansion H c N ∧ c 0 = μ • 1 ∧
        (1 ≤ N → c 1 = (g 1).toBlocks₁₁) := by
  intro H
  have hx₀ : x 0 = 0 := by
    ext i j
    exact compression_entry_coefficients heX hx i j i j (fun _ => rfl) 0 (by omega)
  obtain ⟨_, q, hq, hr, hz⟩ := invariant_graph_isometry_expansion X x hx₀ N heX
  have hupper (t : Spectral.Noise) (i j : E) :
      graphIsometry (X t) (Sum.inl i) j = graphNormalizer (X t) i j := by
    change (graphInclusion (X t) * graphNormalizer (X t)) (Sum.inl i) j = _
    change ((1 : Matrix E E ℝ) * graphNormalizer (X t)) i j = _
    rw [Matrix.one_mul]
  have hlower (t : Spectral.Noise) (i : F) (j : E) :
      graphIsometry (X t) (Sum.inr i) j = (X t * graphNormalizer (X t)) i j := rfl
  have hq₀ : q 0 = fromRows (1 : Matrix E E ℝ) (0 : Matrix F E ℝ) := by
    ext (i | i) j
    · exact compression_entry_coefficients hq hr (Sum.inl i) j i j
        (fun t => hupper t i j) 0 (by omega)
    · exact compression_entry_coefficients hq hz (Sum.inr i) j i j
        (fun t => hlower t i j) 0 (by omega)
  have hq₁ (hN : 1 ≤ N) : q 1 = fromRows (0 : Matrix E E ℝ)
      (q 1 |>.submatrix Sum.inr id) := by
    ext (i | i) j
    · exact compression_entry_coefficients hq hr (Sum.inl i) j i j
        (fun t => hupper t i j) 1 (by omega)
    · rfl
  obtain ⟨A, hA, ha⟩ := he
  obtain ⟨Q, hQ, hqe⟩ := hq
  let P : Matrix (E ⊕ F) (E ⊕ F) ℝ⟦X⟧ :=
    Matrix.of fun i j => PowerSeries.mk fun n => g n i j
  let S : Matrix (E ⊕ F) E ℝ⟦X⟧ :=
    Matrix.of fun i j => PowerSeries.mk fun n => q n i j
  have hp (n : ℕ) : P.map (PowerSeries.coeff n) = g n := by
    ext i j
    simp only [P, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_mk]
  have hs (n : ℕ) : S.map (PowerSeries.coeff n) = q n := by
    ext i j
    simp only [S, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_mk]
  have hp' : HasOneSidedExpansion A (fun n => P.map (PowerSeries.coeff n)) N := by
    simpa only [hp] using ha
  have hs' : HasOneSidedExpansion Q (fun n => S.map (PowerSeries.coeff n)) N := by
    simpa only [hs] using hqe
  have hst : HasOneSidedExpansion (fun t => (Q t)ᵀ)
      (fun n => Sᵀ.map (PowerSeries.coeff n)) N := by
    apply (graph_isometry_series_iff _ _ N).mpr
    exact fun i j => (graph_isometry_series_iff Q S N).mp hs' j i
  let T := Sᵀ * P * S
  let c := fun n => T.map (PowerSeries.coeff n)
  have hc : HasNoiseExpansion H c N :=
    ⟨fun t => (Q t)ᵀ * A t * Q t, fun t => by
      change (Q t.val)ᵀ * A t.val * Q t.val = H t
      rw [hQ, hA],
      graph_isometry_series_mul (graph_isometry_series_mul hst hp') hs'⟩
  have hc₀ : c 0 = (q 0)ᵀ * g 0 * q 0 := by
    change T.map (PowerSeries.coeff 0) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [T, Matrix.map_mul, transpose_map]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hp, hs]
  have hc₁ : c 1 = ((q 1)ᵀ * g 0 + (q 0)ᵀ * g 1) * q 0 +
      ((q 0)ᵀ * g 0) * q 1 := by
    simp only [c, T, compression_coeff_one_mul, Matrix.map_mul, transpose_map]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hp, hs]
  have hK' : (g 0).toBlocks₁₂ = 0 := by
    ext i j
    change g 0 (Sum.inl i) (Sum.inr j) = 0
    rw [← h₀.apply]
    exact congrFun (congrFun hK j) i
  have hblocks : g 0 = fromBlocks (μ • 1) 0 0 ((g 0).toBlocks₂₂) := by
    rw [← hJ, ← hK, ← hK']
    exact (fromBlocks_toBlocks (g 0)).symm
  refine ⟨fun t => ?_, c, hc, ?_, fun hN => ?_⟩
  · change ((graphIsometry (X t))ᵀ * G t * graphIsometry (X t))ᵀ =
      (graphIsometry (X t))ᵀ * G t * graphIsometry (X t)
    rw [transpose_mul, transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
  · rw [hc₀, hq₀, hblocks]
    simp only [transpose_fromRows, transpose_one, transpose_zero,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · rw [hc₁, hq₀, hq₁ hN, hblocks, Matrix.add_mul]
    simp only [transpose_fromRows, transpose_one, transpose_zero,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    conv_lhs => rw [← fromBlocks_toBlocks (g 1)]
    simp only [fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]

open Classical in
/-- The invariant graph compression has exactly the roots in the isolated group. -/
theorem invariant_graph_compressed_spectrum {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]
    (G : Spectral.Noise → Matrix (E ⊕ F) (E ⊕ F) ℝ)
    (g : ℕ → Matrix (E ⊕ F) (E ⊕ F) ℝ) (hG : ∀ t, (G t).IsSymm)
    (μ : ℝ) (h₀ : (g 0).IsSymm) (hJ : (g 0).toBlocks₁₁ = μ • 1) (hK : (g 0).toBlocks₂₁ = 0)
    (X : Spectral.Noise → Matrix F E ℝ) (hx : HasNoiseExpansion X (fun _ => 0) 0)
    (he : HasNoiseExpansion G g 0) (hcount : (g 0).charpoly.roots.count μ = Fintype.card E)
    (δ₀ r : ℝ) (hδ₀ : 0 < δ₀) (hInv : ∀ (t : Spectral.Noise), t.val ≤ δ₀ →
      G t * graphInclusion (X t) =
        graphInclusion (X t) * ((G t).toBlocks₁₁ + ((G t).toBlocks₂₁)ᵀ * X t))
    (hr : 0 < r) (hgap : ∀ l ∈ (g 0).charpoly.roots, l ≠ μ → 3 * r < |l - μ|) :
    let H := fun t => (graphIsometry (X t))ᵀ * G t * graphIsometry (X t)
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min δ₀ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
      G t * graphIsometry (X t) = graphIsometry (X t) * H t ∧
        (H t).charpoly.roots = (G t).charpoly.roots.filter (fun l => |l - μ| < r) := by
  intro H
  let Q := fun t => graphIsometry (X t)
  obtain ⟨hQ, _⟩ := invariant_graph_isometry_expansion X (fun _ => 0) rfl 0 hx
  obtain ⟨hH, c, hc, hc₀, _⟩ :=
    invariant_graph_compressed_expansion G g hG μ h₀ hJ hK X hx 0 he (fun _ => 0) hx
  have hintertwine (t : Spectral.Noise) (ht : t.val ≤ δ₀) : G t * Q t = Q t * H t := by
    let R := graphNormalizer (X t)
    let A := (G t).toBlocks₁₁ + ((G t).toBlocks₂₁)ᵀ * X t
    have hR : IsUnit R.det := (graphNormalizer_spec (X t)).1
    have hfactor : G t * Q t = Q t * (R⁻¹ * (A * R)) := by
      change G t * (graphInclusion (X t) * R) = (graphInclusion (X t) * R) * _
      rw [← Matrix.mul_assoc (G t), hInv t ht]
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left R _ hR]
      rfl
    have hcompress : H t = R⁻¹ * (A * R) := by
      change (Q t)ᵀ * G t * Q t = _
      rw [Matrix.mul_assoc, hfactor, ← Matrix.mul_assoc, (hQ t).1, Matrix.one_mul]
    rw [hcompress]
    exact hfactor
  have hconstant : HasNoiseExpansion G (fun _ => g 0) 0 := by
    obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hb⟩ := he
    exact ⟨f, hf, C, δ, hC, hδ, hδ₁, hb⟩
  have hcountWindow : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
      ((G t).charpoly.roots.filter fun l => |l - μ| < r).card = Fintype.card E := by
    by_cases hμ : μ ∈ (g 0).charpoly.roots
    · simpa only [hcount] using
        ordered_spectrum_isolating_interval G (g 0) hG h₀ hconstant μ r hμ hr hgap
    · -- If μ is absent, every leading root has the strict gap.
      obtain ⟨C, δ, hC, hδ, hδ₁, hb⟩ := ordered_spectrum_order_zero G g hG h₀ he
      have hδr : 0 < r / (2 * C) := div_pos hr (mul_pos (by norm_num) hC)
      refine ⟨min δ (r / (2 * C)), lt_min hδ hδr, (min_le_left _ _).trans hδ₁, ?_⟩
      intro t ht
      have hsmall : C * t.val < r := by
        have h := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp (ht.trans (min_le_right _ _))
        linarith only [h, hr]
      rw [← hcount, Multiset.count_eq_zero_of_notMem hμ, Multiset.card_eq_zero]
      apply Multiset.filter_eq_nil.mpr
      intro l hl hnear
      rw [(isHermitian_iff_isSymm.mpr (hG t)).roots_charpoly_eq_eigenvalues₀] at hl
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hl
      let a := (isHermitian_iff_isSymm.mpr (hG t)).eigenvalues₀ k
      let b := (isHermitian_iff_isSymm.mpr h₀).eigenvalues₀ k
      have hmem : b ∈ (g 0).charpoly.roots := by
        rw [(isHermitian_iff_isSymm.mpr h₀).roots_charpoly_eq_eigenvalues₀]
        exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
      have hsep := hgap b hmem (fun h => hμ (h ▸ hmem))
      have hab : |a - b| ≤ C * t.val := by
        simpa only [Spectral.Perturbation.orderedEigenvalue, Fin.rev_rev] using
          hb t (ht.trans (min_le_left _ _)) k.rev
      change |a - μ| < r at hnear
      have htri := abs_sub_le b a μ
      rw [abs_sub_comm b a] at htri
      linarith only [hsep, htri, hab, hsmall, hnear, hr]
  obtain ⟨δG, hδG, hδG₁, hcardG⟩ := hcountWindow
  have hcSymm : (c 0).IsSymm := hc₀.symm ▸ (Matrix.isSymm_one.smul μ)
  obtain ⟨C, δH, hC, hδH, _, hb⟩ := ordered_spectrum_order_zero H c hH hcSymm hc
  have hδr : 0 < r / (2 * C) := div_pos hr (mul_pos (by norm_num) hC)
  refine ⟨min δ₀ (min δG (min δH (r / (2 * C)))), lt_min hδ₀ (lt_min hδG (lt_min hδH hδr)),
    le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_left _ _).trans hδG₁)), ?_⟩
  intro t ht
  have htG := (ht.trans (min_le_right _ _)).trans (min_le_left _ _)
  have htH := (ht.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hcomm := hintertwine t (ht.trans (min_le_left _ _))
  refine ⟨hcomm, ?_⟩
  have hHroots : (H t).charpoly.roots =
      Finset.univ.val.map (isHermitian_iff_isSymm.mpr (hH t)).eigenvalues₀ := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      (isHermitian_iff_isSymm.mpr (hH t)).roots_charpoly_eq_eigenvalues₀
  have hHnear (l : ℝ) (hl : l ∈ (H t).charpoly.roots) : |l - μ| < r := by
    rw [hHroots] at hl
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hl
    let b := (isHermitian_iff_isSymm.mpr hcSymm).eigenvalues₀ k
    have hmem : b ∈ (c 0).charpoly.roots := by
      rw [(isHermitian_iff_isSymm.mpr hcSymm).roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
    rw [hc₀, Matrix.smul_one_eq_diagonal, Matrix.roots_charpoly_diagonal] at hmem
    obtain ⟨_, _, hμ⟩ := Multiset.mem_map.mp hmem
    have hk : |(isHermitian_iff_isSymm.mpr (hH t)).eigenvalues₀ k - b| ≤ C * t.val := by
      simpa only [Spectral.Perturbation.orderedEigenvalue, Fin.rev_rev] using
        hb t (htH.trans (min_le_left _ _)) k.rev
    change μ = b at hμ
    rw [← hμ] at hk
    have h := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp (htH.trans (min_le_right _ _))
    linarith only [hk, h, hr]
  -- The graph isometry embeds every generalized eigenspace and preserves its dimension.
  have hle : (H t).charpoly.roots ≤ (G t).charpoly.roots := by
    apply Multiset.le_iff_count.mpr
    intro l
    let q := (Q t).toLin'
    have hleft : Function.LeftInverse ((Q t)ᵀ).toLin' q := fun v => by
      change ((Q t)ᵀ).toLin' ((Q t).toLin' v) = v
      rw [← Matrix.toLin'_mul_apply, (hQ t).1, Matrix.toLin'_one, LinearMap.id_apply]
    have hmap : (G t).toLin'.comp q = q.comp (H t).toLin' := by
      simpa only [Matrix.toLin'_mul] using congrArg Matrix.toLin' hcomm
    let W := Module.End.maxGenEigenspace (H t).toLin' l
    have hdim : Module.finrank ℝ W ≤
        Module.finrank ℝ (Module.End.maxGenEigenspace (G t).toLin' l) :=
      (Submodule.equivMapOfInjective q hleft.injective W).finrank_eq.trans_le
        (Submodule.finrank_mono (Module.End.map_genEigenspace_le q hmap l ⊤))
    simpa only [W, LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin',
      Polynomial.count_roots] using hdim
  apply Multiset.eq_of_le_of_card_le (Multiset.le_filter.mpr ⟨hle, hHnear⟩)
  rw [hcardG t htG, hHroots, Multiset.card_map]
  exact le_of_eq (Fintype.card_fin _).symm

end EyringKramer.Multiwell.Hierarchy

end
