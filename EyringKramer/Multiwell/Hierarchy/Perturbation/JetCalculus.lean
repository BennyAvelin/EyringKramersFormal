module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Multiwell.Hierarchy.Foundations.OneSidedExpansion
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Perturbation.OrderedEigenvalue
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import EyringKramer.Multiwell.Hierarchy.Network.PencilRoots
import EyringKramer.Multiwell.Spectral.Perturbation.SimpleEigenvalue
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries

/-! # One-sided pencil expansions and leading eigenspace coordinates -/

set_option autoImplicit false

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

open scoped Matrix.Norms.L2Operator

open Classical in
/-- The matrix Neumann series has a uniform geometric remainder on the half unit ball. -/
theorem matrix_inverse_geometric_remainder {I : Type*} [Fintype I] [DecidableEq I]
    (Y : Matrix I I ℝ) (hY : ‖Y‖ ≤ 1 / 2) :
    IsUnit (1 + Y : Matrix I I ℝ) ∧
      HasSum (fun j : ℕ => (-Y) ^ j) (1 + Y)⁻¹ ∧ ‖(1 + Y)⁻¹‖ ≤ 2 ∧
        ∀ N : ℕ, ‖(1 + Y)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-Y) ^ j‖ ≤
          2 * ‖Y‖ ^ (N + 1) := by
  have hone : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hlt : ‖-Y‖ < 1 := by
    rw [norm_neg]
    exact hY.trans_lt (by norm_num)
  have hunit : IsUnit (1 + Y : Matrix I I ℝ) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hlt
  have hsum : HasSum (fun j : ℕ => (-Y) ^ j) (1 + Y)⁻¹ := by
    simpa only [sub_neg_eq_add, ← Matrix.nonsing_inv_eq_ringInverse] using
      hasSum_geom_series_inverse (-Y) hlt
  have hbound : ‖(1 + Y)⁻¹‖ ≤ 2 := by
    rw [← hsum.tsum_eq]
    have hgeom := tsum_geometric_le_of_norm_lt_one (-Y) hlt
    rw [norm_neg] at hgeom
    have hinv : (1 - ‖Y‖)⁻¹ ≤ 2 := by
      apply (inv_le_comm₀ (by linarith only [hY]) (by norm_num : (0 : ℝ) < 2)).mpr
      norm_num
      linarith only [hY]
    exact hgeom.trans (by linarith only [hone, hinv])
  refine ⟨hunit, hsum, hbound, fun N => ?_⟩
  have hexp := NormedRing.inverse_one_sub_nth_order' (N + 1) hlt
  rw [sub_neg_eq_add, ← Matrix.nonsing_inv_eq_ringInverse] at hexp
  have hrem : (1 + Y)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-Y) ^ j =
      (-Y) ^ (N + 1) * (1 + Y)⁻¹ := by
    exact sub_eq_iff_eq_add.mpr (hexp.trans (add_comm _ _))
  rw [hrem]
  calc
    _ ≤ ‖(-Y) ^ (N + 1)‖ * ‖(1 + Y)⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖-Y‖ ^ (N + 1) * 2 :=
      mul_le_mul (norm_pow_le' _ (Nat.zero_lt_succ N)) hbound (norm_nonneg _)
        (pow_nonneg (norm_nonneg _) _)
    _ = 2 * ‖Y‖ ^ (N + 1) := by rw [norm_neg, mul_comm]

open Classical in
/-- The scalar inverse square root has a uniform Taylor remainder on a positive interval. -/
theorem inverse_sqrt_polynomial_remainder
    (a b x₀ : ℝ) (ha : 0 < a) (hx₀ : x₀ ∈ Set.Icc a b) (N : ℕ) :
    let f := fun x : ℝ => (Real.sqrt x)⁻¹
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc a b,
      |f x - ∑ j ∈ Finset.range (N + 1),
        (iteratedDeriv j f x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j| ≤
        C * |x - x₀| ^ (N + 1) := by
  intro f
  have hsmooth (n : ℕ) {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ n f y := by
    refine (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) hy.ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with z hz
    change (Real.sqrt z)⁻¹ = z ^ (-(1 / 2 : ℝ))
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hz.le]
  have hpos : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun _ hy => ha.trans_le hy.1
  have hdiff : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Ioi 0) :=
    fun _ hy => (hsmooth (N + 1) hy).contDiffWithinAt
  have hderiv : ContinuousOn (iteratedDeriv (N + 1) f) (Set.Ioi 0) :=
    (hdiff.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioi 0)).congr
      (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    ((hderiv.mono hpos).norm.div_const (N.factorial : ℝ))
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  by_cases h : x₀ = x
  · subst x
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  have hsub := Set.uIcc_subset_Icc hx₀ hx
  have hunique := uniqueDiffOn_uIcc h
  have hwithin (j : ℕ) {y : ℝ} (hy : y ∈ Set.uIcc x₀ x) :
      iteratedDerivWithin j f (Set.uIcc x₀ x) y = iteratedDeriv j f y :=
    iteratedDerivWithin_eq_iteratedDeriv hunique (hsmooth j (hpos (hsub hy))) hy
  have hpoly : taylorWithinEval f N (Set.uIcc x₀ x) x₀ x =
      ∑ j ∈ Finset.range (N + 1),
        (iteratedDeriv j f x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j := by
    simp only [taylor_within_apply, hwithin _ Set.left_mem_uIcc, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv]
    ac_rfl
  rw [← hpoly, taylor_integral_remainder (hdiff.mono (hsub.trans hpos)), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := max B 1 * |x - x₀| ^ N) ?_).trans_eq (by rw [pow_succ, mul_assoc])
  intro y hy
  have hy' := Set.uIoc_subset_uIcc hy
  have hdist : |x - y| ≤ |x - x₀| := Set.abs_sub_right_of_mem_uIcc hy'
  have hbound : ‖iteratedDeriv (N + 1) f y‖ / (N.factorial : ℝ) ≤ max B 1 :=
    (hB (Set.mem_image_of_mem _ (hsub hy'))).trans (le_max_left _ _)
  rw [norm_smul, norm_div, Real.norm_eq_abs ((x - y) ^ N), abs_pow,
    Real.norm_eq_abs (N.factorial : ℝ), Nat.abs_cast, hwithin _ hy']
  calc
    _ = (‖iteratedDeriv (N + 1) f y‖ / (N.factorial : ℝ)) * |x - y| ^ N := by ring
    _ ≤ _ :=
      mul_le_mul hbound (pow_le_pow_left₀ (abs_nonneg _) hdist _)
        (pow_nonneg (abs_nonneg _) _) (zero_le_one.trans (le_max_right B 1))

open Classical in
/-- The change in each increasingly ordered eigenvalue is bounded by the operator norm. -/
theorem ordered_eigenvalue_norm_bound {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℝ) (hX : X.IsSymm) (hY : Y.IsSymm) (k : Fin (Fintype.card I)) :
    |Spectral.Perturbation.orderedEigenvalue X hX k -
      Spectral.Perturbation.orderedEigenvalue Y hY k| ≤ ‖X - Y‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  exact Spectral.Perturbation.ordered_eigenvalue_sub_le X Y hX hY k

/-- The shared one-sided expansion on the positive noise carrier. -/
def HasNoiseExpansion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Spectral.Noise → X) (a : ℕ → X) (N : ℕ) : Prop :=
  ∃ g : ℝ → X, (∀ t : Spectral.Noise, g t.val = f t) ∧ HasOneSidedExpansion g a N

/-- A remainder estimate on a positive noise window gives a noise expansion. -/
theorem hasNoiseExpansion_of_window {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Spectral.Noise → X} {a : ℕ → X}
    {N : ℕ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hb : ∀ t : Spectral.Noise, t.val ≤ δ →
      ‖f t - ∑ j ∈ Finset.range (N + 1), t.val ^ j • a j‖ ≤ C * t.val ^ (N + 1)) :
    HasNoiseExpansion f a N := by
  let F : ℝ → X := Function.extend Subtype.val f 0
  have hf (t : Spectral.Noise) : F t.val = f t := Subtype.val_injective.extend_apply f 0 t
  refine ⟨F, hf, (hasOneSidedExpansion_iff_noise F a N).mpr ⟨C, δ, hC, hδ, hδ₁, ?_⟩⟩
  intro t ht
  rw [hf]
  exact hb t ht

open Classical in
/-- An order-zero matrix expansion bounds the error of each ordered eigenvalue linearly. -/
theorem ordered_spectrum_order_zero {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm) (he : HasNoiseExpansion G g 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (t : Spectral.Noise), t.val ≤ δ →
      ∀ k : Fin (Fintype.card I),
        |Spectral.Perturbation.orderedEigenvalue (G t) (hG t) k -
          Spectral.Perturbation.orderedEigenvalue (g 0) hg k| ≤ C * t.val := by
  obtain ⟨F, hF, hFe⟩ := he
  obtain ⟨C, δ, hC, hδ, hδ₁, hrem⟩ := (hasOneSidedExpansion_iff_noise F g 0).mp hFe
  refine ⟨C, δ, hC, hδ, hδ₁, fun t ht k => ?_⟩
  apply (ordered_eigenvalue_norm_bound (G t) (g 0) (hG t) hg k).trans
  simpa only [hF t, zero_add, Finset.sum_range_one, pow_zero, one_smul, pow_one] using hrem t ht

/-- The inverse square root of the diagonal mass used to normalize the pencil. -/
def diagonalMassInvSqrt {I : Type*} [DecidableEq I] (m : I → ℝ) : Matrix I I ℝ :=
  Matrix.diagonal fun i => (Real.sqrt (m i))⁻¹

/-- Columns form a full mass-orthonormal basis of the generalized eigenspace. -/
def IsPencilEigenbasis {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : Matrix I I ℝ) (m : I → ℝ) (μ : ℝ) (V : Matrix I J ℝ) : Prop :=
  let M := Matrix.diagonal m
  let eig := fun x => A *ᵥ x = μ • (M *ᵥ x)
  Vᵀ * M * V = 1 ∧ (∀ j, eig (fun i => V i j)) ∧
    ∀ x, eig x → x ∈ Submodule.span ℝ (Set.range fun j i => V i j)

open Filter Set Asymptotics
open scoped Topology

private theorem mass_expansion_iff_bigO {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → X) (a : ℕ → X) (N : ℕ) :
    HasOneSidedExpansion f a N ↔
      (fun t => f t - ∑ j ∈ Finset.range (N + 1), (t ^ j) • a j)
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (N + 1)) := by
  constructor
  · rintro ⟨C, δ, hC, hδ, _, h⟩
    apply IsBigO.of_bound C
    filter_upwards [(nhdsGT_basis_Ioc 0).mem_of_mem hδ] with t ht
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 _)] using h t ht.1 ht.2
  · intro h
    obtain ⟨C, hC, hbound⟩ := h.exists_pos
    obtain ⟨δ, hδ, hbound⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp hbound.bound
    refine ⟨C, min δ 1, hC, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
    intro t ht htδ
    have hb := hbound ⟨ht, htδ.trans (min_le_left _ _)⟩
    change ‖f t - ∑ j ∈ Finset.range (N + 1), (t ^ j) • a j‖ ≤
      C * ‖t ^ (N + 1)‖ at hb
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos ht _)] using hb

open Classical in
/-- Two finite one-sided expansions agree through their common degree. -/
theorem one_sided_coefficients_agree (f : ℝ → ℝ) (a b : ℕ → ℝ) (M N : ℕ)
    (ha : HasOneSidedExpansion f a M) (hb : HasOneSidedExpansion f b N) :
    ∀ j ≤ min M N, a j = b j := by
  let K := min M N + 1
  have pow_bound {i : ℕ} (hi : K ≤ i) :
      (fun t : ℝ => t ^ i) =O[𝓝[>] 0] (fun t => t ^ K) := by
    rcases hi.eq_or_lt with he | hlt
    · rw [he]
    · exact (isLittleO_pow_pow hlt).isBigO.mono nhdsWithin_le_nhds
  have truncate (c : ℕ → ℝ) (L : ℕ) (hL : K ≤ L + 1) (hc : HasOneSidedExpansion f c L) :
      (fun t => f t - ∑ i ∈ Finset.range K, t ^ i • c i) =O[𝓝[>] 0] (fun t => t ^ K) := by
    have htail : (fun t : ℝ => ∑ i ∈ Finset.Ico K (L + 1), t ^ i • c i)
        =O[𝓝[>] 0] (fun t => t ^ K) := by
      apply IsBigO.fun_sum
      intro i hi
      simpa only [smul_eq_mul, mul_comm (c i)] using
        (pow_bound (Finset.mem_Ico.mp hi).1).const_mul_left (c i)
    refine ((((mass_expansion_iff_bigO _ _ _).mp hc).trans (pow_bound hL)).add
      htail).congr_left fun t => ?_
    rw [← Finset.sum_range_add_sum_Ico (fun i => t ^ i • c i) hL]
    abel
  have ha' := truncate a M (Nat.succ_le_succ (min_le_left M N)) ha
  have hb' := truncate b N (Nat.succ_le_succ (min_le_right M N)) hb
  let d (i : ℕ) := a i - b i
  have hdiff : (fun t : ℝ => ∑ i ∈ Finset.range K, t ^ i • d i)
      =O[𝓝[>] 0] (fun t => t ^ K) := by
    refine (hb'.sub ha').congr_left fun t => ?_
    simp only [d, smul_sub, Finset.sum_sub_distrib]
    abel
  -- The square substitution follows the argument in `LocalSaddle/EnergySeries.lean` (Apache 2.0).
  let e (i : ℕ) := if i % 2 = 0 then d (i / 2) else 0
  have hsquare : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_ne_zero (show x ≠ 0 from hx)
  have he (x : ℝ) : (∑ i ∈ Finset.range (2 * K), x ^ i • e i) =
      ∑ i ∈ Finset.range K, (x ^ 2) ^ i • d i := by
    rw [Finset.sum_range_mul_eq_sum_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heven : (2 * i) % 2 = 0 := by omega
    have hodd : ¬(2 * i + 1) % 2 = 0 := by omega
    have hindex : 2 * i / 2 = i := by omega
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e, add_zero, heven, hodd,
      ite_true, ite_false, smul_zero, hindex, pow_mul]
  have heO : (fun x : ℝ => ∑ i ∈ Finset.range (2 * K), x ^ i • e i)
      =O[𝓝[≠] 0] (fun x => x ^ (2 * K)) :=
    ((hdiff.comp_tendsto hsquare).congr_left fun x => (he x).symm).congr_right
      fun x => (pow_mul x 2 K).symm
  intro j hj
  have hz := TauCeti.eq_zero_of_isBigO_sum_pow_smul heO (2 * j) (by omega)
  have heven : (2 * j) % 2 = 0 := by omega
  have hindex : 2 * j / 2 = j := by omega
  exact sub_eq_zero.mp (by simpa only [e, d, heven, ite_true, hindex] using hz)

private theorem mass_polynomial_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℕ → X) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), ((0 : ℝ) ^ j) • a j) = a 0 := by
  rw [Finset.sum_range_succ']
  simp

private theorem mass_polynomial_deriv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℕ → X) (N : ℕ) (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (N + 1), (t ^ j) • a j) (a 1) 0 := by
  have h : HasDerivAt
      (fun t : ℝ => ∑ j ∈ Finset.range (N + 1), (t ^ j) • a j)
      (∑ j ∈ Finset.range (N + 1), ((j : ℝ) * 0 ^ (j - 1)) • a j) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    simpa using ((hasDerivAt_id (0 : ℝ)).pow j).smul_const (a j)
  convert h using 1
  symm
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | j
    · simp
    · have : j ≠ 0 := by omega
      simp [this]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem mass_taylor_expansion {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → X) (N : ℕ)
    (hf : ContDiffAt ℝ (N + 1) f 0) :
    HasOneSidedExpansion f (fun j => ((j.factorial : ℝ)⁻¹) • iteratedDeriv j f 0) N := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hsub : Icc (0 : ℝ) δ ⊆ u := by
    intro t ht
    apply hru
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (hfu.mono hsub)
  refine ⟨max C 1, δ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hδ,
    min_le_right _ _, fun t ht htδ => ?_⟩
  have heq : taylorWithinEval f N (Icc 0 δ) 0 t =
      ∑ j ∈ Finset.range (N + 1),
        (t ^ j) • (((j.factorial : ℝ)⁻¹) • iteratedDeriv j f 0) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
      (hf.of_le (by exact_mod_cast (Finset.mem_range.mp hj).le)) ⟨le_rfl, hδ.le⟩]
    simp only [sub_zero, smul_smul]
    rw [mul_comm]
  rw [← heq]
  exact (hC t ⟨ht.le, htδ⟩).trans (by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le _))

private theorem mass_smooth_remainder {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f p : ℝ → X) (x : X) (Φ : X → Y) (N : ℕ)
    (he : (fun t => f t - p t) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (N + 1)))
    (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 x)) (hΦ : ContDiffAt ℝ 1 Φ x) :
    (fun t => Φ (f t) - Φ (p t)) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (N + 1)) := by
  have hz : Tendsto (fun t : ℝ => t ^ (N + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using! (((show ContinuousAt (fun t : ℝ => t) 0 from continuousAt_id).pow
      (N + 1)).tendsto.mono_left nhdsWithin_le_nhds)
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [zero_add, sub_add_cancel] using (he.trans_tendsto hz).add hp
  obtain ⟨K, u, hu, hK⟩ := hΦ.exists_lipschitzOnWith
  refine (IsBigO.of_bound (K : ℝ) ?_).trans he
  filter_upwards [hf hu, hp hu] with t hft hpt
  exact hK.norm_sub_le hft hpt

private theorem mass_whitening_contDiffAt {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (hB : ∀ i, 0 < B i i) (n : ℕ) :
    ContDiffAt ℝ n (fun M : Matrix I I ℝ => diagonalMassInvSqrt (fun i => M i i)) B := by
  let D := (Matrix.diagonalLinearMap I ℝ ℝ).toContinuousLinearMap
  apply D.contDiff.contDiffAt.comp B
  apply contDiffAt_pi.mpr
  intro i
  let e := (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap
  have he : ContDiffAt ℝ n (fun M : Matrix I I ℝ => M i i) B := e.contDiff.contDiffAt
  exact (he.sqrt (hB i).ne').inv (Real.sqrt_pos.mpr (hB i)).ne'

private theorem mass_whitening_deriv {I : Type*} [Finite I] [DecidableEq I]
    (p : ℝ → Matrix I I ℝ) (m₀ m₁ : I → ℝ) (hm₀ : ∀ i, 0 < m₀ i)
    (hp₀ : p 0 = diagonal m₀) (hp : HasDerivAt p (diagonal m₁) 0) :
    HasDerivAt (fun t => diagonalMassInvSqrt (fun i => p t i i))
      (diagonal fun i => -(m₁ i) / (2 * (Real.sqrt (m₀ i)) ^ 3)) 0 := by
  let := Fintype.ofFinite I
  let D := (Matrix.diagonalLinearMap I ℝ ℝ).toContinuousLinearMap
  apply D.hasFDerivAt.comp_hasDerivAt 0
  apply hasDerivAt_pi.mpr
  intro i
  let e := (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap
  have he : HasDerivAt (fun t => p t i i) (m₁ i) 0 := by
    simpa only [e, LinearMap.coe_toContinuousLinearMap', entryLinearMap_apply,
      diagonal_apply_eq, Function.comp_def] using! e.hasFDerivAt.comp_hasDerivAt 0 hp
  have hpi : p 0 i i = m₀ i := by rw [hp₀, diagonal_apply_eq]
  have hs : Real.sqrt (p 0 i i) ≠ 0 := by rw [hpi]; exact (Real.sqrt_pos.mpr (hm₀ i)).ne'
  have h := (he.sqrt (by rw [hpi]; exact (hm₀ i).ne')).inv hs
  convert! h using 1
  rw [hpi]
  field_simp

open Classical in
private theorem mass_normalization_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (A : Spectral.Noise → Matrix I I ℝ) (m : Spectral.Noise → I → ℝ)
    (a : ℕ → Matrix I I ℝ) (b : ℕ → I → ℝ) (hb : ∀ i, 0 < b 0 i) (N : ℕ)
    (hAe : HasNoiseExpansion A a N)
    (hBe : HasNoiseExpansion (fun t => diagonal (m t)) (fun j => diagonal (b j)) N) :
    let W := fun t => diagonalMassInvSqrt (m t)
    let W₀ := diagonalMassInvSqrt (b 0)
    let G := fun t => W t * A t * W t
    ∃ g : ℕ → Matrix I I ℝ, HasNoiseExpansion G g N ∧ g 0 = W₀ * a 0 * W₀ ∧
      (1 ≤ N → let W₁ := diagonal fun i => -(b 1 i) / (2 * (Real.sqrt (b 0 i)) ^ 3)
        g 1 = W₁ * a 0 * W₀ + W₀ * a 1 * W₀ + W₀ * a 0 * W₁) := by
  intro W W₀ G
  obtain ⟨fA, hfA, heA⟩ := hAe
  obtain ⟨fB, hfB, heB⟩ := hBe
  let pA := fun t : ℝ => ∑ j ∈ Finset.range (N + 1), (t ^ j) • a j
  let pB := fun t : ℝ => ∑ j ∈ Finset.range (N + 1), (t ^ j) • diagonal (b j)
  let p := fun t : ℝ => (pA t, pB t)
  let x := (a 0, diagonal (b 0))
  let Φ := fun M : Matrix I I ℝ × Matrix I I ℝ =>
    diagonalMassInvSqrt (fun i => M.2 i i) * M.1 *
      diagonalMassInvSqrt (fun i => M.2 i i)
  have hpA : ContDiff ℝ (N + 1) pA := by fun_prop
  have hpB : ContDiff ℝ (N + 1) pB := by fun_prop
  have hp₀ : p 0 = x := by
    dsimp only [p, pA, pB, x]
    rw [mass_polynomial_zero, mass_polynomial_zero]
  have hΦ (n : ℕ) : ContDiffAt ℝ n Φ x := by
    have hw := (mass_whitening_contDiffAt (diagonal (b 0))
      (fun i => by simpa only [diagonal_apply_eq] using hb i) n).comp x contDiffAt_snd
    exact (hw.mul contDiffAt_fst).mul hw
  let F := fun t => Φ (p t)
  have hF : ContDiffAt ℝ (N + 1) F 0 := by
    exact (hp₀ ▸ hΦ (N + 1)).comp 0 (hpA.prodMk hpB).contDiffAt
  let g := fun j => ((j.factorial : ℝ)⁻¹) • iteratedDeriv j F 0
  have heF : HasOneSidedExpansion F g N := mass_taylor_expansion F N hF
  have he : (fun t => (fA t, fB t) - p t)
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (N + 1)) :=
    ((mass_expansion_iff_bigO _ _ _).mp heA).prod_left
      ((mass_expansion_iff_bigO _ _ _).mp heB)
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [← hp₀]
    exact (hpA.prodMk hpB).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have herror := mass_smooth_remainder (fun t => (fA t, fB t)) p x Φ N he hp (hΦ 1)
  have heG : HasOneSidedExpansion (fun t => Φ (fA t, fB t)) g N := by
    apply (mass_expansion_iff_bigO _ _ _).mpr
    convert herror.add ((mass_expansion_iff_bigO _ _ _).mp heF) using 1
    ext t
    exact (sub_add_sub_cancel _ _ _).symm
  refine ⟨g, ⟨fun t => Φ (fA t, fB t), ?_, heG⟩, ?_, ?_⟩
  · intro t
    dsimp only [Φ, G, W]
    rw [hfA, hfB]
    simp only [diagonal_apply_eq]
  · simp only [g, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero]
    change Φ (p 0) = W₀ * a 0 * W₀
    rw [hp₀]
    dsimp only [Φ, x]
    simp only [diagonal_apply_eq]
    rfl
  · intro hN W₁
    have hdA : HasDerivAt pA (a 1) 0 := mass_polynomial_deriv a N hN
    have hdB : HasDerivAt pB (diagonal (b 1)) 0 :=
      mass_polynomial_deriv (fun j => diagonal (b j)) N hN
    have hpB₀ : pB 0 = diagonal (b 0) := mass_polynomial_zero _ _
    have hpA₀ : pA 0 = a 0 := mass_polynomial_zero _ _
    have hdW := mass_whitening_deriv pB (b 0) (b 1) hb hpB₀ hdB
    have hdF := (hdW.mul hdA).mul hdW
    have hW₀ : diagonalMassInvSqrt (fun i => pB 0 i i) = W₀ := by
      rw [hpB₀]
      simp only [diagonal_apply_eq]
      rfl
    simp only [Pi.mul_apply, hpA₀, hW₀] at hdF
    have hderiv : deriv F 0 = W₁ * a 0 * W₀ + W₀ * a 1 * W₀ + W₀ * a 0 * W₁ := by
      simpa only [add_mul] using! hdF.deriv
    simpa only [g, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_one] using hderiv

open Classical in
/-- Diagonal whitening preserves finite noise jets and the complete pencil root multiset. -/
theorem diagonal_mass_normalization {I : Type*} [Fintype I] [DecidableEq I]
    (A : Spectral.Noise → Matrix I I ℝ) (m : Spectral.Noise → I → ℝ)
    (a : ℕ → Matrix I I ℝ) (b : ℕ → I → ℝ) (hA : ∀ t, (A t).IsSymm)
    (hm : ∀ t i, 0 < m t i) (hb : ∀ i, 0 < b 0 i) (N : ℕ)
    (hAe : HasNoiseExpansion A a N)
    (hBe : HasNoiseExpansion (fun t => diagonal (m t)) (fun j => diagonal (b j)) N) :
    let W := fun t => diagonalMassInvSqrt (m t)
    let W₀ := diagonalMassInvSqrt (b 0)
    let G := fun t => W t * A t * W t
    ∃ g : ℕ → Matrix I I ℝ, HasNoiseExpansion G g N ∧ g 0 = W₀ * a 0 * W₀ ∧
      (1 ≤ N → let W₁ := diagonal fun i => -(b 1 i) / (2 * (Real.sqrt (b 0 i)) ^ 3)
        g 1 = W₁ * a 0 * W₀ + W₀ * a 1 * W₀ + W₀ * a 0 * W₁) ∧
      ∀ t, (G t).IsSymm ∧
        (G t).charpoly.roots = (Spectral.pencilPolynomial (A t) (m t)).roots := by
  intro W W₀ G
  obtain ⟨g, he, hg₀, hg₁⟩ := mass_normalization_expansion A m a b hb N hAe hBe
  refine ⟨g, he, hg₀, hg₁, ?_⟩
  intro t
  obtain ⟨_, _, _, hG, hroots, _⟩ := symmetric_pencil_roots (A t) (m t) (hA t) (hm t)
  exact ⟨hG, hroots⟩

end EyringKramer.Multiwell.Hierarchy

end
