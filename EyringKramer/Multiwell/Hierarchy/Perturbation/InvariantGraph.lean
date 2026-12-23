module

public import EyringKramer.Multiwell.Hierarchy.Perturbation.JetCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.RingTheory.PowerSeries.Trunc

/-! # Coordinate maps for invariant graphs -/

set_option autoImplicit false

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace EyringKramer.Multiwell.Hierarchy

/-- Coordinate matrix of the map sending (x) to ((x,Xx)). -/
def graphInclusion {E F : Type*} [DecidableEq E] (X : Matrix F E ℝ) :
    Matrix (E ⊕ F) E ℝ :=
  Matrix.of fun i j => i.elim (fun k => (1 : Matrix E E ℝ) k j) (fun k => X k j)

/-- Fixed-point map obtained from the two block equations for an invariant graph. -/
def invariantGraphMap {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    (μ : ℝ) (W : Matrix F F ℝ) (J : Matrix E E ℝ) (K : Matrix F E ℝ)
    (L L₀ : Matrix F F ℝ) (X : Matrix F E ℝ) : Matrix F E ℝ :=
  W * (-K - (L - L₀) * X + X * (J - μ • 1) + X * Kᵀ * X)

open Classical in
/-- The graph is invariant with upper action `J + Kᵀ * X` exactly at a fixed point. -/
theorem invariant_graph_equation {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F] [Nonempty F] (μ : ℝ) (J : Matrix E E ℝ) (K : Matrix F E ℝ)
    (L L₀ : Matrix F F ℝ) (hW : IsUnit (L₀ - μ • 1).det) (X : Matrix F E ℝ) :
    Matrix.fromBlocks J Kᵀ K L * graphInclusion X = graphInclusion X * (J + Kᵀ * X) ↔
      X = invariantGraphMap μ (L₀ - μ • 1)⁻¹ J K L L₀ X := by
  have hgraph : graphInclusion X = Matrix.fromRows 1 X := by
    ext (i | i) j <;> rfl
  simp only [hgraph, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_ext_iff, Matrix.mul_one, Matrix.one_mul, eq_self, true_and]
  let A : Matrix F F ℝ := L₀ - μ • 1
  let B : Matrix F E ℝ := -K - (L - L₀) * X + X * (J - μ • 1) + X * Kᵀ * X
  have hresidual : K + L * X - X * (J + Kᵀ * X) = A * X - B := by
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hW
  obtain ⟨hInvertible⟩ := hA.nonempty_invertible
  change K + L * X = X * (J + Kᵀ * X) ↔ X = A⁻¹ * B
  calc
    K + L * X = X * (J + Kᵀ * X) ↔ K + L * X - X * (J + Kᵀ * X) = 0 := sub_eq_zero.symm
    _ ↔ A * X = B := by rw [hresidual, sub_eq_zero]
    _ ↔ X = A⁻¹ * B :=
      (eq_comm.trans (Matrix.inv_mul_eq_iff_eq_mul_of_invertible A B X).symm).trans eq_comm


open Classical in
/-- The invariant graph map and its Lipschitz constant are of order noise on the unit ball. -/
theorem invariant_graph_map_bounds {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F] (μ : ℝ) (J : Spectral.Noise → Matrix E E ℝ)
    (K : Spectral.Noise → Matrix F E ℝ) (L : Spectral.Noise → Matrix F F ℝ)
    (L₀ : Matrix F F ℝ) [Nonempty F] (W : Matrix F F ℝ)
    (hJ : HasNoiseExpansion J (fun _ => μ • 1) 0)
    (hK : HasNoiseExpansion K (fun _ => 0) 0)
    (hL : HasNoiseExpansion L (fun _ => L₀) 0) :
    let M := fun t => invariantGraphMap μ W (J t) (K t) (L t) L₀
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
      (∀ X : Matrix F E ℝ, ‖X‖ ≤ 1 → ‖M t X‖ ≤ C * t.val) ∧
      (∀ X Y : Matrix F E ℝ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖M t X - M t Y‖ ≤ C * t.val * ‖X - Y‖) ∧
      (C * t.val < 1 / 2 →
        Set.MapsTo (M t) (Metric.closedBall 0 1) (Metric.closedBall 0 1)) := by
  intro M
  obtain ⟨j, hj, CJ, δJ, hCJ, hδJ, hδJ₁, hjbound⟩ := hJ
  obtain ⟨k, hk, CK, δK, hCK, hδK, _, hkbound⟩ := hK
  obtain ⟨l, hl, CL, δL, hCL, hδL, _, hlbound⟩ := hL
  let S := CJ + CL + 2 * CK
  have hS : 0 < S := by dsimp [S]; positivity
  let C := (‖W‖ + 1) * S
  have hC : 0 < C := mul_pos (by positivity) hS
  refine ⟨C, min δJ (min δK δL), hC, lt_min hδJ (lt_min hδK hδL),
    (min_le_left _ _).trans hδJ₁, ?_⟩
  intro t ht
  have ht₀ : 0 ≤ t.val := t.property.1.le
  have htJ := ht.trans (min_le_left δJ (min δK δL))
  have htK := ht.trans ((min_le_right δJ (min δK δL)).trans (min_le_left δK δL))
  have htL := ht.trans ((min_le_right δJ (min δK δL)).trans (min_le_right δK δL))
  have hJt := hjbound t.val t.property.1 htJ
  have hKt := hkbound t.val t.property.1 htK
  have hLt := hlbound t.val t.property.1 htL
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    pow_one, hj] at hJt
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    pow_one, hk, sub_zero] at hKt
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    pow_one, hl] at hLt
  have hKtT : ‖(K t)ᵀ‖ ≤ CK * t.val := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (K t), Matrix.l2_opNorm_conjTranspose]
    exact hKt
  have hcoeff : ‖W‖ * (S * t.val) ≤ C * t.val := by
    calc
      _ ≤ (‖W‖ + 1) * (S * t.val) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hS.le t.property.1.le)
      _ = C * t.val := (mul_assoc _ _ _).symm
  have hmap (X : Matrix F E ℝ) (hX : ‖X‖ ≤ 1) : ‖M t X‖ ≤ C * t.val := by
    calc
      ‖M t X‖ ≤ ‖W‖ *
          (‖K t‖ + ‖L t - L₀‖ * ‖X‖ + ‖X‖ * ‖J t - μ • 1‖ +
            ‖X‖ * ‖(K t)ᵀ‖ * ‖X‖) := by
        apply (Matrix.l2_opNorm_mul _ _).trans
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg W)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_add_le _ _).trans (add_le_add ?_ (Matrix.l2_opNorm_mul _ _))
          exact (norm_sub_le _ _).trans
            (add_le_add (le_of_eq (norm_neg _)) (Matrix.l2_opNorm_mul _ _))
        · exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg X))
      _ ≤ ‖W‖ * (CK * t.val + CL * t.val * 1 + 1 * (CJ * t.val) +
          1 * (CK * t.val) * 1) := by gcongr
      _ = ‖W‖ * (S * t.val) := by dsimp [S]; ring
      _ ≤ C * t.val := hcoeff
  refine ⟨hmap, ?_, ?_⟩
  · intro X Y hX hY
    have hdiff : M t X - M t Y = W *
        (-(L t - L₀) * (X - Y) + (X - Y) * (J t - μ • 1) +
          (X - Y) * (K t)ᵀ * X + Y * (K t)ᵀ * (X - Y)) := by
      dsimp [M, invariantGraphMap]
      simp only [neg_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_neg]
      abel
    rw [hdiff]
    calc
      _ ≤ ‖W‖ * (‖L t - L₀‖ * ‖X - Y‖ + ‖X - Y‖ * ‖J t - μ • 1‖ +
          ‖X - Y‖ * ‖(K t)ᵀ‖ * ‖X‖ + ‖Y‖ * ‖(K t)ᵀ‖ * ‖X - Y‖) := by
        apply (Matrix.l2_opNorm_mul _ _).trans
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg W)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_add_le _ _).trans (add_le_add ?_ (Matrix.l2_opNorm_mul _ _))
            simpa only [norm_neg] using
              (Matrix.l2_opNorm_mul (-(L t - L₀)) (X - Y))
          · exact (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg X))
        · exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖W‖ * (CL * t.val * ‖X - Y‖ + ‖X - Y‖ * (CJ * t.val) +
          ‖X - Y‖ * (CK * t.val) * 1 + 1 * (CK * t.val) * ‖X - Y‖) := by gcongr
      _ = (‖W‖ * (S * t.val)) * ‖X - Y‖ := by dsimp [S]; ring
      _ ≤ C * t.val * ‖X - Y‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  · intro hsmall X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX ⊢
    exact (hmap X hX).trans (hsmall.le.trans (by norm_num))

-- The row type carries decidable equality although the contraction estimate only uses its norm.
set_option linter.unusedDecidableInType false in
open Classical in
/-- The graph map has a unique small fixed point, obtained by iteration from zero. -/
theorem invariant_graph_contraction {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F] [Nonempty F]
    (M : Spectral.Noise → Matrix F E ℝ → Matrix F E ℝ) (C δ : ℝ)
    (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hmap : ∀ (t : Spectral.Noise), t.val ≤ δ → ∀ X : Matrix F E ℝ,
      ‖X‖ ≤ 1 → ‖M t X‖ ≤ C * t.val)
    (hlip : ∀ (t : Spectral.Noise), t.val ≤ δ → ∀ X Y : Matrix F E ℝ,
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖M t X - M t Y‖ ≤ C * t.val * ‖X - Y‖) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ t : Spectral.Noise, t.val ≤ δ' →
      C * t.val < 1 / 2 ∧ ∃ X : Matrix F E ℝ, ‖X‖ ≤ 1 ∧ M t X = X ∧
        ‖X‖ ≤ C * t.val ∧
        Filter.Tendsto (fun n : ℕ => (M t)^[n] 0) Filter.atTop (𝓝 X) ∧
        ∀ Y : Matrix F E ℝ, ‖Y‖ ≤ 1 → M t Y = Y → Y = X := by
  refine ⟨min δ (δ / (4 * C)), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  intro t ht
  have htδ : t.val ≤ δ := ht.trans (min_le_left _ _)
  have hsmall : C * t.val < 1 / 2 := by
    have hbound := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp
      (ht.trans (min_le_right _ _))
    linarith only [hbound, hδ₁]
  refine ⟨hsmall, ?_⟩
  have hmaps : Set.MapsTo (M t) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro X hX
    rw [mem_closedBall_zero_iff] at hX ⊢
    exact (hmap t htδ X hX).trans (hsmall.le.trans (by norm_num))
  have hlipschitz : LipschitzOnWith (C * t.val).toNNReal (M t) (Metric.closedBall 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun X hX Y hY => by
      rw [mem_closedBall_zero_iff] at hX hY
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hC.le t.property.1.le)]
      exact hlip t htδ X Y hX hY
  have hcontract : ContractingWith (C * t.val).toNNReal (hmaps.restrict _ _ _) :=
    ⟨Real.toNNReal_lt_one.mpr (hsmall.trans (by norm_num)),
      hlipschitz.mapsToRestrict hmaps⟩
  obtain ⟨X, hX, hfix, hlimit, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (mem_closedBall_zero_iff.mpr (show ‖(0 : Matrix F E ℝ)‖ ≤ 1 by simp))
    (edist_ne_top _ _)
  rw [mem_closedBall_zero_iff] at hX
  refine ⟨X, hX, hfix, ?_, hlimit, ?_⟩
  · rw [← hfix]
    exact hmap t htδ X hX
  · intro Y hY hYfix
    apply congrArg Subtype.val
      (hcontract.fixedPoint_unique' (x := ⟨Y, mem_closedBall_zero_iff.mpr hY⟩)
        (y := ⟨X, mem_closedBall_zero_iff.mpr hX⟩) ?_ ?_)
    · exact Subtype.ext hYfix
    · exact Subtype.ext hfix

-- The coordinate types carry decidable equality although the iteration estimate only uses the norm.
set_option linter.unusedDecidableInType false in
open Classical in
/-- Iterating the invariant graph map from zero gives a geometric error bound. -/
theorem invariant_graph_iteration_tail {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F] [Nonempty F] (M : Matrix F E ℝ → Matrix F E ℝ) (C : ℝ)
    (t : Spectral.Noise) (hq₀ : 0 ≤ C * t.val) (hq : C * t.val < 1 / 2)
    (hM : Set.MapsTo M (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hlip : ∀ X Y : Matrix F E ℝ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖M X - M Y‖ ≤ C * t.val * ‖X - Y‖)
    (X : Matrix F E ℝ) (hX : M X = X) (hsmall : ‖X‖ ≤ C * t.val) :
    ∀ N : ℕ, ‖M^[N] 0 - X‖ ≤ (C * t.val) ^ N * (C * t.val) := by
  have hlipschitz : LipschitzOnWith (C * t.val).toNNReal M (Metric.closedBall 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun Y hY Z hZ => by
      rw [mem_closedBall_zero_iff] at hY hZ
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hq₀] using hlip Y Z hY hZ
  let z : Metric.closedBall (0 : Matrix F E ℝ) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let x : Metric.closedBall (0 : Matrix F E ℝ) 1 :=
    ⟨X, mem_closedBall_zero_iff.mpr (hsmall.trans (hq.le.trans (by norm_num)))⟩
  intro N
  have hdist := ((hlipschitz.mapsToRestrict hM).iterate N).dist_le_mul z x
  calc
    ‖M^[N] 0 - X‖ ≤ (C * t.val) ^ N * ‖X‖ := by
      simpa only [Subtype.dist_eq, hM.coe_iterate_restrict, Function.iterate_fixed hX,
        z, x, NNReal.coe_pow, Real.coe_toNNReal _ hq₀, dist_eq_norm, zero_sub, norm_neg]
        using hdist
    _ ≤ (C * t.val) ^ N * (C * t.val) := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hq₀ N)

open Filter Asymptotics

private abbrev graphNoiseFilter : Filter Spectral.Noise :=
  comap Subtype.val (𝓝[>] (0 : ℝ))

private theorem graph_noise_expansion_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Spectral.Noise → V} {a : ℕ → V} {N : ℕ} :
    HasNoiseExpansion f a N ↔
      (fun t : Spectral.Noise => f t - ∑ j ∈ Finset.range (N + 1), t.val ^ j • a j)
        =O[graphNoiseFilter] (fun t => t.val ^ (N + 1)) := by
  have basis := (nhdsGT_basis_Ioc (0 : ℝ)).comap (Subtype.val : Spectral.Noise → ℝ)
  constructor
  · rintro ⟨g, hg, C, δ, _, hδ, _, hrem⟩
    refine IsBigO.of_bound C (basis.eventually_iff.mpr ⟨δ, hδ, ?_⟩)
    intro t ht
    simpa only [hg t, Real.norm_of_nonneg (pow_nonneg t.property.1.le _)]
      using hrem t.val t.property.1 ht.2
  · intro h
    classical
    let g : ℝ → V := fun t => if ht : t ∈ Set.Ioc (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
    have hg (t : Spectral.Noise) : g t.val = f t := dite_eq_left t.property
    obtain ⟨C, hC, hbound⟩ := h.exists_pos
    obtain ⟨δ, hδ, hrem⟩ := basis.eventually_iff.mp hbound.bound
    refine ⟨g, hg, (hasOneSidedExpansion_iff_noise _ _ _).mpr
      ⟨C, min δ 1, hC, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩⟩
    intro t ht
    simpa only [hg t, Real.norm_of_nonneg (pow_nonneg t.property.1.le _)]
      using @hrem t ⟨t.property.1, ht.trans (min_le_left _ _)⟩

private theorem graph_expansion_order_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Spectral.Noise → V} {a : ℕ → V} {N : ℕ} (h : HasNoiseExpansion f a N) :
    HasNoiseExpansion f (fun _ => a 0) 0 := by
  have hpow (j : ℕ) :
      (fun t : Spectral.Noise => t.val ^ (j + 1)) =O[graphNoiseFilter] Subtype.val :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg t.property.1.le _),
        Real.norm_of_nonneg t.property.1.le]
      simpa only [pow_one] using
        pow_le_pow_of_le_one t.property.1.le t.property.2 (Nat.succ_le_succ (Nat.zero_le j)))
  have hsum : (fun t : Spectral.Noise => ∑ j ∈ Finset.range N, t.val ^ (j + 1) • a (j + 1))
      =O[graphNoiseFilter] Subtype.val := by
    have hterm (j : ℕ) :
        (fun t : Spectral.Noise => t.val ^ (j + 1) • a (j + 1))
          =O[graphNoiseFilter] (fun t => t.val ^ (j + 1)) :=
      IsBigO.of_bound ‖a (j + 1)‖ (Eventually.of_forall fun t =>
        (norm_smul_le _ _).trans_eq (mul_comm _ _))
    refine (IsBigO.sum (s := Finset.range N)
      (A := fun j (t : Spectral.Noise) => t.val ^ (j + 1) • a (j + 1))
      (fun j _ => (hterm j).trans (hpow j))).congr_left fun t => ?_
    rw [Finset.sum_apply]
  have he := ((graph_noise_expansion_iff.mp h).trans (hpow N)).add hsum
  apply graph_noise_expansion_iff.mpr
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_smul, pow_one]
  refine he.congr_left fun t => ?_
  rw [Finset.sum_range_succ', pow_zero, one_smul]
  abel

open scoped PowerSeries

/-- Entrywise remainders for the formal power series of graph iterates. -/
private abbrev GraphSeriesExpansion {I J : Type*} (N : ℕ)
    (A : Spectral.Noise → Matrix I J ℝ) (P : Matrix I J ℝ⟦X⟧) : Prop :=
  ∀ i j, (fun t => A t i j - (PowerSeries.trunc (N + 1) (P i j)).eval t.val)
    =O[graphNoiseFilter] (fun t => t.val ^ (N + 1))

open Classical in
private theorem graph_series_expansion_iff {I J : Type*} [Fintype I] [Fintype J]
    {N : ℕ} {A : Spectral.Noise → Matrix I J ℝ} {P : Matrix I J ℝ⟦X⟧} :
    GraphSeriesExpansion N A P ↔
      HasNoiseExpansion A (fun n => P.map (PowerSeries.coeff n)) N := by
  rw [graph_noise_expansion_iff]
  let e : (I → J → ℝ) ≃L[ℝ] Matrix I J ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  let r := fun t : Spectral.Noise =>
    A t - ∑ n ∈ Finset.range (N + 1), t.val ^ n • P.map (PowerSeries.coeff n)
  have hr (t : Spectral.Noise) (i : I) (j : J) :
      e.symm (r t) i j = A t i j - (PowerSeries.trunc (N + 1) (P i j)).eval t.val := by
    change r t i j = _
    simp only [r, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, PowerSeries.eval_trunc, mul_comm]
  constructor
  · intro h
    have he : (fun t => e.symm (r t)) =O[graphNoiseFilter] (fun t => t.val ^ (N + 1)) :=
      isBigO_pi.mpr fun i => isBigO_pi.mpr fun j => (h i j).congr_left fun t => (hr t i j).symm
    exact (e.symm.isBigO_comp_rev r graphNoiseFilter).trans he
  · intro h
    have he := (e.symm.isBigO_comp r graphNoiseFilter).trans h
    exact fun i j => ((isBigO_pi.mp (isBigO_pi.mp he i)) j).congr_left fun t => hr t i j

private theorem GraphSeriesExpansion.const {I J : Type*} (N : ℕ) (A : Matrix I J ℝ) :
    GraphSeriesExpansion N (fun _ => A) (A.map PowerSeries.C) := by
  intro i j
  simpa only [Matrix.map_apply, PowerSeries.trunc_C, Polynomial.eval_C, sub_self]
    using isBigO_zero (fun t : Spectral.Noise => t.val ^ (N + 1)) graphNoiseFilter

private theorem GraphSeriesExpansion.add {I J : Type*} {N : ℕ}
    {A B : Spectral.Noise → Matrix I J ℝ} {P Q : Matrix I J ℝ⟦X⟧}
    (hA : GraphSeriesExpansion N A P) (hB : GraphSeriesExpansion N B Q) :
    GraphSeriesExpansion N (fun t => A t + B t) (P + Q) :=
  fun i j => PowerSeries.isBigO_add_sub_eval_trunc_add (hA i j) (hB i j)

private theorem GraphSeriesExpansion.sub {I J : Type*} {N : ℕ}
    {A B : Spectral.Noise → Matrix I J ℝ} {P Q : Matrix I J ℝ⟦X⟧}
    (hA : GraphSeriesExpansion N A P) (hB : GraphSeriesExpansion N B Q) :
    GraphSeriesExpansion N (fun t => A t - B t) (P - Q) := by
  intro i j
  refine ((hA i j).sub (hB i j)).congr_left fun t => ?_
  simp only [Matrix.sub_apply, map_sub, Polynomial.eval_sub]
  abel

private theorem GraphSeriesExpansion.mul {I J H : Type*} [Fintype J] {N : ℕ}
    {A : Spectral.Noise → Matrix I J ℝ} {B : Spectral.Noise → Matrix J H ℝ}
    {P : Matrix I J ℝ⟦X⟧} {Q : Matrix J H ℝ⟦X⟧}
    (hA : GraphSeriesExpansion N A P) (hB : GraphSeriesExpansion N B Q) :
    GraphSeriesExpansion N (fun t => A t * B t) (P * Q) := by
  have ht : Tendsto (Subtype.val : Spectral.Noise → ℝ) graphNoiseFilter (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  intro i k
  simp only [Matrix.mul_apply]
  exact PowerSeries.isBigO_sum_sub_eval_trunc_sum Finset.univ fun j _ =>
    PowerSeries.isBigO_mul_sub_eval_trunc_mul ht (hA i j) (hB j k)

open Classical in
private theorem GraphSeriesExpansion.of_noiseExpansion {I J : Type*} [Fintype I] [Fintype J]
    {N : ℕ} {A : Spectral.Noise → Matrix I J ℝ} {a : ℕ → Matrix I J ℝ}
    (h : HasNoiseExpansion A a N) :
    GraphSeriesExpansion N A (Matrix.of fun i j => PowerSeries.mk fun n => a n i j) := by
  let P : Matrix I J ℝ⟦X⟧ := Matrix.of fun i j => PowerSeries.mk fun n => a n i j
  have he : (fun n => P.map (PowerSeries.coeff n)) = a := by
    funext n
    apply Matrix.ext
    intro i j
    exact PowerSeries.coeff_mk (R := ℝ) n (fun m => a m i j)
  exact (graph_series_expansion_iff (P := P)).mpr (he.symm ▸ h)

open Classical in
/-- Every finite iterate from zero has a jet through order `N` with zero constant term. -/
private theorem invariant_graph_iterate_expansion {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] (μ : ℝ) (J : Spectral.Noise → Matrix E E ℝ)
    (K : Spectral.Noise → Matrix F E ℝ) (L : Spectral.Noise → Matrix F F ℝ)
    (L₀ W : Matrix F F ℝ) {j : ℕ → Matrix E E ℝ} {k : ℕ → Matrix F E ℝ}
    {l : ℕ → Matrix F F ℝ} (hk₀ : k 0 = 0) {N : ℕ}
    (hj : HasNoiseExpansion J j N) (hk : HasNoiseExpansion K k N)
    (hl : HasNoiseExpansion L l N) (m : ℕ) :
    ∃ x : ℕ → Matrix F E ℝ, x 0 = 0 ∧ HasNoiseExpansion
      (fun t => (invariantGraphMap μ W (J t) (K t) (L t) L₀)^[m] 0) x N := by
  let Jp : Matrix E E ℝ⟦X⟧ := Matrix.of fun i s => PowerSeries.mk fun n => j n i s
  let Kp : Matrix F E ℝ⟦X⟧ := Matrix.of fun i s => PowerSeries.mk fun n => k n i s
  let Lp : Matrix F F ℝ⟦X⟧ := Matrix.of fun i s => PowerSeries.mk fun n => l n i s
  have hJp : GraphSeriesExpansion N J Jp := GraphSeriesExpansion.of_noiseExpansion hj
  have hKp : GraphSeriesExpansion N K Kp := GraphSeriesExpansion.of_noiseExpansion hk
  have hLp : GraphSeriesExpansion N L Lp := GraphSeriesExpansion.of_noiseExpansion hl
  let M := fun t => invariantGraphMap μ W (J t) (K t) (L t) L₀
  let T := fun (P : Matrix F E ℝ⟦X⟧) => W.map PowerSeries.C *
    (0 - Kp - (Lp - L₀.map PowerSeries.C) * P +
      P * (Jp - (μ • (1 : Matrix E E ℝ)).map PowerSeries.C) + P * Kpᵀ * P)
  have hT (n : ℕ) :
      GraphSeriesExpansion N (fun t => (M t)^[n] 0) (T^[n] 0) := by
    induction n with
    | zero =>
      simpa only [Function.iterate_zero_apply, Matrix.map_zero _ (map_zero PowerSeries.C)]
        using GraphSeriesExpansion.const N (0 : Matrix F E ℝ)
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      let A := fun t => (M t)^[n] 0
      let P := T^[n] 0
      change GraphSeriesExpansion N A P at ih
      change GraphSeriesExpansion N
        (fun t => W * (-K t - (L t - L₀) * A t + A t * (J t - μ • 1) + A t * (K t)ᵀ * A t))
        (W.map PowerSeries.C * (0 - Kp - (Lp - L₀.map PowerSeries.C) * P +
          P * (Jp - (μ • (1 : Matrix E E ℝ)).map PowerSeries.C) + P * Kpᵀ * P))
      have hzero := GraphSeriesExpansion.const N (0 : Matrix F E ℝ)
      rw [Matrix.map_zero _ (map_zero PowerSeries.C)] at hzero
      have hKt : GraphSeriesExpansion N (fun t => (K t)ᵀ) Kpᵀ :=
        fun i s => hKp s i
      have hLP := (hLp.sub (GraphSeriesExpansion.const N L₀)).mul ih
      have hPJ := ih.mul (hJp.sub (GraphSeriesExpansion.const N (μ • (1 : Matrix E E ℝ))))
      have hPKP := (ih.mul hKt).mul ih
      have hsum := (((hzero.sub hKp).sub hLP).add hPJ).add hPKP
      simpa only [zero_sub] using (GraphSeriesExpansion.const N W).mul hsum
  have hcK : Kp.map PowerSeries.constantCoeff = 0 := by
    ext i s
    simp only [Kp, Matrix.map_apply, Matrix.of_apply, PowerSeries.constantCoeff_mk, hk₀]
  have hc (n : ℕ) : (T^[n] 0).map PowerSeries.constantCoeff = 0 := by
    induction n with
    | zero => simp only [Function.iterate_zero_apply, Matrix.map_zero _ (map_zero _)]
    | succ n ih =>
      simp only [Function.iterate_succ_apply', T, Matrix.map_mul (f := PowerSeries.constantCoeff),
        Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), Matrix.map_zero _ (map_zero _),
        hcK, ih, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]
  exact ⟨fun n => (T^[m] 0).map (PowerSeries.coeff n),
    by simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc m,
    graph_series_expansion_iff.mp (hT m)⟩

open Classical in
/-- A small invariant graph has a jet through the same order as its block data. -/
theorem invariant_graph_expansion {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F] (μ : ℝ) (J : Spectral.Noise → Matrix E E ℝ)
    (K : Spectral.Noise → Matrix F E ℝ) (L : Spectral.Noise → Matrix F F ℝ)
    (L₀ : Matrix F F ℝ) [Nonempty F] (W : Matrix F F ℝ)
    (j : ℕ → Matrix E E ℝ) (k : ℕ → Matrix F E ℝ) (l : ℕ → Matrix F F ℝ)
    (hj₀ : j 0 = μ • 1) (hk₀ : k 0 = 0) (hl₀ : l 0 = L₀) (N : ℕ)
    (hj : HasNoiseExpansion J j N) (hk : HasNoiseExpansion K k N)
    (hl : HasNoiseExpansion L l N) (X : Spectral.Noise → Matrix F E ℝ)
    (hX : HasNoiseExpansion X (fun _ => 0) 0) (δ : ℝ) (hδ : 0 < δ)
    (hfix : ∀ t : Spectral.Noise, t.val ≤ δ →
      X t = invariantGraphMap μ W (J t) (K t) (L t) L₀ (X t)) :
    ∃ x : ℕ → Matrix F E ℝ, x 0 = 0 ∧ HasNoiseExpansion X x N := by
  let M := fun t => invariantGraphMap μ W (J t) (K t) (L t) L₀
  have hJ₀ : HasNoiseExpansion J (fun _ => μ • 1) 0 := by
    simpa only [hj₀] using graph_expansion_order_zero hj
  have hK₀ : HasNoiseExpansion K (fun _ => 0) 0 := by
    simpa only [hk₀] using graph_expansion_order_zero hk
  have hL₀ : HasNoiseExpansion L (fun _ => L₀) 0 := by
    simpa only [hl₀] using graph_expansion_order_zero hl
  obtain ⟨C, δM, hC, hδM, _, hM⟩ :=
    invariant_graph_map_bounds μ J K L L₀ W hJ₀ hK₀ hL₀
  obtain ⟨f, hf, CX, δX, hCX, hδX, _, hrem⟩ := hX
  have basis := (nhdsGT_basis_Ioc (0 : ℝ)).comap (Subtype.val : Spectral.Noise → ℝ)
  have window (r : ℝ) (hr : 0 < r) : ∀ᶠ t : Spectral.Noise in graphNoiseFilter, t.val ≤ r :=
    basis.eventually_iff.mpr ⟨r, hr, fun _ ht => ht.2⟩
  have htail : (fun t => X t - (M t)^[N] 0) =O[graphNoiseFilter]
      (fun t => t.val ^ (N + 1)) := by
    apply IsBigO.of_bound (C ^ (N + 1))
    filter_upwards [window δ hδ, window δM hδM, window δX hδX,
      window CX⁻¹ (inv_pos.mpr hCX), window (1 / (4 * C)) (by positivity)]
      with t ht htM htX htCX htC
    have hXnorm : ‖X t‖ ≤ 1 := by
      have hbound := hrem t.val t.property.1 htX
      simp only [hf t, Nat.zero_add, Finset.sum_range_one, pow_zero, one_smul, sub_zero,
        pow_one] at hbound
      exact hbound.trans ((mul_le_mul_of_nonneg_left htCX hCX.le).trans_eq
        (mul_inv_cancel₀ hCX.ne'))
    obtain ⟨hmap, hlip, hball⟩ := hM t htM
    have hq : C * t.val < 1 / 2 := by
      have h := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp htC
      linarith only [h]
    have hfixed : M t (X t) = X t := (hfix t ht).symm
    have hsmall : ‖X t‖ ≤ C * t.val := hfixed ▸ hmap (X t) hXnorm
    have herr := invariant_graph_iteration_tail (M t) C t
      (mul_nonneg hC.le t.property.1.le) hq (hball hq) hlip (X t) hfixed hsmall N
    rw [norm_sub_rev, Real.norm_of_nonneg (pow_nonneg t.property.1.le _)]
    exact herr.trans_eq (by rw [← pow_succ, mul_pow])
  obtain ⟨x, hx₀, hx⟩ := invariant_graph_iterate_expansion μ J K L L₀ W hk₀ hj hk hl N
  refine ⟨x, hx₀, graph_noise_expansion_iff.mpr ?_⟩
  exact (htail.add (graph_noise_expansion_iff.mp hx)).congr_left fun _ =>
    sub_add_sub_cancel _ _ _

end EyringKramer.Multiwell.Hierarchy

end
