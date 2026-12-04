/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, The Tau Ceti contributors
-/
module

public import EyringKramer.Localization.Objects
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Normed.Operator.Dense

/-! # Backward Euler approximation of the heat semigroup

Self-adjointness and nonnegativity give contractive resolvents through the
Tau Ceti resolvent API. The generator graph identifies their commutation with the semigroup.
On the operator domain the one-step error is `o(h)`. Commutation and the uniform
bound for the semigroup on a compact time interval control the telescoping sum.
Contractivity and density then extend convergence to every vector.

Resolvent existence and
the operator-norm bound use
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent` (Apache 2.0).
-/

public noncomputable section

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace EyringKramer.Localization

variable {H : Type*} [NormedAddCommGroup H]

section Normed

variable [NormedSpace ℝ H]

private theorem heat_semigroup_euler_limit_zero (A : H →ₗ.[ℝ] H)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) :
    ∃ R : ℕ → H →L[ℝ] H,
      (∀ n (x : H), 0 < (0 : ℝ) → ∃ hx : R n x ∈ A.domain,
        R n x + ((0 : ℝ) / (n + 1 : ℕ)) • A ⟨R n x, hx⟩ = x) ∧
      ((0 : ℝ) = 0 → ∀ n, R n = ContinuousLinearMap.id ℝ H) ∧
      ∀ x : H, Tendsto (fun n : ℕ => ((R n) ^ (n + 1)) x) atTop (𝓝 (P 0 x)) := by
  refine ⟨fun _ => ContinuousLinearMap.id ℝ H, ?_, ?_, ?_⟩
  · intro n x ht
    exact (lt_irrefl (0 : ℝ) ht).elim
  · intro _ n
    rfl
  · intro x
    rw [hP.1]
    simpa only [← ContinuousLinearMap.one_def, one_pow, one_apply_eq_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

private theorem norm_pow_apply_le (R : H →L[ℝ] H)
    (hR : ∀ x : H, ‖R x‖ ≤ ‖x‖) (n : ℕ) (x : H) :
    ‖(R ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, le_refl]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hR _).trans ih

private theorem norm_pow_sub_apply_le_of_bound (R S : H →L[ℝ] H)
    (hR : ∀ x : H, ‖R x‖ ≤ ‖x‖) (hcomm : Commute R S) (C : ℝ) (n : ℕ)
    (hS : ∀ k ≤ n, ∀ z : H, ‖(S ^ k) z‖ ≤ C * ‖z‖) (x : H) :
    ‖(R ^ n) x - (S ^ n) x‖ ≤ (n : ℝ) * C * ‖R x - S x‖ := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    have hc : R ((S ^ n) x) = (S ^ n) (R x) :=
      congrArg (fun T : H →L[ℝ] H => T x) (hcomm.pow_right n).eq
    have heq : (R ^ (n + 1)) x - (S ^ (n + 1)) x =
        R ((R ^ n) x - (S ^ n) x) + (S ^ n) (R x - S x) := by
      rw [pow_succ' R, pow_succ S]
      simp only [mul_apply_eq_comp, map_sub, hc]
      abel
    have ih' := ih (fun k hk => hS k (hk.trans (Nat.le_succ n)))
    rw [heq]
    calc
      _ ≤ ‖R ((R ^ n) x - (S ^ n) x)‖ + ‖(S ^ n) (R x - S x)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * C * ‖R x - S x‖ + C * ‖R x - S x‖ :=
        add_le_add ((hR _).trans ih') (hS n (Nat.le_succ n) _)
      _ = ((n + 1 : ℕ) : ℝ) * C * ‖R x - S x‖ := by push_cast; ring

private theorem tendsto_apply_of_dense_contractions {D : Set H} (hD : Dense D)
    (T : ℕ → H →L[ℝ] H) (G : H →L[ℝ] H)
    (hT : ∀ n (x : H), ‖T n x‖ ≤ ‖x‖)
    (hconv : ∀ y ∈ D, Tendsto (fun n => T n y) atTop (𝓝 (G y))) (x : H) :
    Tendsto (fun n => T n x) atTop (𝓝 (G x)) := by
  apply ContinuousLinearMap.tendsto_apply_of_dense (𝕜 := ℝ) hD (C := 1) ?_ hconv x
  exact .of_forall fun n => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => by simpa only [one_mul] using hT n z)

end Normed

section Hilbert

variable [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem neg_mul_norm_le_norm_smul_sub (A : H →ₗ.[ℝ] H)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) (t : ℝ) (u : A.domain) :
    -t * ‖(u : H)‖ ≤ ‖t • (u : H) - A u‖ := by
  have hγ : ∀ x : A.domain, (0 : ℝ) * ‖(x : H)‖ ^ 2 ≤
      RCLike.re (inner ℝ (A x) (x : H)) := by
    intro x
    change 0 * ‖(x : H)‖ ^ 2 ≤ ⟪A x, (x : H)⟫
    rw [zero_mul, real_inner_comm]
    exact hnonneg x
  simpa only [zero_sub, RCLike.ofReal_real_eq_id, id_eq] using
    LinearPMap.sub_mul_norm_le_norm_smul_sub (𝕜 := ℝ) hγ t u

omit [CompleteSpace H] in
private theorem norm_le_norm_add_smul_apply
    (A : H →ₗ.[ℝ] H) (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫)
    {h : ℝ} (hh : 0 ≤ h) (u : A.domain) :
    ‖(u : H)‖ ≤ ‖(u : H) + h • A u‖ := by
  rcases hh.eq_or_lt with rfl | hh
  · simp only [zero_smul, add_zero, le_refl]
  have hb := neg_mul_norm_le_norm_smul_sub A hnonneg (-h⁻¹) u
  have hshift : (-h⁻¹) • (u : H) - A u = (-h⁻¹) • ((u : H) + h • A u) := by
    rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hh.ne', neg_one_smul,
      sub_eq_add_neg]
  rw [neg_neg, hshift, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hh)] at hb
  exact le_of_mul_le_mul_left hb (inv_pos.mpr hh)

private theorem exists_resolvent (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) {h : ℝ} (hh : 0 < h) :
    ∃ R : H →L[ℝ] H, (∀ x, ‖R x‖ ≤ ‖x‖) ∧
      ∀ x, ∃ hx : R x ∈ A.domain, R x + h • A ⟨R x, hx⟩ = x := by
  let z : ℝ := -h⁻¹
  have hzabs : |z| = h⁻¹ := by
    dsimp [z]
    rw [abs_neg, abs_of_pos (inv_pos.mpr hh)]
  have hzh : z * h = -1 := by
    dsimp [z]
    rw [neg_mul, inv_mul_cancel₀ hh.ne']
  have hbound (u : A.domain) : h⁻¹ * ‖(u : H)‖ ≤ ‖z • (u : H) - A u‖ := by
    simpa only [z, neg_neg] using neg_mul_norm_le_norm_smul_sub A hnonneg (-h⁻¹) u
  have hz : z ∈ A.resolventSet := hA.mem_resolventSet_of_norm_le (inv_pos.mpr hh) hbound
  have hnorm : ‖A.resolvent z‖ ≤ h := by
    simpa only [inv_inv] using hA.norm_resolvent_le_of_norm_le (inv_pos.mpr hh) hbound
  let R : H →L[ℝ] H := z • A.resolvent z
  have hmem (x : H) : R x ∈ A.domain :=
    A.domain.smul_mem z (LinearPMap.resolvent_mem_domain hz x)
  refine ⟨R, fun x => ?_, fun x => ⟨hmem x, ?_⟩⟩
  · change ‖z • A.resolvent z x‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_eq_abs, hzabs]
    calc
      _ ≤ h⁻¹ * (h * ‖x‖) := mul_le_mul_of_nonneg_left
        ((A.resolvent z).le_of_opNorm_le hnorm x) (inv_nonneg.mpr hh.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  · have happly : A ⟨R x, hmem x⟩ =
        z • A ⟨A.resolvent z x, LinearPMap.resolvent_mem_domain hz x⟩ := by
      change A (z • ⟨A.resolvent z x, LinearPMap.resolvent_mem_domain hz x⟩) = _
      exact A.map_smul z _
    change z • A.resolvent z x + h • A ⟨R x, hmem x⟩ = x
    rw [happly, smul_smul, mul_comm h z, hzh, neg_one_smul, ← sub_eq_add_neg]
    exact LinearPMap.smul_sub_apply_resolvent hz x

omit [CompleteSpace H] in
private theorem resolvent_unique (A : H →ₗ.[ℝ] H)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) {h : ℝ} (hh : 0 ≤ h)
    (u v : A.domain) (heq : (u : H) + h • A u = (v : H) + h • A v) :
    (u : H) = v := by
  have hl := norm_le_norm_add_smul_apply A hnonneg hh (u - v)
  have hz : ((u - v : A.domain) : H) + h • A (u - v) = 0 := by
    simp only [Submodule.coe_sub, LinearPMap.map_sub, smul_sub]
    have : (u : H) - v + (h • A u - h • A v) =
        ((u : H) + h • A u) - ((v : H) + h • A v) := by abel
    rw [this, heq, sub_self]
  rw [hz, norm_zero] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)

omit [CompleteSpace H] in
private theorem resolvent_sub_self (A : H →ₗ.[ℝ] H)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫) {h : ℝ} (hh : 0 ≤ h)
    (R : H →L[ℝ] H)
    (hR : ∀ x, ∃ hx : R x ∈ A.domain, R x + h • A ⟨R x, hx⟩ = x)
    (u : A.domain) : R u - u = -h • R (A u) := by
  obtain ⟨hv, hvEq⟩ := hR ((u : H) + h • A u)
  have hinv : R ((u : H) + h • A u) = (u : H) :=
    resolvent_unique A hnonneg hh ⟨_, hv⟩ u hvEq
  rw [map_add, map_smul] at hinv
  calc
    R u - u = R u - (R u + h • R (A u)) := by rw [hinv]
    _ = -h • R (A u) := by module

omit [CompleteSpace H] in
private theorem heat_semigroup_map_graph (A : H →ₗ.[ℝ] H)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) (s : ℝ≥0)
    (u : A.domain) : (P s u, P s (A u)) ∈ A.graph := by
  have hlim := (hP.2.2.2 (u : H) (A u)).mp (A.mem_graph_iff.mpr ⟨u, rfl, rfl⟩)
  have hmap := ((P s).continuous.tendsto _).comp hlim
  rw [map_neg] at hmap
  apply (hP.2.2.2 _ _).mpr
  refine hmap.congr (fun t => ?_)
  simp only [Function.comp_apply]
  rw [map_smul, map_sub]
  congr 2
  have hcomm : (P s).comp (P t) = (P t).comp (P s) := by
    rw [← hP.2.1 s t, ← hP.2.1 t s, add_comm]
  exact congrArg (fun T : H →L[ℝ] H => T u) hcomm

omit [CompleteSpace H] in
private theorem resolvent_commute (A : H →ₗ.[ℝ] H)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) {h : ℝ} (hh : 0 ≤ h)
    (R : H →L[ℝ] H)
    (hR : ∀ x, ∃ hx : R x ∈ A.domain, R x + h • A ⟨R x, hx⟩ = x)
    (s : ℝ≥0) : Commute R (P s) := by
  apply DFunLike.ext
  intro x
  change R (P s x) = P s (R x)
  obtain ⟨hu, hueq⟩ := hR x
  obtain ⟨hv, hveq⟩ := hR (P s x)
  obtain ⟨w, hw, hAw⟩ := A.mem_graph_iff.mp (heat_semigroup_map_graph A P hP s ⟨_, hu⟩)
  have hwEq : (w : H) + h • A w = P s x := by
    rw [hw, hAw, ← map_smul, ← map_add, hueq]
  have huniq := resolvent_unique A hnonneg hh ⟨_, hv⟩ w (hveq.trans hwEq.symm)
  exact huniq.trans hw

private theorem resolvents_tendsto (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (R : ℕ → H →L[ℝ] H) (hnorm : ∀ n x, ‖R n x‖ ≤ ‖x‖)
    (hR : ∀ n x, ∃ hx : R n x ∈ A.domain, R n x + a n • A ⟨R n x, hx⟩ = x)
    (x : H) : Tendsto (fun n => R n x) atTop (𝓝 x) := by
  apply tendsto_apply_of_dense_contractions hA.dense_domain R (ContinuousLinearMap.id ℝ H)
    hnorm (fun y hy => ?_) x
  let u : A.domain := ⟨y, hy⟩
  have hb (n : ℕ) : ‖R n y - y‖ ≤ |a n| * ‖A u‖ := by
    rw [resolvent_sub_self A hnonneg (ha n) (R n) (hR n) u,
      norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (hnorm n _) (abs_nonneg _)
  have hz : Tendsto (fun n => |a n| * ‖A u‖) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using ha0.abs.mul_const ‖A u‖
  simpa only [sub_add_cancel, ContinuousLinearMap.id_apply, zero_add] using
    (squeeze_zero_norm (fun n => hb n) hz).add_const y

private theorem heat_semigroup_uniform_bound (A : H →ₗ.[ℝ] H)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 t, ‖P s‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun s : Set.Icc (0 : ℝ≥0) t => P s)
    (fun x => by
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.2.2.1 x).continuousOn
      exact ⟨K, fun s => hK s s.property⟩)
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC ⟨s, hs⟩).trans (le_max_left _ _)⟩

omit [CompleteSpace H] in
private theorem heat_semigroup_nat_mul (A : H →ₗ.[ℝ] H)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) (s : ℝ≥0) (k : ℕ) :
    P ((k : ℝ≥0) * s) = (P s) ^ k := by
  let F : Multiplicative ℝ≥0 →* (H →L[ℝ] H) :=
    { toFun := fun t => P t.toAdd
      map_one' := hP.1.trans ContinuousLinearMap.one_def.symm
      map_mul' := fun a b => hP.2.1 a.toAdd b.toAdd }
  rw [← nsmul_eq_mul]
  exact map_pow F (Multiplicative.ofAdd s) k

/-- The backward Euler resolvent products converge strongly to the heat semigroup. -/
theorem heat_semigroup_euler_limit (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hnonneg : ∀ u : A.domain, 0 ≤ ⟪(u : H), A u⟫)
    (P : ℝ≥0 → H →L[ℝ] H) (hP : IsHeatSemigroup A P) :
    ∀ t : ℝ≥0, ∃ R : ℕ → H →L[ℝ] H,
      (∀ n (x : H), 0 < (t : ℝ) → ∃ hx : R n x ∈ A.domain,
        R n x + ((t : ℝ) / (n + 1 : ℕ)) • A ⟨R n x, hx⟩ = x) ∧
      ((t : ℝ) = 0 → ∀ n, R n = ContinuousLinearMap.id ℝ H) ∧
      ∀ x : H, Tendsto (fun n : ℕ => ((R n) ^ (n + 1)) x) atTop (𝓝 (P t x)) := by
  intro t
  by_cases ht : (t : ℝ) = 0
  · have ht' : t = 0 := NNReal.coe_eq_zero.mp ht
    subst t
    exact heat_semigroup_euler_limit_zero A P hP
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht)
  let a : ℕ → ℝ := fun n => (t : ℝ) / (n + 1 : ℕ)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [a, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_nhds.div_atTop hn :
        Tendsto (fun n : ℕ => (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  choose R hnorm hR using fun n => exists_resolvent A hA hnonneg (ha n)
  refine ⟨R, fun n x _ => hR n x, fun hz => (ht hz).elim, ?_⟩
  let τ : ℕ → ℝ≥0 := fun n => ⟨a n, (ha n).le⟩
  have hτ : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => ha n⟩
    exact NNReal.tendsto_coe.mp ha0
  have htime (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0) * τ n = t := by
    apply NNReal.eq
    change ((n + 1 : ℕ) : ℝ) * ((t : ℝ) / (n + 1 : ℕ)) = (t : ℝ)
    field_simp
  obtain ⟨C, _, hC⟩ := heat_semigroup_uniform_bound A P hP t
  apply tendsto_apply_of_dense_contractions hA.dense_domain
    (fun n => (R n) ^ (n + 1)) (P t)
    (fun n x => norm_pow_apply_le (R n) (hnorm n) (n + 1) x) (fun y hy => ?_)
  let u : A.domain := ⟨y, hy⟩
  have hqR : Tendsto (fun n => (a n)⁻¹ • (R n y - y)) atTop (𝓝 (-A u)) := by
    have hr := (resolvents_tendsto A hA hnonneg a (fun n => (ha n).le) ha0
      R hnorm hR (A u)).neg
    refine hr.congr (fun n => ?_)
    rw [resolvent_sub_self A hnonneg (ha n).le (R n) (hR n) u,
      smul_smul, mul_neg, inv_mul_cancel₀ (ha n).ne', neg_one_smul]
  have hqP : Tendsto (fun n => (a n)⁻¹ • (P (τ n) y - y)) atTop (𝓝 (-A u)) :=
    ((hP.2.2.2 y (A u)).mp (A.mem_graph_iff.mpr ⟨u, rfl, rfl⟩)).comp hτ
  have hdiff : Tendsto (fun n => (a n)⁻¹ • (R n y - y) -
      (a n)⁻¹ • (P (τ n) y - y)) atTop (𝓝 0) := by
    simpa only [sub_self] using hqR.sub hqP
  have hscaled : Tendsto
      (fun n => (((n + 1 : ℕ) : ℝ) • (R n y - P (τ n) y))) atTop (𝓝 0) := by
    have hs := hdiff.const_smul (t : ℝ)
    rw [smul_zero] at hs
    refine hs.congr (fun n => ?_)
    have hcoef : (t : ℝ) * (a n)⁻¹ = ((n + 1 : ℕ) : ℝ) := by
      dsimp [a]
      field_simp
    rw [← smul_sub, sub_sub_sub_cancel_right, smul_smul, hcoef]
  have hzero : Tendsto
      (fun n => C * ‖((n + 1 : ℕ) : ℝ) • (R n y - P (τ n) y)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hscaled.norm.const_mul C
  have hb (n : ℕ) : ‖((R n) ^ (n + 1)) y - P t y‖ ≤
      C * ‖((n + 1 : ℕ) : ℝ) • (R n y - P (τ n) y)‖ := by
    have hpow (k : ℕ) (hk : k ≤ n + 1) (z : H) :
        ‖((P (τ n)) ^ k) z‖ ≤ C * ‖z‖ := by
      rw [← heat_semigroup_nat_mul A P hP]
      have hkt : (k : ℝ≥0) * τ n ≤ t := by
        rw [← htime n]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (τ n).coe_nonneg
      exact (P ((k : ℝ≥0) * τ n)).le_of_opNorm_le (hC _ ⟨by positivity, hkt⟩) z
    have hh := norm_pow_sub_apply_le_of_bound (R n) (P (τ n)) (hnorm n)
      (resolvent_commute A hnonneg P hP (ha n).le (R n) (hR n) (τ n)) C (n + 1) hpow y
    rw [← heat_semigroup_nat_mul A P hP, htime n] at hh
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) * C * ‖R n y - P (τ n) y‖ := hh
      _ = C * (((n + 1 : ℕ) : ℝ) * ‖R n y - P (τ n) y‖) := by ring
  simpa only [sub_add_cancel, zero_add] using
    (squeeze_zero_norm hb hzero).add_const (P t y)

end Hilbert

end EyringKramer.Localization

end
