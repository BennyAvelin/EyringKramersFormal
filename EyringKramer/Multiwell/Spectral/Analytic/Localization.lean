/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Indexing
public import EyringKramer.Multiwell.Spectral.Geometry.Cores
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Spectral.Analytic.AnnularTail
import EyringKramer.Multiwell.Spectral.Geometry.FastBarrier
import EyringKramer.Multiwell.Spectral.Geometry.DescentChains
import EyringKramer.Multiwell.Analytic.LowCubeChains
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import EyringKramer.Multiwell.Spectral.Local.References

/-! # Localization by slow reference means

Restricting the free-vertex vector of reference-cube means to the slow vertices gives
the slow anchor vector. The weighted square norm of this vector and the Gibbs mass of
a Dirichlet function bound each other up to energy and localization errors.
-/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The slow part of the same full free-vertex anchor vector. -/
def slowAnchor (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (c : FreeVector G D) : SlowVector G A D h :=
  restrictSlow G A D h c

/-- The slow anchor at a vertex equals the full anchor at that vertex. -/
@[simp] theorem slowAnchor_apply (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (h : ℝ) (c : FreeVector G D)
    (v : SlowVertex G A D h) : slowAnchor G A D h c v = c v.val := rfl

set_option linter.unusedVariables false in
/-- The slow anchor uses the same reference-cube means as the full anchor vector. -/
theorem slowAnchor_eq_restrict {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa : ℝ) (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε) :
    let c : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f));
    slowAnchor G A D 0 c = restrictSlow G A D 0 c ∧
      ∀ v : SlowVertex G A D 0, slowAnchor G A D 0 c v =
        EyringKramer.Multiwell.Comparison.referenceMean (Q v.val.val).cube.set f := by
  exact ⟨rfl, fun _ => rfl⟩

open MeasureTheory Set in
open scoped Laplacian in
/-- A fixed radius splits the Gibbs mass into slow-core, compact off-core, and energy terms. -/
theorem exists_localization_radius {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) :
    ∃ R : ℝ, 1 ≤ R ∧ (slowCores G A D 0 ⊆ {x : Point d | ‖x‖ < R}) ∧
      (∀ x : Point d, R ≤ ‖x‖ → 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) ∧
      let Y := (Metric.closedBall (0 : Point d) (R + 1) \ interior (slowCores G A D 0));
      IsCompact Y ∧ ∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
          massSq U ε f ≤ (∫ x in slowCores G A D 0, (f x) ^ 2 ∂gibbs U.U ε) +
            9 * (∫ x in Y, (f x) ^ 2 ∂gibbs U.U ε) + 2 * formEnergy U ε g := by
  obtain ⟨_, hUnion, hCore⟩ := slowCore_eq_union G A D
  have hCores : IsCompact (slowCores G A D 0) := by
    rw [hUnion]
    exact isCompact_iUnion fun v => (hCore v).1
  obtain ⟨K, hK, hconf⟩ := U.confinement
  obtain ⟨R, hR, hRadius⟩ := (hCores.union hK).isBounded.subset_ball_lt 1 0
  have hInside (x : Point d) (hx : x ∈ slowCores G A D 0 ∪ K) : ‖x‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hRadius hx
  have hCoresR : slowCores G A D 0 ⊆ {x : Point d | ‖x‖ < R} :=
    fun x hx => hInside x (Or.inl hx)
  have hConfR (x : Point d) (hx : R ≤ ‖x‖) :
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2 :=
    hconf x fun hxK => (not_lt_of_ge hx) (hInside x (Or.inr hxK))
  let B := Metric.closedBall (0 : Point d) (R + 1)
  let Y := B \ interior (slowCores G A D 0)
  refine ⟨R, hR.le, hCoresR, hConfR, (isCompact_closedBall _ _).diff isOpen_interior, ?_⟩
  intro ε f g hfg
  let I (s : Set (Point d)) : ℝ := ∫ x in s, (f x) ^ 2 ∂gibbs U.U ε
  let annulus : Set (Point d) := {x | R < ‖x‖ ∧ ‖x‖ < R + 1}
  change massSq U ε f ≤ I (slowCores G A D 0) + 9 * I Y + 2 * formEnergy U ε g
  have hf : MemWeightedH1 U.U ε f g := ⟨hfg.1, Lp.memLp f, Lp.memLp g⟩
  have hint := hf.2.1.integrable_sq
  have hExterior : Bᶜ = {x : Point d | R + 1 < ‖x‖} := by
    ext x
    simp only [B, mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_ofPred_eq]
  have hInt : interior (slowCores G A D 0) ⊆ B := by
    intro x hx
    have hxR : ‖x‖ < R := hCoresR (interior_subset hx)
    exact mem_closedBall_zero_iff.mpr (hxR.le.trans (le_add_of_nonneg_right zero_le_one))
  have hAnnulus : annulus ⊆ Y := fun x hx =>
    ⟨mem_closedBall_zero_iff.mpr hx.2.le,
      fun hxInt => (not_lt_of_ge hx.1.le) (hCoresR (interior_subset hxInt))⟩
  have hCoreMass : I (interior (slowCores G A D 0)) ≤ I (slowCores G A D 0) :=
    setIntegral_mono_set hint.integrableOn (ae_of_all _ fun x => sq_nonneg (f x))
      (ae_of_all _ interior_subset)
  have hAnnMass : I annulus ≤ I Y :=
    setIntegral_mono_set hint.integrableOn (ae_of_all _ fun x => sq_nonneg (f x))
      (ae_of_all _ hAnnulus)
  have hAnnNonneg : 0 ≤ I annulus :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg (f x))
  have hTail : I Bᶜ ≤ 2 * formEnergy U ε g + 8 * (ε : ℝ) * I annulus := by
    rw [hExterior, formEnergy_eq_gibbsEnergy]
    exact annular_tail_bound U R hR.le hConfR ε f g hf
  have hAnnBound : 8 * (ε : ℝ) * I annulus ≤ 8 * I Y := by
    have hCoeff : 8 * (ε : ℝ) ≤ 8 := mul_le_of_le_one_right (by norm_num) ε.property.2
    exact mul_le_mul hCoeff hAnnMass hAnnNonneg (by norm_num)
  have hSplit : massSq U ε f = I (interior (slowCores G A D 0)) + I Y + I Bᶜ := by
    have hBall : I (B ∩ interior (slowCores G A D 0)) + I Y = I B :=
      integral_inter_add_sdiff isOpen_interior.measurableSet hint.integrableOn
    rw [inter_eq_right.mpr hInt] at hBall
    rw [hBall, massSq_eq_integral]
    exact (integral_add_compl Metric.isClosed_closedBall.measurableSet hint).symm
  linarith only [hSplit, hCoreMass, hTail, hAnnBound]

set_option linter.unusedVariables false in
open MeasureTheory Set in
/-- The slow cores are controlled by their fixed reference means and the form energy. -/
theorem localization_core_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    ∃ C : ℝ, 0 < C ∧
      (∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g → ∀ v : SlowVertex G A D 0,
          (∫ x in slowCore A 0 v.val.val.val, (f x - a ε f v.val) ^ 2 ∂gibbs U.U ε) ≤
            C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) ∧
      (∀ (ε : Noise) (τ : ℝ), 0 < τ → τ ≤ 1 → ∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
          (∫ x in slowCores G A D 0, (f x) ^ 2 ∂gibbs U.U ε) ≤ (1 + τ) * Sμ ε f +
            2 * ((slowVertices G A D 0).card : ℝ) * C * τ⁻¹ * (ε : ℝ)⁻¹ *
              Real.exp ((J + η) / ε) * formEnergy U ε g) := by
  classical
  intro J _γ₀ _c₀ a M Sμ _Fμ
  let K (v : SlowVertex G A D 0) := slowCore A 0 v.val.val.val
  let Jv (v : SlowVertex G A D 0) :=
    EyringKramer.Multiwell.Comparison.anchorClimb N v.val.val (ref v.val.val) (K v)
  obtain ⟨_, hUnion, hCore⟩ := slowCore_eq_union G A D
  choose Cv hCv using fun v : SlowVertex G A D 0 =>
    compact_anchor_estimate G N ref href ηa hηa Q v.val.val (K v) (hCore v).1 (hCore v).2.1
  let C := 1 + ∑ v : SlowVertex G A D 0, max (Cv v) 0
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun v _ => le_max_right (Cv v) 0)
  have hCvC (v : SlowVertex G A D 0) : Cv v ≤ C := by
    calc
      Cv v ≤ max (Cv v) 0 := le_max_left _ _
      _ ≤ ∑ w : SlowVertex G A D 0, max (Cv w) 0 :=
        Finset.single_le_sum (fun w _ => le_max_right (Cv w) 0) (Finset.mem_univ v)
      _ ≤ C := le_add_of_nonneg_left zero_le_one
  have hJv (v : SlowVertex G A D 0) : Jv v ≤ J := by
    obtain ⟨_, _, hnonneg, hle⟩ := slow_reference_height_and_climb G A D hD hne 0 N ref href h₁ v
    dsimp only [Jv, EyringKramer.Multiwell.Comparison.anchorClimb]
    split_ifs
    · exact hnonneg.trans hle
    · exact hle
  have hbound (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε)
      (hfg : DirichletGradient U ε (targetSet A D) f g) (v : SlowVertex G A D 0) :
      (∫ x in K v, (f x - a ε f v.val) ^ 2 ∂gibbs U.U ε) ≤
        C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g := by
    have hε := ε.property.1.le
    have hf : MemWeightedH1 U.U ε f g := ⟨hfg.1, Lp.memLp f, Lp.memLp g⟩
    have hlocal := hCv v ε f g hf
    rw [← formEnergy_eq_gibbsEnergy U ε g] at hlocal
    refine hlocal.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (hCvC v) (inv_nonneg.mpr hε))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add (hJv v) hη) hε))
        (Real.exp_nonneg _) (mul_nonneg hC.le (inv_nonneg.mpr hε))
    · rw [formEnergy_eq_gibbsEnergy]
      exact gibbsEnergy_self_nonneg U ε g
  refine ⟨C, hC, hbound, ?_⟩
  intro ε τ hτ hτ₁ f g hfg
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  let E := C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g
  have hf : MemLp f 2 μ := Lp.memLp f
  have hdisjoint : Pairwise (fun v w => Disjoint (K v) (K w)) := by
    intro v w hvw
    rw [Set.disjoint_left]
    intro x hxv hxw
    obtain ⟨p, _, hp⟩ := G.vertex_cluster _ v.val.val.property
    obtain ⟨q, _, hq⟩ := G.vertex_cluster _ w.val.val.property
    have hvx := hp.trans (connectedComponentIn_eq (hp ▸ (hCore v).2.1 hxv))
    have hwx := hq.trans (connectedComponentIn_eq (hq ▸ (hCore w).2.1 hxw))
    exact hvw (Subtype.ext (Subtype.ext (Subtype.ext (hvx.trans hwx.symm))))
  have hτinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ₁
  have hCoeff : 1 + τ⁻¹ ≤ 2 * τ⁻¹ := by linarith only [hτinv]
  have hYoung (u c : ℝ) : u ^ 2 ≤ (1 + τ) * c ^ 2 + (2 * τ⁻¹) * (u - c) ^ 2 := by
    calc
      u ^ 2 ≤ (1 + τ) * c ^ 2 + (1 + τ⁻¹) * (u - c) ^ 2 := by
        nlinarith only [two_mul_le_add_mul_sq (a := c) (b := u - c) hτ]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
  rw [hUnion, integral_iUnion_fintype (fun v => (hCore v).1.measurableSet)
    hdisjoint (fun _ => hf.integrable_sq.integrableOn)]
  calc
    _ ≤ ∑ v : SlowVertex G A D 0, ((1 + τ) * (M ε v.val * (a ε f v.val) ^ 2) +
        2 * τ⁻¹ * E) := by
      apply Finset.sum_le_sum
      intro v _
      let c := a ε f v.val
      have hdev : IntegrableOn (fun x => (f x - c) ^ 2) (K v) μ :=
        (hf.sub (memLp_const c)).integrable_sq.integrableOn
      have hconst : IntegrableOn (fun _ : Point d => (1 + τ) * c ^ 2) (K v) μ :=
        (integrable_const _).integrableOn
      have hmass : μ.real (K v) ≤ M ε v.val := by
        change μ.real (K v) ≤ clusterMass A (G.vertex_cluster _ v.val.val.property) ε
        rw [(Interfaces.clusterMass_eq_gibbs A _ (G.vertex_cluster _ v.val.val.property) ε).1]
        exact measureReal_mono (hCore v).2.2
      calc
        _ ≤ ∫ x in K v, (1 + τ) * c ^ 2 + (2 * τ⁻¹) * (f x - c) ^ 2 ∂μ :=
          integral_mono hf.integrable_sq.integrableOn
            (Integrable.add hconst (hdev.const_mul (2 * τ⁻¹))) (fun x => hYoung (f x) c)
        _ = (1 + τ) * (μ.real (K v) * c ^ 2) +
            2 * τ⁻¹ * (∫ x in K v, (f x - c) ^ 2 ∂μ) := by
          rw [integral_add hconst (hdev.const_mul _), setIntegral_const, smul_eq_mul,
            integral_const_mul]
          ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass (sq_nonneg _))
            (by positivity))
          (mul_le_mul_of_nonneg_left (hbound ε f g hfg v) (by positivity))
    _ = (1 + τ) * Sμ ε f + ((slowVertices G A D 0).card : ℝ) * (2 * τ⁻¹ * E) := by
      simp only [Sμ, slowAnchor_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      ring
    _ = _ := by dsimp only [E]; ring

private theorem localizationClusterMass_nonneg (A : MinimumBalls L)
    (v : Set (Point d)) (hv : IsCluster L v) (ε : Noise) : 0 ≤ clusterMass A hv ε := by
  rw [(Interfaces.clusterMass_eq_gibbs A v hv ε).1]
  exact MeasureTheory.measureReal_nonneg

private theorem slowAnchorMass_nonneg (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (ε : Noise) (c : FreeVector G D) :
    0 ≤ ∑ v : SlowVertex G A D 0,
      clusterMass A (G.vertex_cluster v.val.val.val v.val.val.property) ε *
        (slowAnchor G A D 0 c v) ^ 2 := by
  refine Finset.sum_nonneg fun (v : SlowVertex G A D 0) _ => mul_nonneg ?_ (sq_nonneg _)
  let w : ↥G.V := v.val.val
  exact localizationClusterMass_nonneg A w.val (G.vertex_cluster w.val w.property) ε

set_option linter.unusedVariables false in
open MeasureTheory Set in
open scoped Laplacian in
/-- The compact off-core mass has an exponentially small slow-anchor contribution. -/
theorem localization_offcore_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) (R : ℝ) (hR : 1 ≤ R)
    (hcore : slowCores G A D 0 ⊆ {x : Point d | ‖x‖ < R})
    (hconf : ∀ x : Point d, R ≤ ‖x‖ →
      1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) :
    let Y := (Metric.closedBall (0 : Point d) (R + 1) \ interior (slowCores G A D 0))
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    ∃ C : ℝ, ∀ (ε : Noise) (f : ScalarL2 U ε) (g : VectorL2 U ε),
      DirichletGradient U ε (targetSet A D) f g →
        (∫ x in Y, (f x) ^ 2 ∂gibbs U.U ε) ≤
          C * Real.exp (-c₀ / ε) * Sμ ε f +
            C * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g := by
  classical
  intro Y J γ₀ c₀ a M Sμ _Fμ
  have hY : IsCompact Y := (isCompact_closedBall _ _).diff isOpen_interior
  have hYoff : Y ∩ interior (slowCores G A D 0) = ∅ :=
    disjoint_iff_inter_eq_empty.mp disjoint_sdiff_left
  obtain ⟨n, P, e, CY, hCY, hcover, hdev, hgap⟩ :=
    descent_chains G A D hD hne N ref href h₁ ηa hηa Q η hη Y hY
  obtain ⟨hγ, ⟨cA, hcA, hball⟩, _⟩ :=
    offcore G A D hD hne (N.above_h.trans N.below_H) h₁
  have hrate : γ₀ / 2 - c₀ = γ₀ / 4 := by
    rw [show c₀ = γ₀ / 4 from (offCoreGap_eq G A D hD hne).2.2.1]
    ring
  obtain ⟨B, hB, hdecay⟩ :=
    Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity) (γ₀ / 4) (by positivity)
  let V := ∑ k : Fin n, volume.real (P k).set
  let Cmass := V / cA * B
  let C := max (2 * (n : ℝ) * Cmass) (2 * (n : ℝ) * CY)
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hCmass : 0 ≤ Cmass := mul_nonneg (div_nonneg hV hcA.le) hB.le
  have hPk (k : Fin n) : volume (P k).set ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono
      (Poisson.cube_subset_closedBall (P k)))
  refine ⟨C, ?_⟩
  intro ε f g hfg
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  let W := (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g
  let Z := Real.exp (-c₀ / ε)
  have hε := ε.property.1
  have hW : 0 ≤ W := by
    dsimp only [W]
    rw [formEnergy_eq_gibbsEnergy]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (Real.exp_nonneg _))
      (gibbsEnergy_self_nonneg U ε g)
  have hM (v : FreeVertex G D) : 0 ≤ M ε v :=
    localizationClusterMass_nonneg A v.val.val
      (G.vertex_cluster v.val.val v.val.property) ε
  have hS : 0 ≤ Sμ ε f := slowAnchorMass_nonneg G A D ε (a ε f)
  have hmass (k : Fin n) (v : SlowVertex G A D 0) (hev : e k = some v) :
      μ.real (P k).set ≤ Cmass * Z * M ε v.val := by
    have hlower : cA * (ε : ℝ) ^ ((d : ℝ) / 2) ≤ M ε v.val := by
      have hm := hball (ref v.val.val).val ε
      rw [(slow_reference_height_and_climb G A D hD hne 0 N ref href h₁ v).1,
        neg_zero, zero_div, Real.exp_zero, mul_one, setIntegral_const, smul_eq_mul,
        mul_one] at hm
      refine hm.trans ?_
      dsimp only [M]
      rw [(Interfaces.clusterMass_eq_gibbs A _ (G.vertex_cluster _ v.val.val.property) ε).1]
      exact measureReal_mono fun x hx =>
        A.mem_clusterBalls.mpr ⟨(ref v.val.val).val, (ref v.val.val).property, hx⟩
    let q := Real.exp (-(γ₀ / 2) / ε)
    have hupper : μ.real (P k).set ≤ V * q := by
      have hcont := continuous_gibbsDensity U.smooth.continuous ε
      have hdensity : μ.real (P k).set = ∫ x in (P k).set, gibbsDensity U.U ε x := by
        rw [show μ = volume.withDensity
          (fun x => ENNReal.ofReal (gibbsDensity U.U ε x)) from
            EyringKramer.Multiwell.gibbs_eq_withDensity U.U ε]
        exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
          (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)
          (Poisson.cube_isOpen (P k)).measurableSet.nullMeasurableSet
          hcont.measurable.aemeasurable.restrict
      rw [hdensity]
      calc
        _ ≤ ∫ _ in (P k).set, q := by
          apply setIntegral_mono_on
            ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
              (Poisson.cube_subset_closedBall (P k)))
            (integrableOn_const (hPk k)) (Poisson.cube_isOpen (P k)).measurableSet
          intro x hx
          exact Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (neg_le_neg (hgap hYoff k v hev x hx)) hε.le)
        _ = volume.real (P k).set * q := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ V * q := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => (measureReal_nonneg :
            0 ≤ volume.real (P j).set)) (Finset.mem_univ k))
          (Real.exp_nonneg _)
    let t := (ε : ℝ) ^ (-((d : ℝ) / 2)) * q
    have ht : t ≤ B * Z := (hdecay ε).2 (γ₀ / 2) c₀ hrate
    have hcancel : (ε : ℝ) ^ (-((d : ℝ) / 2)) *
        (ε : ℝ) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    have hscale : V * q ≤ (V / cA * t) * M ε v.val := by
      calc
        _ = (V / cA * t) * (cA * (ε : ℝ) ^ ((d : ℝ) / 2)) := by
          dsimp only [t]
          calc
            _ = (V / cA * cA) *
                ((ε : ℝ) ^ (-((d : ℝ) / 2)) * (ε : ℝ) ^ ((d : ℝ) / 2)) * q := by
              rw [div_mul_cancel₀ _ hcA.ne', hcancel, mul_one]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlower
          (mul_nonneg (div_nonneg hV hcA.le)
            (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_nonneg _)))
    refine hupper.trans (hscale.trans ?_)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (div_nonneg hV hcA.le)) (hM v.val)
    simpa only [Cmass, mul_assoc] using h
  let b (k : Fin n) := (e k).elim 0 (fun v => a ε f v.val)
  have hanchor (k : Fin n) : μ.real (P k).set * (b k) ^ 2 ≤ Cmass * Z * Sμ ε f := by
    cases hev : e k with
    | none =>
      simp only [b, hev, Option.elim_none, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (mul_nonneg hCmass (Real.exp_nonneg _)) hS
    | some v =>
      have hv : M ε v.val * (a ε f v.val) ^ 2 ≤ Sμ ε f := by
        change M ε v.val * (a ε f v.val) ^ 2 ≤
          ∑ w : SlowVertex G A D 0, M ε w.val * (a ε f w.val) ^ 2
        exact Finset.single_le_sum (fun w _ => mul_nonneg (hM w.val)
          (sq_nonneg (a ε f w.val))) (Finset.mem_univ v)
      calc
        _ ≤ (Cmass * Z * M ε v.val) * (a ε f v.val) ^ 2 := by
          simpa only [b, hev, Option.elim_some] using
            mul_le_mul_of_nonneg_right (hmass k v hev) (sq_nonneg (a ε f v.val))
        _ = (Cmass * Z) * (M ε v.val * (a ε f v.val) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (mul_nonneg hCmass (Real.exp_nonneg _))
  have hf : MemLp f 2 μ := Lp.memLp f
  have hlocal (k : Fin n) : (∫ x in (P k).set, (f x) ^ 2 ∂μ) ≤
      2 * (Cmass * Z * Sμ ε f) + 2 * CY * W := by
    have hd : IntegrableOn (fun x => (f x - b k) ^ 2) (P k).set μ :=
      (hf.sub (memLp_const (b k))).integrable_sq.integrableOn
    have hc : IntegrableOn (fun _ : Point d => (b k) ^ 2) (P k).set μ := integrable_const _
    have hdevk : (∫ x in (P k).set, (f x - b k) ^ 2 ∂μ) ≤ CY * W := by
      simpa only [W, b, a, mul_assoc] using hdev ε f g hfg k
    calc
      _ ≤ ∫ x in (P k).set, 2 * (b k) ^ 2 + 2 * (f x - b k) ^ 2 ∂μ :=
        integral_mono hf.integrable_sq.integrableOn ((hc.const_mul _).add (hd.const_mul _))
          (fun x => by nlinarith only [sq_nonneg (f x - 2 * b k)])
      _ = 2 * (μ.real (P k).set * (b k) ^ 2) +
          2 * (∫ x in (P k).set, (f x - b k) ^ 2 ∂μ) := by
        rw [integral_add (hc.const_mul _) (hd.const_mul _), integral_const_mul,
          integral_const_mul, setIntegral_const, smul_eq_mul]
      _ ≤ _ := by
        have ha := mul_le_mul_of_nonneg_left (hanchor k) (by norm_num : (0 : ℝ) ≤ 2)
        have he := mul_le_mul_of_nonneg_left hdevk (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [ha, he]
  have hcoverInt : (∫ x in Y, (f x) ^ 2 ∂μ) ≤
      ∑ k : Fin n, ∫ x in (P k).set, (f x) ^ 2 ∂μ := by
    have hmeasure : μ.restrict Y ≤ ∑ k : Fin n, μ.restrict (P k).set := by
      rw [← Measure.sum_fintype]
      exact (Measure.restrict_mono hcover le_rfl).trans Measure.restrict_iUnion_le
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x => (f x) ^ 2) (μ.restrict (P k).set) :=
      fun _ _ => hf.integrable_sq.integrableOn
    exact (integral_mono_measure hmeasure (ae_of_all _ fun x => sq_nonneg (f x))
      (integrable_finsetSum_measure.mpr hint)).trans_eq (integral_finsetSum_measure hint)
  calc
    _ ≤ ∑ _ : Fin n, (2 * (Cmass * Z * Sμ ε f) + 2 * CY * W) :=
      hcoverInt.trans (Finset.sum_le_sum fun k _ => hlocal k)
    _ = (2 * (n : ℝ) * Cmass) * Z * Sμ ε f + (2 * (n : ℝ) * CY) * W := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ C * Z * Sμ ε f + C * W := add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) hS)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
    _ = _ := by dsimp only [W, Z]; ring

set_option linter.unusedVariables false in
open MeasureTheory Set in
/-- The squared mass of the slow anchors is controlled by the total mass and form energy. -/
theorem localization_lower {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    ∃ C : ℝ, ∀ (ε : Noise) (τ : ℝ), 0 < τ → τ ≤ 1 →
      ∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
          Sμ ε f ≤ (1 + C * Real.exp (-c₀ / ε)) * ((1 + τ) * massSq U ε f +
            C * τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) := by
  classical
  intro J γ₀ c₀ a M Sμ _Fμ
  obtain ⟨Ccore, hCcore, hdev, _⟩ :=
    localization_core_bound G A D hD hne N ref href h₁ ηa hηa Q η hη
  obtain ⟨hγ, _, Cmass, hratio⟩ := offcore G A D hD hne (N.above_h.trans N.below_H) h₁
  have hgap : 0 < γ₀ - c₀ := by
    change 0 < γ₀ - γ₀ / 4
    linarith only [hγ]
  obtain ⟨B, hB, hdecay⟩ :=
    Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity) (γ₀ - c₀) hgap
  let Cenergy := 2 * ((slowVertices G A D 0).card : ℝ) * Ccore
  let C := max (max Cmass 0 * B) Cenergy
  have hC : 0 ≤ C := (mul_nonneg (le_max_right Cmass 0) hB.le).trans (le_max_left _ _)
  let K (v : SlowVertex G A D 0) := slowCore A 0 v.val.val.val
  obtain ⟨_, hUnion, hCore⟩ := slowCore_eq_union G A D
  have hdisjoint : Pairwise (fun v w => Disjoint (K v) (K w)) := by
    intro v w hvw
    rw [Set.disjoint_left]
    intro x hxv hxw
    obtain ⟨p, _, hp⟩ := G.vertex_cluster _ v.val.val.property
    obtain ⟨q, _, hq⟩ := G.vertex_cluster _ w.val.val.property
    have hvx := hp.trans (connectedComponentIn_eq (hp ▸ (hCore v).2.1 hxv))
    have hwx := hq.trans (connectedComponentIn_eq (hq ▸ (hCore w).2.1 hxw))
    exact hvw (Subtype.ext (Subtype.ext (Subtype.ext (hvx.trans hwx.symm))))
  refine ⟨C, ?_⟩
  intro ε τ hτ hτ₁ f g hfg
  let μ := gibbs U.U ε
  let : IsFiniteMeasure μ := Analytic.isFiniteMeasure_gibbs U ε
  let P := 1 + C * Real.exp (-c₀ / ε)
  let W := (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g
  have hP : 0 ≤ P := add_nonneg zero_le_one (mul_nonneg hC (Real.exp_nonneg _))
  have hW : 0 ≤ W := by
    dsimp only [W]
    rw [formEnergy_eq_gibbsEnergy]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ε.property.1.le) (Real.exp_nonneg _))
      (gibbsEnergy_self_nonneg U ε g)
  have hI : MemLp f 2 μ := Lp.memLp f
  have hCoeff : 1 + τ⁻¹ ≤ 2 * τ⁻¹ := by
    linarith only [(one_le_inv₀ hτ).mpr hτ₁]
  have hYoung (u c : ℝ) : c ^ 2 ≤ (1 + τ) * u ^ 2 + (2 * τ⁻¹) * (u - c) ^ 2 := by
    calc
      _ ≤ (1 + τ) * u ^ 2 + (1 + τ⁻¹) * (u - c) ^ 2 := by
        nlinarith only [two_mul_le_add_mul_sq (a := u) (b := -(u - c)) hτ]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
  have hmass (v : SlowVertex G A D 0) : M ε v.val ≤ P * μ.real (K v) := by
    let t := (ε : ℝ) ^ (-((d : ℝ) / 2)) * Real.exp (-γ₀ / ε)
    have ht : t ≤ B * Real.exp (-c₀ / ε) :=
      (hdecay ε).2 γ₀ c₀ rfl
    have ht₀ : 0 ≤ t := mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_nonneg _)
    have hcorrection : Cmass * t ≤ C * Real.exp (-c₀ / ε) := calc
      _ ≤ max Cmass 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht₀
      _ ≤ max Cmass 0 * (B * Real.exp (-c₀ / ε)) :=
        mul_le_mul_of_nonneg_left ht (le_max_right _ _)
      _ = (max Cmass 0 * B) * Real.exp (-c₀ / ε) := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    calc
      _ ≤ (1 + Cmass * t) * μ.real (K v) := by
        simpa only [t, setIntegral_const, smul_eq_mul, mul_one, mul_assoc, neg_div] using
          (hratio v ε).2
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hcorrection) measureReal_nonneg
  have hone (v : SlowVertex G A D 0) :
      μ.real (K v) * (a ε f v.val) ^ 2 ≤
        (1 + τ) * (∫ x in K v, (f x) ^ 2 ∂μ) + (2 * τ⁻¹) * (Ccore * W) := by
    let c := a ε f v.val
    have hDsq : IntegrableOn (fun x => (f x - c) ^ 2) (K v) μ :=
      (hI.sub (memLp_const c)).integrable_sq.integrableOn
    have hFsq := hI.integrable_sq.integrableOn (s := K v)
    have hlocal : (∫ x in K v, (f x - c) ^ 2 ∂μ) ≤ Ccore * W := by
      simpa only [W, mul_assoc] using hdev ε f g hfg v
    calc
      _ = ∫ _ in K v, c ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in K v, (1 + τ) * (f x) ^ 2 + (2 * τ⁻¹) * (f x - c) ^ 2 ∂μ :=
        integral_mono (integrable_const _) ((hFsq.const_mul _).add (hDsq.const_mul _))
          (fun x => hYoung (f x) c)
      _ = (1 + τ) * (∫ x in K v, (f x) ^ 2 ∂μ) +
          (2 * τ⁻¹) * (∫ x in K v, (f x - c) ^ 2 ∂μ) := by
        rw [integral_add (hFsq.const_mul _) (hDsq.const_mul _), integral_const_mul,
          integral_const_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlocal (by positivity))
  have hsum : (∑ v : SlowVertex G A D 0, ∫ x in K v, (f x) ^ 2 ∂μ) ≤ massSq U ε f := by
    rw [← integral_iUnion_fintype (fun v => (hCore v).1.measurableSet)
      hdisjoint (fun _ => hI.integrable_sq.integrableOn), ← hUnion, massSq_eq_integral]
    exact setIntegral_le_integral hI.integrable_sq (ae_of_all _ fun x => sq_nonneg (f x))
  calc
    Sμ ε f ≤ P * ∑ v : SlowVertex G A D 0, (μ.real (K v) * (a ε f v.val) ^ 2) := by
      simp only [Sμ, slowAnchor_apply, Finset.mul_sum, ← mul_assoc]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hmass v) (sq_nonneg _)
    _ ≤ P * ∑ v : SlowVertex G A D 0,
        ((1 + τ) * (∫ x in K v, (f x) ^ 2 ∂μ) + (2 * τ⁻¹) * (Ccore * W)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hone v) hP
    _ = P * ((1 + τ) * (∑ v : SlowVertex G A D 0, ∫ x in K v, (f x) ^ 2 ∂μ) +
        Cenergy * (τ⁻¹ * W)) := by
      simp only [Cenergy, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      ring
    _ ≤ P * ((1 + τ) * massSq U ε f + C * (τ⁻¹ * W)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hW))) hP
    _ = _ := by dsimp only [P, W]; ring

set_option linter.unusedVariables false in
open MeasureTheory Set in
/-- The total mass is controlled by the slow anchors and the form energy. -/
theorem localization_upper {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    ∃ C : ℝ, ∀ (ε : Noise) (τ : ℝ), 0 < τ → τ ≤ 1 →
      ∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
          massSq U ε f ≤ (1 + τ + C * Real.exp (-c₀ / ε)) * Sμ ε f +
            C * τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g := by
  classical
  intro J _γ₀ c₀ a _M Sμ _Fμ
  obtain ⟨R, hR, hcore, hconf, _, hsplit⟩ := exists_localization_radius G A D
  obtain ⟨Ccore, hCcore, _, hcoreBound⟩ :=
    localization_core_bound G A D hD hne N ref href h₁ ηa hηa Q η hη
  obtain ⟨Coff, hoffBound⟩ :=
    localization_offcore_bound G A D hD hne N ref href h₁ ηa hηa Q η hη R hR hcore hconf
  have hJ : 0 ≤ J := by
    let climb (v : SlowVertex G A D 0) :=
      EyringKramer.Multiwell.Comparison.referenceClimb v.val.val (ref v.val.val)
    have hb : BddAbove ({0} ∪ range climb) :=
      ((finite_singleton 0).union (finite_range climb)).bddAbove
    have hz : (0 : ℝ) ∈ {0} ∪ range climb := Or.inl (mem_singleton 0)
    exact (le_csSup hb hz).trans (show sSup ({0} ∪ range climb) ≤ J from le_max_left _ _)
  let K := 2 * ((slowVertices G A D 0).card : ℝ) * Ccore
  let B := max Coff 0
  let C := K + 9 * B + 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hB : 0 ≤ B := le_max_right _ _
  have hBC : 9 * B ≤ C := by dsimp only [C]; linarith only [hK]
  refine ⟨C, ?_⟩
  intro ε τ hτ hτ₁ f g hfg
  let Y := Metric.closedBall (0 : Point d) (R + 1) \ interior (slowCores G A D 0)
  let E := formEnergy U ε g
  let Z := Real.exp (-c₀ / ε)
  let W := (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * E
  let T := τ⁻¹ * W
  have hE : 0 ≤ E := by
    dsimp only [E]
    rw [formEnergy_eq_gibbsEnergy]
    exact gibbsEnergy_self_nonneg U ε g
  have hS : 0 ≤ Sμ ε f := slowAnchorMass_nonneg G A D ε (a ε f)
  have hZS : 0 ≤ Z * Sμ ε f := mul_nonneg (Real.exp_nonneg _) hS
  have hEW : E ≤ W := by
    have hinv := (one_le_inv₀ ε.property.1).mpr ε.property.2
    have hexp : 1 ≤ Real.exp ((J + η) / ε) :=
      Real.one_le_exp (div_nonneg (add_nonneg hJ (hηa.le.trans hη)) ε.property.1.le)
    exact le_mul_of_one_le_left hE (one_le_mul_of_one_le_of_one_le hinv hexp)
  have hW := hE.trans hEW
  have hWT : W ≤ T := le_mul_of_one_le_left hW ((one_le_inv₀ hτ).mpr hτ₁)
  have hOff : (∫ x in Y, (f x) ^ 2 ∂gibbs U.U ε) ≤ B * (Z * Sμ ε f) + B * T := by
    have hoff : (∫ x in Y, (f x) ^ 2 ∂gibbs U.U ε) ≤
        Coff * (Z * Sμ ε f) + Coff * W := by
      simpa only [Z, W, E, mul_assoc] using hoffBound ε f g hfg
    exact hoff.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left Coff 0) hZS)
      (mul_le_mul (le_max_left Coff 0) hWT hW hB))
  calc
    massSq U ε f ≤ (∫ x in slowCores G A D 0, (f x) ^ 2 ∂gibbs U.U ε) +
        9 * (∫ x in Y, (f x) ^ 2 ∂gibbs U.U ε) + 2 * E := hsplit ε f g hfg
    _ ≤ ((1 + τ) * Sμ ε f + K * T) + 9 * (B * (Z * Sμ ε f) + B * T) + 2 * T := by
      refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left hOff (by norm_num)))
        (mul_le_mul_of_nonneg_left (hEW.trans hWT) (by norm_num))
      simpa only [K, T, W, E, mul_assoc] using hcoreBound ε τ hτ hτ₁ f g hfg
    _ = (1 + τ) * Sμ ε f + (9 * B) * (Z * Sμ ε f) + C * T := by dsimp only [C]; ring
    _ ≤ (1 + τ) * Sμ ε f + C * (Z * Sμ ε f) + C * T :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBC hZS)) le_rfl
    _ = _ := by dsimp only [T, W, E, Z]; ring

set_option linter.unusedVariables false in
/-- Both localization inequalities hold with one constant and the prescribed core rate. -/
theorem localization {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val).val.val)
    (h₁ : DepthCondition G A D 0) (ηa : ℝ) (hηa : 0 < ηa)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (η : ℝ) (hη : ηa ≤ η) :
    let J := (fastBarrier G A D hD hne 0 ref href)
    let γ₀ := (offCoreGap G A D 0)
    let c₀ := (coreRate G A D 0)
    let a (ε : Noise) (f : ScalarL2 U ε) : FreeVector G D := (WithLp.toLp 2 (fun v =>
      EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f))
    let M (ε : Noise) (v : FreeVertex G D) :=
      (clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
    let Sμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : SlowVertex G A D 0, M ε v.val * (slowAnchor G A D 0 (a ε f) v) ^ 2)
    let Fμ (ε : Noise) (f : ScalarL2 U ε) :=
      (∑ v : FreeVertex G D, M ε v * (a ε f v) ^ 2)
    ∃ C : ℝ, ∀ (ε : Noise) (τ : ℝ), 0 < τ → τ ≤ 1 →
      ∀ (f : ScalarL2 U ε) (g : VectorL2 U ε),
        DirichletGradient U ε (targetSet A D) f g →
          (massSq U ε f ≤ (1 + τ + C * Real.exp (-c₀ / ε)) * Sμ ε f +
            C * τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g) ∧
          (Sμ ε f ≤ (1 + C * Real.exp (-c₀ / ε)) * ((1 + τ) * massSq U ε f +
            C * τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g)) := by
  classical
  intro J _γ₀ c₀ a _M Sμ _Fμ
  obtain ⟨Cu, hu⟩ := localization_upper G A D hD hne N ref href h₁ ηa hηa Q η hη
  obtain ⟨Cl, hl⟩ := localization_lower G A D hD hne N ref href h₁ ηa hηa Q η hη
  let C := max Cu |Cl|
  have hCu : Cu ≤ C := le_max_left _ _
  have hCl : Cl ≤ C := (le_abs_self Cl).trans (le_max_right _ _)
  have hsq : Cl ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((le_max_right Cu |Cl|).trans (le_abs_self C))
  refine ⟨C, ?_⟩
  intro ε τ hτ hτ₁ f g hfg
  let Z := Real.exp (-c₀ / ε)
  let T := τ⁻¹ * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) * formEnergy U ε g
  let B := (1 + τ) * massSq U ε f
  have hZ : 0 ≤ Z := Real.exp_nonneg _
  have hT : 0 ≤ T := by
    have hε := ε.property.1
    dsimp only [T]
    rw [formEnergy_eq_integral]
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    rw [massSq_eq_integral]
    exact mul_nonneg (add_nonneg zero_le_one hτ.le)
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hS : 0 ≤ Sμ ε f := slowAnchorMass_nonneg G A D ε (a ε f)
  constructor
  · have hu' : massSq U ε f ≤ (1 + τ + Cu * Z) * Sμ ε f + Cu * T := by
      simpa only [Z, T, mul_assoc] using hu ε τ hτ hτ₁ f g hfg
    have hmono : (1 + τ + Cu * Z) * Sμ ε f + Cu * T ≤
        (1 + τ + C * Z) * Sμ ε f + C * T := add_le_add
      (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCu hZ)) hS)
      (mul_le_mul_of_nonneg_right hCu hT)
    exact hu'.trans (by simpa only [Z, T, mul_assoc] using hmono)
  · have hl' : Sμ ε f ≤ (1 + Cl * Z) * (B + Cl * T) := by
      simpa only [Z, T, B, mul_assoc] using hl ε τ hτ hτ₁ f g hfg
    have hmono : (1 + Cl * Z) * (B + Cl * T) ≤ (1 + C * Z) * (B + C * T) := by
      calc
        _ = B + Cl * (Z * B) + Cl * T + Cl ^ 2 * (Z * T) := by ring
        _ ≤ B + C * (Z * B) + C * T + C ^ 2 * (Z * T) :=
          add_le_add (add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCl (mul_nonneg hZ hB)))
            (mul_le_mul_of_nonneg_right hCl hT))
            (mul_le_mul_of_nonneg_right hsq (mul_nonneg hZ hT))
        _ = _ := by ring
    exact hl'.trans (by simpa only [Z, T, B, mul_assoc] using hmono)

end EyringKramer.Multiwell.Spectral

end
