/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Local.CollarRates
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Multiwell.Comparison.Trial
import all EyringKramer.Multiwell.Comparison.TrialEnergy
import EyringKramer.Multiwell.Comparison.TrialEstimates
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Spectral.Interfaces.Sobolev
import EyringKramer.Multiwell.Spectral.Local.ConductanceBounds
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Signed trial gradient formulas -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
variable {A : MinimumBalls L} {h : ℝ}

/-- The glued trial agrees with the box formula and exterior lift, and inactive saddles
have a common endpoint value. -/
theorem glued_trial_formula {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (q : ↥G.E → Point d → ℝ) (c : ↥G.V → ℝ) :
    (∀ (z : HeightSaddle L) (x : Point d), x ∈ (N.box z).domain →
      EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ q x =
        χ z x * EyringKramer.Multiwell.Comparison.boxInterpolation G c q z x +
          (1 - χ z x) * EyringKramer.Multiwell.Comparison.exteriorLift bumps G c x) ∧
    (∀ x, (∀ z : HeightSaddle L, x ∉ (N.box z).domain) →
      EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ q x =
        ∑ v : ↥G.V, c v * bumps.bump v.val x) ∧
    (∀ (z : HeightSaddle L), z ∉ G.E →
      EyringKramer.Multiwell.Comparison.clusterValue G c (G.tail z) =
        EyringKramer.Multiwell.Comparison.clusterValue G c (G.head z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z x hx
    have hout (w : HeightSaddle L) (hw : w ≠ z) : x ∉ (N.box w).domain :=
      fun hxw => Set.disjoint_left.mp (N.disjoint hw) (subset_closure hxw) (subset_closure hx)
    rw [EyringKramer.Multiwell.Comparison.gluedTrial,
      finsum_eq_single _ z (fun w hw => indicator_of_notMem (hout w hw) _), indicator_of_mem hx]
    ring
  · intro x hx
    rw [EyringKramer.Multiwell.Comparison.gluedTrial,
      finsum_eq_zero_of_forall_eq_zero (fun z => indicator_of_notMem (hx z) _), add_zero]
    rfl
  · intro z hz
    by_cases hsame : G.tail z = G.head z
    · rw [hsame]
    · have houtside : ¬ (G.tail z ∈ G.V ∨ G.head z ∈ G.V) :=
        fun hv => hz (G.complete z hsame hv)
      simp only [EyringKramer.Multiwell.Comparison.clusterValue,
        dite_eq_right (fun ht => houtside (Or.inl ht)),
        dite_eq_right (fun hh => houtside (Or.inr hh))]

set_option linter.unusedDecidableInType false in
/-- Summing a finite family of bumps with pairwise disjoint topological supports
by cluster label gives cluster bumps. -/
theorem exists_clusterBumps_of_disjoint_bumps {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (N : SaddleNeighborhoods A 0) {ι : Type} [Fintype ι]
    [DecidableEq ι] (K : ι → Set (Point d)) (label : ι → Set (Point d))
    (β : ι → Point d → ℝ) (_hlabel : ∀ i, IsCluster L (label i))
    (_hK : ∀ i, IsCompact (K i))
    (_hpieces : ∀ v, IsCluster L v →
      EyringKramer.Multiwell.Comparison.labeledPiece N v = ⋃ i, ⋃ (_ : label i = v), K i)
    (_hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β i) ∧ HasCompactSupport (β i) ∧
      (∀ x, β i x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K i, β i =ᶠ[𝓝 x] fun _ => 1)
    (_hdisj : Pairwise fun i j => Disjoint (tsupport (β i)) (tsupport (β j))) :
    ∃ bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N,
      ∀ v, IsCluster L v → ∀ x,
        bumps.bump v x = ∑ i, if label i = v then β i x else 0 := by
  classical
  let b : Set (Point d) → Point d → ℝ :=
    fun v x => ∑ i, if label i = v then β i x else 0
  have hzero (i : ι) (x : Point d) (hi : β i x ≠ 0) (j : ι) (hji : j ≠ i) :
      β j x = 0 := by
    by_contra hj
    exact Set.disjoint_left.mp (_hdisj hji) (subset_closure hj) (subset_closure hi)
  have hsingle (i : ι) (x : Point d) (hi : β i x ≠ 0) (v : Set (Point d)) :
      b v x = if label i = v then β i x else 0 := by
    apply Fintype.sum_eq_single i
    intro j hji
    rw [hzero i x hi j hji]
    exact ite_self _
  have hsupp (v : Set (Point d)) :
      tsupport (b v) ⊆ ⋃ i, ⋃ (_ : label i = v), tsupport (β i) := by
    apply closure_minimal ?_
      (isClosed_iUnion_of_finite fun i =>
        isClosed_iUnion_of_finite fun _ => isClosed_tsupport (β i))
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    by_cases hiv : label i = v
    · rw [ite_eq_left hiv] at hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiv, subset_closure hi⟩⟩
    · exact (hi (ite_eq_right hiv)).elim
  refine ⟨{
    bump := b
    smooth := ?_
    compact := ?_
    range := ?_
    one_near := ?_
    disjoint := ?_ }, fun _ _ _ => rfl⟩
  · intro v _
    apply ContDiff.sum
    intro i _
    by_cases hi : label i = v
    · simpa only [ite_eq_left hi] using (_hβ i).1
    · simp only [ite_eq_right hi]
      exact contDiff_const
  · intro v _
    change HasCompactSupport (fun x => ∑ i, if label i = v then β i x else 0)
    simpa only [Finset.sum_fn] using
      (HasCompactSupport.finset_sum (s := Finset.univ)
        (f := fun i x => if label i = v then β i x else 0) (fun i _ => by
          by_cases hi : label i = v
          · simpa only [ite_eq_left hi] using (_hβ i).2.1
          · simp only [ite_eq_right hi]
            exact HasCompactSupport.zero))
  · intro v _ x
    by_cases hx : ∃ i, β i x ≠ 0
    · obtain ⟨i, hi⟩ := hx
      rw [hsingle i x hi v]
      split_ifs
      · exact (_hβ i).2.2.1 x
      · exact ⟨le_rfl, zero_le_one⟩
    · have hz : b v x = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [not_not.mp (not_exists.mp hx i)]
        exact ite_self _
      rw [hz]
      exact ⟨le_rfl, zero_le_one⟩
  · intro v hv x hx
    rw [_hpieces v hv] at hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp hx
    obtain ⟨hiv, hxK⟩ := mem_iUnion.mp hix
    filter_upwards [(_hβ i).2.2.2 x hxK] with y hy
    rw [hsingle i y (hy.trans_ne one_ne_zero) v, ite_eq_left hiv, hy]
  · intro v _ w _ hvw
    apply Set.disjoint_left.mpr
    intro x hxv hxw
    obtain ⟨i, hix⟩ := mem_iUnion.mp (hsupp v hxv)
    obtain ⟨hiv, hxi⟩ := mem_iUnion.mp hix
    obtain ⟨j, hjx⟩ := mem_iUnion.mp (hsupp w hxw)
    obtain ⟨hjw, hxj⟩ := mem_iUnion.mp hjx
    have hij : i ≠ j := fun hij => hvw (hiv.symm.trans (hij ▸ hjw))
    exact Set.disjoint_left.mp (_hdisj hij) hxi hxj

/-- A local affine Sobolev minimizer has a supported variation representative with
energy equal to the saddle conductance. -/
theorem local_minimizer_variation_representation {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (B : SaddleBox z) (hB : IsOpen B.domain)
    (ε : Noise) (p q : TauCeti.W1p volume ⟨B.domain, hB⟩ 2)
    (_hp : TauCeti.W1p.value p =ᵐ[volume.restrict B.domain] LocalSaddle.lifting B)
    (_htrace : q - p ∈ TauCeti.w1p0Submodule volume ⟨B.domain, hB⟩ 2)
    (_hmin : ∀ v : TauCeti.W1p volume ⟨B.domain, hB⟩ 2,
      v - p ∈ TauCeti.w1p0Submodule volume ⟨B.domain, hB⟩ 2 →
        gibbsEnergyOn U.U ε B.domain (TauCeti.W1p.gradient q) (TauCeti.W1p.gradient q) ≤
          gibbsEnergyOn U.U ε B.domain (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient v)) :
    ∃ (w : Point d → ℝ) (wg : Point d → Point d) (κ : ℝ),
      LocalSaddle.MemVariation B w wg ∧
      (TauCeti.W1p.value q =ᵐ[volume.restrict B.domain]
        fun x => LocalSaddle.lifting B x + w x) ∧
      (TauCeti.W1p.gradient q =ᵐ[volume.restrict B.domain]
        fun x => gradient (LocalSaddle.lifting B) x + wg x) ∧
      IsSaddleConductance B ε κ ∧
      gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
        (fun x => gradient (LocalSaddle.lifting B) x + wg x) = κ := by
  obtain ⟨hN, hclass, hrep, hconductance⟩ := LocalSaddle.affine_trace_class B
  let Ω : TopologicalSpace.Opens (Point d) := ⟨B.domain, hB⟩
  let t : TauCeti.W1p0 volume Ω 2 := ⟨q - p, _htrace⟩
  obtain ⟨w, wg, hw, hwv, hwg⟩ := hrep t
  have hpg := TauCeti.W1p.gradient_ae_eq_of_contDiffOn p
    (LocalSaddle.lifting_contDiff_one B).contDiffOn _hp
  have hqv : TauCeti.W1p.value q =ᵐ[volume.restrict B.domain]
      fun x => LocalSaddle.lifting B x + w x := by
    filter_upwards [TauCeti.W1p.value_sub_ae q p, _hp, hwv] with x hx hpx hwx
    change w x = TauCeti.W1p.value (q - p) x at hwx
    rw [hx, Pi.sub_apply, hpx] at hwx
    exact (eq_add_of_sub_eq hwx.symm).trans (add_comm _ _)
  have hqg : TauCeti.W1p.gradient q =ᵐ[volume.restrict B.domain]
      fun x => gradient (LocalSaddle.lifting B) x + wg x := by
    filter_upwards [TauCeti.W1p.gradient_sub_ae q p, hpg, hwg] with x hx hpx hwx
    change wg x = TauCeti.W1p.gradient (q - p) x at hwx
    rw [hx, Pi.sub_apply, hpx] at hwx
    exact (eq_add_of_sub_eq hwx.symm).trans (add_comm _ _)
  have henergy (g k : Point d → Point d) (hgk : g =ᵐ[volume.restrict B.domain] k) :
      gibbsEnergyOn U.U ε B.domain g g = gibbsEnergyOn U.U ε B.domain k k := by
    unfold gibbsEnergyOn
    congr 1
    apply integral_congr_ae
    filter_upwards [(gibbs_absolutelyContinuous U.U ε).restrict B.domain hgk] with x hx
    rw [hx]
  obtain ⟨w₀, wg₀, hw₀, hmin₀, _, _⟩ := LocalSaddle.box_minimizer_exists_unique B ε
  let κ := gibbsEnergyOn U.U ε B.domain
    (fun x => gradient (LocalSaddle.lifting B) x + wg₀ x)
    (fun x => gradient (LocalSaddle.lifting B) x + wg₀ x)
  have hκeq : κ = gibbsEnergyOn U.U ε B.domain
      (fun x => gradient (LocalSaddle.lifting B) x + wg₀ x)
      (fun x => gradient (LocalSaddle.lifting B) x + wg₀ x) := rfl
  have hκ : IsSaddleConductance B ε κ :=
    (hconductance ε κ).mpr ⟨⟨w₀, wg₀, hw₀, rfl⟩, hmin₀⟩
  obtain ⟨t₀, ⟨_, ht₀g⟩, _⟩ := (hclass w₀ wg₀).mp hw₀
  have ht₀grad : TauCeti.W1p.gradient (p + (t₀ : TauCeti.W1p volume Ω 2))
      =ᵐ[volume.restrict B.domain]
        fun x => gradient (LocalSaddle.lifting B) x + wg₀ x := by
    filter_upwards [TauCeti.W1p.gradient_add_ae p (t₀ : TauCeti.W1p volume Ω 2),
      hpg, ae_restrict_of_ae ht₀g, ae_restrict_mem (μ := volume) hB.measurableSet]
      with x hx hpx htx hxB
    rw [indicator_of_mem hxB] at htx
    exact hx.trans (congrArg₂ (· + ·) hpx htx.symm)
  have ht₀trace : p + (t₀ : TauCeti.W1p volume Ω 2) - p ∈
      TauCeti.w1p0Submodule volume Ω 2 := by
    rw [add_sub_cancel_left]
    exact t₀.property
  have hle : gibbsEnergyOn U.U ε B.domain
      (fun x => gradient (LocalSaddle.lifting B) x + wg x)
      (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤ κ := calc
    _ = gibbsEnergyOn U.U ε B.domain (TauCeti.W1p.gradient q)
        (TauCeti.W1p.gradient q) := (henergy _ _ hqg).symm
    _ ≤ gibbsEnergyOn U.U ε B.domain
        (TauCeti.W1p.gradient (p + (t₀ : TauCeti.W1p volume Ω 2)))
        (TauCeti.W1p.gradient (p + (t₀ : TauCeti.W1p volume Ω 2))) := _hmin _ ht₀trace
    _ = gibbsEnergyOn U.U ε B.domain
        (fun x => gradient (LocalSaddle.lifting B) x + wg₀ x)
        (fun x => gradient (LocalSaddle.lifting B) x + wg₀ x) := henergy _ _ ht₀grad
    _ = κ := hκeq.symm
  exact ⟨w, wg, κ, hw, hqv, hqg, hκ,
    le_antisymm hle (hκeq ▸ hmin₀ w wg hw)⟩

open Classical in
/-- The leading local gradient field, extended by zero from every open saddle box. -/
def trialLeading (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (χ : HeightSaddle L → Point d → ℝ) (qg : ↥G.E → Point d → Point d)
    (c : ↥G.V → ℝ) (x : Point d) : Point d :=
  ∑ e : ↥G.E, (N.box e.val).domain.indicator
    (fun y => (χ e.val y * EyringKramer.Multiwell.Comparison.clusterDifference G c e.val) •
      EyringKramer.Multiwell.Comparison.orientGradient G e.val (qg e y)) x

open Classical in
/-- The explicit product-rule remainder; no weak gradient is chosen independently for c. -/
def trialRemainder (N : SaddleNeighborhoods A h)
    (B : EyringKramer.Multiwell.Comparison.ClusterBumps N) (G : ClusterGraph L)
    (χ : HeightSaddle L → Point d → ℝ) (q : ↥G.E → Point d → ℝ)
    (c : ↥G.V → ℝ) (x : Point d) : Point d :=
  (1 - ∑ᶠ z : HeightSaddle L, χ z x) •
      gradient (EyringKramer.Multiwell.Comparison.exteriorLift B G c) x +
    ∑ᶠ z : HeightSaddle L,
      (EyringKramer.Multiwell.Comparison.boxInterpolation G c q z x -
        EyringKramer.Multiwell.Comparison.exteriorLift B G c x) • gradient (χ z) x

open Classical in
/-- The glued trial gradient sums the leading edge field and the product-rule remainder. -/
def trialGradient (N : SaddleNeighborhoods A h)
    (B : EyringKramer.Multiwell.Comparison.ClusterBumps N) (G : ClusterGraph L)
    (χ : HeightSaddle L → Point d → ℝ) (q : ↥G.E → Point d → ℝ)
    (qg : ↥G.E → Point d → Point d) (c : ↥G.V → ℝ) (x : Point d) : Point d :=
  trialLeading N G χ qg c x + trialRemainder N B G χ q c x

set_option linter.unusedVariables false in
/-- Changing each canonical profile on a box-null set preserves the glued trial a.e. -/
theorem represented_trial_identification {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x))
    (qsrc : Noise → ↥G.E → Point d → ℝ)
    (_hqsrc : ∀ ε e, qsrc ε e =ᵐ[volume.restrict (N.box e.val).domain]
      (fun x => LocalSaddle.lifting (N.box e.val) x + w ε e x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    let Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε)
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c
    let gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c
    ∀ (ε : Noise) (c : ↥G.V → ℝ),
      EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (qsrc ε) =ᵐ[volume]
        Φ ε c := by
  classical
  intro q qg Φ b gΦ ε c
  have hq : ∀ᵐ x ∂volume, ∀ e : ↥G.E,
      x ∈ (N.box e.val).domain → qsrc ε e x = q ε e x := by
    apply ae_all_iff.mpr
    intro e
    exact (ae_restrict_iff' (LocalSaddle.affine_trace_class
      (N.box e.val)).choose.measurableSet).mp (_hqsrc ε e)
  filter_upwards [hq] with x hx
  change EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (qsrc ε) x =
    EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε) x
  unfold EyringKramer.Multiwell.Comparison.gluedTrial
  congr 1
  apply finsum_congr
  intro z
  by_cases hxz : x ∈ (N.box z).domain
  · rw [indicator_of_mem hxz, indicator_of_mem hxz]
    by_cases hz : z ∈ G.E
    · simp only [EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_left hz,
        EyringKramer.Multiwell.Comparison.localInterpolation, hx ⟨z, hz⟩ hxz]
    · simp only [EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_right hz]
  · rw [indicator_of_notMem hxz, indicator_of_notMem hxz]

/-- The weak gradient of the glued trial splits into the oriented edge field and the
explicit product-rule remainder for arbitrary real vertex coefficients. -/
theorem trial_remainder_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    let Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε)
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c
    let gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c
    ∀ (ε : Noise) (c : ↥G.V → ℝ), IsWeakGradient (Φ ε c) (gΦ ε c) ∧
      (∀ x, b ε c x = gΦ ε c x - trialLeading N G χ (qg ε) c x) ∧
      AEStronglyMeasurable (b ε c) volume := by
  classical
  intro q qg Φ b gΦ ε c
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Fintype (HeightSaddle L) := hfinite.fintype
  let F := EyringKramer.Multiwell.Comparison.exteriorLift bumps G c
  let Q := EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε)
  let j (z : HeightSaddle L) (x : Point d) : Point d := if hz : z ∈ G.E then
    EyringKramer.Multiwell.Comparison.clusterDifference G c z •
      EyringKramer.Multiwell.Comparison.orientGradient G z (qg ε ⟨z, hz⟩ x) else 0
  let P (z : HeightSaddle L) (x : Point d) := χ z x * (Q z x - F x)
  let D (z : HeightSaddle L) (x : Point d) :=
    χ z x • (j z x - gradient F x) + (Q z x - F x) • gradient (χ z) x
  have hF : TauCeti.HasWeakFDerivOn volume ⊤ F (fun x => innerSL ℝ (gradient F x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      ((EyringKramer.Multiwell.Comparison.exteriorLift_contDiff bumps G c).of_le
        (by simp)).contDiffOn
  have hχzero (z : HeightSaddle L) {x : Point d} (hx : x ∉ tsupport (χ z)) : χ z x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hbox (z : HeightSaddle L) : IsOpen (N.box z).domain :=
    (LocalSaddle.affine_trace_class (N.box z)).choose
  have hP (z : HeightSaddle L) :
      TauCeti.HasWeakFDerivOn volume ⊤ (P z) (fun x => innerSL ℝ (D z x)) := by
    let t := EyringKramer.Multiwell.Comparison.clusterValue G c (G.tail z)
    have hconst (a : ℝ) : IsWeakGradient (fun _ : Point d => a) 0 := by
      apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      simpa only [gradient_fun_const, map_zero, Pi.zero_apply] using
        TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := (volume : Measure (Point d)))
          (Ω := ⊤) (contDiffOn_const (c := a))
    have hQ : IsWeakGradient (Q z) (j z) := by
      by_cases hz : z ∈ G.E
      · let e : ↥G.E := ⟨z, hz⟩
        -- The smooth lifting and the supported variation already form a whole-space pair.
        have hq : IsWeakGradient (q ε e) (qg ε e) :=
          (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
            (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
              (LocalSaddle.lifting_contDiff_one (N.box z)).contDiffOn)).add (_hw ε e).1
        have ho : IsWeakGradient
            (fun x => EyringKramer.Multiwell.Comparison.orientProfile G z (q ε e x))
            (fun x => EyringKramer.Multiwell.Comparison.orientGradient G z (qg ε e x)) := by
          rcases (G.orientation z).property with hs | hs
          · simpa only [EyringKramer.Multiwell.Comparison.orientProfile,
              EyringKramer.Multiwell.Comparison.orientGradient, hs, ite_true, one_smul] using hq
          · simpa only [EyringKramer.Multiwell.Comparison.orientProfile,
              EyringKramer.Multiwell.Comparison.orientGradient, hs, neg_one_smul,
              show (-1 : ℝ) ≠ 1 by norm_num, ite_false, Pi.sub_def, Pi.zero_apply, zero_sub,
              Pi.neg_def]
              using (hconst 1).sub hq
        have hval : Q z = fun x => t + EyringKramer.Multiwell.Comparison.clusterDifference G c z *
            EyringKramer.Multiwell.Comparison.orientProfile G z (q ε e x) := by
          funext x
          simp only [Q, t, e, EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_left hz,
            EyringKramer.Multiwell.Comparison.localInterpolation]
        rw [hval]
        simpa only [j, e, dite_eq_left hz, Pi.add_def,
          Pi.smul_def, Pi.zero_apply, zero_add, smul_eq_mul] using
          (hconst t).add (ho.const_smul
            (EyringKramer.Multiwell.Comparison.clusterDifference G c z))
      · have hval : Q z = fun _ => t := by
          funext x
          simp only [Q, t, EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_right hz]
        simpa only [hval, j, dite_eq_right hz, Pi.zero_def] using hconst t
    simpa only [P, D, Pi.sub_def, smul_eq_mul] using
      (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp
        (hQ.sub (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hF))
        ).contDiff_smul_gradient (_hχ z).1
  have hΦ : Φ ε c = fun x => F x + ∑ z, P z x := by
    obtain ⟨hinside, houtside, _⟩ := glued_trial_formula G N bumps χ _hχ (q ε) c
    funext x
    change EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε) x = _
    by_cases hx : ∃ z, x ∈ (N.box z).domain
    · obtain ⟨z, hz⟩ := hx
      rw [hinside z x hz, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
      · dsimp only [P, Q, F]
        ring
      · intro y _ hy
        have hout : x ∉ (N.box y).domain := fun hxy =>
          Set.disjoint_left.mp (N.disjoint hy) (subset_closure hxy) (subset_closure hz)
        simp only [P, hχzero y (fun hs => hout ((_hχ y).2.2.1 hs)), zero_mul]
    · have hzero : (∑ z, P z x) = 0 := Finset.sum_eq_zero fun z _ => by
        simp only [P, hχzero z (fun hs => hx ⟨z, (_hχ z).2.2.1 hs⟩), zero_mul]
      rw [houtside x (fun z hz => hx ⟨z, hz⟩), hzero, add_zero]
      rfl
  have hleading (x : Point d) : trialLeading N G χ (qg ε) c x = ∑ z, χ z x • j z x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G.E)]
    have hzero : (∑ z ∈ Finset.univ.filter (fun z => z ∉ G.E), χ z x • j z x) = 0 :=
      Finset.sum_eq_zero fun z hz => by
        simp only [j, dite_eq_right (Finset.mem_filter.mp hz).2, smul_zero]
    rw [hzero, add_zero, Finset.sum_subtype (p := (· ∈ G.E)) _ (fun z => by simp)]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hx : x ∈ (N.box e.val).domain
    · simp only [indicator_of_mem hx, j, dite_eq_left e.property, smul_smul]
    · simp only [indicator_of_notMem hx, j, hχzero e.val (fun hs => hx ((_hχ e.val).2.2.1 hs)),
        zero_smul]
  have hsplit (x : Point d) : b ε c x = gΦ ε c x - trialLeading N G χ (qg ε) c x := by
    change _ = _ + _ - _
    exact (add_sub_cancel_left _ _).symm
  have hweak : IsWeakGradient (Φ ε c) (gΦ ε c) := by
    have hsum := hF.add (TauCeti.HasWeakFDerivOn.sum Finset.univ fun z _ => hP z)
    apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    rw [hΦ]
    convert hsum using 1
    funext x
    have hgrad : gΦ ε c x = gradient F x + ∑ z, D z x := by
      simp only [gΦ, trialGradient, trialRemainder, F, Q, finsum_eq_sum_of_fintype,
        hleading, D, smul_sub, sub_smul, one_smul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_smul]
      abel
    simp only [hgrad, Pi.add_apply, map_add, map_sum]
  refine ⟨hweak, hsplit, ?_⟩
  have hlead : AEStronglyMeasurable (trialLeading N G χ (qg ε) c) volume := by
    unfold trialLeading
    apply Finset.aestronglyMeasurable_fun_sum
    intro e _
    have hg : AEStronglyMeasurable (qg ε e) volume :=
      ((LocalSaddle.lifting_contDiff_one (N.box e.val)).continuous_gradient
        one_ne_zero).aestronglyMeasurable.add (_hw ε e).2.2.1.aestronglyMeasurable
    exact (((_hχ e.val).1.continuous.aestronglyMeasurable.mul aestronglyMeasurable_const).smul
      (hg.fun_const_smul (G.orientation e.val).val)).indicator (hbox e.val).measurableSet
  exact (hweak.2.1.aestronglyMeasurable.sub hlead).congr (ae_of_all _ fun x => (hsplit x).symm)

/-- The compact-support energy bound for the measurable trial remainder. -/
private theorem trial_remainder_energy_bound (ε : Noise) {K : Set (Point d)}
    (hK : IsCompact K) {f : Point d → Point d} {M : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ M ∧ (x ∉ K → f x = 0)) :
    gibbsEnergy U.U ε f f ≤
      M ^ 2 * volume.real K * Real.exp (-sInf (U.U '' K) / ε) := by
  let E := Real.exp (-sInf (U.U '' K) / ε)
  rw [gibbsEnergy, gibbs_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := K) (by
    filter_upwards [hf] with x hx hxK
    rw [hx.2 hxK, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])]
  have hpoint : ∀ᵐ x ∂(volume : Measure (Point d)).restrict K,
      ‖gibbsDensity U.U ε x * ‖f x‖ ^ 2‖ ≤ E * M ^ 2 := by
    filter_upwards [ae_restrict_of_ae hf,
      ae_restrict_mem (μ := volume) hK.measurableSet] with x hx hxK
    have hU : sInf (U.U '' K) ≤ U.U x :=
      csInf_le (hK.image U.smooth.continuous).bddBelow (mem_image_of_mem _ hxK)
    have he : gibbsDensity U.U ε x ≤ E := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hU) ε.property.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (gibbsDensity_pos U.U ε _).le (sq_nonneg _))]
    exact mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hx.1 2)
      (sq_nonneg _) (Real.exp_nonneg _)
  have hi := norm_setIntegral_le_of_norm_le_const_ae hK.measure_lt_top hpoint
  calc
    _ ≤ (ε : ℝ) * (E * M ^ 2 * volume.real K) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) ε.property.1.le
    _ ≤ 1 * (E * M ^ 2 * volume.real K) :=
      mul_le_mul_of_nonneg_right ε.property.2
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) ENNReal.toReal_nonneg)
    _ = _ := by dsimp only [E]; ring

/-- The trial remainder is uniformly bounded and compactly supported, and its energy
has any prescribed exponential rate on a compact noise interval. -/
theorem trial_remainder_compact_noise {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x))
    (ε0 : Noise) (σ0 : ℝ) (_hσ0 : 0 < σ0) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    let _Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε)
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c
    let _gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c
    ∃ (K0 : Set (Point d)) (M C : ℝ), IsCompact K0 ∧
      ∀ (ε : Noise), (ε0 : ℝ) ≤ ε → ∀ c : ↥G.V → ℝ,
      (∀ v, c v ∈ Icc (0 : ℝ) 1) →
      (∀ᵐ x ∂volume, ‖b ε c x‖ ≤ M ∧ (x ∉ K0 → b ε c x = 0)) ∧
      gibbsEnergy U.U ε (b ε c) (b ε c) ≤
        M ^ 2 * volume.real K0 * Real.exp (-sInf (U.U '' K0) / ε) ∧
      gibbsEnergy U.U ε (b ε c) (b ε c) ≤ C * Real.exp (-(L.H + σ0) / ε) := by
  classical
  intro q qg _Φ b _gΦ
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Fintype (HeightSaddle L) := hfinite.fintype
  let β (v : ↥G.V) := gradient (bumps.bump v.val)
  have hβ (v : ↥G.V) : HasCompactSupport (β v) :=
    (bumps.compact v.val (G.vertex_cluster _ v.property)).gradient
  have hβc (v : ↥G.V) : Continuous (β v) :=
    ((bumps.smooth v.val (G.vertex_cluster _ v.property)).of_le
      (by simp) : ContDiff ℝ 1 _).continuous_gradient one_ne_zero
  choose B hB using fun v => (hβ v).exists_bound_of_continuous (hβc v)
  have hD (z : HeightSaddle L) : HasCompactSupport (gradient (χ z)) :=
    (_hχ z).2.2.2.1.gradient
  have hDc (z : HeightSaddle L) : Continuous (gradient (χ z)) :=
    ((_hχ z).1.of_le (by simp) : ContDiff ℝ 1 _).continuous_gradient one_ne_zero
  choose D hDb using fun z => (hD z).exists_bound_of_continuous (hDc z)
  let K := (⋃ v, tsupport (β v)) ∪ ⋃ z, tsupport (gradient (χ z))
  have hK : IsCompact K := (isCompact_iUnion hβ).union (isCompact_iUnion hD)
  let M := (1 + (Fintype.card (HeightSaddle L) : ℝ)) * ∑ v, B v + 3 * ∑ z, D z
  let a := sInf (U.U '' K)
  let T := L.H + σ0 - a
  let C := (M ^ 2 * volume.real K) * Real.exp (|T| / (ε0 : ℝ))
  refine ⟨K, M, C, hK, ?_⟩
  intro ε hε c hc
  let F := EyringKramer.Multiwell.Comparison.exteriorLift bumps G c
  have hgrad (x : Point d) : gradient F x = ∑ v, c v • β v x := by
    change gradient (fun y => ∑ v : ↥G.V, c v * bumps.bump v.val y) x = _
    have hd (v : ↥G.V) :=
      (bumps.smooth v.val (G.vertex_cluster _ v.property)).differentiable (by simp) x
    rw [gradient, fderiv_fun_sum (fun v _ => (hd v).const_mul (c v)), map_sum]
    simp only [fderiv_const_mul (hd _), map_smul, β, gradient]
  have hF (x : Point d) : ‖gradient F x‖ ≤ ∑ v, B v := by
    rw [hgrad]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc v).1]
    simpa only [one_mul] using
      mul_le_mul (hc v).2 (hB v x) (norm_nonneg _) zero_le_one
  have hχbound (x : Point d) : |1 - ∑ z, χ z x| ≤
      1 + (Fintype.card (HeightSaddle L) : ℝ) := by
    have hs : (0 : ℝ) ≤ ∑ z, χ z x :=
      Finset.sum_nonneg fun z _ => ((_hχ z).2.1 x).1
    have ht : (∑ z, χ z x) ≤ (Fintype.card (HeightSaddle L) : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using
        (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => ((_hχ z).2.1 x).2)
    exact abs_le.mpr ⟨by linarith only [ht],
      by linarith only [hs, Nat.cast_nonneg (α := ℝ) (Fintype.card (HeightSaddle L))]⟩
  have hq : ∀ᵐ x ∂volume, ∀ e, q ε e x ∈ Icc (0 : ℝ) 1 := by
    apply ae_all_iff.mpr
    intro e
    have hin := LocalSaddle.box_minimizer_mem_Icc (N.box e.val) ε (w ε e) (wg ε e)
      (_hw ε e) (_hmin ε e)
    have hopen := (LocalSaddle.affine_trace_class (N.box e.val)).choose
    filter_upwards [(ae_restrict_iff' hopen.measurableSet).mp hin, (_hw ε e).2.2.2]
      with x hx hzero
    by_cases hxin : x ∈ (N.box e.val).domain
    · exact hx hxin
    · change LocalSaddle.lifting (N.box e.val) x + w ε e x ∈ _
      rw [hzero hxin, add_zero]
      exact (N.box e.val).bounds _
  have hbound : ∀ᵐ x ∂volume, ‖b ε c x‖ ≤ M ∧ (x ∉ K → b ε c x = 0) := by
    filter_upwards [hq] with x hx
    have hv := EyringKramer.Multiwell.Comparison.clusterValue_mem_Icc G c hc
    have hFx := EyringKramer.Multiwell.Comparison.exteriorLift_mem_Icc bumps G c hc x
    have hQ (z : HeightSaddle L) :
        |EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε) z x - F x| ≤ 3 := by
      have hQabs : |EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε) z x| ≤ 2 := by
        by_cases hz : z ∈ G.E
        · have hp :
              |EyringKramer.Multiwell.Comparison.orientProfile G z (q ε ⟨z, hz⟩ x)| ≤ 1 := by
            unfold EyringKramer.Multiwell.Comparison.orientProfile
            split <;> apply abs_le.mpr <;> constructor <;>
              linarith only [(hx ⟨z, hz⟩).1, (hx ⟨z, hz⟩).2]
          have hd : |EyringKramer.Multiwell.Comparison.clusterDifference G c z| ≤ 1 := by
            simpa only [Real.dist_eq, EyringKramer.Multiwell.Comparison.clusterDifference] using
              Real.dist_le_of_mem_Icc_01 (hv (G.head z)) (hv (G.tail z))
          simp only [EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_left hz,
            EyringKramer.Multiwell.Comparison.localInterpolation]
          calc
            _ ≤ |EyringKramer.Multiwell.Comparison.clusterValue G c (G.tail z)| +
                |EyringKramer.Multiwell.Comparison.clusterDifference G c z *
                  EyringKramer.Multiwell.Comparison.orientProfile G z (q ε ⟨z, hz⟩ x)| :=
              abs_add_le _ _
            _ ≤ 1 + 1 * 1 := add_le_add
              (abs_le.mpr ⟨by linarith only [(hv (G.tail z)).1], (hv (G.tail z)).2⟩)
              (by rw [abs_mul]; exact mul_le_mul hd hp (abs_nonneg _) zero_le_one)
            _ = 2 := by norm_num
        · simp only [EyringKramer.Multiwell.Comparison.boxInterpolation, dite_eq_right hz]
          exact (abs_of_nonneg (hv (G.tail z)).1 ▸ (hv (G.tail z)).2).trans (by norm_num)
      exact (abs_sub _ _).trans (by
        have hf : |F x| ≤ 1 := abs_le.mpr ⟨by linarith only [hFx.1], hFx.2⟩
        linarith only [hQabs, hf])
    constructor
    · change ‖(1 - ∑ᶠ z, χ z x) • gradient F x +
          ∑ᶠ z, (EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε) z x - F x) •
            gradient (χ z) x‖ ≤ M
      simp only [finsum_eq_sum_of_fintype]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hχbound x) (hF x) (norm_nonneg _) (by positivity)
      · calc
          _ ≤ ∑ z,
              ‖(EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε) z x - F x) •
                gradient (χ z) x‖ := norm_sum_le _ _
          _ ≤ ∑ z, 3 * D z := Finset.sum_le_sum fun z _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hQ z) (hDb z x) (norm_nonneg _) (by norm_num)
          _ = 3 * ∑ z, D z := (Finset.mul_sum _ _ _).symm
    · intro hxK
      have hzβ (v : ↥G.V) : β v x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inl (mem_iUnion.mpr ⟨v, h⟩)))
      have hzχ (z : HeightSaddle L) : gradient (χ z) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inr (mem_iUnion.mpr ⟨z, h⟩)))
      change (1 - ∑ᶠ z, χ z x) • gradient F x +
        ∑ᶠ z, (EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε) z x - F x) •
          gradient (χ z) x = 0
      simp only [finsum_eq_sum_of_fintype, hgrad, hzβ, hzχ,
        smul_zero, Finset.sum_const_zero, add_zero]
  have he := trial_remainder_energy_bound (U := U) ε hK hbound
  refine ⟨hbound, he, he.trans ?_⟩
  have hT : T / (ε : ℝ) ≤ |T| / (ε0 : ℝ) :=
    (div_le_div_of_nonneg_right (le_abs_self T) ε.property.1.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg T) ε0.property.1 hε)
  have hexp : Real.exp (-a / (ε : ℝ)) ≤
      Real.exp (|T| / (ε0 : ℝ)) * Real.exp (-(L.H + σ0) / ε) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : -a / (ε : ℝ) = T / ε + -(L.H + σ0) / ε := by
      dsimp only [T]
      ring
    rw [heq]
    exact add_le_add hT le_rfl
  exact (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (sq_nonneg M) ENNReal.toReal_nonneg)).trans_eq (mul_assoc _ _ _).symm

/-- On the unit cube of vertex values, the explicit glued trial is admissible and its
remainder has an exponential energy bound with one rate for all vertex values and noises. -/
theorem unit_cube_trial_estimates {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    let Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε)
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c
    let gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c : ↥G.V → ℝ, (∀ v, c v ∈ Icc (0 : ℝ) 1) →
      ∃ Cc : ℝ, ∀ ε : Noise, MemWeightedH1 U.U ε (Φ ε c) (gΦ ε c) ∧
        (∀ v : ↥G.V, ∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
          ∀ᵐ x ∂volume.restrict (A.ball m.val), (Φ ε c) x = c v) ∧
        gibbsEnergy U.U ε (b ε c) (b ε c) ≤ Cc * Real.exp (-(L.H + σ0) / ε) := by
  classical
  intro q qg Φ b gΦ
  obtain ⟨C, σ, t, _, hσ, ht, hsmall⟩ :=
    EyringKramer.Multiwell.Comparison.glued_trial_gradient_remainder N G bumps χ _hχ
  let ε₀ : Noise := ⟨min t 1, lt_min ht zero_lt_one, min_le_right _ _⟩
  obtain ⟨_, _, C', _, hlarge⟩ :=
    trial_remainder_compact_noise G N bumps χ _hχ w wg _hw _hmin ε₀ σ hσ
  refine ⟨σ, hσ, fun c hc => ⟨max C C', fun ε => ?_⟩⟩
  let k (e : ↥G.E) := gibbsEnergyOn U.U ε (N.box e.val).domain (qg ε e) (qg ε e)
  have hk (e : ↥G.E) : LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e) ∧
      IsSaddleConductance (N.box e.val) ε (k e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain (qg ε e) (qg ε e) = k e := by
    obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class (N.box e.val)
    exact ⟨_hw ε e, (hconductance ε (k e)).mpr
      ⟨⟨w ε e, wg ε e, _hw ε e, rfl⟩, _hmin ε e⟩, rfl⟩
  obtain ⟨⟨g, hg⟩, _, hballs, _, _⟩ :=
    EyringKramer.Multiwell.Comparison.glued_trial_memWeightedH1
      N G bumps χ _hχ c hc ε (w ε) (wg ε) k hk
  obtain ⟨hweak, hsplit, _⟩ := trial_remainder_eq G N bumps χ _hχ w wg _hw _hmin ε c
  have hgrad : g =ᵐ[gibbs U.U ε] gΦ ε c := gibbs_absolutelyContinuous U.U ε
    (Interfaces.isWeakGradient_unique (Φ ε c) g (gΦ ε c) hg.1 hweak)
  refine ⟨⟨hweak, hg.2.1, MemLp.ae_eq hgrad hg.2.2⟩, ?_, ?_⟩
  · intro v m
    have hsub : A.ball m.val ⊆ A.clusterBalls v.val :=
      fun _ hx => A.mem_clusterBalls.mpr ⟨m.val, m.property, hx⟩
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (hballs v)
  · by_cases hε : (ε : ℝ) ≤ ε₀
    · obtain ⟨r, hr, henergy⟩ :=
        hsmall c hc ε (hε.trans (min_le_left _ _)) (w ε) (wg ε) k hk
      have hlead (x : Point d) : trialLeading N G χ (qg ε) c x =
          ∑ e : ↥G.E, (χ e.val x *
            EyringKramer.Multiwell.Comparison.clusterDifference G c e.val) •
            EyringKramer.Multiwell.Comparison.orientGradient G e.val (qg ε e x) := by
        unfold trialLeading
        apply Finset.sum_congr rfl
        intro e _
        by_cases hx : x ∈ (N.box e.val).domain
        · rw [indicator_of_mem hx]
        · have hz : χ e.val x = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hx ((_hχ e.val).2.2.1 hs))
          rw [indicator_of_notMem hx, hz, zero_mul, zero_smul]
      have heq : b ε c =ᵐ[gibbs U.U ε] r := gibbs_absolutelyContinuous U.U ε (by
        filter_upwards [Interfaces.isWeakGradient_unique _ _ _ hweak hr.1] with x hx
        calc
          b ε c x = gΦ ε c x - trialLeading N G χ (qg ε) c x := hsplit x
          _ = r x := (congrArg₂ (· - ·) hx (hlead x)).trans (add_sub_cancel_left _ _))
      have henergy_eq : gibbsEnergy U.U ε (b ε c) (b ε c) = gibbsEnergy U.U ε r r := by
        unfold gibbsEnergy
        congr 1
        apply integral_congr_ae
        filter_upwards [heq] with x hx
        rw [hx]
      rw [henergy_eq]
      exact henergy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · exact (hlarge ε (le_of_lt (lt_of_not_ge hε)) c hc).2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- The trial and its remainder are linear in signed vertex data, and the trial has the
prescribed weighted Sobolev membership and target values. -/
theorem signed_trial_linear {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    let Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε)
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c
    let gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c
    (∀ (ε : Noise) (c : ↥G.V → ℝ) (x : Point d),
      Φ ε c x = ∑ v : ↥G.V, c v * Φ ε (fun u => if u = v then 1 else 0) x) ∧
    (∀ (ε : Noise) (c : ↥G.V → ℝ) (x : Point d),
      b ε c x = ∑ v : ↥G.V, c v • b ε (fun u => if u = v then 1 else 0) x) ∧
    (∀ ε : Noise, IsLinearMap ℝ (Φ ε) ∧ IsLinearMap ℝ (b ε)) ∧
    (∀ (ε : Noise) (c : ↥G.V → ℝ),
      MemWeightedH1 U.U ε (Φ ε c) (gΦ ε c) ∧
      (∀ v : ↥G.V, ∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
        ∀ᵐ x ∂volume.restrict (A.ball m.val), (Φ ε c) x = c v) ∧
      ∀ (D : Finset (Set (Point d))), D ⊆ G.V → (∀ v : ↥G.V, v.val ∈ D → c v = 0) →
        MemWeightedH1ZeroOn U.U ε (targetSet A D) (Φ ε c) (gΦ ε c)) := by
  classical
  intro q qg Φ b gΦ
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  let : Fintype (HeightSaddle L) := hfinite.fintype
  let vertex (v : Set (Point d)) : (↥G.V → ℝ) →ₗ[ℝ] ℝ :=
    if hv : v ∈ G.V then LinearMap.proj ⟨v, hv⟩ else 0
  have hvertex (v : Set (Point d)) (c : ↥G.V → ℝ) :
      vertex v c = EyringKramer.Multiwell.Comparison.clusterValue G c v := by
    by_cases hv : v ∈ G.V <;>
      simp only [vertex, EyringKramer.Multiwell.Comparison.clusterValue, hv, dite_true,
        dite_false, LinearMap.proj_apply, LinearMap.zero_apply]
  let F : (↥G.V → ℝ) →ₗ[ℝ] Point d → ℝ := LinearMap.pi fun x =>
    ∑ v : ↥G.V, (LinearMap.proj v).smulRight (bumps.bump v.val x)
  have hF (c : ↥G.V → ℝ) :
      F c = EyringKramer.Multiwell.Comparison.exteriorLift bumps G c := by
    funext x
    simp only [F, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, smul_eq_mul, EyringKramer.Multiwell.Comparison.exteriorLift]
  have hFd (c : ↥G.V → ℝ) : Differentiable ℝ (F c) :=
    (hF c).symm ▸
      (EyringKramer.Multiwell.Comparison.exteriorLift_contDiff bumps G c).differentiable (by simp)
  let gradF (x : Point d) : (↥G.V → ℝ) →ₗ[ℝ] Point d :=
    { toFun := fun c => gradient (F c) x
      map_add' := fun c c' => by
        rw [map_add, TauCeti.gradient_add (hFd c x) (hFd c' x)]
      map_smul' := fun a c => by
        rw [map_smul, TauCeti.gradient_const_smul, conj_trivial, RingHom.id_apply] }
  let diff (z : HeightSaddle L) := vertex (G.head z) - vertex (G.tail z)
  let box (ε : Noise) (z : HeightSaddle L) (x : Point d) : (↥G.V → ℝ) →ₗ[ℝ] ℝ :=
    if hz : z ∈ G.E then
      vertex (G.tail z) +
        EyringKramer.Multiwell.Comparison.orientProfile G z (q ε ⟨z, hz⟩ x) • diff z
    else vertex (G.tail z)
  have hbox (ε : Noise) (z : HeightSaddle L) (x : Point d) (c : ↥G.V → ℝ) :
      box ε z x c = EyringKramer.Multiwell.Comparison.boxInterpolation G c (q ε) z x := by
    by_cases hz : z ∈ G.E
    · simp only [box, EyringKramer.Multiwell.Comparison.boxInterpolation, hz, dite_true,
        EyringKramer.Multiwell.Comparison.localInterpolation, diff, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, hvertex,
        EyringKramer.Multiwell.Comparison.clusterDifference, smul_eq_mul, mul_comm]
    · simp only [box, EyringKramer.Multiwell.Comparison.boxInterpolation, hz, dite_false, hvertex]
  -- At each point the box, when present, is fixed before the vertex vector.
  let value (ε : Noise) : (↥G.V → ℝ) →ₗ[ℝ] Point d → ℝ := LinearMap.pi fun x =>
    if hx : ∃ z, x ∈ (N.box z).domain then
      χ hx.choose x • box ε hx.choose x + (1 - χ hx.choose x) • (LinearMap.proj x).comp F
    else (LinearMap.proj x).comp F
  have hvalue (ε : Noise) (c : ↥G.V → ℝ) : value ε c = Φ ε c := by
    funext x
    obtain ⟨hin, hout, _⟩ := glued_trial_formula G N bumps χ _hχ (q ε) c
    change value ε c x = EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε) x
    by_cases hx : ∃ z, x ∈ (N.box z).domain
    · rw [hin hx.choose x hx.choose_spec]
      simp only [value, LinearMap.pi_apply, dite_eq_left hx, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, hbox, hF, smul_eq_mul]
    · rw [hout x (fun z hz => hx ⟨z, hz⟩)]
      simp only [value, LinearMap.pi_apply, dite_eq_right hx, LinearMap.comp_apply,
        LinearMap.proj_apply, hF, EyringKramer.Multiwell.Comparison.exteriorLift]
  let remainder (ε : Noise) (x : Point d) : (↥G.V → ℝ) →ₗ[ℝ] Point d :=
    (1 - ∑ z : HeightSaddle L, χ z x) • gradF x +
      ∑ z : HeightSaddle L, (box ε z x - (LinearMap.proj x).comp F).smulRight (gradient (χ z) x)
  let rem (ε : Noise) : (↥G.V → ℝ) →ₗ[ℝ] Point d → Point d :=
    LinearMap.pi (remainder ε)
  have hrem (ε : Noise) (c : ↥G.V → ℝ) : rem ε c = b ε c := by
    funext x
    change remainder ε x c = trialRemainder N bumps G χ (q ε) c x
    simp only [remainder, trialRemainder, finsum_eq_sum_of_fintype, LinearMap.add_apply,
      LinearMap.smul_apply, gradF, LinearMap.coe_mk, AddHom.coe_mk, hF, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, hbox]
  let full (ε : Noise) : (↥G.V → ℝ) →ₗ[ℝ] Point d → Point d := LinearMap.pi fun x =>
    (∑ e : ↥G.E, if x ∈ (N.box e.val).domain then
      (χ e.val x • diff e.val).smulRight
        (EyringKramer.Multiwell.Comparison.orientGradient G e.val (qg ε e x))
      else 0) + remainder ε x
  have hfull (ε : Noise) (c : ↥G.V → ℝ) : full ε c = gΦ ε c := by
    funext x
    change full ε c x = trialLeading N G χ (qg ε) c x + b ε c x
    rw [← hrem ε c]
    simp only [full, rem, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply]
    congr 1
    unfold trialLeading
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : x ∈ (N.box e.val).domain
    · simp only [hx, ite_true, indicator_of_mem, LinearMap.smulRight_apply, LinearMap.smul_apply,
        diff, LinearMap.sub_apply, hvertex, EyringKramer.Multiwell.Comparison.clusterDifference,
        smul_eq_mul]
    · simp only [hx, ite_false, indicator_of_notMem, LinearMap.zero_apply, not_false_eq_true]
  let unit (v : ↥G.V) (u : ↥G.V) : ℝ := if u = v then 1 else 0
  have hsum (ε : Noise) (c : ↥G.V → ℝ) :
      Φ ε c = ∑ v : ↥G.V, c v • Φ ε (unit v) := by
    simpa only [hvalue, unit, eq_comm] using (value ε).pi_apply_eq_sum_univ c
  have hgsum (ε : Noise) (c : ↥G.V → ℝ) :
      gΦ ε c = ∑ v : ↥G.V, c v • gΦ ε (unit v) := by
    simpa only [hfull, unit, eq_comm] using (full ε).pi_apply_eq_sum_univ c
  refine ⟨fun ε c x => ?_, fun ε c x => ?_, fun ε => ?_, ?_⟩
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hsum ε c) x
  · have hb : b ε c = ∑ v : ↥G.V, c v • b ε (unit v) := by
      simpa only [hrem, unit, eq_comm] using (rem ε).pi_apply_eq_sum_univ c
    simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun hb x
  · rw [← funext (hvalue ε), ← funext (hrem ε)]
    exact ⟨(value ε).isLinear, (rem ε).isLinear⟩
  · intro ε c
    obtain ⟨_, _, hcube⟩ := unit_cube_trial_estimates G N bumps χ _hχ w wg _hw _hmin
    have hunit (v u : ↥G.V) : unit v u ∈ Icc (0 : ℝ) 1 := by
      unfold unit
      split
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hbasis (v : ↥G.V) : MemWeightedH1 U.U ε (Φ ε (unit v)) (gΦ ε (unit v)) ∧
        ∀ u : ↥G.V, ∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A u.val,
          ∀ᵐ x ∂volume.restrict (A.ball m.val), Φ ε (unit v) x = unit v u := by
      obtain ⟨_, h⟩ := hcube (unit v) (hunit v)
      exact ⟨(h ε).1, (h ε).2.1⟩
    have hH1 : MemWeightedH1 U.U ε (Φ ε c) (gΦ ε c) := by
      refine ⟨(trial_remainder_eq G N bumps χ _hχ w wg _hw _hmin ε c).1, ?_, ?_⟩
      · rw [hsum ε c]
        exact memLp_finsetSum' _ fun v _ => (hbasis v).1.2.1.const_smul (c v)
      · rw [hgsum ε c]
        exact memLp_finsetSum' _ fun v _ => (hbasis v).1.2.2.const_smul (c v)
    have hballs (v : ↥G.V) (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val) :
        ∀ᵐ x ∂volume.restrict (A.ball m.val), Φ ε c x = c v := by
      filter_upwards [ae_all_iff.2 (fun u => (hbasis u).2 v m)] with x hx
      rw [congrFun (hsum ε c) x]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx]
      simp only [unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine ⟨hH1, hballs, fun D hD hground => ⟨hH1, ?_⟩⟩
    have hmeas : MeasurableSet (targetSet A D) := by
      rw [targetSet_eq_closedBallUnion]
      exact (isCompact_closedBallUnion Subtype.val A.radius _).isClosed.measurableSet
    apply (ae_restrict_iff' hmeas).1
    let selected : Set ↥A.minima := {m | ∃ v ∈ D, m.val ∈ v}
    change ∀ᵐ x ∂volume.restrict (⋃ m ∈ selected, A.ball m), Φ ε c x = 0
    refine (ae_restrict_biUnion_iff A.ball (Set.to_countable selected) _).2 ?_
    rintro m ⟨v, hv, hmv⟩
    exact (hballs ⟨v, hD hv⟩ ⟨m, hmv⟩).mono fun _ hx => hx.trans (hground ⟨v, hD hv⟩ hv)

/-- The remainder energy for signed vertex data is bounded by the squared Euclidean norm
of the data times the common exponential rate of the unit-vector estimates. -/
theorem signed_trial_remainder_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x
    let _Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε)
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c
    let _gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c
    ∃ σ0 Cgl : ℝ, 0 < σ0 ∧ ∀ (ε : Noise) (c : ↥G.V → ℝ),
      gibbsEnergy U.U ε (b ε c) (b ε c) ≤
        Cgl * ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ ^ 2 *
          Real.exp (-(L.H + σ0) / ε) := by
  classical
  intro q _qg _Φ b _gΦ
  let unit (v u : ↥G.V) : ℝ := if u = v then 1 else 0
  have hunit (v u : ↥G.V) : unit v u ∈ Icc (0 : ℝ) 1 := by
    unfold unit
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨σ, hσ, hcube⟩ := unit_cube_trial_estimates G N bumps χ _hχ w wg _hw _hmin
  choose C hC using fun v => hcube (unit v) (hunit v)
  refine ⟨σ, ∑ v, C v, hσ, fun ε c => ?_⟩
  let B (v : ↥G.V) := b ε (unit v)
  let s := ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ ^ 2
  have hsum (x : Point d) : b ε c x = ∑ v, c v • B v x :=
    (signed_trial_linear G N bumps χ _hχ w wg _hw _hmin).2.1 ε c x
  have hpoint (x : Point d) : ‖b ε c x‖ ^ 2 ≤ s * ∑ v, ‖B v x‖ ^ 2 := by
    rw [hsum x]
    calc
      _ ≤ (∑ v, ‖c v • B v x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        rw [show s = ∑ v, (c v) ^ 2 from EuclideanSpace.real_norm_sq_eq _]
        simpa only [norm_smul, Real.norm_eq_abs, sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => |c v|) (fun v => ‖B v x‖)
  obtain ⟨K, M, _, hK, hcompact⟩ :=
    trial_remainder_compact_noise G N bumps χ _hχ w wg _hw _hmin ε σ hσ
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hmajorant : MemLp (K.indicator fun _ => M) 2 (gibbs U.U ε) :=
    memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet M (Or.inr hK.measure_ne_top)
  have hB (v : ↥G.V) : MemLp (B v) 2 (gibbs U.U ε) := by
    refine hmajorant.mono' ((trial_remainder_eq G N bumps χ _hχ w wg _hw _hmin
      ε (unit v)).2.2.mono_ac (gibbs_absolutelyContinuous U.U ε)) ?_
    apply gibbs_absolutelyContinuous U.U ε
    filter_upwards [(hcompact ε le_rfl (unit v) (hunit v)).1] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      exact hx.1
    · rw [indicator_of_notMem hxK, show B v x = 0 from hx.2 hxK, norm_zero]
  have hmono := integral_mono_of_nonneg (ae_of_all (gibbs U.U ε) fun x => sq_nonneg ‖b ε c x‖)
    ((integrable_finsetSum Finset.univ fun v _ => (hB v).norm.integrable_sq).const_mul s)
    (ae_of_all _ hpoint)
  rw [integral_const_mul, integral_finsetSum _ (fun v _ => (hB v).norm.integrable_sq)] at hmono
  calc
    gibbsEnergy U.U ε (b ε c) (b ε c) ≤ s * ∑ v, gibbsEnergy U.U ε (B v) (B v) := by
      simp only [gibbsEnergy, real_inner_self_eq_norm_sq]
      rw [← Finset.mul_sum, mul_left_comm s (ε : ℝ)]
      exact mul_le_mul_of_nonneg_left hmono ε.property.1.le
    _ ≤ s * ∑ v, C v * Real.exp (-(L.H + σ) / ε) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => (hC v ε).2.2) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc, mul_comm s]

/-- Cutting off a canonical box gradient loses at most its inner collar energy.
The same defect applies to either incidence orientation. -/
private theorem trial_oriented_cutoff_loss {z : HeightSaddle L} (B : SaddleBox z)
    (G : ClusterGraph L) (ε : Noise) {χ : Point d → ℝ} (hχ : LocalSaddle.IsBoxCutoff B χ)
    (f : Point d → Point d) (hf : MemLp f 2 ((gibbs U.U ε).restrict B.domain)) :
    let v := fun x => χ x • EyringKramer.Multiwell.Comparison.orientGradient G z (f x)
    MemLp v 2 (gibbs U.U ε) ∧
      0 ≤ gibbsEnergyOn U.U ε B.domain f f - gibbsEnergy U.U ε v v ∧
      gibbsEnergyOn U.U ε B.domain f f - gibbsEnergy U.U ε v v ≤
        gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) f f := by
  intro v
  let f' := fun x => EyringKramer.Multiwell.Comparison.orientGradient G z (f x)
  have hf' : MemLp f' 2 ((gibbs U.U ε).restrict B.domain) :=
    hf.const_smul (G.orientation z).val
  have henergy (S : Set (Point d)) :
      gibbsEnergyOn U.U ε S f' f' = gibbsEnergyOn U.U ε S f f := by
    rcases (G.orientation z).property with hs | hs <;>
      simp only [f', EyringKramer.Multiwell.Comparison.orientGradient, hs,
        one_smul, neg_one_smul, gibbsEnergyOn, inner_neg_left, inner_neg_right, neg_neg]
  obtain ⟨hv, hnonneg, hloss⟩ :=
    EyringKramer.Multiwell.Comparison.trial_cutoff_energy B hχ ε f' hf'
  exact ⟨hv, by simpa only [henergy] using hnonneg, by simpa only [henergy] using hloss⟩

/-- An unscaled exponential at the larger gap is bounded by the energy scale
times the exponential at the smaller gap. -/
private theorem trial_exp_le_scaled (s t : ℝ) (hst : t < s) :
    ∃ C > 0, ∀ ε : Noise, Real.exp (-(L.H + s) / ε) ≤
      C * (LocalSaddle.energyScale d L.H ε * Real.exp (-t / ε)) := by
  obtain ⟨C, hC, hbound⟩ :=
    Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity) (s - t) (sub_pos.mpr hst)
  refine ⟨C, hC, fun ε => ?_⟩
  have h := (hbound ε).2 (L.H + s) (L.H + t) (by ring)
  rw [Real.rpow_neg ε.property.1.le, ← div_eq_inv_mul,
    div_le_iff₀ (Real.rpow_pos_of_pos ε.property.1 _)] at h
  convert h using 1
  unfold LocalSaddle.energyScale
  rw [show -(L.H + t) / (ε : ℝ) = -L.H / ε + -t / ε by ring, Real.exp_add]
  ring

/-- Pairings of the leading fields sum edgewise because the cutoff supports are disjoint. -/
private theorem trial_leading_pairing_eq (N : SaddleNeighborhoods A h) (G : ClusterGraph L)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (ε : Noise) (qg : ↥G.E → Point d → Point d)
    (a c : ↥G.V → ℝ) :
    let v (e : ↥G.E) (x : Point d) :=
      χ e.val x • EyringKramer.Multiwell.Comparison.orientGradient G e.val (qg e x)
    (∀ e, MemLp (v e) 2 (gibbs U.U ε)) →
    (∀ c, MemLp (trialLeading N G χ qg c) 2 (gibbs U.U ε)) ∧
    gibbsEnergy U.U ε (trialLeading N G χ qg a) (trialLeading N G χ qg c) =
      ∑ e, gibbsEnergy U.U ε (v e) (v e) *
        EyringKramer.Multiwell.Comparison.clusterDifference G a e.val *
        EyringKramer.Multiwell.Comparison.clusterDifference G c e.val := by
  classical
  intro v hv
  let f (c : ↥G.V → ℝ) (e : ↥G.E) :=
    EyringKramer.Multiwell.Comparison.clusterDifference G c e.val • v e
  have hzero (e : ↥G.E) (x : Point d) (hx : x ∉ (N.box e.val).domain) : χ e.val x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx ((hχ e.val).2.2.1 hs))
  have hlead (c : ↥G.V → ℝ) : trialLeading N G χ qg c = fun x => ∑ e, f c e x := by
    funext x
    unfold trialLeading
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : x ∈ (N.box e.val).domain
    · rw [indicator_of_mem hx]
      simp only [f, v, Pi.smul_apply, smul_smul, mul_comm]
    · simp only [indicator_of_notMem hx, f, v, hzero e x hx, Pi.smul_apply, zero_smul, smul_zero]
  have hf (c : ↥G.V → ℝ) (e : ↥G.E) : MemLp (f c e) 2 (gibbs U.U ε) :=
    (hv e).const_smul _
  refine ⟨fun u => hlead u ▸ memLp_finsetSum Finset.univ (fun e _ => hf u e), ?_⟩
  have hoff (x : Point d) (e j : ↥G.E) (hej : e ≠ j) : ⟪f a e x, f c j x⟫ = 0 := by
    by_cases hx : x ∈ (N.box e.val).domain
    · have hnot : x ∉ (N.box j.val).domain := fun hj =>
        Set.disjoint_left.mp (N.disjoint (fun h => hej (Subtype.ext h)))
          (subset_closure hx) (subset_closure hj)
      simp only [f, v, Pi.smul_apply, hzero j x hnot, zero_smul, smul_zero, inner_zero_right]
    · simp only [f, v, Pi.smul_apply, hzero e x hx, zero_smul, smul_zero, inner_zero_left]
  have hpoint (x : Point d) : ⟪∑ e, f a e x, ∑ e, f c e x⟫ =
      ∑ e, ⟪f a e x, f c e x⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem e (Finset.mem_univ e) fun j _ hj => hoff x e j hj.symm
  simp only [hlead, gibbsEnergy, hpoint]
  rw [integral_finsetSum _ (fun e _ => (hf a e).integrable_inner (𝕜 := ℝ) (hf c e)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [f, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
  ring

/-- The three remainder pairings are bounded by Cauchy–Schwarz in the Gibbs energy. -/
private theorem trial_pairing_remainder_bound (ε : Noise)
    {f k b r : Point d → Point d}
    (hf : MemLp f 2 (gibbs U.U ε)) (hk : MemLp k 2 (gibbs U.U ε))
    (hb : MemLp b 2 (gibbs U.U ε)) (hr : MemLp r 2 (gibbs U.U ε))
    {F K B R : ℝ} (hF : 0 ≤ F) (hK : 0 ≤ K) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hfE : gibbsEnergy U.U ε f f ≤ F ^ 2) (hkE : gibbsEnergy U.U ε k k ≤ K ^ 2)
    (hbE : gibbsEnergy U.U ε b b ≤ B ^ 2) (hrE : gibbsEnergy U.U ε r r ≤ R ^ 2) :
    |gibbsEnergy U.U ε (f + b) (k + r) - gibbsEnergy U.U ε f k| ≤
      F * R + B * K + B * R := by
  let E := gibbsEnergy U.U ε
  have hcs {g l : Point d → Point d}
      (hg : MemLp g 2 (gibbs U.U ε)) (hl : MemLp l 2 (gibbs U.U ε))
      {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hgE : E g g ≤ X ^ 2) (hlE : E l l ≤ Y ^ 2) :
      |E g l| ≤ X * Y := by
    calc
      |E g l| ≤ Real.sqrt (E g g) * Real.sqrt (E l l) := by
        have h := (abs_integral_le_integral_abs (f := fun x => ⟪g x, l x⟫)).trans
          (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U.U ε) g l hg hl).2
        simp only [E, gibbsEnergy, real_inner_self_eq_norm_sq, abs_mul,
          abs_of_pos ε.property.1, Real.sqrt_mul ε.property.1.le]
        refine (mul_le_mul_of_nonneg_left h ε.property.1.le).trans_eq ?_
        generalize Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε) = Gnorm
        generalize Real.sqrt (∫ x, ‖l x‖ ^ 2 ∂gibbs U.U ε) = Lnorm
        calc
          _ = Real.sqrt (ε : ℝ) ^ 2 * (Gnorm * Lnorm) := by rw [Real.sq_sqrt ε.property.1.le]
          _ = _ := by ring
      _ ≤ X * Y := mul_le_mul (Real.sqrt_le_iff.mpr ⟨hX, hgE⟩)
        (Real.sqrt_le_iff.mpr ⟨hY, hlE⟩) (Real.sqrt_nonneg _) hX
  have hexpand : E (f + b) (k + r) - E f k = E f r + E b k + E b r := by
    simp only [E, gibbsEnergy, Pi.add_apply, inner_add_left, inner_add_right]
    have hfk := hf.integrable_inner (𝕜 := ℝ) hk
    have hbk := hb.integrable_inner (𝕜 := ℝ) hk
    have hfr := hf.integrable_inner (𝕜 := ℝ) hr
    have hbr := hb.integrable_inner (𝕜 := ℝ) hr
    have hsum := integral_add (hfk.add hbk) (hfr.add hbr)
    have hleft := integral_add hfk hbk
    have hright := integral_add hfr hbr
    simp only [Pi.add_apply] at hsum hleft hright
    rw [hsum, hleft, hright]
    ring
  rw [hexpand]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hcs hf hr hF hR hfE hrE) (hcs hb hk hB hK hbE hkE)))
    (hcs hb hr hB hR hbE hrE))

set_option linter.unusedVariables false in
/-- The signed glued-trial pairing approximates the network pairing with any decay
rate below both the minimum collar rate and half the remainder rate. -/
theorem signed_trial_pairing {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x;
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x;
    let Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε);
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c;
    let gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c;
    ∃ σ0 : ℝ, 0 < σ0 ∧ ∀ c1 : ℝ, 0 < c1 → c1 < min (minCollarRate N) (σ0 / 2) →
      ∃ Ctr : ℝ, ∀ (ε : Noise) (a c : ↥G.V → ℝ),
        |gibbsEnergy U.U ε (gΦ ε a) (gΦ ε c) -
          (∑ e : ↥G.E, gibbsEnergyOn U.U ε (N.box e.val).domain (qg ε e) (qg ε e) *
            EyringKramer.Multiwell.Comparison.clusterDifference G a e.val *
            EyringKramer.Multiwell.Comparison.clusterDifference G c e.val)| ≤
          Ctr * LocalSaddle.energyScale d L.H ε * Real.exp (-c1 / ε) *
            ‖(WithLp.toLp 2 a : EuclideanSpace ℝ ↥G.V)‖ *
            ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ := by
  classical
  intro q qg Φ b gΦ
  let κ (ε : Noise) (e : ↥G.E) := gibbsEnergyOn U.U ε (N.box e.val).domain (qg ε e) (qg ε e)
  have hκ (ε : Noise) (e : ↥G.E) : IsSaddleConductance (N.box e.val) ε (κ ε e) := by
    obtain ⟨_, _, _, hclass⟩ := LocalSaddle.affine_trace_class (N.box e.val)
    exact (hclass ε (κ ε e)).mpr ⟨⟨w ε e, wg ε e, _hw ε e, rfl⟩, _hmin ε e⟩
  obtain ⟨Cκ, hCκ, hκsize, _⟩ := conductance_size_bounds G N κ hκ
  have hCκ₀ : 0 ≤ Cκ := zero_le_one.trans hCκ
  obtain ⟨σ0, Cgl, hσ0, hgl⟩ := signed_trial_remainder_bound G N bumps χ _hχ w wg _hw _hmin
  obtain ⟨Ccol, hcol⟩ := collar_estimate_sharp N
  refine ⟨σ0, hσ0, fun c1 hc1 hc => ?_⟩
  obtain ⟨Pc, hPc, hPcε⟩ := trial_exp_le_scaled (L := L) (minCollarRate N) c1
    (lt_of_lt_of_le hc (min_le_left _ _))
  obtain ⟨Pr, hPr, hPrε⟩ := trial_exp_le_scaled (L := L) σ0 (2 * c1)
    (by linarith only [lt_of_lt_of_le hc (min_le_right _ _)])
  let Dcol := max Ccol 0 * Pc
  let M := (Fintype.card ↥G.E : ℝ) * (4 * Cκ)
  let R := max Cgl 0 * Pr
  have hDcol : 0 ≤ Dcol := mul_nonneg (le_max_right _ _) hPc.le
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hCκ₀)
  have hR : 0 ≤ R := mul_nonneg (le_max_right _ _) hPr.le
  let Ccut := (Fintype.card ↥G.E : ℝ) * (4 * Dcol)
  let Crem := Real.sqrt M * Real.sqrt R + Real.sqrt R * Real.sqrt M + R
  refine ⟨Crem + Ccut, fun ε a c => ?_⟩
  let E := gibbsEnergy U.U ε
  let K := LocalSaddle.energyScale d L.H ε
  let t := Real.exp (-c1 / (ε : ℝ))
  have hK : 0 ≤ K :=
    mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_pos _).le
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc1.le) ε.property.1.le)
  let n (u : ↥G.V → ℝ) := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ↥G.V)‖
  let δ (u : ↥G.V → ℝ) (e : ↥G.E) :=
    EyringKramer.Multiwell.Comparison.clusterDifference G u e.val
  let v (e : ↥G.E) (x : Point d) :=
    χ e.val x • EyringKramer.Multiwell.Comparison.orientGradient G e.val (qg ε e x)
  let lead := trialLeading N G χ (qg ε)
  have hδ (u : ↥G.V → ℝ) (e : ↥G.E) : |δ u e| ≤ 2 * n u := by
    obtain ⟨htail, hhead⟩ := G.endpoints_mem e.val e.property
    simp only [δ, EyringKramer.Multiwell.Comparison.clusterDifference,
      EyringKramer.Multiwell.Comparison.clusterValue, dite_eq_left htail, dite_eq_left hhead]
    calc
      _ ≤ |u ⟨G.head e.val, hhead⟩| + |u ⟨G.tail e.val, htail⟩| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (u ⟨G.head e.val, hhead⟩) 0 (u ⟨G.tail e.val, htail⟩))
      _ ≤ n u + n u := add_le_add (PiLp.norm_apply_le (WithLp.toLp 2 u) _)
        (PiLp.norm_apply_le (WithLp.toLp 2 u) _)
      _ = _ := (two_mul _).symm
  have hedge (e : ↥G.E) : MemLp (v e) 2 (gibbs U.U ε) ∧
      0 ≤ κ ε e - E (v e) (v e) ∧ κ ε e - E (v e) (v e) ≤ Dcol * (K * t) := by
    let B := N.box e.val
    let S := {x | U.U x ≤ L.H + 2 * B.r}
    let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
      isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
    have hS : IsCompact S := Geometry.isCompact_sublevel U _
    have hlift := (LocalSaddle.lifting_contDiff_one B).continuous_gradient one_ne_zero
    have hqg : MemLp (qg ε e) 2 ((gibbs U.U ε).restrict B.domain) :=
      ((hlift.continuousOn.memLp_restrict_of_subset_isCompact hS hS.measurableSet Subset.rfl
        2).mono_measure (Measure.restrict_mono (LocalSaddle.box_subset_potential_sublevel B)
          le_rfl)).add
        ((EyringKramer.Multiwell.Comparison.memLp_two_gibbs_of_volume (U := U)
          ε (_hw ε e).2.2.1).restrict _)
    obtain ⟨hv, hnonneg, hloss⟩ := trial_oriented_cutoff_loss B G ε (_hχ e.val) (qg ε e) hqg
    have hinner : gibbsEnergyOn U.U ε (LocalSaddle.innerCollar B) (qg ε e) (qg ε e) ≤
        Ccol * Real.exp (-(L.H + collarRate B) / ε) := by
      exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
        (hcol e.val ε (w ε e) (wg ε e) (_hw ε e) (_hmin ε e))
    have hrate := (collar_rates_spec N).2.2.1 e.val
    have hgap : Real.exp (-(L.H + collarRate B) / ε) ≤
        Real.exp (-(L.H + minCollarRate N) / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add_right hrate L.H)) ε.property.1.le)
    refine ⟨hv, hnonneg, hloss.trans (hinner.trans ?_)⟩
    calc
      _ ≤ max Ccol 0 * Real.exp (-(L.H + collarRate B) / ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max Ccol 0 * (Pc * (K * t)) :=
        mul_le_mul_of_nonneg_left (hgap.trans (hPcε ε)) (le_max_right _ _)
      _ = _ := (mul_assoc _ _ _).symm
  have hpair (u z : ↥G.V → ℝ) :
      E (lead u) (lead z) = ∑ e, E (v e) (v e) * δ u e * δ z e :=
    (trial_leading_pairing_eq N G χ _hχ ε (qg ε) u z (fun e => (hedge e).1)).2
  have hlead (u : ↥G.V → ℝ) : MemLp (lead u) 2 (gibbs U.U ε) :=
    (trial_leading_pairing_eq N G χ _hχ ε (qg ε) a c (fun e => (hedge e).1)).1 u
  have hb (u : ↥G.V → ℝ) : MemLp (b ε u) 2 (gibbs U.U ε) := by
    have hg := ((signed_trial_linear G N bumps χ _hχ w wg _hw _hmin).2.2.2 ε u).1.2.2
    have heq : b ε u = gΦ ε u - lead u := by
      funext x
      exact (trial_remainder_eq G N bumps χ _hχ w wg _hw _hmin ε u).2.1 x
    rw [heq]
    exact hg.sub (hlead u)
  have hleadE (u : ↥G.V → ℝ) : E (lead u) (lead u) ≤ M * K * n u ^ 2 := by
    rw [hpair]
    calc
      _ ≤ ∑ _e : ↥G.E, (Cκ * K) * (2 * n u) ^ 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mul_assoc, ← sq]
        have hle : E (v e) (v e) ≤ Cκ * K :=
          (sub_nonneg.mp (hedge e).2.1).trans (hκsize ε e).2
        have hsq : δ u e ^ 2 ≤ (2 * n u) ^ 2 := by
          rw [← sq_abs (δ u e)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hδ u e) 2
        exact mul_le_mul hle hsq (sq_nonneg _) (mul_nonneg hCκ₀ hK)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]; ring
  have hbE (u : ↥G.V → ℝ) : E (b ε u) (b ε u) ≤ R * K * t ^ 2 * n u ^ 2 := by
    have he : Real.exp (-(2 * c1) / (ε : ℝ)) = t ^ 2 := by
      rw [show -(2 * c1) / (ε : ℝ) = -c1 / ε + -c1 / ε by ring, Real.exp_add, sq]
    calc
      _ ≤ Cgl * n u ^ 2 * Real.exp (-(L.H + σ0) / ε) := hgl ε u
      _ ≤ max Cgl 0 * n u ^ 2 * Real.exp (-(L.H + σ0) / ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (sq_nonneg _)) (Real.exp_pos _).le
      _ ≤ max Cgl 0 * n u ^ 2 * (Pr * (K * Real.exp (-(2 * c1) / ε))) :=
        mul_le_mul_of_nonneg_left (hPrε ε) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
      _ = _ := by rw [he]; unfold R; ring
  let net := ∑ e, κ ε e * δ a e * δ c e
  have hcut : |E (lead a) (lead c) - net| ≤ Ccut * K * t * n a * n c := by
    dsimp only [net]
    rw [hpair, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _e : ↥G.E, Dcol * (K * t) * (2 * n a) * (2 * n c) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_sub_comm,
          abs_of_nonneg (hedge e).2.1]
        exact mul_le_mul (mul_le_mul (hedge e).2.2 (hδ a e) (abs_nonneg _)
          (mul_nonneg hDcol (mul_nonneg hK ht))) (hδ c e) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hDcol (mul_nonneg hK ht)) (mul_nonneg (by norm_num)
            (norm_nonneg _)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Ccut]; ring
  let F (u : ↥G.V → ℝ) := Real.sqrt M * Real.sqrt K * n u
  let B (u : ↥G.V → ℝ) := Real.sqrt R * Real.sqrt K * t * n u
  have hF (u) : 0 ≤ F u := by unfold F; positivity
  have hB (u) : 0 ≤ B u := by unfold B; positivity
  have hFE (u) : E (lead u) (lead u) ≤ F u ^ 2 := by
    simpa only [F, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt hK] using hleadE u
  have hBE (u) : E (b ε u) (b ε u) ≤ B u ^ 2 := by
    simpa only [B, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hK] using hbE u
  have hrem : |E (gΦ ε a) (gΦ ε c) - E (lead a) (lead c)| ≤ Crem * K * t * n a * n c := by
    have h := trial_pairing_remainder_bound ε (hlead a) (hlead c) (hb a) (hb c)
      (hF a) (hF c) (hB a) (hB c) (hFE a) (hFE c) (hBE a) (hBE c)
    change |E (lead a + b ε a) (lead c + b ε c) - E (lead a) (lead c)| ≤ _ at h
    change |E (lead a + b ε a) (lead c + b ε c) - E (lead a) (lead c)| ≤ _
    refine h.trans ?_
    have ht₂ : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht ht₁
    calc
      _ = (Real.sqrt M * Real.sqrt R + Real.sqrt R * Real.sqrt M) * K * t * n a * n c +
          R * K * t ^ 2 * n a * n c := by
        unfold F B
        calc
          _ = (Real.sqrt M * Real.sqrt R + Real.sqrt R * Real.sqrt M) *
              Real.sqrt K ^ 2 * t * n a * n c +
              Real.sqrt R ^ 2 * Real.sqrt K ^ 2 * t ^ 2 * n a * n c := by ring
          _ = _ := by rw [Real.sq_sqrt hK, Real.sq_sqrt hR]
      _ ≤ _ := by
        unfold Crem
        simp only [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ (mul_nonneg hR hK))
            (norm_nonneg _)) (norm_nonneg _))
  change |E (gΦ ε a) (gΦ ε c) - net| ≤ (Crem + Ccut) * K * t * n a * n c
  rw [← sub_add_sub_cancel (E (gΦ ε a) (gΦ ε c)) (E (lead a) (lead c)) net]
  exact (abs_add_le _ _).trans ((add_le_add hrem hcut).trans_eq (by simp only [add_mul]))

/-- Signed glued trials have linearity, prescribed Sobolev data and uniform remainder
and pairing bounds with one common positive rate. -/
theorem signed_trial_estimates {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (bumps : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (_hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (w : Noise → ↥G.E → Point d → ℝ) (wg : Noise → ↥G.E → Point d → Point d)
    (_hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (wg ε e))
    (_hmin : ∀ ε e (v : Point d → ℝ) (vg : Point d → Point d),
      LocalSaddle.MemVariation (N.box e.val) v vg →
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)) :
    let q := fun ε e x => LocalSaddle.lifting (N.box e.val) x + w ε e x;
    let qg := fun ε e x => gradient (LocalSaddle.lifting (N.box e.val)) x + wg ε e x;
    let Φ := fun ε c => EyringKramer.Multiwell.Comparison.gluedTrial N bumps G c χ (q ε);
    let b := fun ε c => trialRemainder N bumps G χ (q ε) c;
    let gΦ := fun ε c => trialGradient N bumps G χ (q ε) (qg ε) c;
    ((∀ (ε : Noise) (c : ↥G.V → ℝ) (x : Point d),
      Φ ε c x = ∑ v : ↥G.V, c v * Φ ε (fun u => if u = v then 1 else 0) x) ∧
    (∀ (ε : Noise) (c : ↥G.V → ℝ) (x : Point d),
      b ε c x = ∑ v : ↥G.V, c v • b ε (fun u => if u = v then 1 else 0) x) ∧
    (∀ ε : Noise, IsLinearMap ℝ (Φ ε) ∧ IsLinearMap ℝ (b ε))) ∧
    (∀ (ε : Noise) (c : ↥G.V → ℝ),
      MemWeightedH1 U.U ε (Φ ε c) (gΦ ε c) ∧
      (∀ v : ↥G.V, ∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
        ∀ᵐ x ∂volume.restrict (A.ball m.val), (Φ ε c) x = c v) ∧
      ∀ (D : Finset (Set (Point d))), D ⊆ G.V → (∀ v : ↥G.V, v.val ∈ D → c v = 0) →
        MemWeightedH1ZeroOn U.U ε (targetSet A D) (Φ ε c) (gΦ ε c)) ∧
    ∃ σ0 Cgl : ℝ, 0 < σ0 ∧
      (∀ (ε : Noise) (c : ↥G.V → ℝ),
        gibbsEnergy U.U ε (b ε c) (b ε c) ≤
          Cgl * ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ ^ 2 *
            Real.exp (-(L.H + σ0) / ε)) ∧
      (∀ c1 : ℝ, 0 < c1 → c1 < min (minCollarRate N) (σ0 / 2) →
        ∃ Ctr : ℝ, ∀ (ε : Noise) (a c : ↥G.V → ℝ),
          |gibbsEnergy U.U ε (gΦ ε a) (gΦ ε c) -
            (∑ e : ↥G.E, gibbsEnergyOn U.U ε (N.box e.val).domain (qg ε e) (qg ε e) *
              EyringKramer.Multiwell.Comparison.clusterDifference G a e.val *
              EyringKramer.Multiwell.Comparison.clusterDifference G c e.val)| ≤
            Ctr * LocalSaddle.energyScale d L.H ε * Real.exp (-c1 / ε) *
              ‖(WithLp.toLp 2 a : EuclideanSpace ℝ ↥G.V)‖ *
              ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖) := by
  intro q qg Φ b gΦ
  obtain ⟨hΦ, hb, hlinear, hH1⟩ :=
    signed_trial_linear G N bumps χ _hχ w wg _hw _hmin
  obtain ⟨σgl, Cgl, hσgl, hgl⟩ :=
    signed_trial_remainder_bound G N bumps χ _hχ w wg _hw _hmin
  obtain ⟨σtr, hσtr, htr⟩ := signed_trial_pairing G N bumps χ _hχ w wg _hw _hmin
  refine ⟨⟨hΦ, hb, hlinear⟩, hH1, min σgl σtr, max Cgl 0,
    lt_min hσgl hσtr, ?_, ?_⟩
  · intro ε c
    have hexp : Real.exp (-(L.H + σgl) / ε) ≤
        Real.exp (-(L.H + min σgl σtr) / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add le_rfl (min_le_left σgl σtr))) ε.property.1.le)
    calc
      gibbsEnergy U.U ε (b ε c) (b ε c) ≤
          Cgl * ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ ^ 2 *
            Real.exp (-(L.H + σgl) / ε) := hgl ε c
      _ ≤ max Cgl 0 * ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ ^ 2 *
          Real.exp (-(L.H + σgl) / ε) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cgl 0) (sq_nonneg _))
          (Real.exp_pos _).le
      _ ≤ max Cgl 0 * ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ↥G.V)‖ ^ 2 *
          Real.exp (-(L.H + min σgl σtr) / ε) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (le_max_right Cgl 0) (sq_nonneg _))
  · intro c1 hc1 hc
    exact htr c1 hc1 (hc.trans_le (min_le_min_left _
      (div_le_div_of_nonneg_right (min_le_right σgl σtr) (by norm_num))))

/-- An admissible profile attaining the saddle conductance minimizes the box energy. -/
theorem saddleConductance_attains_minimum {z : HeightSaddle L} (B : SaddleBox z)
    (ε : Noise) {gw : Point d → Point d} {κ : ℝ} (hκ : IsSaddleConductance B ε κ) :
    let E := fun g : Point d → Point d =>
      gibbsEnergyOn U.U ε B.domain
        (fun x => gradient (LocalSaddle.lifting B) x + g x)
        (fun x => gradient (LocalSaddle.lifting B) x + g x)
    E gw = κ → ∀ w g, LocalSaddle.MemVariation B w g → E gw ≤ E g := by
  intro E heq w g hw
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class B
  exact heq.trans_le (((hconductance ε κ).mp hκ).2 w g hw)

/-- Specialize the signed trial API to the supplied minimizers at one noise. -/
theorem trial_data_at_noise (G : ClusterGraph L) {A : MinimumBalls L}
    (N : SaddleNeighborhoods A 0)
    (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) (ε : Noise)
    (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d) (κ : ↥G.E → ℝ)
    (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
      IsSaddleConductance (N.box e.val) ε (κ e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e) :
    let q := fun e x => LocalSaddle.lifting (N.box e.val) x + w e x
    let g := fun e x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
    let Φ := fun c => EyringKramer.Multiwell.Comparison.gluedTrial N Bump G c χ q
    IsLinearMap ℝ Φ ∧ ∀ c : ↥G.V → ℝ,
      MemWeightedH1 U.U ε (Φ c) (trialGradient N Bump G χ q g c) ∧
      (∀ v : ↥G.V, ∀ m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val,
        ∀ᵐ x ∂volume.restrict (A.ball m.val), Φ c x = c v) ∧
      ∀ D : Finset (Set (Point d)), D ⊆ G.V →
        (∀ v : ↥G.V, v.val ∈ D → c v = 0) →
        MemWeightedH1ZeroOn U.U ε (targetSet A D) (Φ c)
          (trialGradient N Bump G χ q g c) := by
  classical
  intro q g Φ
  have hex (t : Noise) (e : ↥G.E) :=
    LocalSaddle.box_minimizer_exists_unique (N.box e.val) t
  choose w₀ g₀ h₀ using hex
  let W (t : Noise) (e : ↥G.E) := if t = ε then w e else w₀ t e
  let H (t : Noise) (e : ↥G.E) := if t = ε then gw e else g₀ t e
  have hW (t : Noise) (e : ↥G.E) :
      LocalSaddle.MemVariation (N.box e.val) (W t e) (H t e) := by
    by_cases ht : t = ε
    · simpa only [W, H, ite_eq_left ht] using (hw e).1
    · simpa only [W, H, ite_eq_right ht] using (h₀ t e).1
  have hmin (t : Noise) (e : ↥G.E) (v : Point d → ℝ) (vg : Point d → Point d)
      (hv : LocalSaddle.MemVariation (N.box e.val) v vg) :
      gibbsEnergyOn U.U t (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + H t e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + H t e x) ≤
      gibbsEnergyOn U.U t (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x) := by
    by_cases ht : t = ε
    · subst t
      simp only [H, ite_eq_left rfl]
      exact saddleConductance_attains_minimum
        (N.box e.val) ε (hw e).2.1 (hw e).2.2 v vg hv
    · simpa only [H, ite_eq_right ht] using (h₀ t e).2.1 v vg hv
  have hs := signed_trial_linear G N Bump χ hχ W H hW hmin
  exact ⟨by simpa only [W, ite_eq_left rfl] using (hs.2.2.1 ε).1,
    by simpa only [W, H, ite_eq_left rfl] using hs.2.2.2 ε⟩

end EyringKramer.Multiwell.Spectral

end
