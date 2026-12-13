/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Local.Trial
public import EyringKramer.Multiwell.Spectral.Analytic.DirichletSpace
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
import EyringKramer.Multiwell.Spectral.Analytic.Minmax
import EyringKramer.Multiwell.Spectral.Analytic.Constants
import EyringKramer.Multiwell.Spectral.Interfaces.References
import EyringKramer.Multiwell.Spectral.Energy.GroundedExtension
import EyringKramer.Multiwell.Spectral.Energy.LowerBound
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import EyringKramer.Multiwell.LocalSaddle.BoxCutoff
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Comparison.Labels
import EyringKramer.Multiwell.Comparison.LiftProperties
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Spectral.Network.DefinitePencil
import EyringKramer.Multiwell.Spectral.Local.ConductanceBounds
import EyringKramer.Multiwell.Spectral.Local.CollarRates
import EyringKramer.Multiwell.Spectral.Interfaces.Network
import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import EyringKramer.Multiwell.Spectral.Network.KronBounds
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import Mathlib.MeasureTheory.Function.L2Space
import EyringKramer.Multiwell.Spectral.Analytic.LowEnergy
import EyringKramer.Multiwell.Spectral.Interfaces.Anchors
import EyringKramer.Multiwell.Geometry.Neighborhoods
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Spectral.Normalization.Comparison
import EyringKramer.Multiwell.Spectral.Normalization.Geometry

/-! # Trial embedding and energy bounds for the network comparison -/

public noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Spectral.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- Integrate the prescribed free values over the disjoint cluster balls. -/
private theorem trial_mass_lower_bound (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (Point d))) (N : SaddleNeighborhoods A 0) (ε : Noise)
    (c : FreeVector G D) (f : ScalarL2 U ε)
    (hballs : ∀ v : FreeVertex G D,
      ∀ᵐ x ∂(gibbs U.U ε).restrict (A.clusterBalls v.val.val), f x = c v) :
    (∑ v : FreeVertex G D,
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v ^ 2) ≤
        massSq U ε f := by
  classical
  have hdisj : Pairwise fun v w : FreeVertex G D =>
      Disjoint (A.clusterBalls v.val.val) (A.clusterBalls w.val.val) := by
    intro v w hne
    have hv := G.vertex_cluster _ v.val.property
    have hw := G.vertex_cluster _ w.val.property
    have hvw : v.val.val ≠ w.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
    exact (((EyringKramer.Multiwell.Comparison.isCompact_labeledPiece N).2.2.2
        _ _ hv hw hvw).1).mono
      (EyringKramer.Multiwell.Comparison.clusterBalls_subset_labeledPiece N hv)
      (EyringKramer.Multiwell.Comparison.clusterBalls_subset_labeledPiece N hw)
  have hint := (Lp.memLp f).integrable_sq
  calc
    _ = ∑ v : FreeVertex G D,
        ∫ x in A.clusterBalls v.val.val, (f x) ^ 2 ∂gibbs U.U ε := by
      apply Finset.sum_congr rfl
      intro v _
      rw [integral_congr_ae ((hballs v).mono fun _ hx => congrArg (fun r : ℝ => r ^ 2) hx),
        integral_const, Measure.real, smul_eq_mul,
        (Interfaces.clusterMass_eq_gibbs A _ (G.vertex_cluster _ v.val.property) ε).1,
        Measure.restrict_apply_univ]
    _ = ∫ x in ⋃ v : FreeVertex G D, A.clusterBalls v.val.val,
        (f x) ^ 2 ∂gibbs U.U ε :=
      (integral_iUnion_fintype (μ := gibbs U.U ε) (f := fun x => f x ^ 2)
        (s := fun v : FreeVertex G D => A.clusterBalls v.val.val)
        (fun v => A.measurableSet_clusterBalls v.val.val)
        hdisj (fun _ => hint.integrableOn)).symm
    _ ≤ massSq U ε f := setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _)

/-- The trial map preserves all free coordinates and dominates their physical mass norm. -/
theorem trial_embedding {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (N : SaddleNeighborhoods A 0)
    (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z)) (ε : Noise)
    (w : ↥G.E → Point d → ℝ) (gw : ↥G.E → Point d → Point d) (κ : ↥G.E → ℝ)
    (hw : ∀ e, LocalSaddle.MemVariation (N.box e.val) (w e) (gw e) ∧
      IsSaddleConductance (N.box e.val) ε (κ e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x) = κ e) :
    let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w e x
    let gz := fun (e : ↥G.E) x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw e x
    ∃ (T : FreeVector G D →ₗ[ℝ] ScalarL2 U ε)
      (TG : FreeVector G D →ₗ[ℝ] VectorL2 U ε),
      Function.Injective T ∧
      (∀ c : FreeVector G D, (fun x => TG c x) =ᵐ[volume]
        trialGradient N Bump G χ qz gz
          (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v))) ∧
      ∀ c : FreeVector G D,
        DirichletGradient U ε (targetSet A D) (T c) (TG c) ∧
        (∀ᵐ x ∂gibbs U.U ε, T c x =
          EyringKramer.Multiwell.Comparison.gluedTrial N Bump G
            (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v)) χ qz x) ∧
        (∑ v : FreeVertex G D,
          clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v ^ 2) ≤
            massSq U ε (T c) := by
  classical
  intro qz gz
  obtain ⟨hlinear, hdata⟩ := trial_data_at_noise G N Bump χ hχ ε w gw κ hw
  let ext : FreeVector G D →ₗ[ℝ] (↥G.V → ℝ) :=
    { toFun := fun c => EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v)
      map_add' := by
        intro a b
        ext v
        dsimp only [Pi.add_apply]
        simp only [EyringKramer.Multiwell.Comparison.extendGrounded]
        split_ifs <;> simp only [PiLp.add_apply, add_zero]
      map_smul' := by
        intro r c
        ext v
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        simp only [EyringKramer.Multiwell.Comparison.extendGrounded]
        split_ifs <;> simp only [PiLp.smul_apply, smul_zero] }
  let Φ := fun c : FreeVector G D =>
    EyringKramer.Multiwell.Comparison.gluedTrial N Bump G (ext c) χ qz
  let gΦ := fun c : FreeVector G D => trialGradient N Bump G χ qz gz (ext c)
  have hH1 (c : FreeVector G D) : MemWeightedH1 U.U ε (Φ c) (gΦ c) := (hdata (ext c)).1
  have hzero (c : FreeVector G D) : ∀ᵐ x ∂volume,
      x ∈ targetSet A D → Φ c x = 0 := by
    apply ((hdata (ext c)).2.2 D hD _).2
    intro v hv
    change EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v) v = 0
    exact dite_eq_right (not_not.mpr hv)
  let T : FreeVector G D →ₗ[ℝ] ScalarL2 U ε :=
    { toFun := fun c => (hH1 c).2.1.toLp (Φ c)
      map_add' := by
        intro a b
        have heq : Φ (a + b) = Φ a + Φ b := by
          exact (congrArg
            (fun c => EyringKramer.Multiwell.Comparison.gluedTrial N Bump G c χ qz)
            (ext.map_add a b)).trans (hlinear.map_add (ext a) (ext b))
        exact ((hH1 (a + b)).2.1.toLp_congr ((hH1 a).2.1.add (hH1 b).2.1)
          (Filter.Eventually.of_forall (congrFun heq))).trans
          (MemLp.toLp_add (hH1 a).2.1 (hH1 b).2.1)
      map_smul' := by
        intro r c
        have heq : Φ (r • c) = r • Φ c := by
          exact (congrArg
            (fun c => EyringKramer.Multiwell.Comparison.gluedTrial N Bump G c χ qz)
            (ext.map_smul r c)).trans (hlinear.map_smul r (ext c))
        exact ((hH1 (r • c)).2.1.toLp_congr ((hH1 c).2.1.const_smul r)
          (Filter.Eventually.of_forall (congrFun heq))).trans
          (MemLp.toLp_const_smul r (hH1 c).2.1) }
  have hpair (c : FreeVector G D) : DirichletGradient U ε (targetSet A D)
      (T c) ((hH1 c).2.2.toLp (gΦ c)) :=
    (Analytic.dirichletGradient_iff_weightedH1 A D ε).1 _ _ (hH1 c) (hzero c)
  obtain ⟨S, hS, _⟩ := Analytic.exists_unique_gradientLinearMap A D ε T.range (by
    rintro f ⟨c, rfl⟩
    exact ⟨_, hpair c⟩)
  let TG : FreeVector G D →ₗ[ℝ] VectorL2 U ε := S.comp T.rangeRestrict
  have hTG (c : FreeVector G D) : TG c = (hH1 c).2.2.toLp (gΦ c) :=
    ((Analytic.dirichletGradient_iff_weightedH1 A D ε).2 _ _ (hpair c)).2 _
      (hS (T.rangeRestrict c))
  have hT (c : FreeVector G D) : (fun x => T c x) =ᵐ[gibbs U.U ε] Φ c :=
    (hH1 c).2.1.coeFn_toLp
  have hballs (c : FreeVector G D) (v : FreeVertex G D) :
      ∀ᵐ x ∂(gibbs U.U ε).restrict (A.clusterBalls v.val.val), T c x = c v := by
    have hb : ∀ᵐ x ∂volume.restrict (A.clusterBalls v.val.val), Φ c x = c v := by
      apply (ae_restrict_biUnion_iff A.ball (Set.to_countable {m | m.val ∈ v.val.val}) _).2
      intro m hm
      have hb := (hdata (ext c)).2.1 v.val ⟨m, hm⟩
      change ∀ᵐ x ∂volume.restrict (A.ball m), Φ c x =
        EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v) v.val at hb
      simpa only [EyringKramer.Multiwell.Comparison.extendGrounded,
        dite_eq_left v.property] using hb
    filter_upwards [ae_restrict_of_ae (hT c),
      (gibbs_absolutelyContinuous U.U ε).restrict (A.clusterBalls v.val.val) hb]
      with x hx hy
    exact hx.trans hy
  have hmass (c : FreeVector G D) :
      (∑ v : FreeVertex G D,
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v ^ 2) ≤
          massSq U ε (T c) := trial_mass_lower_bound G A D N ε c (T c) (hballs c)
  have hinj : Function.Injective T := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have h0 : (fun x => T c x) =ᵐ[gibbs U.U ε] (0 : Point d → ℝ) :=
      hc ▸ Lp.coeFn_zero ℝ 2 (gibbs U.U ε)
    have hΦ0 : ∀ᵐ x ∂volume, Φ c x = (0 : ℝ) :=
      (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mp ((hT c).symm.trans h0)
    ext v
    obtain ⟨x, hx, hcluster⟩ := G.vertex_cluster _ v.val.property
    obtain ⟨m, hm, hmin, _⟩ :=
      (Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U)
        L.H x hx).2.2.1
    let mi : ↥A.minima := ⟨m, (A.mem_minima m).mpr hmin⟩
    have hb : ∀ᵐ x ∂volume.restrict (A.ball mi), Φ c x = c v := by
      have hb := (hdata (ext c)).2.1 v.val ⟨mi, hcluster.symm ▸ hm⟩
      change ∀ᵐ x ∂volume.restrict (A.ball mi), Φ c x =
        EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => c v) v.val at hb
      simpa only [EyringKramer.Multiwell.Comparison.extendGrounded,
        dite_eq_left v.property] using hb
    have hpos : 0 < volume (A.ball mi) :=
      Metric.measure_closedBall_pos volume m (A.radius_pos mi)
    have : (ae (volume.restrict (A.ball mi))).NeBot :=
      ae_neBot.mpr (fun hz => hpos.ne' (Measure.restrict_eq_zero.mp hz))
    have heq : ∀ᵐ x ∂volume.restrict (A.ball mi), c v = (0 : ℝ) := by
      filter_upwards [hb, ae_restrict_of_ae hΦ0] with x hx hx0
      exact hx.symm.trans hx0
    exact Filter.eventually_const.mp heq
  refine ⟨T, TG, hinj, ?_, fun c => ⟨hS (T.rangeRestrict c), hT c, hmass c⟩⟩
  intro c
  rw [hTG c]
  exact (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mp (hH1 c).2.2.coeFn_toLp

set_option linter.unusedVariables false in
/-- The signed trial energy on every initial spectral span is bounded by the network
Rayleigh value, with one exponentially small relative error. -/
theorem trial_rayleigh {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hH : 0 < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D 0) (hpath : PathCondition G A D hD hne 0)
    (N : SaddleNeighborhoods A 0)
    (Bump : EyringKramer.Multiwell.Comparison.ClusterBumps N)
    (χ : HeightSaddle L → Point d → ℝ)
    (hχ : ∀ z, LocalSaddle.IsBoxCutoff (N.box z) (χ z))
    (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (w : Noise → ↥G.E → Point d → ℝ) (gw : Noise → ↥G.E → Point d → Point d)
    (hw : ∀ ε e, LocalSaddle.MemVariation (N.box e.val) (w ε e) (gw ε e) ∧
      gibbsEnergyOn U.U ε (N.box e.val).domain
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
        (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) = κ ε e) :
    let m := fun (ε : Noise) (v : FreeVertex G D) =>
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
    ∃ (hm : ∀ ε v, 0 < m ε v)
      (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
      (hr : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε)) (m ε)).roots.card =
        Fintype.card (FreeVertex G D)),
      let net := fun (ε : Noise) (j : Fin (Fintype.card (FreeVertex G D))) =>
        pencilEigenvalue (groundedLaplacian G D (κ ε)) (m ε)
          (hsym ε) (hm ε) (hr ε) j
      ∃ Cu c1 εnet : ℝ, 0 < Cu ∧ 0 < c1 ∧ 0 < εnet ∧ εnet ≤ 1 ∧
        ∀ ε : Noise, (ε : ℝ) ≤ εnet →
        ∀ X : Module.Basis (Fin (Fintype.card (FreeVertex G D))) ℝ (FreeVector G D),
          (∀ j v, (groundedLaplacian G D (κ ε) *ᵥ (fun v => X j v)) v =
            net ε j * m ε v * X j v) →
          (∀ i j, (∑ v : FreeVertex G D, m ε v * X i v * X j v) =
            if i = j then 1 else 0) →
          ∀ k : Fin (Fintype.card (FreeVertex G D)),
            k.val < (slowVertices G A D 0).card →
            ∀ b ∈ Submodule.span ℝ (Set.image X (Set.range fun i : Fin (k.val + 1) =>
              (⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩ :
                Fin (Fintype.card (FreeVertex G D))))),
              let qz := fun (e : ↥G.E) x => LocalSaddle.lifting (N.box e.val) x + w ε e x
              let gz := fun (e : ↥G.E) x =>
                gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x
              let cb := EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)
              gibbsEnergy U.U ε (trialGradient N Bump G χ qz gz cb)
                  (trialGradient N Bump G χ qz gz cb) ≤
                (1 + Cu * Real.exp (-c1 / ε)) * net ε k *
                  (∑ v : FreeVertex G D, m ε v * b v ^ 2) := by
  classical
  intro m
  choose hsym hm hr hminmax using
    fun ε => network_pencil_minmax G A D 0 hH hD hne N κ hκ ε
  refine ⟨hm, hsym, hr, ?_⟩
  intro net
  by_cases hVD : G.V = D
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, le_rfl, ?_⟩
    intro ε hε X heig horth k
    have hempty : IsEmpty (FreeVertex G D) :=
      ⟨fun v => v.property (hVD ▸ v.val.property)⟩
    exact Fin.elim0 (Fin.cast (Fintype.card_eq_zero) k)
  obtain ⟨Cκ, hCκ, _, hground⟩ := conductance_size_bounds G N κ hκ
  obtain ⟨lambdaD, hlam, _, _, hcoerce⟩ := hground D hD hne hVD
  let γ := lambdaD / Cκ
  have hγ : 0 < γ := div_pos hlam (zero_lt_one.trans_le hCκ)
  have hmin (ε : Noise) (e : ↥G.E) (v : Point d → ℝ) (vg : Point d → Point d)
      (hv : LocalSaddle.MemVariation (N.box e.val) v vg) :
      gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x) ≤
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + vg x) := by
    exact saddleConductance_attains_minimum
      (N.box e.val) ε (hκ ε e) (hw ε e).2 v vg hv
  obtain ⟨_, _, σ, Cgl, hσ, _, hpair⟩ :=
    signed_trial_estimates G N Bump χ hχ w gw (fun ε e => (hw ε e).1) hmin
  let rate := min (minCollarRate N) (σ / 2)
  have hrate : 0 < rate := lt_min (collar_rates_spec N).2.1 (half_pos hσ)
  let c1 := rate / 2
  have hc1 : 0 < c1 := half_pos hrate
  obtain ⟨Ctr, htrial⟩ := hpair c1 hc1 (half_lt_self hrate)
  let C := max Ctr 0 + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hCtr : Ctr ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  let Cu := C / γ
  have hCu : 0 < Cu := div_pos hC hγ
  refine ⟨Cu, c1, 1, hCu, hc1, one_pos, le_rfl, ?_⟩
  intro ε hε X heig horth k hk b hb qz gz cb
  let x := X.map (WithLp.linearEquiv 2 ℝ (FreeVertex G D → ℝ))
  have hx (j) : x j = fun v => X j v := rfl
  have hmon : Monotone (net ε) := by
    intro i j hij
    exact (Multiset.pairwise_sort (pencilPolynomial (groundedLaplacian G D (κ ε))
      (m ε)).roots (· ≤ ·)).sortedLE.monotone_get hij
  have hspan : (fun v => b v) ∈ Submodule.span ℝ (x '' {j | j ≤ k}) := by
    have hmap := Submodule.mem_map_of_mem
      (f := (WithLp.linearEquiv 2 ℝ (FreeVertex G D → ℝ)).toLinearMap) hb
    rw [LinearMap.map_span] at hmap
    apply Submodule.span_mono _ hmap
    rintro _ ⟨_, ⟨j, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, (show i.val ≤ k.val from Nat.le_of_lt_succ i.isLt), rfl⟩
  have henergy := spectral_span_bound (groundedLaplacian G D (κ ε)) (m ε)
    (hsym ε) (hm ε) (net ε) x hmon
    (fun j => funext fun v => by
      simpa only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] using heig j v)
    (by simpa only [hx] using horth) k (fun v => b v) hspan
  have hnet : networkEnergy G D (κ ε) (fun v => b v) ≤
      net ε k * ∑ v, m ε v * b v ^ 2 := by
    rwa [((Interfaces.groundedLaplacian_quadratic G D (κ ε)).2 _).trans
      (networkEnergy_eq_sum G D (κ ε) _).symm] at henergy
  have hdiff (e : ↥G.E) :
      EyringKramer.Multiwell.Comparison.clusterDifference G cb e.val =
        edgeDifference G D e (fun v => b v) :=
    clusterDifference_extendGrounded G D (fun v => b v) e
  have hcb : ‖(WithLp.toLp 2 cb : EuclideanSpace ℝ ↥G.V)‖ = ‖b‖ :=
    extendGrounded_norm G D b
  have hnorm := congrArg (fun r : ℝ => r ^ 2) hcb
  have herr := (le_abs_self _).trans (htrial ε cb cb)
  have hmodel :
      (∑ e : ↥G.E, gibbsEnergyOn U.U ε (N.box e.val).domain
        (gz e) (gz e) *
          EyringKramer.Multiwell.Comparison.clusterDifference G cb e.val *
          EyringKramer.Multiwell.Comparison.clusterDifference G cb e.val) =
        networkEnergy G D (κ ε) (fun v => b v) := by
    simp only [networkEnergy_eq_sum, hdiff, (hw ε _).2, gz, ← sq, mul_assoc]
  change gibbsEnergy U.U ε (trialGradient N Bump G χ qz gz cb)
    (trialGradient N Bump G χ qz gz cb) - _ ≤ _ at herr
  rw [hmodel, mul_assoc (Ctr * LocalSaddle.energyScale d L.H ε *
    Real.exp (-c1 / ε)), ← sq, hnorm] at herr
  have hbound : Ctr * LocalSaddle.energyScale d L.H ε * Real.exp (-c1 / ε) *
      ‖b‖ ^ 2 ≤ Cu * Real.exp (-c1 / ε) *
        networkEnergy G D (κ ε) (fun v => b v) := by
    calc
      _ ≤ C * LocalSaddle.energyScale d L.H ε * Real.exp (-c1 / ε) * ‖b‖ ^ 2 := by
        gcongr
        exact (energy_scale_pos d L.H ε).le
      _ = (Cu * Real.exp (-c1 / ε)) *
          (γ * LocalSaddle.energyScale d L.H ε * ‖b‖ ^ 2) := by
        dsimp only [Cu]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoerce ε b).1
        (mul_nonneg hCu.le (Real.exp_pos _).le)
  calc
    _ ≤ (1 + Cu * Real.exp (-c1 / ε)) *
        networkEnergy G D (κ ε) (fun v => b v) := by linarith only [herr, hbound]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hnet
        (by positivity : 0 ≤ 1 + Cu * Real.exp (-c1 / ε))

/-- Extract the attained variation for the supplied saddle conductance. -/
private theorem saddleConductance_variation {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) (κ : ℝ)
    (hκ : IsSaddleConductance B ε κ) :
    ∃ (w : Point d → ℝ) (gw : Point d → Point d),
      LocalSaddle.MemVariation B w gw ∧
        gibbsEnergyOn U.U ε B.domain
          (fun x => gradient (LocalSaddle.lifting B) x + gw x)
          (fun x => gradient (LocalSaddle.lifting B) x + gw x) = κ := by
  obtain ⟨_, _, _, hclass⟩ := LocalSaddle.affine_trace_class B
  obtain ⟨w, gw, hw, heq⟩ := ((hclass ε κ).mp hκ).1
  exact ⟨w, gw, hw, heq.symm⟩

/-- The trial image of the initial network spectral span gives the continuum upper bound. -/
theorem minmax_upper_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hH : 0 < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D 0) (hpath : PathCondition G A D hD hne 0)
    (N : SaddleNeighborhoods A 0) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    let m := fun (ε : Noise) (v : FreeVertex G D) =>
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
    ∃ (hm : ∀ ε v, 0 < m ε v)
      (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
      (hr : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε)) (m ε)).roots.card =
        Fintype.card (FreeVertex G D)),
      let net := fun (ε : Noise) (j : Fin (Fintype.card (FreeVertex G D))) =>
        pencilEigenvalue (groundedLaplacian G D (κ ε)) (m ε)
          (hsym ε) (hm ε) (hr ε) j
      ∃ Cu c1 εnet : ℝ, 0 < Cu ∧ 0 < c1 ∧ 0 < εnet ∧ εnet ≤ 1 ∧
        ∀ ε : Noise, (ε : ℝ) ≤ εnet →
        ∀ k : Fin (Fintype.card (FreeVertex G D)),
          k.val < (slowVertices G A D 0).card →
          minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ ≤
            (1 + Cu * Real.exp (-c1 / ε)) * net ε k := by
  classical
  intro m
  obtain ⟨Bump, _, _⟩ := EyringKramer.Multiwell.Comparison.exists_clusterBumps N
  choose χ hχ using fun z : HeightSaddle L => LocalSaddle.box_cutoff_exists (N.box z)
  choose w gw hw using fun (ε : Noise) (e : ↥G.E) =>
    saddleConductance_variation (N.box e.val) ε (κ ε e) (hκ ε e)
  obtain ⟨hm, hsym, hr, Cu, c1, εnet, hCu, hc1, hεnet, hεone, htrial⟩ :=
    trial_rayleigh G A D hH hD hne hdepth hpath N Bump χ hχ κ hκ w gw hw
  refine ⟨hm, hsym, hr, Cu, c1, εnet, hCu, hc1, hεnet, hεone, ?_⟩
  intro ε hε k hk
  obtain ⟨ν, x, hν, hx, horth, _⟩ :=
    generalized_spectral_basis (groundedLaplacian G D (κ ε)) (m ε) (hsym ε) (hm ε)
  have hread := ordered_root_identification (groundedLaplacian G D (κ ε)) (m ε)
    (hsym ε) (hm ε) (hr ε) ν x hν hx horth
  let X := x.map (WithLp.linearEquiv 2 ℝ (FreeVertex G D → ℝ)).symm
  have hX (j) (v) : X j v = x j v := rfl
  have heig (j) (v) : (groundedLaplacian G D (κ ε) *ᵥ (fun v => X j v)) v =
      pencilEigenvalue (groundedLaplacian G D (κ ε)) (m ε)
        (hsym ε) (hm ε) (hr ε) j * m ε v * X j v := by
    rw [hread]
    simpa only [hX, Pi.smul_apply, smul_eq_mul, mul_assoc] using congrFun (hx j) v
  have hXorth (i j) : (∑ v, m ε v * X i v * X j v) =
      if i = j then 1 else 0 := horth i j
  let i : Fin (k.val + 1) ↪ Fin (Fintype.card (FreeVertex G D)) :=
    Fin.castLEEmb (Nat.succ_le_of_lt k.isLt)
  let V := Submodule.span ℝ (X '' Set.range i)
  obtain ⟨T, TG, hinj, hTG, hT⟩ :=
    trial_embedding G A D hD N Bump χ hχ ε (w ε) (gw ε) (κ ε)
      (fun e => ⟨(hw ε e).1, hκ ε e, (hw ε e).2⟩)
  let W := V.map T
  have hdimV : Module.finrank ℝ V = k.val + 1 := by
    change Module.finrank ℝ (Submodule.span ℝ (X '' Set.range i)) = k.val + 1
    rw [← Set.range_comp]
    simpa only [Fintype.card_fin] using
      finrank_span_eq_card (X.linearIndependent.comp i i.injective)
  have hdim : Module.finrank ℝ W = k.val + 1 :=
    (Submodule.equivMapOfInjective T hinj V).finrank_eq.symm.trans hdimV
  have hadm : ∀ f ∈ W, ∃ g : VectorL2 U ε,
      DirichletGradient U ε (targetSet A D) f g := by
    rintro f ⟨b, _, rfl⟩
    exact ⟨TG b, (hT b).1⟩
  have henergy (b : FreeVector G D) : formEnergy U ε (TG b) =
      gibbsEnergy U.U ε
        (trialGradient N Bump G χ
          (fun e x => LocalSaddle.lifting (N.box e.val) x + w ε e x)
          (fun e x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
          (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v)))
        (trialGradient N Bump G χ
          (fun e x => LocalSaddle.lifting (N.box e.val) x + w ε e x)
          (fun e x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw ε e x)
          (EyringKramer.Multiwell.Comparison.extendGrounded G D (fun v => b v))) := by
    rw [formEnergy_eq_gibbsEnergy, gibbsEnergy, gibbsEnergy]
    congr 1
    apply integral_congr_ae
    filter_upwards [(gibbs_absolutelyContinuous U.U ε) (hTG b)] with y hy
    rw [hy]
  let R := (1 + Cu * Real.exp (-c1 / ε)) *
    pencilEigenvalue (groundedLaplacian G D (κ ε)) (m ε) (hsym ε) (hm ε) (hr ε) k
  have hbound (b : FreeVector G D) (hb : b ∈ V) :
      formEnergy U ε (TG b) ≤ R * ∑ v, m ε v * b v ^ 2 := by
    rw [henergy]
    exact htrial ε hε X heig hXorth k hk b hb
  have hXk : X k ∈ V := by
    apply Submodule.subset_span
    exact ⟨k, ⟨⟨k.val, Nat.lt_succ_self _⟩, Fin.ext rfl⟩, rfl⟩
  have hmassX : (∑ v, m ε v * X k v ^ 2) = 1 := by
    simpa only [pow_two, mul_assoc, ite_true] using hXorth k k
  have hR : 0 ≤ R := by
    have hb := hbound (X k) hXk
    rw [hmassX, mul_one] at hb
    exact (mul_nonneg ε.property.1.le
      (integral_nonneg fun y => sq_nonneg ‖TG (X k) y‖)).trans hb
  apply ((Analytic.minmax_variational A D ε ⟨k.val + 1, Nat.succ_pos _⟩).2.2.2.2.1
    W hdim hadm).trans
  have hW : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  let : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
  apply csSup_le (Analytic.finite_rayleigh_set A D ε W hW hadm).1
  rintro q ⟨f, ⟨b, hb, rfl⟩, hf, g, hg, rfl⟩
  have hgT : g = TG b :=
    ((Analytic.dirichletGradient_iff_weightedH1 A D ε).2 _ _ (hT b).1).2 g hg
  rw [hgT, rayleighValue_eq]
  apply (div_le_iff₀ (Analytic.integral_sq_pos _ (T b) hf)).mpr
  exact (hbound b hb).trans (mul_le_mul_of_nonneg_left (hT b).2.2 hR)

/-- Approximate min–max subspaces have a uniform slow-scale energy ceiling. -/
theorem exists_approximate_subspace {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hH : 0 < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D 0) (hpath : PathCondition G A D hD hne 0)
    (N : SaddleNeighborhoods A 0) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    ∃ Λ0 ε2 : ℝ, 0 < Λ0 ∧ 0 < ε2 ∧ ε2 ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ ε2 →
      ∀ k : ℕ+, (k : ℕ) ≤ (slowVertices G A D 0).card →
      ∀ θ : ℝ, 0 < θ → θ ≤ Λ0 * Real.exp (-L.H / ε) →
      ∃ W : Submodule ℝ (ScalarL2 U ε), Module.finrank ℝ W = (k : ℕ) ∧
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) ∧
        sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
          DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g} ≤
          minmaxValue A D ε k + θ ∧
        minmaxValue A D ε k + θ ≤ 3 * Λ0 * Real.exp (-L.H / ε) := by
  classical
  by_cases hslow : (slowVertices G A D 0).Nonempty
  swap
  · refine ⟨1, 1, one_pos, one_pos, le_rfl, ?_⟩
    intro ε hε k hk θ hθ hθbound
    have hcard := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hslow)
    exact False.elim (Nat.not_lt_of_ge (hk.trans_eq hcard) k.property)
  obtain ⟨hm, hsym, hr, Cu, c1, εnet, hCu, hc1, hεnet, hεone, hupper⟩ :=
    minmax_upper_bound G A D hH hD hne hdepth hpath N κ hκ
  obtain ⟨εp, hεp, _, hpencil⟩ := pencil_size G A D 0 hH hD hne hdepth N κ hκ
  let Λ := pencilLambda G A D 0 (conductanceBound G κ) hslow
  have hΛ : 0 < Λ := (pencil_constants G A D 0 hH hD hne N κ hκ hslow).2.2.2.2
  let Λ0 := (1 + Cu) * Λ
  have hΛ0 : 0 < Λ0 := mul_pos (by linarith only [hCu]) hΛ
  refine ⟨Λ0, min εnet εp, hΛ0, lt_min hεnet hεp,
    (min_le_left _ _).trans hεone, ?_⟩
  intro ε hε k hk θ hθ hθbound
  have hcard : Fintype.card (SlowVertex G A D 0) ≤ Fintype.card (FreeVertex G D) :=
    Fintype.card_le_of_injective (fun v : SlowVertex G A D 0 => v.val)
      Subtype.val_injective
  let ks : Fin (Fintype.card (SlowVertex G A D 0)) :=
    ⟨(k : ℕ) - 1, by
      have hs : (k : ℕ) - 1 < (slowVertices G A D 0).card :=
        Nat.sub_one_lt_of_le k.property hk
      simpa only [Fintype.card_coe] using hs⟩
  let kf : Fin (Fintype.card (FreeVertex G D)) := ⟨ks.val, ks.isLt.trans_le hcard⟩
  have hkf : kf.val + 1 = (k : ℕ) := Nat.sub_add_cancel k.property
  have hkfslow : kf.val < (slowVertices G A D 0).card := by
    simpa only [Fintype.card_coe] using ks.isLt
  obtain ⟨hcN, hmN, hrN, _, _, _, hsize, _, _⟩ :=
    hpencil ε (hε.trans (min_le_right _ _))
  obtain ⟨_, _, _, _, _, _, hscale, _⟩ :=
    network_eigenvalue_scale G A D 0 hH hD hne N κ hκ ε
  have hnet := (hsize hslow).2 ks kf rfl |>.2
  have hphysical :
      pencilEigenvalue (groundedLaplacian G D (κ ε))
        (fun v : FreeVertex G D => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
        (hsym ε) (hm ε) (hr ε) kf ≤ Λ * Real.exp (-L.H / ε) := by
    rw [hscale kf]
    simpa only [sub_zero] using hnet
  have hexp : Real.exp (-c1 / (ε : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc1.le)
      ε.property.1.le)
  have hfactor : 1 + Cu * Real.exp (-c1 / (ε : ℝ)) ≤ 1 + Cu :=
    add_le_add (le_refl 1)
      ((mul_le_mul_of_nonneg_left hexp hCu.le).trans_eq (mul_one Cu))
  have hbound : minmaxValue A D ε k ≤ Λ0 * Real.exp (-L.H / ε) := by
    have hu := hupper ε (hε.trans (min_le_left _ _)) kf hkfslow
    have hkindex : (⟨kf.val + 1, Nat.succ_pos _⟩ : ℕ+) = k := Subtype.ext hkf
    rw [hkindex] at hu
    calc
      _ ≤ _ := hu
      _ ≤ (1 + Cu * Real.exp (-c1 / ε)) * (Λ * Real.exp (-L.H / ε)) :=
        mul_le_mul_of_nonneg_left hphysical (by positivity)
      _ ≤ (1 + Cu) * (Λ * Real.exp (-L.H / ε)) :=
        mul_le_mul_of_nonneg_right hfactor (mul_pos hΛ (Real.exp_pos _)).le
      _ = Λ0 * Real.exp (-L.H / ε) := (mul_assoc _ _ _).symm
  obtain ⟨W, hdim, hadm, hsup, _⟩ := Analytic.exists_minmax_approximation A D ε k θ hθ
  refine ⟨W, hdim, hadm, hsup, ?_⟩
  have hpositive : 0 < Λ0 * Real.exp (-L.H / (ε : ℝ)) := mul_pos hΛ0 (Real.exp_pos _)
  linarith only [hbound, hθbound, hpositive]

set_option linter.unusedVariables false in
/-- The common reference means embed every admissible low-energy subspace with its mass bound. -/
theorem anchor_image {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hH : 0 < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D 0) (hpath : PathCondition G A D hD hne 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa η : ℝ) (hηa : 0 < ηa) (haη : ηa ≤ η) (hη : 0 < η)
    (Q : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (href : ∀ v (a : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U a.val.val)
    (hηgap : η < L.H - fastBarrier G A D hD hne 0 ref href)
    (Λ0 : ℝ) (hΛ0 : 0 < Λ0) :
    ∃ C4 cstar ε1 : ℝ, 0 < C4 ∧ 0 < cstar ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧
      ∀ ε : Noise, (ε : ℝ) ≤ ε1 →
      ∃ T : ScalarL2 U ε →ₗ[ℝ] FreeVector G D,
        (∀ f v, T f v = EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f) ∧
        ∀ (k : ℕ) (W : Submodule ℝ (ScalarL2 U ε)), Module.finrank ℝ W = k →
          (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) →
          (∀ f ∈ W, ∀ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g →
            formEnergy U ε g ≤ (3 * Λ0) * Real.exp (-L.H / ε) * massSq U ε f) →
          Function.Injective (T.comp W.subtype) ∧ Module.finrank ℝ (W.map T) = k ∧
          ∀ f ∈ W, massSq U ε f ≤ (1 + C4 * Real.exp (-cstar / ε)) *
            ∑ v : FreeVertex G D,
              clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * (T f v) ^ 2 := by
  classical
  obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A 0 hH
  obtain ⟨hcstar, hlocal⟩ :=
    low_energy_localization G A D hD hne N ref href hdepth hpath ηa hηa Q η haη hηgap
  obtain ⟨ε1, C, _, hsubspace⟩ := hlocal (3 * Λ0)
  refine ⟨max C 1, _, (ε1 : ℝ), lt_of_lt_of_le one_pos (le_max_right C 1),
    hcstar, ε1.property.1, ε1.property.2, ?_⟩
  intro ε hε
  let T := l2AnchorLinearMap G D ref ηa Q ε
  refine ⟨T, fun f v => rfl, ?_⟩
  intro k W hdim hadm henergy
  have hW (f : ScalarL2 U ε) (hf : f ∈ W) :
      ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g ∧
        formEnergy U ε g ≤ (3 * Λ0) * Real.exp (-L.H / ε) * massSq U ε f := by
    obtain ⟨g, hg⟩ := hadm f hf
    exact ⟨g, hg, henergy f hf g hg⟩
  obtain ⟨hslow, _, hmass⟩ := hsubspace ε hε W hW
  have hinj : Function.Injective (T.comp W.subtype) := by
    intro f g hfg
    apply hslow
    exact congrArg (slowAnchor G A D 0) hfg
  refine ⟨hinj, ?_, ?_⟩
  · have hrange : (T.comp W.subtype).range = W.map T := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, hdim]
  · intro f hf
    have hnonneg : 0 ≤ ∑ v : FreeVertex G D,
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * (T f v) ^ 2 :=
      Finset.sum_nonneg fun v _ => by
        have hv := G.vertex_cluster v.val.val v.val.property
        rw [(Interfaces.clusterMass_eq_gibbs A v.val.val hv ε).1]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    exact (hmass f hf).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.exp_nonneg _)) 1) hnonneg)

/-- Attainment turns finite pencil min–max into a witness on the supplied image. -/
private theorem lower_pencil_witness {I : Type*} [Fintype I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (hr : (pencilPolynomial C m).roots.card = Fintype.card I) (hpos : C.PosDef)
    (k : Fin (Fintype.card I))
    (hminmax : pencilEigenvalue C m hC hm hr k = pencilMinmax C m (k.val + 1))
    (V : Submodule ℝ (I → ℝ)) (hdim : Module.finrank ℝ V = k.val + 1) :
    0 ≤ pencilEigenvalue C m hC hm hr k ∧
      ∃ c ∈ V, c ≠ 0 ∧ 0 < (∑ i, m i * c i ^ 2) ∧
        pencilEigenvalue C m hC hm hr k * (∑ i, m i * c i ^ 2) ≤
          dotProduct c (C *ᵥ c) := by
  classical
  let M := QuadraticMap.weightedSumSquares ℝ m
  have hM (c : I → ℝ) : M c = ∑ i, m i * c i ^ 2 := by
    simp only [M, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two]
  have hMpos (c : I → ℝ) (hc : c ≠ 0) : 0 < M c :=
    ((QuadraticMap.posDef_weightedSumSquares_iff m).2 hm) c hc
  have hne (W : Submodule ℝ (I → ℝ))
      (hW : Module.finrank ℝ W = k.val + 1) : W ≠ ⊥ :=
    mt Submodule.finrank_eq_zero.mpr (hW.symm ▸ Nat.succ_ne_zero k.val)
  have hattain (W : Submodule ℝ (I → ℝ))
      (hW : Module.finrank ℝ W = k.val + 1) :
      ∃ c ∈ W, c ≠ 0 ∧ pencilRayleigh C m c = pencilSup C m W := by
    obtain ⟨c, hc, hc0, heq⟩ := Analytic.exists_rayleigh_maximizer W (hne W hW)
      C.toQuadraticForm' M (fun c _ hc => hMpos c hc)
    have hforms (c : I → ℝ) : C.toQuadraticForm' c / M c = pencilRayleigh C m c := by
      rw [hM, Matrix.toQuadraticForm'_apply, pencilRayleigh]
    simp only [hforms] at heq
    have hset : {q | ∃ u ∈ W, u ≠ 0 ∧ q = pencilRayleigh C m u} =
        pencilRayleigh C m '' {u | u ∈ W ∧ u ≠ 0} := by
      ext q
      constructor
      · rintro ⟨u, hu, hu0, rfl⟩
        exact ⟨u, ⟨hu, hu0⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ⟨u, hu, hu0, rfl⟩
    exact ⟨c, hc, hc0, heq.trans (congrArg sSup hset)⟩
  have hsup (W : Submodule ℝ (I → ℝ)) (hW : Module.finrank ℝ W = k.val + 1) :
      0 ≤ pencilSup C m W := by
    obtain ⟨c, _, hc0, heq⟩ := hattain W hW
    rw [← heq]
    exact div_nonneg (hpos.dotProduct_mulVec_pos hc0).le
      (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
  have hbdd : BddBelow (pencilSup C m ''
      {W : Submodule ℝ (I → ℝ) | Module.finrank ℝ W = k.val + 1}) :=
    ⟨0, by rintro q ⟨W, hW, rfl⟩; exact hsup W hW⟩
  have houter : (pencilSup C m ''
      {W : Submodule ℝ (I → ℝ) | Module.finrank ℝ W = k.val + 1}).Nonempty :=
    ⟨_, V, hdim, rfl⟩
  have hle : pencilEigenvalue C m hC hm hr k ≤ pencilSup C m V := by
    rw [hminmax]
    exact csInf_le hbdd ⟨V, hdim, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hminmax]
    exact le_csInf houter (by rintro q ⟨W, hW, rfl⟩; exact hsup W hW)
  · obtain ⟨c, hc, hc0, heq⟩ := hattain V hdim
    refine ⟨c, hc, hc0, hM c ▸ hMpos c hc0, ?_⟩
    apply (le_div_iff₀ (hM c ▸ hMpos c hc0)).mp
    exact hle.trans_eq heq.symm

/-- The common anchor image gives the continuum lower comparison without a tolerance. -/
theorem minmax_lower_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hH : 0 < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D 0) (hpath : PathCondition G A D hD hne 0)
    (N : SaddleNeighborhoods A 0) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    let m := fun (ε : Noise) (v : FreeVertex G D) =>
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
    ∃ (hm : ∀ ε v, 0 < m ε v)
      (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
      (hr : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε)) (m ε)).roots.card =
        Fintype.card (FreeVertex G D)),
      let net := fun (ε : Noise) (j : Fin (Fintype.card (FreeVertex G D))) =>
        pencilEigenvalue (groundedLaplacian G D (κ ε)) (m ε)
          (hsym ε) (hm ε) (hr ε) j
      ∃ C3 C4 c3 cstar ε1 : ℝ, 0 < C3 ∧ 0 < C4 ∧ 0 < c3 ∧ 0 < cstar ∧
        0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε1 →
        ∀ k : Fin (Fintype.card (FreeVertex G D)),
          k.val < (slowVertices G A D 0).card →
          (1 - C3 * Real.exp (-c3 / ε) - C4 * Real.exp (-cstar / ε)) * net ε k ≤
            minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ := by
  classical
  intro m
  choose hsym hm hr hnet using fun ε =>
    network_pencil_minmax G A D 0 hH hD hne N κ hκ ε
  obtain ⟨ref, href⟩ := Interfaces.exists_lowest_references G A
  obtain ⟨η, hη, hηlt, ηa, hηa, haη, Q, r1, r2, r3,
    hr1, hr1lt, hr2, hr2lt, _, _, hgap⟩ :=
    exists_ordered_comparison_constants G A D hD hne N ref href hdepth hpath 1 one_pos
  obtain ⟨Bump, _, _⟩ := EyringKramer.Multiwell.Comparison.exists_clusterBumps N
  choose χ hχ using fun z : HeightSaddle L => LocalSaddle.box_cutoff_exists (N.box z)
  obtain ⟨σ0, hσ0, henergy⟩ :=
    Energy.energy_lower_bound G A D hD hne N Bump χ hχ ref ηa η hηa haη hη Q hgap
  let c1 := min r1 (σ0 / 4)
  let c2 := min r2 (σ0 / 4)
  have hc1 : 0 < c1 := lt_min hr1 (by positivity)
  have hc2 : 0 < c2 := lt_min hr2 (by positivity)
  have hc1σ : c1 < σ0 / 2 := (min_le_right _ _).trans_lt (by linarith only [hσ0])
  have hc2σ : c2 < σ0 / 2 := (min_le_right _ _).trans_lt (by linarith only [hσ0])
  let c3 := min c1 c2
  have hc3 : 0 < c3 := lt_min hc1 hc2
  obtain ⟨C3, hC3, henergy⟩ := henergy c1 c2 hc1
    ((min_le_left _ _).trans_lt (lt_min_iff.mp hr1lt).1) hc1σ hc2
    ((min_le_left _ _).trans_lt (lt_min_iff.mp hr2lt).1) hc2σ c3 hc3 le_rfl
  have hmin (ε : Noise) (e : ↥G.E) :
      ∃ (w : Point d → ℝ) (gw : Point d → Point d),
        LocalSaddle.MemVariation (N.box e.val) w gw ∧
        IsSaddleConductance (N.box e.val) ε (κ ε e) ∧
        gibbsEnergyOn U.U ε (N.box e.val).domain
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x)
          (fun x => gradient (LocalSaddle.lifting (N.box e.val)) x + gw x) = κ ε e := by
    obtain ⟨w, gw, hw, heq⟩ :=
      saddleConductance_variation (N.box e.val) ε (κ ε e) (hκ ε e)
    exact ⟨w, gw, hw, hκ ε e, heq⟩
  choose w gw hw using hmin
  obtain ⟨Λ0, ε2, hΛ0, hε2, hε2one, happrox⟩ :=
    exists_approximate_subspace G A D hH hD hne hdepth hpath N κ hκ
  obtain ⟨C4, cstar, εa, hC4, hcstar, hεa, hεaone, hanchor⟩ :=
    anchor_image G A D hH hD hne hdepth hpath ref ηa η hηa haη hη Q href
      (lt_min_iff.mp hηlt).2 Λ0 hΛ0
  refine ⟨hm, hsym, hr, C3, C4, c3, cstar, min εa ε2,
    hC3, hC4, hc3, hcstar, lt_min hεa hε2, (min_le_left _ _).trans hεaone, ?_⟩
  intro ε hε k hk
  let K : ℕ+ := ⟨k.val + 1, Nat.succ_pos _⟩
  let lam := minmaxValue A D ε K
  let ν := pencilEigenvalue (groundedLaplacian G D (κ ε)) (m ε)
    (hsym ε) (hm ε) (hr ε) k
  let a := C3 * Real.exp (-c3 / (ε : ℝ))
  let b := C4 * Real.exp (-cstar / (ε : ℝ))
  have ha : 0 ≤ a := mul_nonneg hC3.le (Real.exp_pos _).le
  have hb : 0 ≤ b := mul_nonneg hC4.le (Real.exp_pos _).le
  have hlam : 0 ≤ lam := (Analytic.minmax_variational A D ε K).2.2.2.1
  change (1 - a - b) * ν ≤ lam
  apply le_of_forall_pos_le_add
  intro δ hδ
  let θ := min δ (Λ0 * Real.exp (-L.H / (ε : ℝ)))
  have hθ : 0 < θ := lt_min hδ (mul_pos hΛ0 (Real.exp_pos _))
  obtain ⟨W, hdim, hadm, hsup, hceiling⟩ :=
    happrox ε (hε.trans (min_le_right _ _)) K (Nat.succ_le_of_lt hk) θ hθ (min_le_right _ _)
  have hdimpos : 0 < Module.finrank ℝ W := hdim.symm ▸ K.property
  let : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos hdimpos
  have hW : W ≠ ⊥ := mt Submodule.finrank_eq_zero.mpr hdimpos.ne'
  obtain ⟨_, _, _, hquot⟩ := Analytic.finite_rayleigh_set A D ε W hW hadm
  obtain ⟨TG, hTG, _⟩ := Analytic.exists_unique_gradientLinearMap A D ε W hadm
  have hmass (f : ScalarL2 U ε) : 0 ≤ massSq U ε f :=
    integral_nonneg fun x => sq_nonneg (f x)
  have hbound (f : ScalarL2 U ε) (hf : f ∈ W) (g : VectorL2 U ε)
      (hg : DirichletGradient U ε (targetSet A D) f g) :
      formEnergy U ε g ≤ (lam + θ) * massSq U ε f := by
    by_cases hf0 : f = 0
    · subst f
      have hg0 : g = 0 := by
        have hu := ((Analytic.dirichletGradient_iff_weightedH1 A D ε).2
          0 (TG 0) (hTG 0)).2 g hg
        exact hu.trans TG.map_zero
      rw [formEnergy_eq_integral, gibbs_eq_withDensity_exp, Lp.integral_norm_sq_eq_norm_sq g, hg0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (add_nonneg hlam hθ.le) (hmass 0)
    · exact (div_le_iff₀ (Analytic.integral_sq_pos _ f hf0)).mp
        ((hquot f hf hf0 g hg).trans hsup)
  obtain ⟨T, hT, himage⟩ := hanchor ε (hε.trans (min_le_left _ _))
  obtain ⟨hinj, _, hmassbound⟩ := himage (k.val + 1) W hdim hadm (by
    intro f hf g hg
    exact (hbound f hf g hg).trans
      (mul_le_mul_of_nonneg_right hceiling (hmass f)))
  let E := WithLp.linearEquiv 2 ℝ (FreeVertex G D → ℝ)
  let F := E.toLinearMap.comp T
  let V := (F.comp W.subtype).range
  have hinjF : Function.Injective (F.comp W.subtype) := E.injective.comp hinj
  have hdimV : Module.finrank ℝ V = k.val + 1 :=
    (LinearMap.finrank_range_of_inj hinjF).trans hdim
  have hpos : (groundedLaplacian G D (κ ε)).PosDef :=
    (Network.grounded_laplacian_posDef G D hD hne (κ ε)
      (fun e => (saddleConductance_existsUnique (N.box e.val) ε).2 _ (hκ ε e))).2.1
  have hquadratic (c : FreeVertex G D → ℝ) :
      dotProduct c (groundedLaplacian G D (κ ε) *ᵥ c) = networkEnergy G D (κ ε) c :=
    (groundedEdgeForm_eq_dotProduct_mulVec G D (κ ε) c c).symm
  have hnet' : ν = pencilMinmax (groundedLaplacian G D (κ ε)) (m ε) (k.val + 1) := by
    unfold pencilMinmax pencilSup pencilRayleigh
    simpa only [hquadratic] using hnet ε k
  obtain ⟨hν, c, hcV, hc0, hcmass, hcenergy⟩ :=
    lower_pencil_witness _ (m ε) (hsym ε) (hm ε) (hr ε) hpos k hnet' V hdimV
  by_cases hp : 0 < 1 - a
  swap
  · have hfactor : 1 - a - b ≤ 0 := sub_nonpos.mpr ((le_of_not_gt hp).trans hb)
    exact (mul_nonpos_of_nonpos_of_nonneg hfactor hν).trans
      ((add_nonneg hlam hθ.le).trans (add_le_add le_rfl (show θ ≤ δ from min_le_left _ _)))
  obtain ⟨f, hfc⟩ := hcV
  have hcf : (fun v => T f.val v) = c := hfc
  obtain ⟨g, hg⟩ := hadm f.val f.property
  have he := henergy ε (w ε) (gw ε) (κ ε) (hw ε) f.val g
    ((Analytic.dirichletGradient_iff_weightedH1 A D ε).2 _ _ hg).1
  change (1 - a) * networkEnergy G D (κ ε)
    (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f.val) ≤
      gibbsEnergy U.U ε g g at he
  have hmeans : (fun v => EyringKramer.Multiwell.Comparison.referenceMean
      (Q v.val).cube.set f.val) = c := (funext (hT f.val)).symm.trans hcf
  rw [hmeans, ← formEnergy_eq_gibbsEnergy] at he
  rw [hquadratic] at hcenergy
  have hmassf : massSq U ε f.val ≤ (1 + b) * ∑ v, m ε v * c v ^ 2 := by
    simpa only [hcf] using hmassbound f.val f.property
  have hscaled : (1 - a) * ν ≤ (lam + θ) * (1 + b) := by
    apply (mul_le_mul_iff_left₀ hcmass).mp
    calc
      _ = (1 - a) * (ν * ∑ v, m ε v * c v ^ 2) := mul_assoc _ _ _
      _ ≤ (1 - a) * networkEnergy G D (κ ε) c :=
        mul_le_mul_of_nonneg_left hcenergy hp.le
      _ ≤ formEnergy U ε g := he
      _ ≤ (lam + θ) * massSq U ε f.val := hbound f.val f.property g hg
      _ ≤ (lam + θ) * ((1 + b) * ∑ v, m ε v * c v ^ 2) :=
        mul_le_mul_of_nonneg_left hmassf (add_nonneg hlam hθ.le)
      _ = _ := (mul_assoc _ _ _).symm
  have hdenom : 0 < 1 + b := by linarith only [hb]
  have hratio : 1 - a - b ≤ (1 - a) / (1 + b) := by
    apply (le_div_iff₀ hdenom).mpr
    nlinarith only [mul_nonneg ha hb, sq_nonneg b]
  calc
    (1 - a - b) * ν ≤ ((1 - a) / (1 + b)) * ν :=
      mul_le_mul_of_nonneg_right hratio hν
    _ = ((1 - a) * ν) / (1 + b) := div_mul_eq_mul_div _ _ _
    _ ≤ lam + θ := (div_le_iff₀ hdenom).mpr hscaled
    _ ≤ lam + δ := add_le_add le_rfl (show θ ≤ δ from min_le_left _ _)

/-- Saddle neighborhoods exist. For each family `N` and every `0 < ε ≤ 1`, each edge `e`
has a saddle conductance for its box `N.box e.val`. The cluster masses are positive on
the free vertex set `I`, the grounded Laplacian is symmetric, and the pencil on `I` has
`Fintype.card I` roots counted with multiplicity. For that family, some `c, C > 0` and
`ε₀ ∈ (0, 1]` work for every slow index and every `0 < ε ≤ ε₀`. The relative error
`|λ / ν - 1|` of the continuum min–max value `λ` against its grounded pencil value `ν`
is at most `C * exp (-c / ε)`, and `ν` is bounded below and above by
`C⁻¹ * exp (-(L.H - h) / ε)` and `C * exp (-(L.H - h) / ε)`, respectively. -/
theorem networkComparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  Nonempty (SaddleNeighborhoods A h) ∧ ∀ N : SaddleNeighborhoods A h,
    ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
        (hm : ∀ ε : Ioc (0 : ℝ) 1, ∀ v : I,
          0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
        (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
        (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε))
          (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)).roots.card =
            Fintype.card I),
      (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ k : Fin Vh.card,
          let netValue := pencilEigenvalue (groundedLaplacian G D (κ ε))
            (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
            (hsym ε) (hm ε) (hroots ε) ⟨k.val, lt_of_lt_of_le k.isLt
              (by simpa only [Finset.card_univ] using
                (Finset.card_le_card (Finset.subset_univ Vh)))⟩
          |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ / netValue - 1| ≤
            C * Real.exp (-c / ε) ∧
          C⁻¹ * Real.exp (-(L.H - h) / ε) ≤ netValue ∧
          netValue ≤ C * Real.exp (-(L.H - h) / ε) :=
  by
    classical
    obtain ⟨Uhat, hU, _⟩ := Normalization.exists_shifted_potential U h
    obtain ⟨Lhat, hL, ez, hz⟩ := Normalization.exists_shifted_height (L := L) h Uhat hU
    obtain ⟨Ahat, em, _, hmpt, hradius, _, _⟩ :=
      Normalization.exists_shifted_minimum_balls h Uhat hU Lhat hL A
    obtain ⟨Ghat, hV, hE, htail, hhead, horient⟩ :=
      Normalization.exists_shifted_graph h Uhat hU Lhat hL ez hz G
    obtain ⟨hDhat, hdepth_iff, hpath_iff, hcomparison⟩ :=
      Normalization.comparison_shift_iff G A D h hh hD hne hdepth hpath Uhat hU Lhat hL
        Ahat em hmpt hradius Ghat hV ez hz hE htail hhead horient
    apply hcomparison.mpr
    have hH : 0 < Lhat.H := hL.symm ▸ sub_pos.mpr hh
    have hdepthHat := hdepth_iff.mpr hdepth
    have hpathHat := hpath_iff.mpr hpath
    obtain ⟨N₀, _⟩ := saddle_neighborhoods_exist (A := Ahat) Ghat hH
    refine ⟨⟨N₀⟩, ?_⟩
    intro N
    obtain ⟨κ, hm, hsym, hroots, hκ, _⟩ :=
      network_pencil_interface Ghat Ahat D 0 hH hDhat hne N
    refine ⟨κ, hm, hsym, hroots, hκ, ?_⟩
    by_cases hslow : (slowVertices Ghat Ahat D 0).Nonempty
    swap
    · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, le_rfl, ?_⟩
      intro _ _ k
      exact (hslow (Finset.card_pos.mp (Nat.zero_lt_of_lt k.isLt))).elim
    obtain ⟨_, _, _, Cu, c₁, εu, hCu, hc₁, hεu, hεu₁, hupper⟩ :=
      EyringKramer.Multiwell.Spectral.Comparison.minmax_upper_bound
        Ghat Ahat D hH hDhat hne hdepthHat hpathHat N κ hκ
    obtain ⟨_, _, _, C₃, C₄, c₃, cstar, εl,
      hC₃, hC₄, hc₃, hcstar, hεl, _, hlower⟩ :=
      EyringKramer.Multiwell.Spectral.Comparison.minmax_lower_bound
        Ghat Ahat D hH hDhat hne hdepthHat hpathHat N κ hκ
    obtain ⟨εs, hεs, _, hsize⟩ := pencil_size Ghat Ahat D 0 hH hDhat hne hdepthHat N κ hκ
    let Cκ := conductanceBound Ghat κ
    let a := pencilGamma Ghat D Cκ / pencilMassUpper Ghat Ahat D 0 hslow
    let Λ := pencilLambda Ghat Ahat D 0 Cκ hslow
    have hfree : Nonempty (FreeVertex Ghat D) := hslow.coe_sort.map Subtype.val
    have hγ := (matrix_bounds Ghat Ahat D 0 hH hDhat hne N κ hκ hfree).2.1
    obtain ⟨hml, hmu, _⟩ := pencil_constants Ghat Ahat D 0 hH hDhat hne N κ hκ hslow
    have ha : 0 < a := div_pos hγ (hml.trans_le hmu)
    -- Take one rate, constant and noise window for all slow indices.
    let c := min c₁ (min c₃ cstar)
    let C := max (max Cu (C₃ + C₄)) (max a⁻¹ Λ)
    have hCuC : Cu ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hCl : C₃ + C₄ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨c, C, min εu (min εl εs), lt_min hc₁ (lt_min hc₃ hcstar), hCu.trans_le hCuC,
      lt_min hεu (lt_min hεl hεs), (min_le_left _ _).trans hεu₁, ?_⟩
    intro ε hε k netValue
    have hcard : (slowVertices Ghat Ahat D 0).card ≤ Fintype.card (FreeVertex Ghat D) := by
      simpa only [Finset.card_univ] using
        Finset.card_le_card (Finset.subset_univ (slowVertices Ghat Ahat D 0))
    let kf : Fin (Fintype.card (FreeVertex Ghat D)) := ⟨k.val, k.isLt.trans_le hcard⟩
    let ks : Fin (Fintype.card (SlowVertex Ghat Ahat D 0)) :=
      ⟨k.val, by simpa only [Fintype.card_coe] using k.isLt⟩
    have hεls := hε.trans (min_le_right _ _)
    obtain ⟨_, _, _, _, _, _, hslowSize, _, _⟩ := hsize ε (hεls.trans (min_le_right _ _))
    obtain ⟨_, _, _, _, _, _, hscale, _⟩ :=
      network_eigenvalue_scale Ghat Ahat D 0 hH hDhat hne N κ hκ ε
    let scale := Real.exp (-(Lhat.H - 0) / ε)
    have hscalePos : 0 < scale := Real.exp_pos _
    have hnet : a * scale ≤ netValue ∧ netValue ≤ Λ * scale := by
      change a * scale ≤ pencilEigenvalue _ _ (hsym ε) (hm ε) (hroots ε) kf ∧
        pencilEigenvalue _ _ (hsym ε) (hm ε) (hroots ε) kf ≤ Λ * scale
      rw [hscale kf]
      exact (hslowSize hslow).2 ks kf rfl
    have hnetPos : 0 < netValue := (mul_pos ha hscalePos).trans_le hnet.1
    have hCa : a⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hCinv : C⁻¹ ≤ a := (inv_anti₀ (inv_pos.mpr ha) hCa).trans_eq (inv_inv a)
    have hΛC : Λ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨?_, (mul_le_mul_of_nonneg_right hCinv hscalePos.le).trans hnet.1,
      hnet.2.trans (mul_le_mul_of_nonneg_right hΛC hscalePos.le)⟩
    have hu := hupper ε (hε.trans (min_le_left _ _)) kf k.isLt
    have hl := hlower ε (hεls.trans (min_le_left _ _)) kf k.isLt
    let lam := minmaxValue Ahat D ε ⟨k.val + 1, Nat.succ_pos _⟩
    have hupperRatio : lam / netValue ≤ 1 + Cu * Real.exp (-c₁ / ε) :=
      (div_le_iff₀ hnetPos).mpr hu
    have hlowerRatio : 1 - C₃ * Real.exp (-c₃ / ε) - C₄ * Real.exp (-cstar / ε) ≤
        lam / netValue :=
      (le_div_iff₀ hnetPos).mpr hl
    have hdecay {r : ℝ} (hcr : c ≤ r) : Real.exp (-r / ε) ≤ Real.exp (-c / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hcr) ε.property.1.le)
    have huError := mul_le_mul_of_nonneg_left (hdecay (min_le_left _ _)) hCu.le
    have hlError₃ := mul_le_mul_of_nonneg_left
      (hdecay ((min_le_right _ _).trans (min_le_left _ _))) hC₃.le
    have hlError₄ := mul_le_mul_of_nonneg_left
      (hdecay ((min_le_right _ _).trans (min_le_right _ _))) hC₄.le
    have hCuError := mul_le_mul_of_nonneg_right hCuC (Real.exp_pos (-c / ε)).le
    have hClError := mul_le_mul_of_nonneg_right hCl (Real.exp_pos (-c / ε)).le
    rw [add_mul] at hClError
    change |lam / netValue - 1| ≤ C * Real.exp (-c / ε)
    exact abs_le.mpr ⟨by linarith only [hlowerRatio, hlError₃, hlError₄, hClError],
      by linarith only [hupperRatio, huError, hCuError]⟩


end EyringKramer.Multiwell.Spectral.Comparison
