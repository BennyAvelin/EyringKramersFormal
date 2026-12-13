/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Multiwell.Comparison.TrialObjects
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Geometry.ConnectingLevels
import EyringKramer.Multiwell.Geometry.Neighborhoods
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import Mathlib.Topology.Order.Compact
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Spectral.Local.Cutoffs
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.Gradient

/-! # Explicit oriented box coordinates -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
variable {A : MinimumBalls L} {h : ℝ}

/-- The saddle energy scale is `(ε : ℝ) ^ ((d : ℝ) / 2) * exp (-L.H / ε)`. -/
theorem energy_scale_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (ε : Noise) :
    LocalSaddle.energyScale d L.H ε =
      (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) := by
  rfl

/-- The common energy scale is positive at every allowed noise. -/
theorem energy_scale_pos (d : ℕ) (H : ℝ) (ε : Noise) :
    0 < LocalSaddle.energyScale d H ε :=
  mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)

/-- Choose the existing saddle neighborhoods with their common connecting level. -/
theorem saddle_neighborhoods_exist {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (_hH : 0 < L.H) :
    ∃ N : SaddleNeighborhoods A 0, 0 < N.s ∧ N.s < L.H ∧
      (∀ x, fderiv ℝ U.U x = 0 → U.U x < L.H → U.U x < N.s) ∧
      (∀ m : ↥A.minima, U.U m.val < L.H → ∀ x ∈ A.ball m, U.U x < N.s) ∧
      ∀ v : ↥G.V, IsPathConnected (v.val ∩ {x | U.U x < N.s}) := by
  obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A 0 _hH
  refine ⟨N, N.above_h, N.below_H, N.above_critical, ?_, ?_⟩
  · intro m hm x hx
    exact N.above_balls m hm hx
  · intro v
    exact N.connected_below v.val (G.vertex_cluster v.val v.property)

/-- Higher cluster cuts are connected, and minimum balls lie strictly below the level. -/
theorem connecting_level_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0) :
    (∀ v : ↥G.V, ∀ t : ℝ, N.s ≤ t → t < L.H →
      IsConnected (v.val ∩ {x | U.U x < t})) ∧
      (∀ m : ↥A.minima, U.U m.val < L.H → sSup (U.U '' A.ball m) < N.s) := by
  constructor
  · intro v t hst htH
    exact (Geometry.connecting_level_of_neighborhoods N v.val
      (G.vertex_cluster v.val v.property)).1 t ⟨hst, htH⟩
  · intro m hm
    exact ((isCompact_closedBall m.val (A.radius m)).sSup_lt_iff_of_continuous
      ⟨m.val, Metric.mem_closedBall_self (A.radius_pos m).le⟩
      U.smooth.continuous.continuousOn N.s).mpr (N.above_balls m hm)

/-- The saddle quadratics and box in axial and transverse coordinates. The transverse
quadratic vanishes in dimension one. -/
theorem saddle_box_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) :
    (∀ x, let s : ℝ := ⟪x - z.val, z.axis⟫;
      let y := WithLp.ofLp (x - z.val - s • z.axis);
      saddleQuadratics z x = (z.lam * s ^ 2 / 2, dotProduct y (z.precision *ᵥ y) / 2)) ∧
    B.domain = {x | (saddleQuadratics z x).1 < 4 * B.r ∧
      (saddleQuadratics z x).2 < B.r} ∧
    (d = 1 → ∀ x, (saddleQuadratics z x).2 = 0) := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  intro hd
  subst d
  intro x
  have hunit := (Geometry.height_saddle_axis_spec z).2.1
  have haxis : z.axis 0 * z.axis 0 = 1 := by
    have hs := real_inner_self_eq_norm_sq z.axis
    rw [hunit] at hs
    simpa only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_one, one_pow] using hs
  have hy : x - z.val - ⟪x - z.val, z.axis⟫ • z.axis = 0 := by
    ext i
    fin_cases i
    simp [PiLp.inner_apply, RCLike.inner_apply]
    linear_combination -(x 0 - z.val 0) * haxis
  simp only [saddleQuadratics, hy, WithLp.ofLp_zero, Matrix.mulVec_zero,
    dotProduct_zero, zero_div]

/-- The outer and inner collars are the regions with the stated axial or transverse thresholds. -/
theorem collars_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) :
    LocalSaddle.collar B = B.domain ∩
      {x | B.r ≤ (saddleQuadratics z x).1 ∨ B.r / 4 ≤ (saddleQuadratics z x).2} ∧
    LocalSaddle.innerCollar B = B.domain ∩
      {x | 2 * B.r ≤ (saddleQuadratics z x).1 ∨ B.r / 2 ≤ (saddleQuadratics z x).2} := by
  exact ⟨rfl, rfl⟩

/-- The saddle box admits a smooth product cutoff with the prescribed plateaus. -/
theorem box_cutoff_exists {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) :
    ∃ χ : Point d → ℝ, LocalSaddle.IsBoxCutoff B χ ∧ ∃ a b : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) a ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
      (∀ t, a t ∈ Icc (0 : ℝ) 1 ∧ b t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * B.r), a t = 1) ∧ (∀ t ≥ 3 * B.r, a t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (B.r / 2), b t = 1) ∧ (∀ t ≥ 3 * B.r / 4, b t = 0) ∧
      (∀ x, χ x = a (saddleQuadratics z x).1 * b (saddleQuadratics z x).2) := by
  have hr := B.radius_pos
  obtain ⟨a, ha, haRange, haOne, haZero, _⟩ :=
    smooth_interval_cutoff (2 * B.r) (3 * B.r) (by linarith only [hr])
  obtain ⟨b, hb, hbRange, hbOne, hbZero, _⟩ :=
    smooth_interval_cutoff (B.r / 2) (3 * B.r / 4) (by linarith only [hr])
  let χ (x : Point d) := a (saddleQuadratics z x).1 * b (saddleQuadratics z x).2
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (saddleQuadratics z) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Point d => ⟪x - z.val, z.axis⟫) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  have hzero (x : Point d) (hx : 3 * B.r ≤ (saddleQuadratics z x).1 ∨
      3 * B.r / 4 ≤ (saddleQuadratics z x).2) : χ x = 0 := by
    rcases hx with hg | hj
    · simp only [χ, haZero _ hg, zero_mul]
    · simp only [χ, hbZero _ hj, mul_zero]
  have hsupp : tsupport χ ⊆ {x | (saddleQuadratics z x).1 ≤ 3 * B.r ∧
      (saddleQuadratics z x).2 ≤ 3 * B.r / 4} := by
    apply closure_minimal ?_ ((isClosed_le hQ.fst.continuous continuous_const).inter
      (isClosed_le hQ.snd.continuous continuous_const))
    exact fun x hx => ⟨le_of_not_gt fun hg => hx (hzero x (Or.inl hg.le)),
      le_of_not_gt fun hj => hx (hzero x (Or.inr hj.le))⟩
  obtain ⟨_, hdomain, hjzero⟩ := saddle_box_spec B
  have hinside : tsupport χ ⊆ B.domain := by
    rw [hdomain]
    intro x hx
    obtain ⟨hg, hj⟩ := hsupp hx
    exact ⟨by linarith only [hg, hr], by linarith only [hj, hr]⟩
  have hcompact : HasCompactSupport χ :=
    (Geometry.isCompact_sublevel U (L.H + 2 * B.r)).of_isClosed_subset
      (isClosed_tsupport χ) (hinside.trans (LocalSaddle.box_subset_potential_sublevel B))
  refine ⟨χ, ⟨(ha.comp hQ.fst).mul (hb.comp hQ.snd), ?_, hinside, hcompact, ?_, hzero, ?_⟩,
    a, b, ha, hb, fun t => ⟨haRange t, hbRange t⟩, fun t ht => haOne t ht.2, haZero,
    fun t ht => hbOne t ht.2, hbZero, fun _ => rfl⟩
  · intro x
    obtain ⟨ha₀, ha₁⟩ := haRange (saddleQuadratics z x).1
    obtain ⟨hb₀, hb₁⟩ := hbRange (saddleQuadratics z x).2
    exact ⟨mul_nonneg ha₀ hb₀, (mul_le_mul_of_nonneg_right ha₁ hb₀).trans
      (by simpa only [one_mul] using hb₁)⟩
  · intro x hg hj
    simp only [χ, haOne _ hg, hbOne _ hj, mul_one]
  · by_cases hd : d = 1
    · refine ⟨a, 1, ha, contDiff_const, fun _ => rfl, fun x => ?_⟩
      simp only [χ, hjzero hd x, hbOne 0 (by positivity), Pi.one_apply]
    · exact ⟨a, b, ha, hb, fun h => (hd h).elim, fun _ => rfl⟩

private theorem saddle_box_closure_subset {z : HeightSaddle L} (B : SaddleBox z) :
    closure B.domain ⊆
      {x | (saddleQuadratics z x).1 ≤ 4 * B.r ∧ (saddleQuadratics z x).2 ≤ B.r} := by
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics Matrix.mulVec dotProduct
    fun_prop
  exact closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le hQ.fst continuous_const).inter (isClosed_le hQ.snd continuous_const))

/-- The closed saddle boxes satisfy the geometric and local analytic input estimates. -/
theorem saddle_neighborhoods_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (N : SaddleNeighborhoods A 0) :
    (Pairwise fun z z' : HeightSaddle L =>
      Disjoint (closure (N.box z).domain) (closure (N.box z').domain)) ∧
    (∀ z m, Disjoint (closure (N.box z).domain) (A.ball m)) ∧
    ∀ z : HeightSaddle L, N.s < sInf (U.U '' closure (N.box z).domain) ∧
      ∀ x ∈ closure (N.box z).domain,
        |U.U x - (L.H - (saddleQuadratics z x).1 + (saddleQuadratics z x).2)| ≤
          ((saddleQuadratics z x).1 + (saddleQuadratics z x).2) / 8 ∧
        ((N.box z).r / 256 ≤ (saddleQuadratics z x).1 →
          (SignType.sign (⟪x - z.val, z.axis⟫ : ℝ) : ℝ) * fderiv ℝ U.U x z.axis ≤
            -(7 / 8) * z.lam * |⟪x - z.val, z.axis⟫|) := by
  refine ⟨N.disjoint, N.avoids_balls, fun z => ?_⟩
  have hcompact : IsCompact (closure (N.box z).domain) :=
    (Geometry.isCompact_sublevel U (L.H + 2 * (N.box z).r)).of_isClosed_subset
      isClosed_closure (closure_minimal (LocalSaddle.box_subset_potential_sublevel (N.box z))
        (isClosed_le U.smooth.continuous continuous_const))
  have hcenter : z.val ∈ (N.box z).domain := by
    change (saddleQuadratics z z.val).1 < 4 * (N.box z).r ∧
      (saddleQuadratics z z.val).2 < (N.box z).r
    simpa only [saddleQuadratics, sub_self, inner_zero_left, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_div, zero_smul, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero]
      using And.intro (mul_pos (by norm_num : (0 : ℝ) < 4) (N.box z).radius_pos)
        (N.box z).radius_pos
  refine ⟨(hcompact.lt_sInf_iff_of_continuous ⟨z.val, subset_closure hcenter⟩
    U.smooth.continuous.continuousOn N.s).mpr (N.above_level z), ?_⟩
  have hbounds := saddle_box_closure_subset (N.box z)
  intro x hx
  exact ⟨(N.box z).taylor x (hbounds hx).1 (hbounds hx).2,
    fun hg => (N.box z).derivative x hg (hbounds hx).1 (hbounds hx).2⟩

/-- The Taylor remainder gives the sharp lower bound on the closed saddle box. -/
theorem potential_lower_on_closed_box {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (x : Point d) (_hx : x ∈ closure B.domain) :
    L.H - (9 / 8) * (saddleQuadratics z x).1 + (7 / 8) * (saddleQuadratics z x).2 ≤
      U.U x := by
  have hb := saddle_box_closure_subset B _hx
  have ht := (abs_le.mp (B.taylor x hb.1 hb.2)).1
  linarith only [ht]

/-- The positive saddle conductance is attained by a unique variation up to a.e. equality. -/
theorem local_conductance_minimizer {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) :
    ∃ κ : ℝ, 0 < κ ∧ IsSaddleConductance B ε κ ∧
      ∃ (w : Point d → ℝ) (wg : Point d → Point d),
        (LocalSaddle.MemVariation B w wg ∧
          (∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
            gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
                (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
              gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
                (fun x => gradient (LocalSaddle.lifting B) x + vg x))) ∧
        κ = gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
            (fun x => gradient (LocalSaddle.lifting B) x + wg x) ∧
        ∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
          gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
            (fun x => gradient (LocalSaddle.lifting B) x + vg x) = κ →
          v =ᵐ[volume] w ∧ vg =ᵐ[volume] wg := by
  obtain ⟨w, wg, hw, hmin, _, huniq⟩ := LocalSaddle.box_minimizer_exists_unique B ε
  obtain ⟨_, _, _, hconductance⟩ := LocalSaddle.affine_trace_class B
  let g := fun x => gradient (LocalSaddle.lifting B) x + wg x
  let κ := gibbsEnergyOn U.U ε B.domain g g
  have hκ : IsSaddleConductance B ε κ :=
    (hconductance ε κ).mpr ⟨⟨w, wg, hw, rfl⟩, hmin⟩
  have hpos := (saddleConductance_existsUnique B ε).2 κ hκ
  exact ⟨κ, hpos, hκ, w, wg, ⟨hw, hmin⟩, rfl, huniq⟩

/-- Every box minimizer lies in `[0, 1]` almost everywhere and is stationary. -/
theorem local_minimizer_range_stationary {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) (w : Point d → ℝ)
    (wg : Point d → Point d) (_hw : LocalSaddle.MemVariation B w wg)
    (_hmin : ∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
      gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
          (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
        gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
          (fun x => gradient (LocalSaddle.lifting B) x + vg x)) :
    let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
    let qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
    (∀ᵐ x ∂volume.restrict B.domain, q x ∈ Icc (0 : ℝ) 1) ∧
      ∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
        gibbsEnergyOn U.U ε B.domain qg vg = 0 := by
  refine ⟨LocalSaddle.box_minimizer_mem_Icc B ε w wg _hw _hmin, ?_⟩
  intro v vg hv
  obtain ⟨w₀, wg₀, hw₀, hmin₀, hstationary, hunique⟩ :=
    LocalSaddle.box_minimizer_exists_unique B ε
  have hgrad := (hunique w wg _hw (le_antisymm (_hmin w₀ wg₀ hw₀) (hmin₀ w wg _hw))).2
  refine Eq.trans ?_ (hstationary v vg hv)
  unfold gibbsEnergyOn
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (gibbs_absolutelyContinuous U.U ε hgrad)] with x hx
  rw [hx]

/-- Full and grounded network pairings are the signed edge sum and matrix pairing. -/
theorem network_bilinear_eq {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (Point d))) (κ : ↥G.E → ℝ)
    (a c : ↥G.V → ℝ) (aD cD : FreeVertex G D → ℝ) :
    groundedEdgeForm G ∅ κ (fun v => a v.val) (fun v => c v.val) =
      (∑ e : ↥G.E, κ e * EyringKramer.Multiwell.Comparison.clusterDifference G a e.val *
        EyringKramer.Multiwell.Comparison.clusterDifference G c e.val) ∧
    groundedEdgeForm G D κ aD cD =
      (∑ e : ↥G.E, κ e * edgeDifference G D e aD * edgeDifference G D e cD) ∧
    groundedEdgeForm G D κ aD cD = dotProduct aD (groundedLaplacian G D κ *ᵥ cD) := by
  classical
  refine ⟨?_, rfl, groundedEdgeForm_eq_dotProduct_mulVec G D κ aD cD⟩
  have hcoord (b : ↥G.V → ℝ) (v : ↥G.V) :
      (∑ w : FreeVertex G ∅, if w.val.val = v.val then b w.val else 0) = b v := by
    rw [Finset.sum_eq_single_of_mem ⟨v, Finset.notMem_empty _⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · intro w _ hw
      exact ite_eq_right fun h => hw (Subtype.ext (Subtype.ext h))
  have hdiff (b : ↥G.V → ℝ) (e : ↥G.E) :
      edgeDifference G ∅ e (fun v => b v.val) =
        EyringKramer.Multiwell.Comparison.clusterDifference G b e.val := by
    obtain ⟨ht, hh⟩ := G.endpoints_mem e.val e.property
    rw [edgeDifference, hcoord b ⟨G.head e.val, hh⟩, hcoord b ⟨G.tail e.val, ht⟩]
    simp only [EyringKramer.Multiwell.Comparison.clusterDifference,
      EyringKramer.Multiwell.Comparison.clusterValue, dite_eq_left hh, dite_eq_left ht]
  unfold groundedEdgeForm
  exact Finset.sum_congr rfl fun e _ => by rw [hdiff a e, hdiff c e]

open Classical in
/-- The canonical axial coordinate in the edge orientation. -/
def orientedCoordinate (G : ClusterGraph L) (z : HeightSaddle L) (x : Point d) : ℝ :=
  (G.orientation z).val * ⟪x - z.val, z.axis⟫

/-- The oriented profile minimizes the same energy with the oriented boundary lifting. -/
theorem oriented_profile_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (ε : Noise) (w : Point d → ℝ)
    (wg : Point d → Point d) (_hw : LocalSaddle.MemVariation B w wg)
    (_hmin : ∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
      gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + wg x)
          (fun x => gradient (LocalSaddle.lifting B) x + wg x) ≤
        gibbsEnergyOn U.U ε B.domain (fun x => gradient (LocalSaddle.lifting B) x + vg x)
          (fun x => gradient (LocalSaddle.lifting B) x + vg x)) (G : ClusterGraph L) :
    let q : Point d → ℝ := fun x => LocalSaddle.lifting B x + w x
    let qg : Point d → Point d := fun x => gradient (LocalSaddle.lifting B) x + wg x
    let pe := fun x => EyringKramer.Multiwell.Comparison.orientProfile G z (LocalSaddle.lifting B x)
    let qe := fun x => EyringKramer.Multiwell.Comparison.orientProfile G z (q x)
    let ge := fun x => EyringKramer.Multiwell.Comparison.orientGradient G z (qg x)
    (∀ x, qe x = if (G.orientation z).val = 1 then q x else 1 - q x) ∧
      (∃ hB : IsOpen B.domain,
        TauCeti.HasWeakFDerivOn volume ⟨B.domain, hB⟩ qe (fun x => innerSL ℝ (ge x))) ∧
      gibbsEnergyOn U.U ε B.domain ge ge = gibbsEnergyOn U.U ε B.domain qg qg ∧
      LocalSaddle.MemVariation B (fun x => qe x - pe x) (fun x => ge x - gradient pe x) ∧
      (∀ x, B.r / 256 ≤ (saddleQuadratics z x).1 →
        pe x = if 0 < orientedCoordinate G z x then 1 else 0) ∧
      ∀ (v : Point d → ℝ) (vg : Point d → Point d), LocalSaddle.MemVariation B v vg →
        gibbsEnergyOn U.U ε B.domain ge ge ≤
          gibbsEnergyOn U.U ε B.domain (fun x => gradient pe x + vg x)
            (fun x => gradient pe x + vg x) := by
  dsimp only
  refine ⟨fun _ => rfl, ?_⟩
  have hB := (LocalSaddle.affine_trace_class B).choose
  have hlift := LocalSaddle.lifting_contDiff_one B
  have hq : IsWeakGradient (fun x => LocalSaddle.lifting B x + w x)
      (fun x => gradient (LocalSaddle.lifting B) x + wg x) :=
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hlift.contDiffOn)).add _hw.1
  rcases (G.orientation z).property with hs | hs
  · simp only [EyringKramer.Multiwell.Comparison.orientProfile,
      EyringKramer.Multiwell.Comparison.orientGradient, orientedCoordinate, hs, ite_true,
      one_smul, one_mul, add_sub_cancel_left]
    exact ⟨⟨hB, (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hq).mono le_top⟩,
      True.intro, _hw, fun x hx => B.step _ hx, _hmin⟩
  · have hnot : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [EyringKramer.Multiwell.Comparison.orientProfile,
      EyringKramer.Multiwell.Comparison.orientGradient, orientedCoordinate, hs, hnot, ite_false,
      neg_one_smul, neg_one_mul, neg_pos]
    have hconst : IsWeakGradient (fun _ : Point d => (1 : ℝ)) (fun _ => 0) := by
      apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      simpa only [gradient_fun_const] using
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
          (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : Point d => (1 : ℝ)) Set.univ)
          (μ := volume) (Ω := ⊤))
    have hweak := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp (hconst.sub hq)
    have hgrad (x : Point d) :
        gradient (fun y => 1 - LocalSaddle.lifting B y) x =
          -gradient (LocalSaddle.lifting B) x := by
      simp only [sub_eq_add_neg, TauCeti.gradient_const_add]
      exact TauCeti.gradient_neg
    have hneg {v : Point d → ℝ} {vg : Point d → Point d} (hv : LocalSaddle.MemVariation B v vg) :
        LocalSaddle.MemVariation B (-v) (-vg) := by
      refine ⟨hv.1.neg, hv.2.1.neg, hv.2.2.1.neg, ?_⟩
      filter_upwards [hv.2.2.2] with x hx houtside
      simp only [Pi.neg_apply, hx houtside, neg_zero]
    refine ⟨⟨hB, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simpa only [Pi.sub_def, zero_sub] using
        hweak.mono (show (⟨B.domain, hB⟩ : TopologicalSpace.Opens (Point d)) ≤ ⊤ from le_top)
    · simp only [gibbsEnergyOn, inner_neg_left, inner_neg_right, neg_neg]
    · simpa only [sub_sub_sub_cancel_left, sub_add_cancel_left, hgrad, neg_add_rev,
        sub_neg_eq_add, neg_add_cancel_right, Pi.neg_def]
        using hneg _hw
    · intro x hx
      rw [LocalSaddle.lifting_apply, B.step _ hx]
      rcases lt_trichotomy (⟪x - z.val, z.axis⟫ : ℝ) 0 with hlt | heq | hgt
      · simp only [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), sub_zero]
      · change B.r / 256 ≤ z.lam * (⟪x - z.val, z.axis⟫ : ℝ) ^ 2 / 2 at hx
        simp only [heq, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at hx
        exact (not_le_of_gt (div_pos B.radius_pos (by norm_num)) hx).elim
      · simp only [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt), sub_self]
    · intro v vg hv
      have hcompetitor : (fun x => -gradient (LocalSaddle.lifting B) x + vg x) =
          -(fun x => gradient (LocalSaddle.lifting B) x + (-vg) x) := by
        funext x
        simp only [Pi.neg_apply, neg_add, neg_neg]
      simp_rw [hgrad]
      rw [hcompetitor]
      simpa only [Pi.neg_apply, gibbsEnergyOn, inner_neg_left, inner_neg_right,
        neg_neg] using _hmin (-v) (-vg) (hneg hv)

open Classical in
/-- The outward face point with transverse coordinate held fixed. -/
def boxFacePoint {z : HeightSaddle L} (B : SaddleBox z) (G : ClusterGraph L)
    (sign : ℝ) (x : Point d) : Point d :=
  x + (sign * Real.sqrt (8 * B.r / z.lam) - orientedCoordinate G z x) •
    ((G.orientation z).val • z.axis)

end EyringKramer.Multiwell.Spectral

end
