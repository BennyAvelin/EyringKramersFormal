/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBoxDomain
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import TauCeti.Analysis.Sobolev.W1p.Zero
import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.Spectral.Local.Sobolev
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Exponent

/-! # Product geometry and zero extensions on the local saddle box -/

public section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open MeasureTheory in
/-- For a continuous potential, the Gibbs energy pairing on a measurable set is the noise
`ε` times the volume integral of the pointwise inner product weighted by the Gibbs density. -/
theorem gibbsEnergyOn_eq_integral_density {d : ℕ} (U : Spectral.Point d → ℝ)
    (hU : Continuous U) (ε : Spectral.Noise) {s : Set (Spectral.Point d)}
    (hs : MeasurableSet s) (g k : Spectral.Point d → Spectral.Point d) :
    gibbsEnergyOn U ε s g k = (ε : ℝ) * ∫ x in s, ⟪g x, k x⟫ * gibbsDensity U ε x := by
  rw [gibbsEnergyOn, gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
      (continuous_gibbsDensity hU ε).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hs]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U ε _).le, smul_eq_mul, mul_comm]

/-- The center of a local saddle box belongs to its open domain. -/
theorem LocalSaddleBox.center_mem_domain {d : ℕ} {U : MorsePotential d}
    {z : IndexOnePoint U} (N : LocalSaddleBox z) : z.val ∈ N.domain := by
  simp only [LocalSaddleBox.domain, mem_ofPred_eq, localSaddleQuadratics, sub_self,
    inner_zero_left, zero_smul, WithLp.ofLp_zero, zero_dotProduct, mul_zero, zero_div,
    zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨mul_pos (by norm_num) N.radius_pos, N.radius_pos⟩

/-- The box is an open, bounded, connected orthogonal product with its expected closure. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_saddle_box_product_domain
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z) :
    let g := saddleGeometry z
    N.domain = EyringKramer.Multiwell.LocalSaddle.productBox z.val g.1 g.2.1 g.2.2 N.r ∧
      IsOpen N.domain ∧ Bornology.IsBounded N.domain ∧ IsConnected N.domain ∧
      IsCompact (closure N.domain) ∧
      closure N.domain = {x | (localSaddleQuadratics z x).1 ≤ 4 * N.r ∧
        (localSaddleQuadratics z x).2 ≤ N.r} ∧
      ∃ I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d,
        Set.range I = {y | (⟪y, g.1⟫ : ℝ) = 0} ∧
        N.domain = {x | ∃ (t : ℝ) (y : Spectral.Point (d - 1)),
          t ∈ Ioo (-Real.sqrt (8 * N.r / g.2.1)) (Real.sqrt (8 * N.r / g.2.1)) ∧
          EyringKramer.Multiwell.LocalSaddle.precisionQuadratic g.2.2 (I y) < N.r ∧
          x = z.val + t • g.1 + I y} := by
  intro g
  obtain ⟨he, hlam, _, _, _, hB, _⟩ := saddle_geometry_spec z
  let e := g.1
  let lam := g.2.1
  let B := g.2.2
  change ‖e‖ = 1 at he
  change 0 < lam at hlam
  change B.PosDef at hB
  have hr := N.radius_pos
  let u (x : Spectral.Point d) : ℝ := ⟪x - z.val, e⟫
  let v (x : Spectral.Point d) : Spectral.Point d := x - z.val - u x • e
  have hax (x : Spectral.Point d) : (localSaddleQuadratics z x).1 = lam * (u x) ^ 2 / 2 :=
    rfl
  have htr (x : Spectral.Point d) : (localSaddleQuadratics z x).2 = quadraticPhase B (v x) :=
    (quadraticPhase_eq_dotProduct B (v x)).symm
  have hu : Continuous u := by
    dsimp only [u]
    fun_prop
  have hv : Continuous v :=
    (continuous_id.sub continuous_const).sub (hu.smul continuous_const)
  have hg : Continuous fun x => (localSaddleQuadratics z x).1 := by
    simp only [hax]
    exact (continuous_const.mul (hu.pow 2)).div_const 2
  have hj : Continuous fun x => (localSaddleQuadratics z x).2 := by
    simp only [htr]
    exact (continuous_quadraticPhase B).comp hv
  have hopen : IsOpen N.domain :=
    (isOpen_lt hg continuous_const).inter (isOpen_lt hj continuous_const)
  let C := {x | (localSaddleQuadratics z x).1 ≤ 4 * N.r ∧
    (localSaddleQuadratics z x).2 ≤ N.r}
  have hC : IsClosed C :=
    (isClosed_le hg continuous_const).inter (isClosed_le hj continuous_const)
  have hsub : N.domain ⊆ C := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  let F (x : Spectral.Point d) (t : ℝ) := z.val + t • (x - z.val)
  have hscale (x : Spectral.Point d) (t : ℝ) :
      u (F x t) = t * u x ∧ v (F x t) = t • v x := by
    have huF : u (F x t) = t * u x := by
      simp only [u, F, add_sub_cancel_left, real_inner_smul_left]
    refine ⟨huF, ?_⟩
    simp only [v]
    rw [huF]
    simp only [F, add_sub_cancel_left, smul_sub, smul_smul]
  -- Inward homotheties send the entire closed box into the open box.
  have hcontract (x : Spectral.Point d) (hx : x ∈ C) {t : ℝ}
      (ht₀ : 0 ≤ t) (ht₁ : t < 1) : F x t ∈ N.domain := by
    obtain ⟨hx₁, hx₂⟩ := hx
    have ht : t ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ ht₀ zero_le_one).2 ht₁
    have hlt {q R : ℝ} (hq : q ≤ R) (hR : 0 < R) : t ^ 2 * q < R := calc
      _ ≤ t ^ 2 * R := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
      _ < 1 * R := mul_lt_mul_of_pos_right ht hR
      _ = R := one_mul _
    have hs := hscale x t
    change (localSaddleQuadratics z (F x t)).1 < 4 * N.r ∧
      (localSaddleQuadratics z (F x t)).2 < N.r
    rw [hax, htr, hs.1, hs.2, quadraticPhase_smul, ← htr, mul_pow]
    rw [show lam * (t ^ 2 * u x ^ 2) / 2 = t ^ 2 * (localSaddleQuadratics z x).1 by
      rw [hax]
      ring]
    exact ⟨hlt hx₁ (by positivity), hlt hx₂ hr⟩
  have hF_one (x : Spectral.Point d) : F x 1 = x := by
    simp only [F, one_smul, add_sub_cancel]
  have hclosure : closure N.domain = C := by
    refine subset_antisymm (closure_minimal hsub hC) (fun x hx => ?_)
    have hF : Continuous (F x) := continuous_const.add (continuous_id.smul continuous_const)
    rw [← hF_one x]
    exact map_mem_closure hF (s := Ioo (0 : ℝ) 1) (by simp [closure_Ioo zero_ne_one])
      (fun _ ht => hcontract x hx ht.1.le ht.2)
  have hcenter : z.val ∈ N.domain := by
    simp [LocalSaddleBox.domain, localSaddleQuadratics, hr]
  have hconn : IsConnected N.domain := by
    apply IsPathConnected.isConnected
    refine StarConvex.isPathConnected (a := z.val) ?_ hcenter
    rw [starConvex_iff_segment_subset]
    intro x hx
    rw [segment_eq_image' ℝ]
    rintro _ ⟨t, ht, rfl⟩
    change F x t ∈ N.domain
    rcases ht.2.lt_or_eq with ht₁ | rfl
    · exact hcontract x (hsub hx) ht.1 ht₁
    · exact (hF_one x).symm ▸ hx
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticPhase B hB
  let R := Real.sqrt (8 * N.r / lam)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 8 * N.r / lam := Real.sq_sqrt (by positivity)
  have hsplit (x : Spectral.Point d) : u x • e + v x = x - z.val := by
    exact add_sub_cancel _ _
  have hbounded : Bornology.IsBounded N.domain := by
    apply (Metric.isBounded_closedBall (x := z.val) (r := R + Real.sqrt (N.r / c))).subset
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := hsub hx
    have huR : |u x| ≤ R := by
      apply abs_le_of_sq_le_sq _ hR
      rw [hR_sq, le_div_iff₀ hlam]
      rw [hax] at hx₁
      linarith only [hx₁]
    have hvR : ‖v x‖ ≤ Real.sqrt (N.r / c) := by
      apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hr.le hc.le)).2
      rw [le_div_iff₀ hc, mul_comm]
      exact (hcoerc (v x)).trans ((htr x).symm ▸ hx₂)
    rw [Metric.mem_closedBall, dist_eq_norm, ← hsplit]
    exact (norm_add_le _ _).trans (by
      simpa only [norm_smul, Real.norm_eq_abs, he, mul_one]
        using add_le_add huR hvR)
  refine ⟨rfl, hopen, hbounded, hconn, hbounded.isCompact_closure, hclosure, ?_⟩
  let K := (ℝ ∙ e)ᗮ
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let : Fact (Module.finrank ℝ (Spectral.Point d) = (d - 1) + 1) := ⟨by
    rw [finrank_euclideanSpace_fin]
    have := U.dim_pos
    omega⟩
  let J : Spectral.Point (d - 1) ≃ₗᵢ[ℝ] K :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) he₀).repr.symm
  let I : Spectral.Point (d - 1) →ₗᵢ[ℝ] Spectral.Point d :=
    K.subtypeₗᵢ.comp J.toLinearIsometry
  have hI : Set.range I = {y | (⟪y, e⟫ : ℝ) = 0} := by
    ext y
    change y ∈ Set.range I ↔ (⟪y, e⟫ : ℝ) = 0
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_left]
    constructor
    · rintro ⟨w, rfl⟩
      exact (J w).property
    · intro hy
      obtain ⟨w, hw⟩ := J.surjective (⟨y, hy⟩ : K)
      exact ⟨w, congrArg Subtype.val hw⟩
  have hinterval (t : ℝ) : t ∈ Ioo (-R) R ↔ lam * t ^ 2 / 2 < 4 * N.r := by
    rw [mem_Ioo, ← abs_lt, ← abs_of_nonneg hR, ← sq_lt_sq, hR_sq, lt_div_iff₀ hlam]
    constructor <;> intro ht <;> linarith only [ht]
  refine ⟨I, hI, ?_⟩
  ext x
  constructor
  · intro hx
    have hvK : v x ∈ K := by
      simpa only [v, u, Submodule.starProjection_unit_singleton ℝ he, real_inner_comm e]
        using (ℝ ∙ e).sub_starProjection_mem_orthogonal (x - z.val)
    obtain ⟨y, hy⟩ := J.surjective ⟨v x, hvK⟩
    have hIy : I y = v x := congrArg Subtype.val hy
    refine ⟨u x, y, (hinterval _).2 (by simpa only [hax] using hx.1), ?_, ?_⟩
    · rw [hIy, LocalSaddle.precisionQuadratic, ← quadraticPhase_eq_dotProduct, ← htr]
      exact hx.2
    · rw [hIy, add_assoc, hsplit, add_sub_cancel]
  · rintro ⟨t, y, ht, hy, rfl⟩
    have hye : (⟪I y, e⟫ : ℝ) = 0 := by
      change I y ∈ {w | (⟪w, e⟫ : ℝ) = 0}
      rw [← hI]
      exact mem_range_self y
    have hee : (⟪e, e⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hu' : u (z.val + t • e + I y) = t := by
      dsimp only [u]
      rw [add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
        hee, hye, mul_one, add_zero]
    have hv' : v (z.val + t • e + I y) = I y := by
      dsimp only [v]
      rw [hu', add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    change (localSaddleQuadratics z _).1 < 4 * N.r ∧ (localSaddleQuadratics z _).2 < N.r
    rw [hax, htr, hu', hv', quadraticPhase_eq_dotProduct]
    exact ⟨(hinterval _).1 ht, hy⟩

open MeasureTheory in
/-- Zero-boundary box variations satisfy the value-gradient bound on an enclosing ball. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_zero_boundary_norm_bound
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z) :
    ∃ (hN : IsOpen N.domain) (R : ℝ), 0 < R ∧ N.domain ⊆ Metric.ball z.val R ∧
      (let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
       ∀ w : TauCeti.W1p0 volume Ω 2,
         ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
           2 * R * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt U.dim_pos)
  obtain ⟨_, hN, hbounded, _⟩ := local_saddle_box_product_domain N
  obtain ⟨R, hR, hball⟩ := hbounded.subset_ball_lt 0 z.val
  refine ⟨hN, R, hR, hball, ?_⟩
  intro Ω w
  exact TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (Omega := Ω)
    hball w.property

open MeasureTheory in
/-- A pair consists of a whole-space `L²` value and weak gradient with the value vanishing
almost everywhere off the open box exactly when both entries agree almost everywhere with
the zero extensions of the value and gradient of a unique zero-trace box variation.
Every zero-trace variation gives such a pair. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_supported_h1_iff_zero_extension
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z) :
    ∃ hN : IsOpen N.domain,
      let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
      (∀ (v : Spectral.Point d → ℝ) (g : Spectral.Point d → Spectral.Point d),
        EyringKramer.Multiwell.LocalSaddle.MemSupportedH1 N.domain v g ↔
          ∃! w : TauCeti.W1p0 volume Ω 2,
            v =ᵐ[volume] N.domain.indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) ∧
            g =ᵐ[volume] N.domain.indicator
              (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))) ∧
      ∀ w : TauCeti.W1p0 volume Ω 2,
        ∃ v g, EyringKramer.Multiwell.LocalSaddle.MemSupportedH1 N.domain v g ∧
          v =ᵐ[volume] N.domain.indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) ∧
          g =ᵐ[volume] N.domain.indicator
            (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)) := by
  have hD := (local_saddle_box_product_domain N).1
  rw [hD]
  let frame := saddleGeometry z
  obtain ⟨he, hlam, _, _, _, hB, _⟩ := saddle_geometry_spec z
  obtain ⟨hN, hclass, _⟩ := LocalSaddle.supported_variations_eq_h1zero
    z.val frame.1 he frame.2.1 hlam frame.2.2 hB N.r N.radius_pos
  refine ⟨hN, hclass, ?_⟩
  intro w
  refine ⟨_, _, (hclass _ _).2 ?_, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  refine ⟨w, ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩, ?_⟩
  intro w' hw'
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  exact Lp.ext ((ae_eq_restrict_iff_indicator_ae_eq hN.measurableSet).2 hw'.1.symm)

open MeasureTheory Filter Topology
open scoped ENNReal Distributions

/-- The squared graph norm of a test-function error equals its unweighted error integral. -/
private theorem local_box_test_error_eq {d : ℕ}
    (Ω : TopologicalSpace.Opens (Spectral.Point d)) (φ : 𝓓(Ω, ℝ))
    (u : TauCeti.W1p volume Ω 2) :
    (∫ x in Ω, |φ x - TauCeti.W1p.value u x| ^ 2 +
      ‖gradient (φ : Spectral.Point d → ℝ) x - TauCeti.W1p.gradient u x‖ ^ 2) =
      ‖TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ - u‖ ^ 2 := by
  let v := TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← integral_add (by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value (v - u))).integrable_norm_pow two_ne_zero)
      (Lp.memLp _ |>.integrable_norm_pow two_ne_zero)]
  apply integral_congr_ae
  filter_upwards [TauCeti.W1p.value_sub_ae v u, TauCeti.W1p.gradient_sub_ae v u,
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
    TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hv hg hφ hgrad
  simp only [hv, hg, Pi.sub_apply, hφ, v, TauCeti.W1p.gradient_ofTestFunctionₗ,
    hgrad, sq_abs]

open MeasureTheory in
/-- The local saddle profile and its classical gradient have a Sobolev representative. -/
theorem local_box_profile_sobolev {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (hN : IsOpen N.domain) :
    let f := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    ∃ p : TauCeti.W1p volume ⟨N.domain, hN⟩ 2,
      TauCeti.W1p.value p =ᵐ[volume.restrict N.domain] f ∧
      TauCeti.W1p.gradient p =ᵐ[volume.restrict N.domain] gradient f := by
  intro f
  have hf : ContDiff ℝ 1 f :=
    (N.smooth.of_le (by norm_num)).comp
      ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨N.domain, hN⟩) (p := 2) isOpen_univ hf.contDiffOn
    (local_saddle_box_product_domain N).2.2.2.2.1 subset_closure (subset_univ _)

/-- At fixed noise the Gibbs density has positive lower and upper bounds on the closed box.
On the open box the Gibbs and volume measures have the same almost-everywhere sets and
`L²` membership, with equivalent norms for values and gradients. The zero-trace subspace
is characterized by smooth approximants with compact support contained in the open box,
converging in the Gibbs `L²` norms of both entries. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_fixed_noise_weight_equivalence
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) :
    let μ := EyringKramer.Multiwell.gibbs U.U ε
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ x ∈ closure N.domain, a ≤ EyringKramer.Multiwell.gibbsDensity U.U ε x ∧
        EyringKramer.Multiwell.gibbsDensity U.U ε x ≤ b) ∧
      (∀ s : Set (Spectral.Point d),
        (∀ᵐ x ∂(μ.restrict N.domain), x ∈ s) ↔
          ∀ᵐ x ∂(volume.restrict N.domain), x ∈ s) ∧
      (∀ f : Spectral.Point d → ℝ,
        MemLp f 2 (μ.restrict N.domain) ↔ MemLp f 2 (volume.restrict N.domain)) ∧
      (∀ g : Spectral.Point d → Spectral.Point d,
        MemLp g 2 (μ.restrict N.domain) ↔ MemLp g 2 (volume.restrict N.domain)) ∧
      (∀ f : Spectral.Point d → ℝ, MemLp f 2 (volume.restrict N.domain) →
        a * (∫ x in N.domain, |f x| ^ 2) ≤ (∫ x in N.domain, |f x| ^ 2 ∂μ) ∧
        (∫ x in N.domain, |f x| ^ 2 ∂μ) ≤ b * ∫ x in N.domain, |f x| ^ 2) ∧
      (∀ g : Spectral.Point d → Spectral.Point d,
        MemLp g 2 (volume.restrict N.domain) →
        a * (∫ x in N.domain, ‖g x‖ ^ 2) ≤ (∫ x in N.domain, ‖g x‖ ^ 2 ∂μ) ∧
        (∫ x in N.domain, ‖g x‖ ^ 2 ∂μ) ≤ b * ∫ x in N.domain, ‖g x‖ ^ 2) ∧
      ∃ hN : IsOpen N.domain,
        let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
        ∀ u : TauCeti.W1p volume Ω 2,
          u ∈ TauCeti.w1p0Submodule volume Ω 2 ↔
          ∃ φ : ℕ → Spectral.Point d → ℝ,
            (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧
              tsupport (φ n) ⊆ N.domain) ∧
            Tendsto (fun n => ∫ x in N.domain,
              |φ n x - TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x| ^ 2 +
              ‖gradient (φ n) x - TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2
                ∂μ) atTop (𝓝 0) := by
  intro μ
  obtain ⟨_, hN, _, hconn, hK, _⟩ := local_saddle_box_product_domain N
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  obtain ⟨a, ha, hlow⟩ := hK.exists_forall_le' hρ.continuousOn
    (fun x _ => gibbsDensity_pos U.U ε x)
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn
    (hconn.nonempty.mono subset_closure) hρ.continuousOn
  let b := gibbsDensity U.U ε x₀
  have hb : 0 < b := gibbsDensity_pos U.U ε x₀
  let ν : Measure (Spectral.Point d) := volume.restrict N.domain
  have hμ : μ.restrict N.domain =
      ν.withDensity (fun x => ENNReal.ofReal (gibbsDensity U.U ε x)) := by
    change (gibbs U.U ε).restrict N.domain = _
    rw [gibbs_eq_withDensity, restrict_withDensity hN.measurableSet]
  have hlower : ENNReal.ofReal a • ν ≤ μ.restrict N.domain := by
    rw [hμ, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hN.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hlow x (subset_closure hx))
  have hupper : μ.restrict N.domain ≤ ENNReal.ofReal b • ν := by
    rw [hμ, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hN.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hmax (subset_closure hx))
  have hinverse : ν ≤ (ENNReal.ofReal a)⁻¹ • μ.restrict N.domain := by
    calc
      ν = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a • ν) := by
        rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top, one_smul]
      _ ≤ _ := _root_.smul_le_smul_left _ hlower
  have hLp {F : Type} [NormedAddCommGroup F] (f : Spectral.Point d → F) :
      MemLp f 2 (μ.restrict N.domain) ↔ MemLp f 2 ν :=
    ⟨MemLp.of_measure_le_smul (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne') hinverse,
      MemLp.of_measure_le_smul ENNReal.ofReal_ne_top hupper⟩
  have hbounds (f : Spectral.Point d → ℝ) (hf : Integrable f ν)
      (hf₀ : ∀ x, 0 ≤ f x) :
      a * (∫ x, f x ∂ν) ≤ (∫ x in N.domain, f x ∂μ) ∧
      (∫ x in N.domain, f x ∂μ) ≤ b * ∫ x, f x ∂ν := by
    have hfμ : Integrable f (μ.restrict N.domain) :=
      (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hupper
    constructor
    · have h := integral_mono_measure hlower (ae_of_all _ hf₀) hfμ
      simpa only [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul] using h
    · have h := integral_mono_measure hupper (ae_of_all _ hf₀)
        (hf.smul_measure ENNReal.ofReal_ne_top)
      simpa only [integral_smul_measure, ENNReal.toReal_ofReal hb.le, smul_eq_mul] using h
  refine ⟨a, b, ha, hb, (fun x hx => ⟨hlow x hx, hmax hx⟩), ?_,
    (fun f => hLp f), (fun g => hLp g), ?_, ?_, hN, ?_⟩
  · intro s
    rw [ae_restrict_iff' hN.measurableSet, ae_restrict_iff' hN.measurableSet]
    exact ae_gibbs_iff U.smooth.continuous.measurable ε
  · intro f hf
    simpa only [Real.norm_eq_abs] using
      hbounds (fun x => ‖f x‖ ^ 2) (hf.integrable_norm_pow two_ne_zero)
        (fun x => sq_nonneg _)
  · intro g hg
    exact hbounds _ (hg.integrable_norm_pow two_ne_zero) (fun x => sq_nonneg _)
  let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
  change ∀ u : TauCeti.W1p volume Ω 2, _
  intro u
  have herror (φ : 𝓓(Ω, ℝ)) :
      a * ‖TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ - u‖ ^ 2 ≤
        (∫ x in N.domain, |φ x - TauCeti.W1p.value u x| ^ 2 +
          ‖gradient (φ : Spectral.Point d → ℝ) x - TauCeti.W1p.gradient u x‖ ^ 2 ∂μ) ∧
      (∫ x in N.domain, |φ x - TauCeti.W1p.value u x| ^ 2 +
          ‖gradient (φ : Spectral.Point d → ℝ) x - TauCeti.W1p.gradient u x‖ ^ 2 ∂μ) ≤
        b * ‖TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ - u‖ ^ 2 := by
    have hv : MemLp (fun x => φ x - TauCeti.W1p.value u x) 2 ν :=
      (TauCeti.memLp_testFunction (mu := volume) 2 φ).sub (Lp.memLp _)
    have hg : MemLp (fun x => gradient (φ : Spectral.Point d → ℝ) x -
        TauCeti.W1p.gradient u x) 2 ν :=
      (TauCeti.memLp_gradient_testFunction (mu := volume) 2 φ).sub (Lp.memLp _)
    have hvint : Integrable (fun x => |φ x - TauCeti.W1p.value u x| ^ 2) ν := by
      simpa only [Real.norm_eq_abs] using hv.integrable_norm_pow two_ne_zero
    have hi := hbounds _ (hvint.add (hg.integrable_norm_pow two_ne_zero))
      (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
    simpa only [Pi.add_apply, show ν = volume.restrict Ω from rfl,
      local_box_test_error_eq] using hi
  rw [TauCeti.mem_w1p0Submodule_iff_exists_seq_tendsto]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun n => φ n, fun n => ⟨(φ n).contDiff, (φ n).hasCompactSupport,
      (φ n).tsupport_subset⟩, ?_⟩
    have hlim := (tendsto_iff_norm_sub_tendsto_zero.1 hφ).pow 2
    apply squeeze_zero (fun n => integral_nonneg (fun x =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))) (fun n => (herror (φ n)).2)
    simpa only [zero_pow two_ne_zero, mul_zero] using hlim.const_mul b
  · rintro ⟨φ, hφ, hlim⟩
    let ψ (n : ℕ) : 𝓓(Ω, ℝ) := ⟨φ n, (hφ n).1, (hφ n).2.1, (hφ n).2.2⟩
    refine ⟨ψ, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    have hs : Tendsto (fun n => ‖TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ n) - u‖ ^ 2)
        atTop (𝓝 0) := by
      apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
        (show Tendsto (fun n => (∫ x in N.domain,
          |φ n x - TauCeti.W1p.value u x| ^ 2 +
          ‖gradient (φ n) x - TauCeti.W1p.gradient u x‖ ^ 2 ∂μ) / a) atTop (𝓝 0) by
            simpa only [zero_div] using hlim.div_const a)
      have hn := (herror (ψ n)).1
      have hψ : (ψ n : Spectral.Point d → ℝ) = φ n := rfl
      rw [hψ] at hn
      exact (le_div_iff₀ ha).2 ((mul_comm _ a).trans_le hn)
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht

/-- An interior smooth cutoff gives a zero-boundary pair with a weighted zero extension. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_cutoff_zero_extension
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U} (N : LocalSaddleBox z)
    (hN : IsOpen N.domain)
    (u : TauCeti.W1p volume (⟨N.domain, hN⟩ : TopologicalSpace.Opens (Spectral.Point d)) 2)
    (χ : Spectral.Point d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hK : HasCompactSupport χ) (hs : tsupport χ ⊆ N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩;
    let f := fun x => χ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x;
    let g := fun x => χ x • TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x +
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x • gradient χ x;
    ∃ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain] f ∧
      TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict N.domain] g ∧
      ∀ ε : Spectral.Noise, EyringKramer.Multiwell.MemWeightedH1 U.U ε
        (N.domain.indicator f) (N.domain.indicator g) := by
  intro Ω f g
  obtain ⟨M, _, hχM, hgradM⟩ :=
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)).exists_abs_le_and_norm_gradient_le hK
  have hμ : (volume : Measure (Spectral.Point d)).withDensity (fun _ => ENNReal.ofReal 1) =
      volume := by
    rw [withDensity_const, ENNReal.ofReal_one, one_smul]
  have hproduct := Spectral.weighted_smooth_multiplier Ω (fun _ => 1) contDiffOn_const
    (fun _ _ => zero_lt_one) (TauCeti.W1p.value u) (TauCeti.W1p.gradient u)
    (TauCeti.W1p.hasWeakFDerivOn u)
    (by rw [hμ]; exact Lp.memLp (TauCeti.W1p.value u))
    (by rw [hμ]; exact Lp.memLp (TauCeti.W1p.gradient u))
    χ hχ.contDiffOn M (fun x _ => ⟨hχM x, hgradM x⟩)
  dsimp only at hproduct
  rw [hμ] at hproduct
  obtain ⟨hweak, hf, hg⟩ := hproduct
  obtain ⟨v, hv, hvg⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL hf hg hweak
  have hv₀ := Spectral.h1zero_of_compact_support Ω v (tsupport χ) hK hs (by
    filter_upwards [hv] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul])
  let w : TauCeti.W1p0 volume Ω 2 := ⟨v, hv₀⟩
  refine ⟨w, hv, hvg, ?_⟩
  obtain ⟨_, _, hext⟩ := local_box_supported_h1_iff_zero_extension N
  obtain ⟨_, _, hpair, hextval, hextgrad⟩ := hext w
  have hD := hN.measurableSet
  have hweak₀ : IsWeakGradient (N.domain.indicator f) (N.domain.indicator g) :=
    hpair.1.congr_ae (hextval.trans ((ae_eq_restrict_iff_indicator_ae_eq hD).1 hv))
      (hextgrad.trans ((ae_eq_restrict_iff_indicator_ae_eq hD).1 hvg))
  intro ε
  obtain ⟨_, _, _, _, _, _, hf_equiv, hg_equiv, _⟩ :=
    local_box_fixed_noise_weight_equivalence N ε
  refine ⟨hweak₀, ?_, ?_⟩
  · exact (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 ((hf_equiv f).2 hf)
  · exact (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 ((hg_equiv g).2 hg)

end EyringKramer.Multiwell.Hierarchy
