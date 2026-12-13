/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Frozen.Thm.Multiwell.FirstLocalCoefficients
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExpansion
import EyringKramer.Frozen.Thm.Multiwell.SaddleConductanceExistsUnique
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Network.LeadingWeights
import EyringKramer.Multiwell.Spectral.Coefficients.Objects
import EyringKramer.Multiwell.Spectral.Coefficients.Witnesses
import EyringKramer.Multiwell.Spectral.Local.Objects
import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Saddle conductance bounds -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Spectral

/-- Compare the saddle conductance with the energy scale on a compact noise interval. -/
theorem conductance_compact_noise {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (B : SaddleBox z) (εstar : Noise) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (ε : Noise) (κ : ℝ), (εstar : ℝ) ≤ ε →
      IsSaddleConductance B ε κ → a * LocalSaddle.energyScale d L.H ε ≤ κ ∧
        κ ≤ b * LocalSaddle.energyScale d L.H ε := by
  obtain ⟨hopen, -⟩ := LocalSaddle.affine_trace_class B
  let K := {x | U.U x ≤ L.H + 2 * B.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hBK : B.domain ⊆ K := LocalSaddle.box_subset_potential_sublevel B
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn U.smooth.continuous.continuousOn
  let R := max M |L.H| / (εstar : ℝ)
  have hexp (ε : Noise) (hε : (εstar : ℝ) ≤ ε) {s : ℝ} (hs : |s| ≤ max M |L.H|) :
      Real.exp (-R) ≤ Real.exp (-s / ε) ∧ Real.exp (-s / ε) ≤ Real.exp R := by
    have h : |-s / (ε : ℝ)| ≤ R := by
      rw [abs_div, abs_neg, abs_of_pos ε.property.1]
      exact (div_le_div_of_nonneg_left (abs_nonneg s) εstar.property.1 hε).trans
        (div_le_div_of_nonneg_right hs εstar.property.1.le)
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩
  let q (g : Point d → Point d) (x : Point d) :=
    ‖gradient (LocalSaddle.lifting B) x + g x‖ ^ 2
  let E (ε : Noise) (g : Point d → Point d) :=
    (ε : ℝ) * ∫ x in B.domain, q g x * Real.exp (-U.U x / ε)
  let m := (εstar : ℝ) * Real.exp (-R)
  let C := Real.exp R
  have hm : 0 < m := mul_pos εstar.property.1 (Real.exp_pos _)
  have hC : 0 < C := Real.exp_pos _
  -- Bound the energy of each competitor by its unweighted gradient integral.
  have henergy (ε : Noise) (hε : (εstar : ℝ) ≤ ε)
      {v : Point d → ℝ} {g : Point d → Point d} (hvg : LocalSaddle.MemVariation B v g) :
      m * (∫ x in B.domain, q g x) ≤ E ε g ∧ E ε g ≤ C * (∫ x in B.domain, q g x) := by
    have hgrad := (LocalSaddle.lifting_contDiff_one B).continuous_gradient one_ne_zero
    have hLp : MemLp (fun x => gradient (LocalSaddle.lifting B) x + g x) 2
        (volume.restrict B.domain) :=
      (hgrad.continuousOn.memLp_restrict_of_subset_isCompact hK hopen.measurableSet hBK 2).add
        (((LocalSaddle.memVariation_iff B v g).mp hvg).2.2.1.restrict _)
    have hq : IntegrableOn (q g) B.domain volume := hLp.integrable_norm_pow (p := 2) (by decide)
    have hweight (x : Point d) (hx : x ∈ B.domain) :
        Real.exp (-R) ≤ Real.exp (-U.U x / ε) ∧ Real.exp (-U.U x / ε) ≤ C := by
      have hxM : |U.U x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (hBK hx)
      exact hexp ε hε (hxM.trans (le_max_left M |L.H|))
    have hρ := continuous_gibbsDensity U.smooth.continuous ε
    have hInt : IntegrableOn (fun x => q g x * Real.exp (-U.U x / ε)) B.domain volume := by
      apply hq.mul_bdd (c := C) hρ.aestronglyMeasurable
      refine (ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun x hx => ?_)
      change ‖Real.exp (-U.U x / ε)‖ ≤ C
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hweight x hx).2
    have hlo := setIntegral_mono_on (hq.mul_const (Real.exp (-R))) hInt hopen.measurableSet
      fun x hx => mul_le_mul_of_nonneg_left (hweight x hx).1 (sq_nonneg _)
    have hhi := setIntegral_mono_on hInt (hq.mul_const C) hopen.measurableSet
      fun x hx => mul_le_mul_of_nonneg_left (hweight x hx).2 (sq_nonneg _)
    rw [integral_mul_const] at hlo hhi
    have hq0 : 0 ≤ ∫ x in B.domain, q g x := integral_nonneg fun _ => sq_nonneg _
    have hI0 : 0 ≤ ∫ x in B.domain, q g x * Real.exp (-U.U x / ε) :=
      integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    constructor
    · calc
        m * (∫ x in B.domain, q g x) =
            (εstar : ℝ) * ((∫ x in B.domain, q g x) * Real.exp (-R)) := by
          dsimp only [m]
          rw [mul_assoc, mul_comm (Real.exp (-R))]
        _ ≤ E ε g := mul_le_mul hε hlo (mul_nonneg hq0 (Real.exp_pos _).le) ε.property.1.le
    · calc
        E ε g ≤ 1 * (∫ x in B.domain, q g x * Real.exp (-U.U x / ε)) :=
          mul_le_mul_of_nonneg_right ε.property.2 hI0
        _ ≤ C * (∫ x in B.domain, q g x) := by simpa only [one_mul, mul_comm C] using hhi
  let c := m / C
  have hc : 0 < c := div_pos hm hC
  have hcompare (ε η : Noise) (hε : (εstar : ℝ) ≤ ε) (hη : (εstar : ℝ) ≤ η)
      {v : Point d → ℝ} {g : Point d → Point d} (hvg : LocalSaddle.MemVariation B v g) :
      c * E η g ≤ E ε g := calc
    c * E η g ≤ c * (C * (∫ x in B.domain, q g x)) :=
      mul_le_mul_of_nonneg_left (henergy η hη hvg).2 hc.le
    _ = m * (∫ x in B.domain, q g x) := by
      rw [← mul_assoc, div_mul_cancel₀ m hC.ne']
    _ ≤ E ε g := (henergy ε hε hvg).1
  let kmin := (εstar : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-R)
  have hkmin : 0 < kmin := mul_pos (Real.rpow_pos_of_pos εstar.property.1 _) (Real.exp_pos _)
  have hscale (ε : Noise) (hε : (εstar : ℝ) ≤ ε) :
      kmin ≤ LocalSaddle.energyScale d L.H ε ∧ LocalSaddle.energyScale d L.H ε ≤ C := by
    have hd : 0 ≤ (d : ℝ) / 2 := by positivity
    have hH := hexp ε hε (le_max_right M |L.H|)
    change kmin ≤ (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) ∧
      (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) ≤ C
    exact ⟨mul_le_mul (Real.rpow_le_rpow εstar.property.1.le hε hd) hH.1
      (Real.exp_pos _).le (Real.rpow_nonneg ε.property.1.le _),
      (mul_le_mul (Real.rpow_le_one ε.property.1.le ε.property.2 hd) hH.2
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul C)⟩
  -- Compare the two minima by testing each one with a minimizer at the other noise.
  obtain ⟨hexists, hpos⟩ := saddleConductance_existsUnique B εstar
  obtain ⟨κstar, hstar, _⟩ := hexists
  have hκstar := hpos κstar hstar
  change (∃ v g, LocalSaddle.MemVariation B v g ∧ κstar = E εstar g) ∧
    (∀ v g, LocalSaddle.MemVariation B v g → κstar ≤ E εstar g) at hstar
  obtain ⟨⟨vstar, gstar, hvstar, hestar⟩, hminstar⟩ := hstar
  refine ⟨c * κstar / C, κstar / c / kmin, div_pos (mul_pos hc hκstar) hC,
    div_pos (div_pos hκstar hc) hkmin, ?_⟩
  intro ε κ hε hκ
  change (∃ v g, LocalSaddle.MemVariation B v g ∧ κ = E ε g) ∧
    (∀ v g, LocalSaddle.MemVariation B v g → κ ≤ E ε g) at hκ
  obtain ⟨⟨v, g, hvg, he⟩, hmin⟩ := hκ
  have hlower : c * κstar ≤ κ := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hminstar v g hvg) hc.le).trans
      (hcompare ε εstar hε le_rfl hvg)
  have hupper : κ ≤ κstar / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm κ, hestar]
    exact (mul_le_mul_of_nonneg_left (hmin vstar gstar hvstar) hc.le).trans
      (hcompare εstar ε le_rfl hε hvstar)
  obtain ⟨hlo, hhi⟩ := hscale ε hε
  have ha := mul_le_mul_of_nonneg_left hhi (div_pos (mul_pos hc hκstar) hC).le
  have hb := mul_le_mul_of_nonneg_left hlo (div_pos (div_pos hκstar hc) hkmin).le
  rw [div_mul_cancel₀ _ hC.ne'] at ha
  rw [div_mul_cancel₀ _ hkmin.ne'] at hb
  exact ⟨ha.trans hlower, hupper.trans hb⟩

set_option linter.unusedVariables false in
/-- The local conductance expansion has a uniform remainder over all height saddles. -/
theorem local_conductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (N : SaddleNeighborhoods A 0) :
    ∃ F : ∀ z : HeightSaddle L, SaddleFrame z,
      ∀ (p : ∀ z : HeightSaddle L, ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z, IsCorrectorSeq (F z).data (p z)),
        (∀ z, capCoeff (F z).data (p z) (hp z) 0 = 1 ∧
          capCoeff (F z).data (p z) (hp z) 1 =
            laplaceTerm U.U U.smooth z.val z.precision⁻¹ -
              saddleCorrection (F z) (p z) (hp z)) ∧
        ∀ (κ : Noise → HeightSaddle L → ℝ),
          (∀ ε z, IsSaddleConductance (N.box z) ε (κ ε z)) →
          ∀ K : ℕ, ∃ C ε0 : ℝ, 0 < ε0 ∧ ∀ (ε : Noise), (ε : ℝ) ≤ ε0 → ∀ z,
            |κ ε z / LocalSaddle.energyScale d L.H ε - saddleLeading z *
              ∑ n ∈ Finset.range (K + 1),
                capCoeff (F z).data (p z) (hp z) n * (ε : ℝ) ^ n| ≤
              C * (ε : ℝ) ^ (K + 1) := by
  classical
  choose F κseries hκseries hseries using fun z : HeightSaddle L =>
    saddleConductance_expansion (N.box z) A (N.avoids_balls z)
  refine ⟨F, fun p hp => ⟨?_, ?_⟩⟩
  · intro z
    obtain ⟨F', hfirst⟩ := (first_local_coefficients A).2 z
    -- Frames certify the same canonical data, so proof irrelevance aligns the coefficients.
    exact ⟨(LocalSaddle.saddle_series_coefficient_formula (F z) (p z) (hp z)).1,
      hfirst (p z) (hp z)⟩
  · intro κ hκ K
    choose B η hη hrem using fun z => hseries z (p z) (hp z) K
    have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
      (Geometry.finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
    let : Finite (HeightSaddle L) := hfinite
    obtain ⟨C, hC⟩ := Finite.exists_le B
    obtain ⟨ε0, hε0⟩ := Finite.exists_ge fun z => (⟨η z, hη z⟩ : Ioi (0 : ℝ))
    refine ⟨C, ε0, ε0.property, fun ε hε z => ?_⟩
    have heq : κ ε z = κseries z ε :=
      (saddleConductance_existsUnique (N.box z) ε).1.unique (hκ ε z) (hκseries z ε)
    rw [heq]
    exact (hrem z ε (hε.trans (hε0 z))).trans
      (mul_le_mul_of_nonneg_right (hC z) (pow_nonneg ε.property.1.le _))

/-- At small noise, an edge conductance lies within a factor of two of its leading term
after dividing by the energy scale. -/
theorem conductance_small_noise {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (κ : Noise → ↥G.E → ℝ)
    (_hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) (e : ↥G.E) :
    ∃ εstar : Noise, ∀ ε : Noise, (ε : ℝ) ≤ εstar →
      saddleLeading e.val / 2 ≤ κ ε e / LocalSaddle.energyScale d L.H ε ∧
      κ ε e / LocalSaddle.energyScale d L.H ε ≤ 2 * saddleLeading e.val := by
  classical
  obtain ⟨F, hexp⟩ := local_conductance_expansion N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  obtain ⟨hcoeff, hrem⟩ := hexp p hp
  -- Extend the specified edge conductance to the full height-saddle family.
  choose k hk using fun (ε : Noise) (z : HeightSaddle L) =>
    (saddleConductance_existsUnique (N.box z) ε).1.exists
  let kAll (ε : Noise) := Function.update (k ε) e.val (κ ε e)
  have hkAll (ε : Noise) (z : HeightSaddle L) :
      IsSaddleConductance (N.box z) ε (kAll ε z) := by
    by_cases hz : z = e.val
    · subst z
      simpa only [kAll, Function.update_self] using _hκ ε e
    · simpa only [kAll, Function.update_of_ne hz] using hk ε z
  obtain ⟨C, ε0, hε0, hbound⟩ := hrem kAll hkAll 0
  obtain ⟨Q, _⟩ := hessian_witnesses A
  have hleading : 0 < saddleLeading e.val := by
    rw [(leading_factors_eq G A ∅ 0 Q).2.1 e]
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hdet := abs_pos.mpr (U.morse e.val.val e.val.property.1)
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hpi _) (F e.val).lam_pos)
      (mul_pos hpi (Real.sqrt_pos.mpr hdet))
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right C 1)
  let δ := (saddleLeading e.val / 2) / M
  let εstar := min 1 (min ε0 δ)
  refine ⟨⟨εstar, lt_min zero_lt_one (lt_min hε0 (div_pos (half_pos hleading) hM)),
    min_le_left _ _⟩, fun ε hε => ?_⟩
  have hεmin : (ε : ℝ) ≤ min ε0 δ := hε.trans (min_le_right _ _)
  have herr : |κ ε e / LocalSaddle.energyScale d L.H ε - saddleLeading e.val| ≤
      C * (ε : ℝ) := by
    simpa only [kAll, Function.update_self, Nat.zero_add, Finset.sum_range_one,
      (hcoeff e.val).1, pow_zero, pow_one, mul_one] using
      hbound ε (hεmin.trans (min_le_left _ _)) e.val
  have hsmall : M * (ε : ℝ) ≤ saddleLeading e.val / 2 :=
    (le_div_iff₀' hM).mp (hεmin.trans (min_le_right _ _))
  obtain ⟨hl, hu⟩ := abs_le.mp
    (herr.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1) ε.property.1.le).trans hsmall))
  exact ⟨by linarith only [hl], by linarith only [hu, hleading]⟩

open Matrix in
/-- The least unit-weight grounded eigenvalue and the edge count control the network energy. -/
theorem network_size_bounds {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (D : Finset (Set (Point d))) (_hDV : D ⊆ G.V) (_hD : D.Nonempty) (_hne : G.V ≠ D)
    (κ : Noise → ↥G.E → ℝ) (_hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (Cκ : ℝ) (_hCκ : 1 ≤ Cκ)
    (_hsize : ∀ ε e, Cκ⁻¹ * LocalSaddle.energyScale d L.H ε ≤ κ ε e ∧
      κ ε e ≤ Cκ * LocalSaddle.energyScale d L.H ε) :
    ∃ lambdaD : ℝ, 0 < lambdaD ∧
      (∃ u : FreeVector G D, ‖u‖ = 1 ∧
        WithLp.toLp 2 (groundedLaplacian G D (fun _ => 1) *ᵥ WithLp.ofLp u) = lambdaD • u) ∧
      (∀ c : FreeVector G D, lambdaD * ‖c‖ ^ 2 ≤
        networkEnergy G D (fun _ => 1) (WithLp.ofLp c)) ∧
      ∀ (ε : Noise) (c : FreeVector G D),
        (lambdaD / Cκ) * LocalSaddle.energyScale d L.H ε * ‖c‖ ^ 2 ≤
          networkEnergy G D (κ ε) (WithLp.ofLp c) ∧
        networkEnergy G D (κ ε) (WithLp.ofLp c) ≤
          2 * (G.E.card : ℝ) * Cκ * LocalSaddle.energyScale d L.H ε * ‖c‖ ^ 2 := by
  classical
  have : Nonempty (FreeVertex G D) := by
    obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp (fun h => _hne (Finset.Subset.antisymm h _hDV))
    exact ⟨⟨⟨v, hv⟩, hvD⟩⟩
  let C := groundedLaplacian G D (fun _ => 1)
  have hC : C.PosDef := (Network.grounded_laplacian_posDef G D _hDV _hD _ fun _ =>
    zero_lt_one).2.1
  obtain ⟨ν, x, hν, heig, horth, hdiag⟩ :=
    generalized_spectral_basis C (fun _ => 1)
      (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian) (fun _ => zero_lt_one)
  let j : Fin (Fintype.card (FreeVertex G D)) := ⟨0, Fintype.card_pos⟩
  have hj (k : Fin (Fintype.card (FreeVertex G D))) : j ≤ k := Nat.zero_le _
  let u : FreeVector G D := WithLp.toLp 2 (x j)
  have hu : ‖u‖ = 1 := by
    have hs : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [u, WithLp.ofLp_toLp, one_mul, ite_true, pow_two] using horth j j
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hs.trans (one_pow 2).symm)
  have he : C *ᵥ WithLp.ofLp u = ν j • WithLp.ofLp u := by
    simpa only [u, WithLp.ofLp_toLp, one_mul] using heig j
  have hpos : 0 < ν j := by
    have hp := hC.dotProduct_mulVec_pos (x.ne_zero j)
    change 0 < star (WithLp.ofLp u) ⬝ᵥ (C *ᵥ WithLp.ofLp u) at hp
    rw [star_trivial, he, dotProduct_smul, smul_eq_mul] at hp
    have hnorm : (∑ i, u i * u i) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [pow_two]
    rw [dotProduct, hnorm, hu, one_pow, mul_one] at hp
    exact hp
  have hunit (c : FreeVector G D) :
      ν j * ‖c‖ ^ 2 ≤ networkEnergy G D (fun _ => 1) (WithLp.ofLp c) := by
    let a := x.equivFun (WithLp.ofLp c)
    have ha : x.equivFun.symm a = WithLp.ofLp c := x.equivFun.symm_apply_apply _
    obtain ⟨hmass, hform⟩ := hdiag a
    rw [ha] at hmass hform
    simp only [one_mul, ← EuclideanSpace.real_norm_sq_eq c] at hmass
    rw [networkEnergy, groundedEdgeForm_eq_dotProduct_mulVec]
    change ν j * ‖c‖ ^ 2 ≤ WithLp.ofLp c ⬝ᵥ (C *ᵥ WithLp.ofLp c)
    rw [hmass, hform, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hν (hj k)) (sq_nonneg _)
  refine ⟨ν j, hpos, ⟨u, hu, ?_⟩, hunit, ?_⟩
  · exact congrArg (WithLp.toLp 2) he
  intro ε c
  let K := LocalSaddle.energyScale d L.H ε
  have hK : 0 ≤ K :=
    mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_pos _).le
  have hCκ : 0 ≤ Cκ := zero_le_one.trans _hCκ
  have hlower : 0 ≤ Cκ⁻¹ * K := mul_nonneg (inv_nonneg.mpr hCκ) hK
  have hweight : 0 ≤ Cκ * K := mul_nonneg hCκ hK
  have hlowerEnergy : (ν j / Cκ) * K * ‖c‖ ^ 2 ≤
      networkEnergy G D (κ ε) (WithLp.ofLp c) := by
    calc
      (ν j / Cκ) * K * ‖c‖ ^ 2 = (Cκ⁻¹ * K) * (ν j * ‖c‖ ^ 2) := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ (Cκ⁻¹ * K) * networkEnergy G D (fun _ => 1) (WithLp.ofLp c) :=
        mul_le_mul_of_nonneg_left (hunit c) hlower
      _ ≤ networkEnergy G D (κ ε) (WithLp.ofLp c) := by
        simp only [networkEnergy_eq_sum, one_mul, Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right (_hsize ε e).1 (sq_nonneg _)
  refine ⟨hlowerEnergy, ?_⟩
  -- The zero-extended value at a vertex selects at most one free coordinate.
  let value (v : Set (Point d)) := ∑ w : FreeVertex G D, if w.val.val = v then c w else 0
  have hvalue (v : Set (Point d)) :
      value v ^ 2 = ∑ w : FreeVertex G D, if w.val.val = v then c w ^ 2 else 0 := by
    by_cases hv : ∃ w : FreeVertex G D, w.val.val = v
    · obtain ⟨w, hw⟩ := hv
      have hother (b : FreeVertex G D) (hb : b ≠ w) : b.val.val ≠ v :=
        fun h => hb (Subtype.ext (Subtype.ext (h.trans hw.symm)))
      unfold value
      rw [Fintype.sum_eq_single w (fun b hb => ite_eq_right (hother b hb)),
        Fintype.sum_eq_single w (fun b hb => ite_eq_right (hother b hb)),
        ite_eq_left hw, ite_eq_left hw]
    · have hnone (w : FreeVertex G D) : w.val.val ≠ v := fun h => hv ⟨w, h⟩
      simp only [value, ite_eq_right (hnone _), Finset.sum_const_zero, zero_pow two_ne_zero]
  have hedge (e : ↥G.E) : edgeDifference G D e (WithLp.ofLp c) ^ 2 ≤ 2 * ‖c‖ ^ 2 := by
    change (value (G.head e.val) - value (G.tail e.val)) ^ 2 ≤ _
    by_cases hloop : G.head e.val = G.tail e.val
    · rw [hloop, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg zero_le_two (sq_nonneg _)
    · have hend : value (G.head e.val) ^ 2 + value (G.tail e.val) ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [hvalue, hvalue, ← Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq]
        apply Finset.sum_le_sum
        intro w _
        by_cases hw : w.val.val = G.head e.val
        · rw [ite_eq_left hw, ite_eq_right (fun ht => hloop (hw.symm.trans ht)), add_zero]
        · rw [ite_eq_right hw, zero_add]
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _
      calc
        _ ≤ 2 * (value (G.head e.val) ^ 2 + value (G.tail e.val) ^ 2) := by
          simpa only [← sub_eq_add_neg, neg_sq] using
            (add_sq_le (a := value (G.head e.val)) (b := -value (G.tail e.val)))
        _ ≤ _ := mul_le_mul_of_nonneg_left hend zero_le_two
  calc
    networkEnergy G D (κ ε) (WithLp.ofLp c) ≤
        ∑ _e : ↥G.E, (Cκ * K) * (2 * ‖c‖ ^ 2) := by
      rw [networkEnergy_eq_sum]
      exact Finset.sum_le_sum fun e _ =>
        (mul_le_mul_of_nonneg_right (_hsize ε e).2 (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hedge e) hweight)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      ring

open Matrix in
/-- All edge conductances are uniformly comparable to the energy scale, with the
corresponding grounded network bounds. -/
theorem conductance_size_bounds {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} (G : ClusterGraph L) (N : SaddleNeighborhoods A 0)
    (κ : Noise → ↥G.E → ℝ)
    (_hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) :
    ∃ Cκ : ℝ, 1 ≤ Cκ ∧
      (∀ ε e, Cκ⁻¹ * LocalSaddle.energyScale d L.H ε ≤ κ ε e ∧
        κ ε e ≤ Cκ * LocalSaddle.energyScale d L.H ε) ∧
      ∀ (D : Finset (Set (Point d))), D ⊆ G.V → D.Nonempty → G.V ≠ D →
        ∃ lambdaD : ℝ, 0 < lambdaD ∧
          (∃ u : FreeVector G D, ‖u‖ = 1 ∧
            WithLp.toLp 2 (groundedLaplacian G D (fun _ => 1) *ᵥ WithLp.ofLp u) =
              lambdaD • u) ∧
          (∀ c : FreeVector G D, lambdaD * ‖c‖ ^ 2 ≤
            networkEnergy G D (fun _ => 1) (WithLp.ofLp c)) ∧
          ∀ (ε : Noise) (c : FreeVector G D),
            (lambdaD / Cκ) * LocalSaddle.energyScale d L.H ε * ‖c‖ ^ 2 ≤
              networkEnergy G D (κ ε) (WithLp.ofLp c) ∧
            networkEnergy G D (κ ε) (WithLp.ofLp c) ≤
              2 * (G.E.card : ℝ) * Cκ * LocalSaddle.energyScale d L.H ε * ‖c‖ ^ 2 := by
  classical
  choose εstar hsmall using conductance_small_noise G N κ _hκ
  choose a b ha hb hlarge using fun e : ↥G.E =>
    conductance_compact_noise (N.box e.val) (εstar e)
  let lower (e : ↥G.E) := min (saddleLeading e.val / 2) (a e)
  let upper (e : ↥G.E) := max (2 * saddleLeading e.val) (b e)
  have hlower (e : ↥G.E) : 0 < lower e :=
    lt_min (half_pos (Network.saddle_leading_pos G e)) (ha e)
  obtain ⟨M, hM⟩ := Finite.exists_le fun e : ↥G.E => max (lower e)⁻¹ (upper e)
  let Cκ := max 1 M
  have hCκ : 1 ≤ Cκ := le_max_left _ _
  have hsize (ε : Noise) (e : ↥G.E) :
      Cκ⁻¹ * LocalSaddle.energyScale d L.H ε ≤ κ ε e ∧
        κ ε e ≤ Cκ * LocalSaddle.energyScale d L.H ε := by
    have hK : 0 < LocalSaddle.energyScale d L.H ε := energy_scale_pos d L.H ε
    have hlo : Cκ⁻¹ ≤ lower e :=
      (inv_le_comm₀ (zero_lt_one.trans_le hCκ) (hlower e)).mpr
        (((le_max_left _ _).trans (hM e)).trans (le_max_right _ _))
    have hhi : upper e ≤ Cκ :=
      ((le_max_right _ _).trans (hM e)).trans (le_max_right _ _)
    have hedge : lower e * LocalSaddle.energyScale d L.H ε ≤ κ ε e ∧
        κ ε e ≤ upper e * LocalSaddle.energyScale d L.H ε := by
      by_cases hε : (ε : ℝ) ≤ εstar e
      · obtain ⟨hl, hu⟩ := hsmall e ε hε
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le).trans
            ((le_div_iff₀ hK).mp hl),
          ((div_le_iff₀ hK).mp hu).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le)⟩
      · obtain ⟨hl, hu⟩ := hlarge e ε (κ ε e) (le_of_not_ge hε) (_hκ ε e)
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans hl,
          hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le)⟩
    exact ⟨(mul_le_mul_of_nonneg_right hlo hK.le).trans hedge.1,
      hedge.2.trans (mul_le_mul_of_nonneg_right hhi hK.le)⟩
  exact ⟨Cκ, hCκ, hsize, fun D hDV hD hne =>
    network_size_bounds G N D hDV hD hne κ _hκ Cκ hCκ hsize⟩

end EyringKramer.Multiwell.Spectral

end
