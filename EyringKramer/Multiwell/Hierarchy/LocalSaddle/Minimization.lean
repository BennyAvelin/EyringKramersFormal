/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.LocalSaddle.ProductBox
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
import EyringKramer.Multiwell.Analytic.Hilbert
import EyringKramer.Multiwell.Hierarchy.LocalSaddle.FaceTraces
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-! # Coercivity, minimization and clipping on a local saddle box -/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open TauCeti.PDE in
/-- Realize the profile and the unscaled Gibbs form on the full Sobolev space.
The form accepts any a.e. gradient representatives and controls the zero-boundary norm. -/
private theorem local_box_weighted_form_and_lifting
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) (hN : IsOpen N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    let H := W1p volume Ω 2
    ∃ (C : H →L[ℝ] H →L[ℝ] ℝ) (p : H),
      W1p.value p =ᵐ[volume.restrict N.domain] lifting ∧
      W1p.gradient p =ᵐ[volume.restrict N.domain] gradient lifting ∧
      (∀ s t : H, ∀ {g k : Spectral.Point d → Spectral.Point d},
        W1p.gradient s =ᵐ[volume.restrict N.domain] g →
        W1p.gradient t =ᵐ[volume.restrict N.domain] k →
        C s t = ∫ x in N.domain, ⟪g x, k x⟫ * Real.exp (-U.U x / ε)) ∧
      (∀ s t, C s t = C t s) ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ v : W1p0 volume Ω 2,
        a * ‖v‖ ^ 2 ≤ C (v : H) (v : H) ∧ C (v : H) (v : H) ≤ b * ‖v‖ ^ 2 := by
  intro Ω lifting H
  let ρ := gibbsDensity U.U ε
  obtain ⟨a, b, ha, hb, hρbound, _⟩ := local_box_fixed_noise_weight_equivalence N ε
  obtain ⟨_, R, _, _, hP⟩ := local_box_zero_boundary_norm_bound N
  obtain ⟨_, _, _, hconn, _, _⟩ := local_saddle_box_product_domain N
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hab : a ≤ b := (hρbound x (subset_closure hx)).1.trans
    (hρbound x (subset_closure hx)).2
  let A := fun x => ρ x • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hell : UniformlyEllipticOn (Ω : Set (Spectral.Point d)) A a b :=
    uniformlyEllipticOn_smul_one _ ρ ha hab (fun {_} hx => hρbound _ (subset_closure hx))
  have hA : AEStronglyMeasurable A (volume.restrict (Ω : Set (Spectral.Point d))) :=
    (continuous_gibbsDensity U.smooth.continuous ε).aestronglyMeasurable.smul_const _
  have hcoeff := hell.memLp_energyIntegrand_zero_zero hA
  obtain ⟨p, hpv, hp⟩ := local_box_profile_sobolev N hN
  let C : H →L[ℝ] H →L[ℝ] ℝ := energyFormH1L hcoeff
  have hC (s t : H) : C s t = ∫ x in N.domain,
      ⟪W1p.gradient s x, W1p.gradient t x⟫ * ρ x := by
    rw [show C s t = energyFormH1 A 0 0 s t from energyFormH1L_apply hcoeff s t,
      energyFormH1_zero_zero_eq_setIntegral]
    apply integral_congr_ae
    filter_upwards with x
    rw [show A x = ρ x • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl,
      matrixBilinearForm_smul_one_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, mul_comm]
  refine ⟨C, p, hpv, hp, ?_, ?_, a / ((2 * R) ^ 2 + 1), b, div_pos ha (by positivity), hb, ?_⟩
  · intro s t g k hg hk
    rw [hC]
    apply integral_congr_ae
    filter_upwards [hg, hk] with x hxg hxk
    rw [hxg, hxk]
    rfl
  · intro s t
    simp only [hC, real_inner_comm]
  · intro v
    rw [show C (v : H) (v : H) = energyFormH1 A 0 0 (v : H) (v : H) from
      energyFormH1L_apply hcoeff _ _]
    refine ⟨hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift hA aestronglyMeasurable_zero
      (fun _ _ => rfl) (gamma := 0) (fun _ _ => le_of_eq norm_zero)
      (fun _ _ => le_rfl) (hP v), ?_⟩
    calc
      _ ≤ ‖energyFormH1 A 0 0 (v : H) (v : H)‖ := le_abs_self _
      _ ≤ b * ‖v‖ ^ 2 := by
        simpa only [zero_add, add_zero, pow_two, Submodule.norm_coe] using
          hell.norm_energyFormH1_le (b := 0) (c := 0) (beta := 0) (gamma := 0)
            (fun _ _ => le_of_eq norm_zero) (fun _ _ => le_of_eq norm_zero) (v : H) (v : H)

/-- The fixed-noise Gibbs form is symmetric and coercive, with a bounded lifting functional. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_energy_coercive
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) (hN : IsOpen N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    ∃ (B : W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ)
      (L : W1p0 volume Ω 2 →L[ℝ] ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧
      (∀ v w, B v w = ∫ x in N.domain,
        ⟪W1p.gradient (v : W1p volume Ω 2) x, W1p.gradient (w : W1p volume Ω 2) x⟫ *
          Real.exp (-U.U x / ε)) ∧
      (∀ v w, B v w = B w v) ∧
      (∀ v, a * ‖v‖ ^ 2 ≤ B v v ∧ B v v ≤ b * ‖v‖ ^ 2) ∧
      ∀ v, L v = -(∫ x in N.domain,
        ⟪gradient lifting x, W1p.gradient (v : W1p volume Ω 2) x⟫ *
          Real.exp (-U.U x / ε)) := by
  intro Ω lifting
  let H := W1p volume Ω 2
  let H₀ := W1p0 volume Ω 2
  obtain ⟨C, p, _, hp, hC, hsymm, a, b, ha, hb, hbound⟩ :=
    local_box_weighted_form_and_lifting N ε hN
  let i : H₀ →L[ℝ] H := (w1p0Submodule volume Ω 2).toSubmodule.subtypeL
  refine ⟨C.bilinearComp i i, -((C p).comp i), a, b, ha, hb, ?_, ?_, hbound, ?_⟩
  · intro v w
    exact hC (v : H) (w : H) .rfl .rfl
  · intro v w
    exact hsymm (v : H) (w : H)
  · intro v
    exact congrArg Neg.neg (hC p (v : H) hp .rfl)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The affine trace class has a unique stationary minimizer, with an exact energy gap. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_local_box_stationary_minimizer
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) :
    ∃ hN : IsOpen N.domain,
      let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
      let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
      ∃ w : W1p0 volume Ω 2,
        (∀ v : W1p0 volume Ω 2, (∫ x in N.domain,
          ⟪gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x,
            W1p.gradient (v : W1p volume Ω 2) x⟫ * Real.exp (-U.U x / ε)) = 0) ∧
        (∀ v : W1p0 volume Ω 2,
          gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
              (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x) -
            gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x)
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x) =
            gibbsEnergyOn U.U ε N.domain
              (fun x => W1p.gradient (v : W1p volume Ω 2) x -
                W1p.gradient (w : W1p volume Ω 2) x)
              (fun x => W1p.gradient (v : W1p volume Ω 2) x -
                W1p.gradient (w : W1p volume Ω 2) x)) ∧
        ∀ v : W1p0 volume Ω 2,
          gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x)
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x) ≤
            gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
              (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x) ∧
          (gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
              (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x) =
            gibbsEnergyOn U.U ε N.domain
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x)
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x) →
            v = w) := by
  classical
  have hN := (local_saddle_box_product_domain N).2.1
  refine ⟨hN, ?_⟩
  intro Ω lifting
  let H := W1p volume Ω 2
  let H₀ := W1p0 volume Ω 2
  obtain ⟨B, L, a, _, ha, _, hB, _, hbound, hL⟩ := local_box_energy_coercive N ε hN
  have hcoercive : IsCoercive B := ⟨a, ha, fun v => by
    simpa only [pow_two, mul_assoc] using (hbound v).1⟩
  obtain ⟨w, hw, _⟩ := Analytic.lax_milgram_existsUnique B hcoercive L
  obtain ⟨C, p, _, hp, hC, hsymm, _⟩ := local_box_weighted_form_and_lifting N ε hN
  have hCB (v t : H₀) : C (v : H) (t : H) = B v t :=
    (hC (v : H) (t : H) .rfl .rfl).trans (hB v t).symm
  have hCp (v : H₀) : C p (v : H) = -L v := by
    rw [hL, neg_neg]
    exact hC p (v : H) hp .rfl
  have hstation (v : H₀) : C (p + (w : H)) (v : H) = 0 := by
    rw [map_add, add_apply, hCp, hCB, hw, neg_add_cancel]
  have henergy (s t : H) {g k : Spectral.Point d → Spectral.Point d}
      (hg : W1p.gradient s =ᵐ[volume.restrict N.domain] g)
      (hk : W1p.gradient t =ᵐ[volume.restrict N.domain] k) :
      gibbsEnergyOn U.U ε N.domain g k = (ε : ℝ) * C s t := by
    simp only [gibbsEnergyOn_eq_integral_density _ U.smooth.continuous ε hN.measurableSet,
      hC s t hg hk, gibbsDensity]
  have hgrad (v : H₀) : W1p.gradient (p + (v : H))
      =ᵐ[volume.restrict N.domain]
        (fun x => gradient lifting x + W1p.gradient (v : H) x) := by
    filter_upwards [W1p.gradient_add_ae p (v : H), hp] with x hx hpx
    exact hx.trans (congrArg (· + W1p.gradient (v : H) x) hpx)
  have hgap (v : H₀) : C (p + (v : H)) (p + (v : H)) -
      C (p + (w : H)) (p + (w : H)) = B (v - w) (v - w) := by
    have hadd : p + (v : H) = p + (w : H) + (↑(v - w) : H) := by
      change p + (v : H) = p + (w : H) + ((v : H) - (w : H))
      abel
    rw [hadd, map_add C, add_apply,
      map_add (C (p + (w : H))), map_add (C (↑(v - w) : H)),
      hsymm (↑(v - w) : H) (p + (w : H)), hstation, add_zero, zero_add,
      add_sub_cancel_left, hCB]
  have hE (v : H₀) := henergy _ _ (hgrad v) (hgrad v)
  have hD (v : H₀) := henergy _ _
    (W1p.gradient_sub_ae (v : H) (w : H)) (W1p.gradient_sub_ae (v : H) (w : H))
  refine ⟨w, ?_, ?_, ?_⟩
  · intro v
    exact (hC _ (v : H) (hgrad w) .rfl).symm.trans (hstation v)
  · intro v
    rw [hE v, hE w, ← mul_sub, hgap, ← hCB]
    exact (hD v).symm
  · intro v
    rw [hE w, hE v]
    have hnon : 0 ≤ B (v - w) (v - w) :=
      (mul_nonneg ha.le (sq_nonneg _)).trans (hbound (v - w)).1
    have hgap' := hgap v
    constructor
    · exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hgap'.symm ▸ hnon)) ε.property.1.le
    · intro heq
      have hzero : B (v - w) (v - w) = 0 := by
        rw [← hgap', (mul_left_cancel₀ ε.property.1.ne' heq), sub_self]
      have hnorm : v - w = 0 := by
        by_contra hne
        exact (not_lt_of_ge ((hbound (v - w)).1.trans_eq hzero))
          (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hne)))
      exact sub_eq_zero.mp hnorm

/-- Clipping an affine variation preserves its trace class and cannot raise the Gibbs energy. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_clip_affine_variation
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) (hN : IsOpen N.domain) :
    let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
    let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
    ∀ w : W1p0 volume Ω 2,
      let f := fun x => lifting x + W1p.value (w : W1p volume Ω 2) x
      ∃ (v lo hi : W1p0 volume Ω 2),
        W1p.value (lo : W1p volume Ω 2) =ᵐ[volume.restrict N.domain]
            (fun x => max 0 (-f x)) ∧
        W1p.value (hi : W1p volume Ω 2) =ᵐ[volume.restrict N.domain]
            (fun x => max 0 (f x - 1)) ∧
        v = w + lo - hi ∧
        (fun x => lifting x + W1p.value (v : W1p volume Ω 2) x)
          =ᵐ[volume.restrict N.domain] (fun x => min 1 (max 0 (f x))) ∧
        (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
          =ᵐ[volume.restrict N.domain]
            ({x | f x ∈ Icc (0 : ℝ) 1}.indicator
              (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x)) ∧
        gibbsEnergyOn U.U ε N.domain
            (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
            (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x) ≤
          gibbsEnergyOn U.U ε N.domain
            (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x)
            (fun x => gradient lifting x + W1p.gradient (w : W1p volume Ω 2) x) := by
  classical
  intro Ω lifting w f
  let H := W1p volume Ω 2
  obtain ⟨_, p, hpv, hpg, _⟩ := local_box_weighted_form_and_lifting N ε hN
  let q : H := p + (w : H)
  let G := fun x => gradient lifting x + W1p.gradient (w : H) x
  have hqv : W1p.value q =ᵐ[volume.restrict N.domain] f := by
    filter_upwards [W1p.value_add_ae p (w : H), hpv] with x hx hpx
    exact hx.trans (congrArg (· + W1p.value (w : H) x) hpx)
  have hqg : W1p.gradient q =ᵐ[volume.restrict N.domain] G := by
    filter_upwards [W1p.gradient_add_ae p (w : H), hpg] with x hx hpx
    exact hx.trans (congrArg (· + W1p.gradient (w : H) x) hpx)
  have hupper : ∀ᵐ x ∂volume.restrict N.domain, W1p.value p x ≤ 1 := by
    filter_upwards [hpv] with x hx
    rw [hx]
    exact (N.bounds _).2
  have hlower : ∀ᵐ x ∂volume.restrict N.domain, W1p.value (-p) x ≤ 0 := by
    filter_upwards [W1p.value_neg_ae p, hpv] with x hx hpx
    rw [hx, Pi.neg_apply, hpx]
    exact neg_nonpos.mpr (N.bounds _).1
  have hqp : q - p ∈ w1p0Submodule volume Ω 2 := by
    rw [show q - p = (w : H) from add_sub_cancel_left _ _]
    exact w.property
  have hnqp : -q - -p ∈ w1p0Submodule volume Ω 2 := by
    rw [neg_sub_neg, ← neg_sub]
    exact (w1p0Submodule volume Ω 2).neg_mem hqp
  let lo : W1p0 volume Ω 2 := ⟨W1p.posPartAbove (by norm_num) (le_refl 0) (-q),
    W1p.posPartAbove_mem_w1p0Submodule_of_sub_mem (by norm_num) (le_refl 0) hnqp hlower⟩
  let hi : W1p0 volume Ω 2 := ⟨W1p.posPartAbove (by norm_num) zero_le_one q,
    W1p.posPartAbove_mem_w1p0Submodule_of_sub_mem (by norm_num) zero_le_one hqp hupper⟩
  let v := w + lo - hi
  have hlo : W1p.value (lo : H) =ᵐ[volume.restrict N.domain]
      (fun x => max 0 (-f x)) := by
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) (le_refl 0) (-q),
      W1p.value_neg_ae q, hqv] with x hx hn hqx
    simpa only [hn, Pi.neg_apply, hqx, sub_zero, max_comm] using hx
  have hhi : W1p.value (hi : H) =ᵐ[volume.restrict N.domain]
      (fun x => max 0 (f x - 1)) := by
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) zero_le_one q, hqv]
      with x hx hqx
    simpa only [hqx, max_comm] using hx
  have hlog : W1p.gradient (lo : H) =ᵐ[volume.restrict N.domain]
      (fun x => if f x < 0 then -G x else 0) := by
    filter_upwards [W1p.gradient_posPartAbove_ae (by norm_num) (le_refl 0) (-q),
      W1p.value_neg_ae q, W1p.gradient_neg_ae q, hqv, hqg]
      with x hx hnv hng hqx hgx
    simpa only [hnv, Pi.neg_apply, hqx, hng, hgx, indicator_apply, mem_ofPred_eq,
      neg_pos] using hx
  have hhig : W1p.gradient (hi : H) =ᵐ[volume.restrict N.domain]
      (fun x => if 1 < f x then G x else 0) := by
    filter_upwards [W1p.gradient_posPartAbove_ae (by norm_num) zero_le_one q, hqv, hqg]
      with x hx hqx hgx
    simpa only [hqx, hgx, indicator_apply, mem_ofPred_eq] using hx
  have hv : (fun x => lifting x + W1p.value (v : H) x)
      =ᵐ[volume.restrict N.domain] (fun x => min 1 (max 0 (f x))) := by
    filter_upwards [W1p.value_sub_ae ((w : H) + (lo : H)) (hi : H),
      W1p.value_add_ae (w : H) (lo : H), hlo, hhi] with x hs ha hl hh
    change lifting x + W1p.value ((w : H) + (lo : H) - (hi : H)) x = _
    rw [hs, Pi.sub_apply, ha, Pi.add_apply, hl, hh]
    rw [← add_sub_assoc, ← add_assoc]
    change f x + max 0 (-f x) - max 0 (f x - 1) = min 1 (max 0 (f x))
    rcases lt_or_ge (f x) 0 with h | h
    · rw [max_eq_right (neg_nonneg.mpr h.le),
        max_eq_left (sub_nonpos.mpr (h.le.trans zero_le_one)),
        max_eq_left h.le, min_eq_right zero_le_one, add_neg_cancel, sub_zero]
    · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h, add_zero]
      rcases le_or_gt (f x) 1 with h' | h'
      · rw [max_eq_left (sub_nonpos.mpr h'), min_eq_right h', sub_zero]
      · rw [max_eq_right (sub_nonneg.mpr h'.le), min_eq_left h'.le, sub_sub_cancel]
  have hvg : (fun x => gradient lifting x + W1p.gradient (v : H) x)
      =ᵐ[volume.restrict N.domain] ({x | f x ∈ Icc (0 : ℝ) 1}.indicator G) := by
    filter_upwards [W1p.gradient_sub_ae ((w : H) + (lo : H)) (hi : H),
      W1p.gradient_add_ae (w : H) (lo : H), hlog, hhig] with x hs ha hl hh
    change gradient lifting x + W1p.gradient ((w : H) + (lo : H) - (hi : H)) x = _
    rw [hs, Pi.sub_apply, ha, Pi.add_apply, hl, hh]
    rw [← add_sub_assoc, ← add_assoc]
    -- Both corrections use strict exterior inequalities, leaving the endpoints in the mask.
    rcases lt_or_ge (f x) 0 with h₀ | h₀
    · have hout : x ∉ {x | f x ∈ Icc (0 : ℝ) 1} := fun h => h₀.not_ge h.1
      rw [ite_eq_left h₀, ite_eq_right (h₀.trans zero_lt_one).not_gt,
        indicator_of_notMem hout, sub_zero]
      exact add_neg_cancel (G x)
    · rw [ite_eq_right h₀.not_gt, add_zero]
      rcases le_or_gt (f x) 1 with h₁ | h₁
      · have hin : x ∈ {x | f x ∈ Icc (0 : ℝ) 1} := ⟨h₀, h₁⟩
        rw [ite_eq_right h₁.not_gt, sub_zero, indicator_of_mem hin]
      · have hout : x ∉ {x | f x ∈ Icc (0 : ℝ) 1} := fun h => h₁.not_ge h.2
        rw [ite_eq_left h₁, indicator_of_notMem hout]
        exact sub_self (G x)
  refine ⟨v, lo, hi, hlo, hhi, rfl, hv, hvg, ?_⟩
  obtain ⟨_, _, _, _, _, hae, _, hLp, _⟩ := local_box_fixed_noise_weight_equivalence N ε
  have hG : MemLp G 2 ((gibbs U.U ε).restrict N.domain) :=
    (hLp G).2 ((Lp.memLp (W1p.gradient q)).ae_eq hqg)
  have hvgμ : (fun x => gradient lifting x + W1p.gradient (v : H) x)
      =ᵐ[(gibbs U.U ε).restrict N.domain] ({x | f x ∈ Icc (0 : ℝ) 1}.indicator G) :=
    (hae {x | gradient lifting x + W1p.gradient (v : H) x =
      ({x | f x ∈ Icc (0 : ℝ) 1}.indicator G) x}).2 hvg
  unfold gibbsEnergyOn
  apply mul_le_mul_of_nonneg_left _ ε.property.1.le
  simp only [real_inner_self_eq_norm_sq]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hG.integrable_norm_pow (p := 2) (by decide))
  filter_upwards [hvgμ] with x hx
  rw [hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self G x) 2

/-- Every attained local saddle minimizer lies between its prescribed boundary values. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_minimizer_mem_Icc
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) (q : Spectral.Point d → ℝ) (κ : ℝ)
    (hκ : IsLocalSaddleConductance N ε q κ) :
    (∀ᵐ x ∂(volume.restrict N.domain), q x ∈ Icc (0 : ℝ) 1) ∧
      ∀ᵐ x ∂((EyringKramer.Multiwell.gibbs U.U ε).restrict N.domain),
        q x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hN, w, hq, hκw, hmin⟩ := hκ
  let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
  let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
  let E (v : W1p0 volume Ω 2) := gibbsEnergyOn U.U ε N.domain
    (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
    (fun x => gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x)
  have hE (v : W1p0 volume Ω 2) : E v = (ε : ℝ) * ∫ x in N.domain,
      ‖gradient lifting x + W1p.gradient (v : W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-U.U x / ε) := by
    dsimp only [E]
    simp only [gibbsEnergyOn_eq_integral_density _ U.smooth.continuous ε
      hN.measurableSet, real_inner_self_eq_norm_sq, gibbsDensity]
  have hwmin (v : W1p0 volume Ω 2) : E w ≤ E v := by
    calc
      E w = κ := (hE w).trans hκw.symm
      _ ≤ E v := (hmin v).trans_eq (hE v).symm
  obtain ⟨_, u, _, _, hu⟩ := exists_local_box_stationary_minimizer N ε
  have hwu : w = u := (hu w).2 (le_antisymm (hwmin u) (hu w).1)
  obtain ⟨v, _, _, _, _, _, hclip, _, henergy⟩ :=
    local_box_clip_affine_variation N ε hN w
  have hvu : v = u := (hu v).2
    (le_antisymm (henergy.trans (hwmin u)) (hu v).1)
  have hvw : v = w := hvu.trans hwu.symm
  have hrange : ∀ᵐ x ∂volume.restrict N.domain, q x ∈ Icc (0 : ℝ) 1 := by
    rw [hvw] at hclip
    filter_upwards [hq, hclip] with x hx hc
    rw [hx, hc]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨_, _, _, _, _, hae, _⟩ := local_box_fixed_noise_weight_equivalence N ε
  exact ⟨hrange, (hae {x | q x ∈ Icc (0 : ℝ) 1}).2 hrange⟩

/-- The two prescribed end values force the attained conductance to be positive. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.local_box_conductance_pos
    {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) (ε : Spectral.Noise) (q : Spectral.Point d → ℝ) (κ : ℝ)
    (hκ : IsLocalSaddleConductance N ε q κ) : 0 < κ := by
  obtain ⟨hN, w, _, hκw, hmin⟩ := hκ
  let Ω : TopologicalSpace.Opens (Spectral.Point d) := ⟨N.domain, hN⟩
  let H := W1p volume Ω 2
  let lifting := fun x => N.p (⟪x - z.val, (saddleGeometry z).1⟫)
  let G (v : W1p0 volume Ω 2) := fun x => gradient lifting x + W1p.gradient (v : H) x
  let E (v : W1p0 volume Ω 2) := gibbsEnergyOn U.U ε N.domain (G v) (G v)
  have hE (v : W1p0 volume Ω 2) : E v = (ε : ℝ) * ∫ x in N.domain,
      ‖G v x‖ ^ 2 * Real.exp (-U.U x / ε) := by
    dsimp only [E]
    simp only [gibbsEnergyOn_eq_integral_density _ U.smooth.continuous ε
      hN.measurableSet, real_inner_self_eq_norm_sq, gibbsDensity]
  obtain ⟨_, v, _, _, hv⟩ := exists_local_box_stationary_minimizer N ε
  have hκE : E w = κ := (hE w).trans hκw.symm
  have hwv : w = v := (hv w).2
    (le_antisymm (hκE.trans_le ((hmin v).trans_eq (hE v).symm)) (hv w).1)
  subst w
  obtain ⟨_, p, hpv, hpg, _⟩ := local_box_weighted_form_and_lifting N ε hN
  let u := p + (v : H)
  have huv : W1p.value u =ᵐ[volume.restrict N.domain]
      (fun x => lifting x + W1p.value (v : H) x) := by
    filter_upwards [W1p.value_add_ae p (v : H), hpv] with x hx hpx
    exact hx.trans (congrArg (· + W1p.value (v : H) x) hpx)
  have hug : W1p.gradient u =ᵐ[volume.restrict N.domain] G v := by
    filter_upwards [W1p.gradient_add_ae p (v : H), hpg] with x hx hpx
    exact hx.trans (congrArg (· + W1p.gradient (v : H) x) hpx)
  have hLp := (Lp.memLp (W1p.gradient u)).ae_eq hug
  obtain ⟨_, _, _, _, _, _, I, hI, _⟩ := local_saddle_box_product_domain N
  obtain ⟨_, _, _, _, _, _, htrace⟩ := local_box_affine_end_face_values N hN I hI
  have hpos : 0 < ∫ x in N.domain, ‖G v x‖ ^ 2 := by
    refine lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro hzero
    have hsq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖G v x‖)
      (hLp.integrable_norm_pow (p := 2) (by decide))).mp hzero.symm
    have hgzero : G v =ᵐ[volume.restrict N.domain] 0 := by
      filter_upwards [hsq] with x hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact (htrace u v huv).2.2
      (local_box_value_ae_const_of_gradient_zero N hN u (hug.trans hgzero))
  obtain ⟨a, _, ha, _, _, _, _, _, _, hlower, _⟩ :=
    local_box_fixed_noise_weight_equivalence N ε
  rw [← hκE]
  dsimp only [E, gibbsEnergyOn]
  simp only [real_inner_self_eq_norm_sq]
  exact mul_pos ε.property.1 ((mul_pos ha hpos).trans_le (hlower (G v) hLp).1)

end EyringKramer.Multiwell.Hierarchy
