/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Perturbation.OrderedEigenvalue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import EyringKramer.Multiwell.Spectral.Perturbation.AnalyticImplicit
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Spectrum

/-! # Analytic eigenpairs from the adjugate

The characteristic determinant gives the simple analytic root. Applying the adjugate
to a fixed base eigenvector gives a branch with an explicit initial value.
-/

public section

open Set Filter Matrix
open scoped Matrix.Norms.Elementwise Topology ContDiff

namespace EyringKramer.Multiwell.Spectral.Perturbation

private theorem analyticAt_adjugate_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {x : ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) x) (v : I → ℝ) :
    AnalyticAt ℝ (fun t => (M t).adjugate *ᵥ v) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    ((ContDiffAt.matrix_adjugate (n := ω)
      (fun a b => (hM a b).contDiffAt) i j).analyticAt).mul analyticAt_const

private theorem adjugate_mulVec_orderedEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (hB : B.IsSymm) (k : Fin (Fintype.card I))
    (v : I → ℝ) (hv : B *ᵥ v = orderedEigenvalue B hB k • v) :
    (B - orderedEigenvalue B hB k • (1 : Matrix I I ℝ)).adjugate *ᵥ v =
      (∏ j ∈ Finset.univ.erase k,
        (orderedEigenvalue B hB j - orderedEigenvalue B hB k)) • v := by
  let h := Matrix.isHermitian_iff_isSymm.mpr hB
  let e : Fin (Fintype.card I) ≃ I :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  have he (j : Fin (Fintype.card I)) : h.eigenvalues (e j) = orderedEigenvalue B hB j := by
    simp only [e, Equiv.trans_apply, Fin.revPerm_apply, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply, orderedEigenvalue]
  have hv' : B *ᵥ v = h.eigenvalues (e k) • v := by
    rw [he]
    exact hv
  have hadj := h.adjugate_scalar_sub_mulVec_eq_prod_smul hv'
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hadj
  have hscalar : Matrix.scalar I (h.eigenvalues (e k)) =
      h.eigenvalues (e k) • (1 : Matrix I I ℝ) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hneg : B - Matrix.scalar I (h.eigenvalues (e k)) =
      (-1 : ℝ) • (Matrix.scalar I (h.eigenvalues (e k)) - B) := by
    simp only [neg_smul, one_smul, neg_sub]
  have hsign : (B - Matrix.scalar I (h.eigenvalues (e k))).adjugate *ᵥ v =
      (∏ i ∈ Finset.univ.erase (e k), (h.eigenvalues i - h.eigenvalues (e k))) • v := by
    rw [hneg, Matrix.adjugate_smul, Matrix.smul_mulVec, hadj, smul_smul]
    congr 1
    have hp := Finset.prod_neg (s := Finset.univ.erase (e k))
      (fun i => h.eigenvalues (e k) - h.eigenvalues i)
    simpa only [neg_sub, Finset.card_erase_of_mem (Finset.mem_univ (e k)),
      Finset.card_univ] using hp.symm
  have hm : (Finset.univ.erase k).map e.toEmbedding = Finset.univ.erase (e k) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]
    rfl
  rw [hscalar, he] at hsign
  rw [hsign, ← hm, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, he]

/-- A simple eigenvalue extends analytically with a nonzero adjugate eigenvector.
Symmetry is used at zero to compute the characteristic product and the initial vector. -/
theorem analytic_adjugate_eigenpair {I : Type*} [Fintype I] [DecidableEq I]
    (_hI : 2 ≤ Fintype.card I) (A : ℝ → Matrix I I ℝ) (r : ℝ) (hr : 0 < r)
    (hanalytic : AnalyticOnNhd ℝ A (Ioo (-r) r))
    (_hsym : ∀ t : ℝ, |t| < r → (A t).IsSymm) (hzero : (A 0).IsSymm)
    (k : Fin (Fintype.card I))
    (hsimple : ∀ j, Perturbation.orderedEigenvalue (A 0) (hzero) j =
      Perturbation.orderedEigenvalue (A 0) (hzero) k → j = k)
    (u₀ : I → ℝ) (hu₀ : u₀ ≠ 0)
    (heigen : A 0 *ᵥ u₀ = Perturbation.orderedEigenvalue (A 0) (hzero) k • u₀) :
    let ell₀ := Perturbation.orderedEigenvalue (A 0) (hzero) k
    let c := ∏ j ∈ Finset.univ.erase k,
      (Perturbation.orderedEigenvalue (A 0) (hzero) j - ell₀)
    deriv (fun z => (z • (1 : Matrix I I ℝ) - A 0).det) ell₀ ≠ 0 ∧ c ≠ 0 ∧
      ∃ δ η : ℝ, 0 < δ ∧ δ < r ∧ 0 < η ∧ ∃ ell : ℝ → ℝ,
        let u := fun t => (A t - ell t • (1 : Matrix I I ℝ)).adjugate *ᵥ u₀
        AnalyticOnNhd ℝ ell (Ioo (-δ) δ) ∧ ell 0 = ell₀ ∧
          AnalyticOnNhd ℝ u (Ioo (-δ) δ) ∧ u 0 = c • u₀ ∧
          ∀ t : ℝ, |t| < δ →
            (ell t • (1 : Matrix I I ℝ) - A t).det = 0 ∧
            A t *ᵥ u t = ell t • u t ∧ u t ≠ 0 ∧ |ell t - ell₀| < η ∧
            ∀ z : ℝ, |z - ell₀| < η →
              ((z • (1 : Matrix I I ℝ) - A t).det = 0 ↔ z = ell t) := by
  intro ell₀ c
  let ev := Perturbation.orderedEigenvalue (A 0) hzero
  let F : ℝ × ℝ → ℝ := fun p => (p.2 • (1 : Matrix I I ℝ) - A p.1).det
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hsimple j heq)
  let h := Matrix.isHermitian_iff_isSymm.mpr hzero
  let e : Fin (Fintype.card I) ≃ I :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  have hscalar (z : ℝ) : Matrix.scalar I z = z • (1 : Matrix I I ℝ) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  let g : ℝ → ℝ := fun z => ∏ j ∈ Finset.univ.erase k, (z - ev j)
  have hfactor (z : ℝ) : F (0, z) = (z - ell₀) * g z := by
    change (z • (1 : Matrix I I ℝ) - A 0).det = _
    rw [← hscalar, ← Matrix.eval_charpoly, h.charpoly_eq, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      RCLike.ofReal_real_eq_id, id_eq]
    rw [← e.prod_comp (fun i => z - h.eigenvalues i)]
    change (∏ j, (z - h.eigenvalues (e j))) = _
    have he (j : Fin (Fintype.card I)) : h.eigenvalues (e j) = ev j := by
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, Matrix.IsHermitian.eigenvalues,
        Equiv.symm_apply_apply, ev, orderedEigenvalue]
    simp_rw [he]
    exact (Finset.mul_prod_erase Finset.univ (fun j => z - ev j) (Finset.mem_univ k)).symm
  have hF0 : F (0, ell₀) = 0 := by rw [hfactor, sub_self, zero_mul]
  have hg : AnalyticAt ℝ g ell₀ :=
    Finset.analyticAt_fun_prod _ fun j _ => analyticAt_id.sub analyticAt_const
  have hderiv : deriv (fun z => F (0, z)) ell₀ ≠ 0 := by
    have hg₀ : g ell₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hsimple j heq.symm)
    have hline := (hasDerivAt_id' (x := ell₀)).sub_const ell₀
    rw [show (fun z => F (0, z)) = (fun z => (z - ell₀) * g z) from funext hfactor]
    change deriv ((fun z => z - ell₀) * g) ell₀ ≠ 0
    rw [(hline.mul hg.differentiableAt.hasDerivAt).deriv, sub_self, zero_mul, one_mul, add_zero]
    exact hg₀
  refine ⟨hderiv, hc, ?_⟩
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := abs_lt.mp (by simpa only [abs_zero] using hr)
  have hA0 := hanalytic 0 h0r
  have hF : AnalyticAt ℝ F (0, ell₀) := by
    apply ContDiffAt.analyticAt
    apply ContDiffAt.matrix_det (n := ω)
    intro i j
    apply AnalyticAt.contDiffAt
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hfst : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (0, ell₀) := analyticAt_fst
    exact (analyticAt_snd.mul analyticAt_const).sub
      ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA0 i) j).comp_of_eq hfst rfl)
  obtain ⟨d, η, hd, hη, ell, hell, hell0, hroot⟩ :=
    Perturbation.analytic_implicit_root F ell₀ hF hF0 hderiv
  let u := fun t => (A t - ell t • (1 : Matrix I I ℝ)).adjugate *ᵥ u₀
  have hu {t : ℝ} (ht : t ∈ Ioo (-r) r) (het : AnalyticAt ℝ ell t) :
      AnalyticAt ℝ u t := by
    apply analyticAt_adjugate_mulVec
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hanalytic t ht) i) j).sub
      (het.mul analyticAt_const)
  have hu0 : u 0 = c • u₀ := by
    dsimp only [u]
    rw [hell0]
    exact adjugate_mulVec_orderedEigenvalue (A 0) hzero k u₀ heigen
  have hu0ne : u 0 ≠ 0 := hu0.symm ▸ smul_ne_zero hc hu₀
  have hune : ∀ᶠ t in 𝓝 (0 : ℝ), u t ≠ 0 :=
    (hu h0r (hell 0 (abs_lt.mp (by simpa only [abs_zero] using hd)))).continuousAt.eventually_ne
      hu0ne
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp hune
  let δ := min (r / 2) (min d s)
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min hd hs)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hellδ : AnalyticOnNhd ℝ ell (Ioo (-δ) δ) := by
    intro t ht
    exact hell t (abs_lt.mp ((abs_lt.mpr ht).trans_le hδd))
  refine ⟨δ, η, hδ, hδr, hη, ell, hellδ, hell0, ?_, hu0, ?_⟩
  · intro t ht
    exact hu (abs_lt.mp ((abs_lt.mpr ht).trans hδr)) (hellδ t ht)
  · intro t ht
    obtain ⟨hclose, hdet, hunique⟩ := hroot t (ht.trans_le hδd)
    have htball : t ∈ Metric.ball 0 s := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht.trans_le hδs
    change (ell t • (1 : Matrix I I ℝ) - A t).det = 0 at hdet
    have hdet' : (A t - ell t • (1 : Matrix I I ℝ)).det = 0 := by
      rw [← neg_sub, Matrix.det_neg, hdet, mul_zero]
    have heq : A t *ᵥ u t = ell t • u t := by
      have hkill : (A t - ell t • (1 : Matrix I I ℝ)) *ᵥ u t = 0 := by
        change (A t - ell t • (1 : Matrix I I ℝ)) *ᵥ
          ((A t - ell t • (1 : Matrix I I ℝ)).adjugate *ᵥ u₀) = 0
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet', zero_smul, Matrix.zero_mulVec]
      exact sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hkill)
    exact ⟨hdet, heq, hball htball, hclose, hunique⟩

end EyringKramer.Multiwell.Spectral.Perturbation

end
