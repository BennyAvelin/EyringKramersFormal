/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.GoodPoint
import EyringKramer.Localization.LocalEquation
import EyringKramer.Localization.LogNormalization
import EyringKramer.Localization.WeakEstimates
import EyringKramer.Passage.DescendingFieldConstruction
import EyringKramer.Passage.Wells
import EyringKramer.Poisson.Regularity
import EyringKramer.Poisson.Variational
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Harnack on rescaled interior well balls
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Laplacian RealInnerProductSpace

namespace EyringKramer.Localization

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- A classical drift equation yields the local weak equation with the classical gradient. -/
private theorem isWeakDriftSolution_of_contDiffOn {W : Opens 𝓔}
    {b : 𝓔 → 𝓔} {f u : 𝓔 → ℝ} (hb : ContinuousOn b W) (hu : ContDiffOn ℝ 2 u W)
    (heq : ∀ x ∈ W, -(Δ u x) + ⟪b x, gradient u x⟫ = f x) :
    IsWeakDriftSolution W b f u (gradient u) := by
  have hg : ContDiffOn ℝ 1 (gradient u) W := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
    exact (InnerProductSpace.toDual ℝ 𝓔).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen W.isOpen (by norm_num))
  refine ⟨⟨hasWeakFDerivOn_gradient_of_contDiffOn (hu.of_le one_le_two), ?_⟩, ?_⟩
  · intro K hK hKW
    exact ⟨(hu.continuousOn.mono hKW).memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2,
      (hg.continuousOn.mono hKW).memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2⟩
  · intro φ hφ hc hts
    let ψ : 𝓓(W, ℝ) := ⟨φ, hφ, hc, hts⟩
    have hdiv : HasWeakDivergenceOn volume W (gradient u) (Δ u) := by
      convert hg.hasWeakDivergenceOn (μ := volume) using 1
      funext x
      rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
        iteratedGradientChain_zero]
    have hint : LocallyIntegrableOn (fun x => ⟪b x, gradient u x⟫) W volume :=
      (hb.inner hg.continuousOn).locallyIntegrableOn W.isOpen.measurableSet
    refine (hdiv.setIntegral_inner_gradient_add_setIntegral_mul_eq hint ψ).trans ?_
    apply setIntegral_congr_fun W.isOpen.measurableSet
    intro x hx
    change (⟪b x, gradient u x⟫ - Δ u x) * φ x = f x * φ x
    rw [← neg_add_eq_sub, heq x hx]

/-- On a rescaled interior well ball, the normalized Poisson solution satisfies the Harnack
inequality with a constant depending only on the dimension and the drift bound. -/
theorem bounded_drift_harnack (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (V : EKPotential d) (Tm : Terminals V) (h₀ : ℝ) (_hh₀ : h₀ < V.U V.z)
      (ε : Ioc (0 : ℝ) 1) (T : C(𝓔, ℝ)) (g : 𝓔 → 𝓔)
      (_hT : IsWeakPoissonSolution Tm ε T g)
      (δ : ℝ) (_hδ : 0 < δ) (x₀ : 𝓔),
      Metric.ball x₀ (4 * (ε : ℝ)) ⊆ wellSublevel V h₀ →
      (∀ y ∈ Metric.ball (0 : 𝓔) 4, ‖gradient V.U (x₀ + (ε : ℝ) • y)‖ ≤ M) →
      ∀ x ∈ Metric.ball (0 : 𝓔) 1, ∀ y ∈ Metric.ball (0 : 𝓔) 1,
        normalizedPoisson (wellSublevel V h₀) T δ (x₀ + (ε : ℝ) • x) ≤
          C * (normalizedPoisson (wellSublevel V h₀) T δ (x₀ + (ε : ℝ) • y) +
            (ε : ℝ) / poissonLogScale (wellSublevel V h₀) T δ) := by
  by_cases hd : 1 ≤ d
  swap
  · have hd0 : d = 0 := by omega
    subst d
    refine ⟨1, zero_lt_one, fun V => ?_⟩
    exact (V.isEKPotential.mA_ne_mB (Subsingleton.elim _ _)).elim
  obtain ⟨p, hp, L, hL, hHarnack⟩ := weak_drift_weak_harnack hd M hM
  obtain ⟨A, hA, hUpper⟩ := weak_drift_local_upper hd p M hp hM
  refine ⟨A * (L + 1), mul_pos hA (add_pos hL zero_lt_one), ?_⟩
  intro V Tm h₀ hh₀ ε T g hT δ hδ x₀ hball hbound
  let Q := wellSublevel V h₀
  let W : Opens 𝓔 := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩
  let a : 𝓔 → 𝓔 := fun x => x₀ + (ε : ℝ) • x
  let k := poissonLogScale Q T δ
  let F := (ε : ℝ) / k
  let u := fun x => normalizedPoisson Q T δ (a x)
  let b := fun x => gradient V.U (a x)
  have hk : 0 < k := Real.exp_pos _
  have hF : 0 ≤ F := (div_pos (noise_pos ε) hk).le
  have ha : ContDiff ℝ 2 a := by unfold a; fun_prop
  obtain ⟨S, hST, _, hS⟩ := Poisson.weak_poisson_classical_representative V Tm ε T g hT
  have hST' : S = T := DFunLike.coe_injective
    ((S.continuous.ae_eq_iff_eq volume T.continuous).1 hST)
  rw [hST'] at hS
  obtain ⟨_, _, hTdiff, hTeq, hTnonneg⟩ := (isNonnegPoissonSolution_iff Tm ε T).1 hS
  have hQwell : Q ⊆ wellA V := connectedComponentIn_mono _ (fun x hx => hx.trans hh₀)
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  obtain ⟨_, _, _, _, _, hsep⟩ := hX.wells_eq_flowBasins
  have haB : MapsTo a W Tm.Bᶜ := by
    intro x hx hxB
    have hxQ : a x ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm,
        show a x - x₀ = (ε : ℝ) • x from add_sub_cancel_left ..,
        norm_smul, Real.norm_eq_abs, abs_of_pos (noise_pos ε), mul_comm 4]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) (noise_pos ε))
    exact Set.disjoint_left.mp hsep (hQwell hxQ) (Tm.subset_wellB hxB)
  let G : 𝓔 → ℝ := (T : 𝓔 → ℝ) + fun _ => δ
  let N : 𝓔 → ℝ := k⁻¹ • G
  have huN : u = N ∘ a := funext fun _ => div_eq_inv_mul _ _
  have hN : ContDiffOn ℝ 2 N Tm.Bᶜ := by
    change ContDiffOn ℝ 2 (fun z => k⁻¹ • (T z + δ)) Tm.Bᶜ
    exact (hTdiff.add contDiffOn_const).const_smul k⁻¹
  have hu : ContDiffOn ℝ 2 u W := huN ▸ hN.comp ha.contDiffOn haB
  have hucont : Continuous u := T.continuous.comp ha.continuous |>.add continuous_const
    |>.div_const k
  have hb : Continuous b :=
    (V.isEKPotential.smooth.continuous_gradient (by simp)).comp ha.continuous
  have hu0 (x : 𝓔) : 0 ≤ u x := div_nonneg (add_nonneg (hTnonneg _) hδ.le) hk.le
  have hweak : IsWeakDriftSolution W b (fun _ => F) u (gradient u) := by
    apply isWeakDriftSolution_of_contDiffOn hb.continuousOn hu
    intro y hy
    obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
    have hBclosed : IsClosed Tm.B := hB ▸ isClosed_closure
    have ht := hTdiff.contDiffAt (hBclosed.isOpen_compl.mem_nhds (haB hy))
    exact normalizedPoisson_rescaled_eq V ε Q T δ x₀ y ht (hTeq _ (haB hy))
  have hbnd : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : 𝓔) 4), ‖b z‖ ≤ M :=
    ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hbound
  have hfnd : ∀ᵐ _z ∂volume.restrict (Metric.ball (0 : 𝓔) 4), |F| ≤ F :=
    ae_of_all _ fun _ => (abs_of_nonneg hF).le
  have hup := (hUpper b (fun _ => F) u (gradient u) F hF hb.aestronglyMeasurable
    hbnd aestronglyMeasurable_const hfnd hweak).2
  have hlow := (hHarnack b (fun _ => F) u (gradient u) F hF hb.aestronglyMeasurable
    hbnd aestronglyMeasurable_const hfnd hweak (ae_of_all _ hu0)).2
  simp only [max_eq_left (hu0 _)] at hup
  -- Continuity turns both almost-everywhere bounds into inequalities on the open unit ball.
  let μ₁ := volume.restrict (Metric.ball (0 : 𝓔) 1)
  have hinf : ∀ᵐ z ∂μ₁, essInf u μ₁ ≤ u z :=
    ae_essInf_le (Filter.isBoundedUnder_of_eventually_ge (ae_of_all μ₁ hu0))
  intro x hx y hy
  have hxup := ContinuousOn.le_of_ae_le Metric.isOpen_ball hucont.continuousOn
    continuousOn_const hup x hx
  have hylow := ContinuousOn.le_of_ae_le Metric.isOpen_ball continuousOn_const
    hucont.continuousOn hinf y hy
  change u x ≤ A * (L + 1) * (u y + F)
  calc
    u x ≤ A * ((eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 2))).toReal +
        F) := hxup
    _ ≤ A * (L * (u y + F) + F) := by
      gcongr
      exact hlow.trans (mul_le_mul_of_nonneg_left (add_le_add hylow le_rfl) hL.le)
    _ ≤ A * (L + 1) * (u y + F) := by
      rw [mul_assoc, add_mul, one_mul]
      gcongr
      exact le_add_of_nonneg_left (hu0 y)

/-- Harnack and a point with controlled logarithm give a uniform bound for the normalized Poisson
solution throughout the fixed interior neighborhood. -/
theorem normalized_poisson_uniform_bound (V : EKPotential d) (Tm : Terminals V)
    (K : Set 𝓔) (hK : IsCompact K) (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : 𝓔, V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) (W : Set 𝓔) (hW : IsOpen W) (hKW : K ⊆ W)
    (hWQ : closure W ⊆ wellSublevel V h₀) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(𝓔, ℝ))
      (g : 𝓔 → 𝓔) (_hT : IsWeakPoissonSolution Tm ε T g), (ε : ℝ) ≤ ε₀ →
      ∀ δ > 0, ∀ x ∈ W, normalizedPoisson (wellSublevel V h₀) T δ x ≤ C := by
  obtain ⟨M, hM, hrescale⟩ := normalized_poisson_rescaled_equation V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨η, hη, hballs⟩ := hrescale W hW hKW hWQ
  obtain ⟨H, hH, hharnack⟩ := bounded_drift_harnack (d := d) M hM.le
  obtain ⟨_, _, θ, hθ, hgood⟩ := normalized_poisson_good_point V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ W hW hKW hWQ
  obtain ⟨A, hA, hnorm⟩ := poisson_log_normalization V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ
  refine ⟨H * (Real.exp 1 + A), mul_pos hH (add_pos (Real.exp_pos _) hA),
    min η θ, lt_min hη hθ, ?_⟩
  intro ε T g hT hε δ hδ x hx
  have hεpos := noise_pos ε
  have hh₀ : h₀ < V.U V.z :=
    hlevels.1.trans (hlevels.2.1.trans (hlevels.2.2.1.trans hlevels.2.2.2))
  obtain ⟨hball, hbound⟩ := hballs ε T g hT (hε.trans (min_le_left _ _)) δ hδ x hx
  obtain ⟨z, hz, hzlog⟩ :=
    (hgood ε T g hT (hε.trans (min_le_right _ _)) δ hδ x hx).2
  have hzvalue : normalizedPoisson (wellSublevel V h₀) T δ z ≤ Real.exp 1 :=
    Real.le_exp_of_log_le ((le_abs_self _).trans hzlog)
  let y : 𝓔 := (ε : ℝ)⁻¹ • (z - x)
  have hy : y ∈ Metric.ball (0 : 𝓔) 1 := by
    rw [mem_ball_zero_iff]
    exact (norm_inv_smul_lt_one_iff hεpos).2 (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz)
  have hxy : x + (ε : ℝ) • y = z := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ hεpos.ne', one_smul, add_sub_cancel]
  have hlocal := hharnack V Tm h₀ hh₀ ε T g hT δ hδ x hball
    (fun w hw => (hbound w (mem_ball_zero_iff.mp hw)).1)
    0 (Metric.mem_ball_self zero_lt_one) y hy
  simp only [smul_zero, add_zero, hxy] at hlocal
  have hexp : Real.exp (-(b₁ - h₀) / (ε : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr hlevels.1.le)) hεpos.le)
  have hinv : (poissonLogScale (wellSublevel V h₀) T δ)⁻¹ ≤ A := by
    calc
      _ ≤ A * (ε : ℝ) * Real.exp (-(b₁ - h₀) / (ε : ℝ)) :=
        (hnorm ε T g hT δ hδ).2
      _ ≤ A * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left ε.property.2 hA.le) hexp (Real.exp_nonneg _)
        (mul_nonneg hA.le zero_le_one)
      _ = A := by rw [mul_one, mul_one]
  have hforcing : (ε : ℝ) / poissonLogScale (wellSublevel V h₀) T δ ≤ A := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ 1 * A := mul_le_mul ε.property.2 hinv
        (inv_nonneg.mpr (Real.exp_pos _).le) zero_le_one
      _ = A := one_mul _
  exact hlocal.trans
    (mul_le_mul_of_nonneg_left (add_le_add hzvalue hforcing) hH.le)

private theorem sq_sub_one_le_mul_abs_log {u H : ℝ} (hu : 0 < u) (hH : 0 < H)
    (hbound : u ≤ H) : (u - 1) ^ 2 ≤ (H + 1) ^ 2 * |Real.log u| := by
  have habs : |u - 1| ≤ H + 1 := abs_le.mpr ⟨by linarith only [hu, hH],
    by linarith only [hbound]⟩
  have hlog : |u - 1| ≤ (H + 1) * |Real.log u| := by
    by_cases h : 1 ≤ u
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      calc
        u - 1 ≤ u * Real.log u := Real.self_sub_one_le_mul_log hu.le
        _ ≤ (H + 1) * |Real.log u| := mul_le_mul
          (hbound.trans (le_add_of_nonneg_right zero_le_one)) (le_abs_self _)
          (Real.log_nonneg h) (by positivity)
    · have hle : u ≤ 1 := (lt_of_not_ge h).le
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      calc
        -(u - 1) ≤ -Real.log u := neg_le_neg (Real.log_le_sub_one_of_pos hu)
        _ ≤ |Real.log u| := neg_le_abs _
        _ ≤ (H + 1) * |Real.log u| :=
          le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hH])
  calc
    (u - 1) ^ 2 = |u - 1| * |u - 1| := by rw [← sq_abs, pow_two]
    _ ≤ (H + 1) * ((H + 1) * |Real.log u|) :=
      mul_le_mul habs hlog (abs_nonneg _) (by positivity)
    _ = (H + 1) ^ 2 * |Real.log u| := by ring

/-- The uniform upper bound converts logarithmic L¹ control into L² closeness to one. -/
theorem normalized_poisson_l2_closeness (V : EKPotential d) (Tm : Terminals V)
    (K : Set 𝓔) (hK : IsCompact K) (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : 𝓔, V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) (W : Set 𝓔) (hW : IsOpen W) (hKW : K ⊆ W)
    (hWQ : closure W ⊆ wellSublevel V h₀) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(𝓔, ℝ))
      (g : 𝓔 → 𝓔) (_hT : IsWeakPoissonSolution Tm ε T g), (ε : ℝ) ≤ ε₀ →
      ∀ δ > 0, MemLp (fun x => normalizedPoisson (wellSublevel V h₀) T δ x - 1) 2
          (volume.restrict W) ∧
        (eLpNorm (fun x => normalizedPoisson (wellSublevel V h₀) T δ x - 1) 2
          (volume.restrict W)).toReal ≤
            C * Real.exp (-(b₁ - h₀) / (4 * (ε : ℝ))) := by
  let Q := wellSublevel V h₀
  obtain ⟨H, hH, η, hη, hbound⟩ := normalized_poisson_uniform_bound V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ W hW hKW hWQ
  obtain ⟨A, hA, hnorm⟩ := poisson_log_normalization V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨⟨θ, hθ⟩, hcutoff⟩ := exists_flatness_cutoff V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨_, hcompact, _, hone, _⟩ := hcutoff θ hθ
  have hQcompact : IsCompact (closure Q) :=
    isCompact_closure_wellSublevel V hcompact hone
  have hWcompact : IsCompact (closure W) :=
    hQcompact.of_isClosed_subset isClosed_closure (hWQ.trans subset_closure)
  refine ⟨Real.sqrt ((H + 1) ^ 2 * A), Real.sqrt_pos.mpr (by positivity), η, hη, ?_⟩
  intro ε T g hT hε δ hδ
  have hTnonneg : ∀ x, 0 ≤ T x :=
    (Continuous.ae_le_iff_le volume continuous_const T.continuous).mp
      ((ae_gibbs_iff V ε).mp (Poisson.weak_poisson_nonneg V Tm ε T g hT))
  have hden (x : 𝓔) : 0 < T x + δ := add_pos_of_nonneg_of_pos (hTnonneg x) hδ
  let F := normalizedPoisson Q T δ
  have hF : Continuous F := (T.continuous.add continuous_const).div_const _
  have hFpos (x : 𝓔) : 0 < F x := div_pos (hden x) (Real.exp_pos _)
  have hlog (x : 𝓔) : Real.log (F x) =
      poissonLog T δ x - Real.log (poissonLogScale Q T δ) :=
    Real.log_div (hden x).ne' (Real.exp_pos _).ne'
  have hlogcont : Continuous (fun x => |Real.log (F x)|) :=
    (hF.log (fun x => (hFpos x).ne')).abs
  have hlogint : IntegrableOn (fun x => |Real.log (F x)|) Q :=
    (hlogcont.continuousOn.integrableOn_compact hQcompact).mono_set subset_closure
  have hFW : MemLp (fun x => F x - 1) 2 (volume.restrict W) :=
    (hF.sub continuous_const).continuousOn.memLp_restrict_of_subset_isCompact
      hWcompact hW.measurableSet subset_closure 2
  refine ⟨hFW, ?_⟩
  have hI : (∫ x in W, (F x - 1) ^ 2) ≤
      (H + 1) ^ 2 * A * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) := by
    calc
      (∫ x in W, (F x - 1) ^ 2) ≤ ∫ x in W, (H + 1) ^ 2 * |Real.log (F x)| :=
        integral_mono_ae hFW.integrable_sq
          ((hlogint.mono_set (subset_closure.trans hWQ)).const_mul _)
          (ae_restrict_of_forall_mem hW.measurableSet fun x hx =>
            sq_sub_one_le_mul_abs_log (hFpos x) hH (hbound ε T g hT hε δ hδ x hx))
      _ = (H + 1) ^ 2 * ∫ x in W, |Real.log (F x)| := integral_const_mul _ _
      _ ≤ (H + 1) ^ 2 * ∫ x in Q, |Real.log (F x)| := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact integral_mono_measure (Measure.restrict_mono (subset_closure.trans hWQ) le_rfl)
          (Filter.Eventually.of_forall fun x => abs_nonneg _) hlogint
      _ ≤ (H + 1) ^ 2 * (A * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [hlog] using (hnorm ε T g hT δ hδ).1
      _ = _ := (mul_assoc _ _ _).symm
  have hroot : Real.sqrt (Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ)))) =
      Real.exp (-(b₁ - h₀) / (4 * (ε : ℝ))) := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (-(b₁ - h₀) / (4 * (ε : ℝ)))), pow_two]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  have hnormeq : (eLpNorm (fun x => F x - 1) 2 (volume.restrict W)).toReal =
      Real.sqrt (∫ x in W, (F x - 1) ^ 2) := by
    have he : eLpNorm (fun x => F x - 1) 2 (volume.restrict W) =
        ENNReal.ofReal (Real.sqrt (∫ x in W, (F x - 1) ^ 2)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div,
        Real.norm_eq_abs, sq_abs] using
          hFW.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [hnormeq]
  exact (Real.sqrt_le_sqrt hI).trans_eq
    (by rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hA.le), hroot])

private theorem rescaled_l2_le (u : 𝓔 → ℝ) (hu : Continuous u) (W : Set 𝓔)
    (hW : MeasurableSet W) (huW : MemLp u 2 (volume.restrict W))
    (x₀ : 𝓔) (r : ℝ) (hr : 0 < r)
    (hsub : ∀ y ∈ Metric.ball (0 : 𝓔) 2, x₀ + r • y ∈ W) :
    (eLpNorm (fun y => u (x₀ + r • y)) 2 (volume.restrict (Metric.ball 0 2))).toReal ≤
      r ^ (-(d : ℝ) / 2) * (eLpNorm u 2 (volume.restrict W)).toReal := by
  let a : 𝓔 → 𝓔 := fun y => x₀ + r • y
  let c : ℝ≥0∞ := ENNReal.ofReal ((r ^ d)⁻¹)
  have ha : Measurable a := by dsimp only [a]; fun_prop
  have hmap : Measure.map a volume = c • volume := by
    change Measure.map ((fun z : 𝓔 => x₀ + z) ∘ (fun y : 𝓔 => r • y)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume hr.ne', Measure.map_smul,
      map_add_left_eq_self]
    · simp only [finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos hr d)), c]
    · fun_prop
  have hle : Measure.map a (volume.restrict (Metric.ball 0 2)) ≤
      c • volume.restrict W := by
    calc
      _ ≤ Measure.map a (volume.restrict (a ⁻¹' W)) :=
        Measure.map_mono (Measure.restrict_mono
          (show Metric.ball (0 : 𝓔) 2 ⊆ a ⁻¹' W from hsub) le_rfl) ha
      _ = (Measure.map a volume).restrict W := (Measure.restrict_map ha hW).symm
      _ = c • volume.restrict W := by rw [hmap, Measure.restrict_smul]
  have huc : MemLp u 2 (c • volume.restrict W) := huW.smul_measure ENNReal.ofReal_ne_top
  have hnorm := eLpNorm_mono_measure (p := 2) u hle
  rw [eLpNorm_map_measure hu.aestronglyMeasurable ha.aemeasurable] at hnorm
  have hreal := ENNReal.toReal_mono huc.eLpNorm_ne_top hnorm
  refine hreal.trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) u c hu.aestronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  congr 1
  simp only [c, ENNReal.toReal_ofReal (inv_pos.mpr (pow_pos hr d)).le,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [Real.inv_rpow (pow_pos hr d).le, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
  congr 1
  ring

private theorem classical_drift_abs_upper (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (b : 𝓔 → 𝓔) (u : 𝓔 → ℝ) (f F : ℝ),
      Continuous b → Continuous u →
      ContDiffOn ℝ 2 u (Metric.ball 0 4) →
      (∀ y ∈ Metric.ball (0 : 𝓔) 4, ‖b y‖ ≤ M) →
      (∀ y ∈ Metric.ball (0 : 𝓔) 4, -(Δ u y) + ⟪b y, gradient u y⟫ = f) →
      |f| ≤ F →
      |u 0| ≤ C * ((eLpNorm u 2 (volume.restrict (Metric.ball 0 2))).toReal + F) := by
  obtain ⟨C, hC, hupper⟩ := weak_drift_local_upper hd 2 M (by norm_num) hM
  refine ⟨C, hC, ?_⟩
  intro b u f F hb hu hdiff hbound heq hf
  have hF : 0 ≤ F := (abs_nonneg f).trans hf
  have hone (v : 𝓔 → ℝ) (q : ℝ) (hv : Continuous v)
      (hdiffv : ContDiffOn ℝ 2 v (Metric.ball 0 4))
      (heqv : ∀ y ∈ Metric.ball (0 : 𝓔) 4, -(Δ v y) + ⟪b y, gradient v y⟫ = q)
      (hq : |q| ≤ F) :
      v 0 ≤ C * ((eLpNorm v 2 (volume.restrict (Metric.ball 0 2))).toReal + F) := by
    have hw := isWeakDriftSolution_of_contDiffOn
      (W := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩) hb.continuousOn hdiffv heqv
    obtain ⟨hpos, hup⟩ := hupper b (fun _ => q) v (gradient v) F hF
      hb.aestronglyMeasurable
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hbound)
      aestronglyMeasurable_const (ae_of_all _ fun _ => hq) hw
    norm_num only [ENNReal.ofReal_ofNat] at hpos hup
    have hv2 : MemLp v 2 (volume.restrict (Metric.ball (0 : 𝓔) 2)) :=
      hv.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 2)
        Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall 2
    have hnorm : (eLpNorm (fun y => max (v y) 0) 2
        (volume.restrict (Metric.ball (0 : 𝓔) 2))).toReal ≤
        (eLpNorm v 2 (volume.restrict (Metric.ball (0 : 𝓔) 2))).toReal := by
      apply ENNReal.toReal_mono hv2.eLpNorm_ne_top
      apply eLpNorm_mono hpos.aestronglyMeasurable
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hpoint := ContinuousOn.le_of_ae_le Metric.isOpen_ball
      (hv.max continuous_const).continuousOn continuousOn_const hup
      0 (Metric.mem_ball_self zero_lt_one)
    exact (le_max_left _ _).trans
      (hpoint.trans (mul_le_mul_of_nonneg_left (add_le_add hnorm le_rfl) hC.le))
  have hplus := hone u f hu hdiff heq hf
  have hminus := hone (-u) (-f) hu.neg hdiff.neg (fun y hy => by
    rw [InnerProductSpace.laplacian_neg, Pi.neg_apply, gradient_neg, inner_neg_right]
    linarith only [heq y hy]) (by simpa only [abs_neg] using hf)
  rw [eLpNorm_neg] at hminus
  exact abs_le.mpr ⟨neg_le.mp hminus, hplus⟩

/-- The signed local upper estimate upgrades normalized L² closeness to pointwise flatness on the
prescribed compact set. -/
theorem normalized_poisson_pointwise_flatness (V : EKPotential d) (Tm : Terminals V)
    (K : Set 𝓔) (hK : IsCompact K) (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ),
      ∀ x : 𝓔, V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(𝓔, ℝ))
      (g : 𝓔 → 𝓔) (_hT : IsWeakPoissonSolution Tm ε T g), (ε : ℝ) ≤ ε₀ →
      ∀ δ > 0, ∀ x ∈ K, |normalizedPoisson (wellSublevel V h₀) T δ x - 1| ≤
        C * ((ε : ℝ) ^ (-(d : ℝ) / 2) *
          Real.exp (-(b₁ - h₀) / (4 * (ε : ℝ))) +
          (ε : ℝ) / poissonLogScale (wellSublevel V h₀) T δ) := by
  by_cases hd : 1 ≤ d
  swap
  · have hd0 : d = 0 := by omega
    subst d
    exact (V.isEKPotential.mA_ne_mB (Subsingleton.elim _ _)).elim
  let Q := wellSublevel V h₀
  have hQopen : IsOpen Q :=
    isOpen_wellSublevel V h₀
  obtain ⟨W, hW, hKW, hWQ⟩ :=
    hK.exists_isOpen_closure_subset (hQopen.mem_nhdsSet.mpr hKQ)
  obtain ⟨ρ, hρ, hthick⟩ := hK.exists_thickening_subset_open hW hKW
  obtain ⟨M, hM, hrescale⟩ := normalized_poisson_rescaled_equation V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨η, hη, hballs⟩ := hrescale W hW hKW hWQ
  obtain ⟨A, hA, θ, hθ, hl2⟩ := normalized_poisson_l2_closeness V Tm K hK hKA
    h₀ b₁ b₂ b₃ hlevels hreg hKQ W hW hKW hWQ
  obtain ⟨B, hB, hupper⟩ := classical_drift_abs_upper hd M hM.le
  refine ⟨B * (A + 1), mul_pos hB (add_pos hA zero_lt_one),
    min η (min θ (ρ / 2)), lt_min hη (lt_min hθ (by positivity)), ?_⟩
  intro ε T g hT hε δ hδ x₀ hx₀
  let k := poissonLogScale Q T δ
  let a : 𝓔 → 𝓔 := fun y => x₀ + (ε : ℝ) • y
  let v : 𝓔 → ℝ := fun y => normalizedPoisson Q T δ (a y)
  let u : 𝓔 → ℝ := fun y => v y - 1
  let b : 𝓔 → 𝓔 := fun y => gradient V.U (a y)
  let F : ℝ := (ε : ℝ) / k
  have hF : 0 ≤ F := (div_pos (noise_pos ε) (Real.exp_pos _)).le
  have ha : ContDiff ℝ 2 a := by dsimp only [a]; fun_prop
  have hb : Continuous b :=
    (V.isEKPotential.smooth.continuous_gradient (by simp)).comp ha.continuous
  have hN : Continuous (normalizedPoisson Q T δ) :=
    (T.continuous.add continuous_const).div_const k
  have hv : Continuous v := hN.comp ha.continuous
  have hu : Continuous u := hv.sub continuous_const
  obtain ⟨hball, heq⟩ := hballs ε T g hT (hε.trans (min_le_left _ _)) δ hδ x₀ (hKW hx₀)
  have hQwell : Q ⊆ wellA V := connectedComponentIn_mono _ (fun x hx =>
    hx.trans (hlevels.1.trans
      (hlevels.2.1.trans (hlevels.2.2.1.trans hlevels.2.2.2))))
  obtain ⟨r, hr, hfields⟩ := exists_isDescendingField V
  obtain ⟨X, hX⟩ := hfields r ⟨hr, le_rfl⟩
  obtain ⟨_, _, _, _, _, hsep⟩ := hX.wells_eq_flowBasins
  have haB : MapsTo a (Metric.ball 0 4) Tm.Bᶜ := by
    intro y hy hyB
    have hay : a y ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm,
        show a y - x₀ = (ε : ℝ) • y from add_sub_cancel_left ..,
        norm_smul, Real.norm_eq_abs, abs_of_pos (noise_pos ε), mul_comm 4]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) (noise_pos ε))
    exact Set.disjoint_left.mp hsep (hQwell hay) (Tm.subset_wellB hyB)
  obtain ⟨S, hST, _, hS⟩ := Poisson.weak_poisson_classical_representative V Tm ε T g hT
  have hST' : S = T := DFunLike.coe_injective
    ((S.continuous.ae_eq_iff_eq volume T.continuous).1 hST)
  rw [hST'] at hS
  obtain ⟨_, _, hTdiff, _, _⟩ := (isNonnegPoissonSolution_iff Tm ε T).1 hS
  have hvdiff : ContDiffOn ℝ 2 v (Metric.ball 0 4) :=
    ((hTdiff.comp ha.contDiffOn haB).add contDiffOn_const).div_const k
  have hudiff : ContDiffOn ℝ 2 u (Metric.ball 0 4) := hvdiff.sub contDiffOn_const
  have hueq : ∀ y ∈ Metric.ball (0 : 𝓔) 4,
      -(Δ u y) + ⟪b y, gradient u y⟫ = F := by
    intro y hy
    have hvy := hvdiff.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    have hΔ : Δ u y = Δ v y := by
      change (Δ (v - (fun _ : 𝓔 => (1 : ℝ)))) y = Δ v y
      rw [hvy.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const,
        Pi.zero_apply, sub_zero]
    have hgrad : gradient u y = gradient v y := by
      change gradient (fun z => v z + -(1 : ℝ)) y = _
      exact gradient_add_const _
    rw [hΔ, hgrad]
    exact (heq y (mem_ball_zero_iff.mp hy)).2
  have hpoint := hupper b u F F hb hu hudiff
    (fun y hy => (heq y (mem_ball_zero_iff.mp hy)).1) hueq (abs_of_nonneg hF).le
  obtain ⟨hlp, hnorm⟩ := hl2 ε T g hT
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) δ hδ
  have hsub : ∀ y ∈ Metric.ball (0 : 𝓔) 2, a y ∈ W := by
    intro y hy
    have hερ : 2 * (ε : ℝ) ≤ ρ := by
      have := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith only [this]
    apply hthick
    refine Metric.mem_thickening_iff.mpr ⟨x₀, hx₀, ?_⟩
    rw [dist_eq_norm, show a y - x₀ = (ε : ℝ) • y from add_sub_cancel_left ..,
      norm_smul, Real.norm_eq_abs, abs_of_pos (noise_pos ε)]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) (noise_pos ε)).trans_le
      (by simpa only [mul_comm] using hερ)
  have hscale := rescaled_l2_le (fun x => normalizedPoisson Q T δ x - 1)
    (hN.sub continuous_const) W hW.measurableSet hlp x₀ (ε : ℝ) (noise_pos ε) hsub
  have hfinal : |u 0| ≤ B *
      (A * ((ε : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp (-(b₁ - h₀) / (4 * (ε : ℝ)))) + F) := by
    apply hpoint.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply add_le_add _ le_rfl
    exact hscale.trans ((mul_le_mul_of_nonneg_left hnorm
      (Real.rpow_nonneg (noise_pos ε).le _)).trans_eq (by ring))
  have hnonneg : 0 ≤ (ε : ℝ) ^ (-(d : ℝ) / 2) *
      Real.exp (-(b₁ - h₀) / (4 * (ε : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg (noise_pos ε).le _) (Real.exp_pos _).le
  change |normalizedPoisson Q T δ x₀ - 1| ≤ _
  have hu0 : u 0 = normalizedPoisson Q T δ x₀ - 1 := by
    simp only [u, v, a, smul_zero, add_zero]
  rw [hu0] at hfinal
  apply hfinal.trans
  change B * (A * _ + F) ≤ B * (A + 1) * (_ + F)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  nlinarith only [hnonneg, hF, mul_nonneg hA.le hF]

end EyringKramer.Localization

end
