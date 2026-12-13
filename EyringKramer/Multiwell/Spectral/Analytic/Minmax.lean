/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Analytic.DirichletSpace
public import EyringKramer.Multiwell.Spectral.Foundations.MinmaxBridge
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Measure.OpenPos
import EyringKramer.Multiwell.Spectral.Interfaces.Targets
import EyringKramer.Multiwell.Spectral.Local.Cutoffs
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # The Dirichlet min–max quotient -/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Analytic

/-- The square integral of a nonzero real `L²` class is strictly positive. -/
theorem integral_sq_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ 2 μ) (hf : f ≠ 0) : 0 < ∫ x, (f x) ^ 2 ∂μ := by
  rw [← L2.norm_sq_eq_integral_sq_of_ae_eq (Filter.EventuallyEq.rfl (f := ⇑f))]
  exact pow_pos (norm_pos_iff.mpr hf) 2

/-- A real linear map with finite-dimensional domain has a nonnegative norm bound. -/
theorem exists_linearMap_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →ₗ[ℝ] F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v, ‖T v‖ ≤ M * ‖v‖ := by
  refine ⟨‖T.toContinuousLinearMap‖, norm_nonneg _, ?_⟩
  intro v
  exact T.toContinuousLinearMap.le_opNorm v

/-- On a nonzero finite-dimensional admissible subspace, all Dirichlet Rayleigh
quotients form a nonempty, bounded, nonnegative set and lie below its real supremum. -/
theorem finite_rayleigh_set {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) (ε : Noise)
    (W : Submodule ℝ (ScalarL2 U ε)) [FiniteDimensional ℝ W] (hW : W ≠ ⊥)
    (hadm : (∀ f ∈ W, ∃ g : VectorL2 U ε,
      DirichletGradient U ε (targetSet A D) f g)) :
    let R := {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
      DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}
    R.Nonempty ∧ BddAbove R ∧ (∀ q ∈ R, 0 ≤ q) ∧
      ∀ f ∈ W, f ≠ 0 → ∀ g : VectorL2 U ε,
        DirichletGradient U ε (targetSet A D) f g →
          rayleighValue U ε f g ≤ sSup R := by
  classical
  dsimp only
  obtain ⟨T, hT, _⟩ := exists_unique_gradientLinearMap A D ε W hadm
  obtain ⟨M, _, hM⟩ := exists_linearMap_bound T
  have hmass (f : ScalarL2 U ε) : massSq U ε f = ‖f‖ ^ 2 := by
    exact (L2.norm_sq_eq_integral_sq_of_ae_eq
      (Filter.EventuallyEq.rfl (f := ⇑f))).symm
  have henergy (g : VectorL2 U ε) : formEnergy U ε g = (ε : ℝ) * ‖g‖ ^ 2 := by
    rw [formEnergy_eq_integral]
    exact congrArg ((ε : ℝ) * ·) (Lp.integral_norm_sq_eq_norm_sq g)
  have hbound (f : ScalarL2 U ε) (hfW : f ∈ W) (hf : f ≠ 0)
      (g : VectorL2 U ε) (hg : DirichletGradient U ε (targetSet A D) f g) :
      rayleighValue U ε f g ≤ (ε : ℝ) * M ^ 2 := by
    have hgT : g = T ⟨f, hfW⟩ :=
      ((dirichletGradient_iff_weightedH1 A D ε).2 f (T ⟨f, hfW⟩) (hT ⟨f, hfW⟩)).2 g hg
    have hn : ‖g‖ ≤ M * ‖f‖ := by
      have hn := hM ⟨f, hfW⟩
      change ‖T ⟨f, hfW⟩‖ ≤ M * ‖f‖ at hn
      rwa [← hgT] at hn
    have hs : ‖g‖ ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg g) hn 2
    have hpos : 0 < massSq U ε f := integral_sq_pos _ f hf
    rw [rayleighValue_eq, henergy, hmass]
    apply (div_le_iff₀ (hmass f ▸ hpos)).2
    calc
      (ε : ℝ) * ‖g‖ ^ 2 ≤ (ε : ℝ) * (M ^ 2 * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hs ε.property.1.le
      _ = ((ε : ℝ) * M ^ 2) * ‖f‖ ^ 2 := (mul_assoc _ _ _).symm
  have hbdd : BddAbove {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
      DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g} := by
    refine ⟨(ε : ℝ) * M ^ 2, ?_⟩
    rintro q ⟨f, hfW, hf, g, hg, rfl⟩
    exact hbound f hfW hf g hg
  refine ⟨?_, hbdd, ?_, ?_⟩
  · obtain ⟨f, hfW, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨g, hg⟩ := hadm f hfW
    exact ⟨rayleighValue U ε f g, f, hfW, hf, g, hg, rfl⟩
  · rintro q ⟨f, _, _, g, _, rfl⟩
    rw [rayleighValue_eq, henergy, hmass]
    exact div_nonneg (mul_nonneg ε.property.1.le (sq_nonneg _)) (sq_nonneg _)
  · intro f hfW hf g hg
    exact le_csSup hbdd ⟨f, hfW, hf, g, hg, rfl⟩

/-- Every positive dimension admits a smooth compactly supported Dirichlet competitor
with disjoint nonzero generators and bounded Rayleigh quotients. -/
theorem exists_bump_competitor {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) (ε : Noise) (k : ℕ+) :
    ∃ (φ : Fin (k : ℕ) → Point d → ℝ) (hφ : ∀ i, MemLp (φ i) 2 (gibbs U.U ε)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) ∧ HasCompactSupport (φ i) ∧
        tsupport (φ i) ⊆ exteriorSet A D) ∧
      Pairwise (fun i j => Disjoint (tsupport (φ i)) (tsupport (φ j))) ∧
      (∀ i, (hφ i).toLp (φ i) ≠ 0) ∧
      let W := Submodule.span ℝ (Set.range (fun i => (hφ i).toLp (φ i)))
      Module.finrank ℝ W = (k : ℕ) ∧
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) ∧
        {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
          DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}.Nonempty ∧
        BddAbove {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
          DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g} := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, U.dim_pos⟩⟩
  let := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hK := (Interfaces.targetSet_eq_clusterBalls A D).2.2.1
  obtain ⟨x, hx⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hK.ne_univ
  have hinf := infinite_of_mem_nhds x (hK.isClosed.isOpen_compl.mem_nhds hx)
  let : Infinite ↥((targetSet A D)ᶜ) := hinf.to_subtype
  let site (i : Fin (k : ℕ)) : Point d :=
    (Infinite.natEmbedding ↥((targetSet A D)ᶜ) i).val
  have hsite : Function.Injective site :=
    Subtype.val_injective.comp ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  obtain ⟨O, hO, hOdisj⟩ := (Set.finite_range site).t2_separation
  obtain ⟨φ, hφraw, hdisj⟩ := disjoint_compact_bumps
    (fun i => {site i}) (fun i => O (site i) ∩ (targetSet A D)ᶜ)
    (fun _ => isCompact_singleton) (fun i => (hO _).2.inter hK.isClosed.isOpen_compl)
    (fun i => Set.singleton_subset_iff.mpr
      ⟨(hO _).1, (Infinite.natEmbedding ↥((targetSet A D)ᶜ) i).property⟩)
    (fun i j hij => (hOdisj (Set.mem_range_self i) (Set.mem_range_self j)
      (hsite.ne hij)).mono Set.inter_subset_left Set.inter_subset_left)
  have hφ (i) : ContDiff ℝ (⊤ : ℕ∞) (φ i) ∧ HasCompactSupport (φ i) ∧
      tsupport (φ i) ⊆ (targetSet A D)ᶜ ∧ ∃ x, φ i x = 1 :=
    ⟨(hφraw i).1, (hφraw i).2.1, fun y hy => ((hφraw i).2.2.1 hy).2,
      site i, ((hφraw i).2.2.2.2 _ (Set.mem_singleton _)).eq_of_nhds⟩
  have hmem (i) : MemLp (φ i) 2 (gibbs U.U ε) :=
    (hφ i).1.continuous.memLp_of_hasCompactSupport (hφ i).2.1
  let b (i : Fin (k : ℕ)) : ScalarL2 U ε := (hmem i).toLp (φ i)
  have hsum (c : Fin (k : ℕ) → ℝ)
      (hs : MemLp (fun x => ∑ i, c i * φ i x) 2 (gibbs U.U ε)) :
      hs.toLp _ = ∑ i, c i • b i := by
    calc
      _ = ∑ i, ((hmem i).const_smul (c i)).toLp (c i • φ i) :=
        hs.toLp_finsetSum (fun i => (hmem i).const_smul (c i))
      _ = _ := Finset.sum_congr rfl fun i _ => MemLp.toLp_const_smul (c i) (hmem i)
  have hind : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hae : (fun x => ∑ j, c j * φ j x) =ᵐ[volume] 0 := by
      apply (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mp
      have hs : MemLp (fun x => ∑ j, c j * φ j x) 2 (gibbs U.U ε) :=
        memLp_finsetSum Finset.univ fun j _ => (hmem j).const_smul (c j)
      have hz : hs.toLp _ = 0 := (hsum c hs).trans hc
      exact hs.coeFn_toLp.symm.trans (hz ▸ Lp.coeFn_zero ℝ 2 (gibbs U.U ε))
    have heq : (fun x => ∑ j, c j * φ j x) = 0 :=
      MeasureTheory.Measure.eq_of_ae_eq hae (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hφ j).1.continuous) continuous_const
    obtain ⟨x, hx⟩ := (hφ i).2.2.2
    have hxi : x ∈ tsupport (φ i) :=
      subset_tsupport _ (show φ i x ≠ 0 by rw [hx]; exact one_ne_zero)
    have hother (j) (hji : j ≠ i) : φ j x = 0 := by
      by_contra hj
      exact Set.disjoint_left.mp (hdisj hji) (subset_tsupport _ hj) hxi
    have heval := congrFun heq x
    rw [Finset.sum_eq_single i] at heval
    · simpa only [hx, mul_one, Pi.zero_apply] using heval
    · intro j _ hji
      rw [hother j hji, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  let W := Submodule.span ℝ (Set.range b)
  have hdim : Module.finrank ℝ W = (k : ℕ) := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hind
  have hadm : ∀ f ∈ W, ∃ g : VectorL2 U ε,
      DirichletGradient U ε (targetSet A D) f g := by
    intro f hf
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    let ψ : Point d → ℝ := fun x => ∑ i, c i * φ i x
    have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      ContDiff.sum fun i _ => contDiff_const.mul (hφ i).1
    have hψc : HasCompactSupport ψ := by
      have hc := HasCompactSupport.finset_sum (s := Finset.univ)
        (f := fun i x => c i * φ i x) (fun i _ => (hφ i).2.1.mul_left)
      convert hc using 1
      ext x
      simp only [ψ, Finset.sum_apply]
    have hψH : MemWeightedH1 U.U ε ψ (gradient ψ) :=
      ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
          (hψs.of_le (by simp)).contDiffOn),
        hψs.continuous.memLp_of_hasCompactSupport hψc,
        hψc.memLp_gradient (hψs.of_le (by simp))⟩
    have hψzero : ∀ᵐ x ∂volume, x ∈ targetSet A D → ψ x = 0 := by
      apply Filter.Eventually.of_forall
      intro x hx
      apply Finset.sum_eq_zero
      intro i _
      have hi : x ∉ tsupport (φ i) := fun hi => (hφ i).2.2.1 hi hx
      rw [image_eq_zero_of_notMem_tsupport hi, mul_zero]
    have hψlp : hψH.2.1.toLp ψ = ∑ i, c i • b i := hsum c hψH.2.1
    refine ⟨hψH.2.2.toLp (gradient ψ), ?_⟩
    rw [← hψlp]
    exact (dirichletGradient_iff_weightedH1 A D ε).1 ψ (gradient ψ) hψH hψzero
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hW : W ≠ ⊥ := by
    intro hbot
    have hzero : b ⟨0, k.pos⟩ = 0 := by
      have hm : b ⟨0, k.pos⟩ ∈ W := Submodule.subset_span (Set.mem_range_self _)
      rw [hbot] at hm
      exact hm
    exact hind.ne_zero _ hzero
  obtain ⟨hne, hbdd, _, _⟩ := finite_rayleigh_set A D ε W hW hadm
  exact ⟨φ, hmem, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1⟩,
    hdisj, fun i => hind.ne_zero i, hdim, hadm, hne, hbdd⟩

/-- A Rayleigh quotient with positive mass attains its supremum on a nonzero
finite-dimensional subspace. -/
theorem exists_rayleigh_maximizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : W ≠ ⊥) (C M : QuadraticForm ℝ E)
    (hM : ∀ v ∈ W, v ≠ 0 → 0 < M v) :
    ∃ v ∈ W, v ≠ 0 ∧ C v / M v = sSup {q : ℝ | ∃ u ∈ W, u ≠ 0 ∧ q = C u / M u} := by
  have : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
  let mass : QuadraticForm ℝ W := M.comp W.subtype
  let energy : QuadraticForm ℝ W := C.comp W.subtype
  let S : Set W := {w | mass w = 1}
  have hmass : mass.Anisotropic := by
    intro w hw
    by_contra hne
    have hw₀ : (w : E) ≠ 0 := fun h => hne (Subtype.ext h)
    exact (hM w w.property hw₀).ne' hw
  have hcompact : IsCompact S :=
    (hmass.isCompact_setOf_norm_apply_le 1).of_isClosed_subset
      (isClosed_eq mass.continuous continuous_const) (fun w hw => by
        change ‖mass w‖ ≤ 1
        rw [show mass w = 1 from hw, norm_one])
  -- Rescaling puts every quotient on the mass unit sphere.
  have normalize (w : W) (hw : (w : E) ≠ 0) :
      ∃ z ∈ S, energy z = C w / M w := by
    have hm := hM w w.property hw
    let a : ℝ := (Real.sqrt (M w))⁻¹
    have ha : a * a = (M w)⁻¹ := by
      dsimp only [a]
      rw [← mul_inv, ← pow_two, Real.sq_sqrt hm.le]
    refine ⟨a • w, ?_, ?_⟩
    · change mass (a • w) = 1
      rw [mass.map_smul, smul_eq_mul, ha]
      exact inv_mul_cancel₀ hm.ne'
    · rw [energy.map_smul, smul_eq_mul, ha]
      exact inv_mul_eq_div _ _
  obtain ⟨u, huW, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨z, hz, _⟩ := normalize ⟨u, huW⟩ hu₀
  obtain ⟨v, hv, hmax⟩ := hcompact.exists_isMaxOn ⟨z, hz⟩ energy.continuous.continuousOn
  have hvM : M (v : E) = 1 := hv
  have hv₀ : (v : E) ≠ 0 := by
    intro h
    rw [h, M.map_zero] at hvM
    exact zero_ne_one hvM
  refine ⟨v, v.property, hv₀, ?_⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨v, v.property, hv₀, rfl⟩, ?_⟩
  rintro q ⟨w, hwW, hw₀, rfl⟩
  obtain ⟨y, hy, hyC⟩ := normalize ⟨w, hwW⟩ hw₀
  rw [hvM, div_one, ← hyC]
  exact hmax hy

/-- The real min–max infimum has competitors, is nonnegative, and satisfies both
variational order directions. -/
theorem minmax_variational {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) (ε : Noise) (k : ℕ+) :
    let S := {r : ℝ | ∃ W : Submodule ℝ (ScalarL2 U ε),
      Module.finrank ℝ W = (k : ℕ) ∧
      (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) ∧
      r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
        DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}}
    minmaxValue A D ε k = sInf S ∧ S.Nonempty ∧ BddBelow S ∧
      0 ≤ minmaxValue A D ε k ∧
      (∀ W : Submodule ℝ (ScalarL2 U ε), Module.finrank ℝ W = (k : ℕ) →
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) →
        minmaxValue A D ε k ≤ sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
          DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}) ∧
      (∀ a : ℝ, (∀ W : Submodule ℝ (ScalarL2 U ε), Module.finrank ℝ W = (k : ℕ) →
        (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) →
        a ≤ sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
          DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}) →
        a ≤ minmaxValue A D ε k) := by
  classical
  dsimp only
  let S := {r : ℝ | ∃ W : Submodule ℝ (ScalarL2 U ε),
    Module.finrank ℝ W = (k : ℕ) ∧
    (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) ∧
    r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
      DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g}}
  have hnonempty : S.Nonempty := by
    obtain ⟨φ, hφ, _, _, _, hdim, hadm, _, _⟩ := exists_bump_competitor A D ε k
    exact ⟨_, Submodule.span ℝ (Set.range (fun i => (hφ i).toLp (φ i))),
      hdim, hadm, rfl⟩
  have hnonneg : ∀ r ∈ S, 0 ≤ r := by
    rintro r ⟨W, hdim, hadm, rfl⟩
    have hpos : 0 < Module.finrank ℝ W := hdim.symm ▸ k.property
    have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos hpos
    have hW : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hpos
      exact (lt_irrefl 0) hpos
    obtain ⟨hne, hbdd, hnn, _⟩ := finite_rayleigh_set A D ε W hW hadm
    obtain ⟨q, hq⟩ := hne
    exact (hnn q hq).trans (le_csSup hbdd hq)
  have hbdd : BddBelow S := ⟨0, hnonneg⟩
  have heq : minmaxValue A D ε k = sInf S := minmaxValue_eq_rayleighValue A D ε k
  refine ⟨heq, hnonempty, hbdd, ?_, ?_, ?_⟩
  · rw [heq]
    exact le_csInf hnonempty hnonneg
  · intro W hdim hadm
    rw [heq]
    exact csInf_le hbdd ⟨W, hdim, hadm, rfl⟩
  · intro a ha
    rw [heq]
    apply le_csInf hnonempty
    rintro r ⟨W, hdim, hadm, rfl⟩
    exact ha W hdim hadm

/-- For every positive tolerance there is an admissible subspace of dimension `k`
whose Rayleigh supremum and individual quotients are within the stated upper bound. -/
theorem exists_minmax_approximation {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) (ε : Noise) (k : ℕ+)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ W : Submodule ℝ (ScalarL2 U ε),
      Module.finrank ℝ W = (k : ℕ) ∧
      (∀ f ∈ W, ∃ g : VectorL2 U ε, DirichletGradient U ε (targetSet A D) f g) ∧
      sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧ ∃ g : VectorL2 U ε,
        DirichletGradient U ε (targetSet A D) f g ∧ q = rayleighValue U ε f g} ≤
        minmaxValue A D ε k + θ ∧
      ∀ f ∈ W, f ≠ 0 → ∀ g : VectorL2 U ε,
        DirichletGradient U ε (targetSet A D) f g →
          rayleighValue U ε f g ≤ minmaxValue A D ε k + θ := by
  obtain ⟨heq, hne, _⟩ := minmax_variational A D ε k
  obtain ⟨_, ⟨W, hdim, hadm, rfl⟩, hsup⟩ :=
    exists_lt_of_csInf_lt (b := minmaxValue A D ε k + θ) hne (by
      rw [← heq]
      exact lt_add_of_pos_right _ hθ)
  have hpos : 0 < Module.finrank ℝ W := hdim.symm ▸ k.property
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos hpos
  have hW : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨_, _, _, hquotient⟩ := finite_rayleigh_set A D ε W hW hadm
  refine ⟨W, hdim, hadm, hsup.le, ?_⟩
  intro f hfW hf g hg
  exact (hquotient f hfW hf g hg).trans hsup.le

end EyringKramer.Multiwell.Spectral.Analytic

end
