/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Localization
public import EyringKramer.Poisson.Green.LocalFlux
public import EyringKramer.Poisson.Green.OffBoundary
public import EyringKramer.Poisson.Green.VolumeIntegrable

/-!
# The global Gauss–Green flux identity

Combine local Gauss–Green identities by a finite partition of unity to obtain
the divergence theorem and boundary flux integrability on a graph domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped Gradient

namespace EyringKramer.Poisson.Green

/-- Let `X` be a compactly supported `C¹` vector field and let `ν` agree with
`gaussGreenChartNormal` at each frontier point for every graph chart there.
The flux of `X` along `ν` on the frontier of the graph domain `O` is integrable
with respect to `μHE[m]`, and its integral equals the divergence integral over `O`. -/
theorem gauss_green_graph_domain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (O : Set E)
    (hO : IsGraphDomain O hm) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) (ν : E → E)
    (hν : ∀ x ∈ frontier O,
      ∀ (Ψ : E ≃ᵃⁱ[ℝ] Chart m)
        (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν x = gaussGreenChartNormal Ψ h x) :
    IntegrableOn (fun x ↦ inner ℝ (X x) (ν x)) (frontier O) μHE[m] ∧
      (∫ x in O, LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) =
        (∫ x in frontier O, inner ℝ (X x) (ν x) ∂μHE[m]) := by
  classical
  obtain ⟨n, Y, hdecomp, hpieces⟩ :=
    exists_sum_eq_of_hasCompactSupport_in_graph_domain hm O hO X hX hXs
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
  let divY : Fin n → E → ℝ := fun i x ↦
    LinearMap.trace ℝ E (fderiv ℝ (Y i) x).toLinearMap
  let fluxY : Fin n → E → ℝ := fun i x ↦ inner ℝ (Y i x) (ν x)
  have hfd (x : E) : fderiv ℝ X x = ∑ i : Fin n, fderiv ℝ (Y i) x := by
    rw [show X = fun x ↦ ∑ i : Fin n, Y i x from funext hdecomp]
    exact fderiv_fun_sum fun i _ ↦ (hpieces i).1.differentiable (by norm_num) x
  have hdivsum (x : E) : divX x = ∑ i : Fin n, divY i x := by
    simp only [divX, divY]
    rw [hfd x]
    simp
  have hfluxsum (x : E) : inner ℝ (X x) (ν x) = ∑ i : Fin n, fluxY i x := by
    dsimp [fluxY]
    rw [hdecomp x, sum_inner]
  have hdivIntegrable (i : Fin n) : IntegrableOn (divY i) O volume := by
    simpa [divY] using
      integrableOn_divergence_of_hasCompactSupport (hpieces i).1 (hpieces i).2.1 O
  have hfrontierMeas : MeasurableSet (frontier O) := isClosed_frontier.measurableSet
  have hpiece (i : Fin n) :
      IntegrableOn (fluxY i) (frontier O) μHE[m] ∧
      (∫ x in O, divY i x ∂volume) =
        (∫ x in frontier O, fluxY i x ∂μHE[m]) := by
    obtain ⟨hYi, hYsi, hsupp⟩ := hpieces i
    rcases hsupp with hinside | hexterior | hchart
    · have hzeroDiv :=
        integral_divergence_eq_zero_of_support_inside_or_disjoint O (Y i) hYi hYsi (Or.inl hinside)
      have hEq : EqOn (fluxY i) (fun _ ↦ (0 : ℝ)) (frontier O) := by
        intro x hx
        have hxnotO : x ∉ O := by
          intro hxO
          exact (disjoint_frontier_iff_isOpen.mpr hO.1).le_bot ⟨hx, hxO⟩
        have hxnotSupp : x ∉ tsupport (Y i) := fun hxSupp ↦ hxnotO (hinside hxSupp)
        simp [fluxY, image_eq_zero_of_notMem_tsupport hxnotSupp]
      refine ⟨integrableOn_zero.congr_fun hEq.symm hfrontierMeas, ?_⟩
      rw [hzeroDiv, setIntegral_congr_fun hfrontierMeas hEq]
      simp only [integral_zero]
    · have hdisjoint : Disjoint (tsupport (Y i)) O := by
        apply disjoint_left.mpr
        intro x hxSupp hxO
        exact (hexterior hxSupp) (subset_closure hxO)
      have hzeroDiv :=
        integral_divergence_eq_zero_of_support_inside_or_disjoint
          O (Y i) hYi hYsi (Or.inr hdisjoint)
      have hEq : EqOn (fluxY i) (fun _ ↦ (0 : ℝ)) (frontier O) := by
        intro x hx
        have hxcl : x ∈ closure O := frontier_subset_closure hx
        have hxnotSupp : x ∉ tsupport (Y i) := by
          intro hxSupp
          exact (hexterior hxSupp) hxcl
        simp [fluxY, image_eq_zero_of_notMem_tsupport hxnotSupp]
      refine ⟨integrableOn_zero.congr_fun hEq.symm hfrontierMeas, ?_⟩
      rw [hzeroDiv, setIntegral_congr_fun hfrontierMeas hEq]
      simp only [integral_zero]
    · rcases hchart with ⟨Ψ, h, V, hVopen, hh, hYV, hchart⟩
      let νchart := gaussGreenChartNormal Ψ h
      have hlocal := gauss_green_of_support_subset_chart Ψ h hh O V (Y i) hYi hYsi hYV hchart
      have hEq : EqOn (fun x ↦ inner ℝ (Y i x) (νchart x)) (fluxY i)
          (frontier O) := by
        intro x hx
        by_cases hxSupp : x ∈ tsupport (Y i)
        · have hxV : x ∈ V := hYV hxSupp
          have hνx := hν x hx Ψ h V (hVopen.mem_nhds hxV) hh hchart
          simp only [νchart, fluxY]
          rw [hνx]
        · have hYi0 : Y i x = 0 := image_eq_zero_of_notMem_tsupport hxSupp
          simp [νchart, fluxY, hYi0]
      refine ⟨hlocal.1.congr_fun hEq hfrontierMeas, ?_⟩
      calc
        (∫ x in O, divY i x ∂volume) =
            (∫ x in frontier O, inner ℝ (Y i x) (νchart x) ∂μHE[m]) := by
              change (∫ x in O, LinearMap.trace ℝ E
                (fderiv ℝ (Y i) x).toLinearMap ∂volume) = _
              exact hlocal.2
        _ = (∫ x in frontier O, fluxY i x ∂μHE[m]) :=
          setIntegral_congr_fun hfrontierMeas hEq
  have hfluxIntegrable (i : Fin n) : IntegrableOn (fluxY i) (frontier O) μHE[m] :=
    (hpiece i).1
  have hsumDiv :
      (∫ x in O, (∑ i : Fin n, divY i x) ∂volume) =
        ∑ i : Fin n, (∫ x in O, divY i x ∂volume) := by
    simpa using (integral_finsetSum
      (μ := volume.restrict O) (Finset.univ : Finset (Fin n))
      (f := divY) (fun i _ ↦ hdivIntegrable i))
  have hsumFlux :
      (∫ x in frontier O, (∑ i : Fin n, fluxY i x) ∂μHE[m]) =
        ∑ i : Fin n, (∫ x in frontier O, fluxY i x ∂μHE[m]) := by
    simpa using (integral_finsetSum
      (μ := (μHE[m] : Measure E).restrict (frontier O))
      (Finset.univ : Finset (Fin n)) (f := fluxY)
      (fun i _ ↦ hfluxIntegrable i))
  refine ⟨?_, ?_⟩
  · exact (integrable_finsetSum Finset.univ (fun i _ ↦ hfluxIntegrable i)).congr
      (Filter.Eventually.of_forall fun x ↦ (hfluxsum x).symm)
  · calc
      (∫ x in O, divX x ∂volume) =
          (∫ x in O, (∑ i : Fin n, divY i x) ∂volume) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hdivsum
      _ = ∑ i : Fin n, (∫ x in O, divY i x ∂volume) := hsumDiv
      _ = ∑ i : Fin n, (∫ x in frontier O, fluxY i x ∂μHE[m]) :=
            Finset.sum_congr rfl fun i _ ↦ (hpiece i).2
      _ = (∫ x in frontier O, (∑ i : Fin n, fluxY i x) ∂μHE[m]) := hsumFlux.symm
      _ = (∫ x in frontier O, inner ℝ (X x) (ν x) ∂μHE[m]) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x ↦ (hfluxsum x).symm

end EyringKramer.Poisson.Green

end
