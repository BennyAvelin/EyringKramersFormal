/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddle
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Foundations.Shift
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Spectral.Interfaces.Targets
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-! # Potential shifts in the spectral setting -/

public section

open scoped Laplacian

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- Subtracting a constant preserves the Morse and confinement conditions and shifts the
constant in each quadratic lower bound. -/
theorem exists_shifted_potential {d : ℕ} (U : MorsePotential d) (c : ℝ) :
    ∃ Uhat : MorsePotential d, Uhat.U = (fun x => U.U x - c) ∧
      (∀ x, fderiv ℝ Uhat.U x = fderiv ℝ U.U x) ∧
      (∀ x, gradient Uhat.U x = gradient U.U x) ∧
      (∀ x, Δ Uhat.U x = Δ U.U x) ∧
      (∀ x, hessianMatrix Uhat.U Uhat.smooth x = hessianMatrix U.U U.smooth x) ∧
      ∀ (a b : ℝ), (∀ x, a * ‖x‖^2 - b ≤ U.U x) →
        ∀ x, a * ‖x‖^2 - (b + c) ≤ Uhat.U x := by
  let V := fun x => U.U x - c
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) V := U.smooth.sub contDiff_const
  have hDeriv (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ V x = fderiv ℝ U.U x :=
    fderiv_sub_const c
  have hGrad (x : EuclideanSpace ℝ (Fin d)) : gradient V x = gradient U.U x := by
    simpa only [V, sub_eq_add_neg] using (TauCeti.gradient_add_const (f := U.U) (x := x) (-c))
  have hLap (x : EuclideanSpace ℝ (Fin d)) : Δ V x = Δ U.U x := by
    have h₂ : ContDiffAt ℝ 2 U.U x := U.smooth.contDiffAt.of_le (by norm_cast)
    change (Δ (U.U - (fun _ : EuclideanSpace ℝ (Fin d) => c))) x = Δ U.U x
    rw [h₂.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const,
      Pi.zero_apply, sub_zero]
  have hHessian (x : EuclideanSpace ℝ (Fin d)) :
      hessianMatrix V hSmooth x = hessianMatrix U.U U.smooth x := by
    have hV : V = (fun y => U.U y + -c) := funext fun y => sub_eq_add_neg (U.U y) c
    revert hSmooth
    rw [hV]
    exact fun h => hessianMatrix_add_const U.U U.smooth (-c) h x
  have hLower (a b : ℝ) (hb : ∀ x, a * ‖x‖ ^ 2 - b ≤ U.U x)
      (x : EuclideanSpace ℝ (Fin d)) : a * ‖x‖ ^ 2 - (b + c) ≤ V x := by
    rw [← sub_sub]
    exact sub_le_sub_right (hb x) c
  let Uhat : MorsePotential d := {
    U := V
    dim_pos := U.dim_pos
    smooth := hSmooth
    quadratic_lower := by
      obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
      exact ⟨a, ha, b + c, hLower a b hb⟩
    confinement := by
      obtain ⟨K, hK, hconf⟩ := U.confinement
      refine ⟨K, hK, fun x hx => ?_⟩
      rw [hGrad, hLap]
      exact hconf x hx
    morse := by
      intro x hx
      rw [hHessian]
      exact U.morse x ((hDeriv x).symm.trans hx) }
  exact ⟨Uhat, rfl, hDeriv, hGrad, hLap, hHessian, hLower⟩

private theorem hessianMatrix_eq_of_potential_eq {d : ℕ} {U V : MorsePotential d}
    (hUV : U.U = V.U) (x : Point d) :
    hessianMatrix U.U U.smooth x = hessianMatrix V.U V.smooth x := by
  suffices h : ∀ hSmooth : ContDiff ℝ (⊤ : ℕ∞) U.U,
      hessianMatrix U.U hSmooth x = hessianMatrix V.U V.smooth x from h U.smooth
  rw [hUV]
  exact fun _ => rfl

/-- A constant shift preserves the common index-one level and the saddle locations. -/
theorem exists_shifted_height {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c) :
    ∃ Lhat : CommonHeight Uhat, Lhat.H = L.H - c ∧
      ∃ ez : HeightSaddle L ≃ HeightSaddle Lhat, ∀ z, (ez z).val = z.val := by
  obtain ⟨V, hV, hD, _, _, hH, _⟩ := exists_shifted_potential U c
  have hUV : Uhat.U = V.U := hU.trans hV.symm
  have hDeriv (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ Uhat.U x = fderiv ℝ U.U x := by
    rw [hUV]
    exact hD x
  have hHessian (x : Point d) :=
    (hessianMatrix_eq_of_potential_eq hUV x).trans (hH x)
  let Lhat : CommonHeight Uhat := {
    H := L.H - c
    index_one := by
      intro x hx hheight
      rw [hHessian]
      apply L.index_one x ((hDeriv x).symm.trans hx)
      exact sub_left_inj.mp ((congrFun hU x).symm.trans hheight) }
  let ez : HeightSaddle L ≃ HeightSaddle Lhat := Equiv.subtypeEquivRight fun x => by
    change (fderiv ℝ U.U x = 0 ∧ U.U x = L.H) ↔
      (fderiv ℝ Uhat.U x = 0 ∧ Uhat.U x = L.H - c)
    rw [hDeriv, hU, sub_left_inj]
  exact ⟨Lhat, rfl, ez, fun _ => rfl⟩

-- The frame comparison uses equality of the saddle points.
set_option linter.unusedVariables false in
/-- A constant shift preserves the canonical saddle frame and its Taylor data of order at
least two at the same saddle point. -/
theorem exists_shifted_frame {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c) (z : HeightSaddle L)
    (zhat : HeightSaddle Lhat) (hz : zhat.val = z.val) (F : SaddleFrame z) :
    ∃ Fhat : SaddleFrame zhat, zhat.axis = z.axis ∧ zhat.lam = z.lam ∧
      zhat.precision = z.precision ∧ Fhat.data.lam = F.data.lam ∧ Fhat.data.e = F.data.e ∧
      Fhat.data.S = F.data.S ∧ ∀ n : ℕ, 2 ≤ n → Fhat.data.P n = F.data.P n := by
  obtain ⟨V, hV, _, _, _, hH, _⟩ := exists_shifted_potential U c
  have hHessian : hessianMatrix Uhat.U Uhat.smooth zhat.val =
      hessianMatrix U.U U.smooth z.val := by
    rw [hz]
    exact (hessianMatrix_eq_of_potential_eq (hU.trans hV.symm) z.val).trans (hH z.val)
  have hProj : zhat.proj = z.proj := by
    simp only [HeightSaddle.proj, hHessian]
  have hAxis : zhat.axis = z.axis := by
    simp only [HeightSaddle.axis, hProj]
  have hLam : zhat.lam = z.lam := by
    simp only [HeightSaddle.lam, hAxis, hHessian]
  have hPrecision : zhat.precision = z.precision := by
    simp only [HeightSaddle.precision, hHessian, hLam, hAxis]
  let Fhat : SaddleFrame zhat :=
    ⟨hLam ▸ F.lam_pos, hAxis ▸ F.norm_axis, hPrecision ▸ F.posDef⟩
  refine ⟨Fhat, hAxis, hLam, hPrecision, hLam, hAxis, hPrecision, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    simp only [SaddleFrame.data, jet, hz, hU, sub_eq_add_neg,
      TauCeti.iteratedFDeriv_succ_add_const]

/-- A constant shift preserves the supplied saddle box and its physical cutoff data. -/
theorem exists_shifted_box {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c) (z : HeightSaddle L)
    (zhat : HeightSaddle Lhat) (hz : zhat.val = z.val) (N : SaddleBox z) :
    ∃ Nhat : SaddleBox zhat, Nhat.r = N.r ∧ Nhat.p = N.p ∧ Nhat.domain = N.domain ∧
      saddleQuadratics zhat = saddleQuadratics z ∧
      LocalSaddle.lifting Nhat = LocalSaddle.lifting N ∧
      LocalSaddle.collar Nhat = LocalSaddle.collar N ∧
      LocalSaddle.innerCollar Nhat = LocalSaddle.innerCollar N ∧
      ∀ χ, LocalSaddle.IsBoxCutoff Nhat χ ↔ LocalSaddle.IsBoxCutoff N χ := by
  obtain ⟨hlam, hnorm, _, _, _, _, hpos, _⟩ := Geometry.height_saddle_axis_spec z
  let F : SaddleFrame z := ⟨hlam, hnorm, hpos⟩
  obtain ⟨_, hAxis, hLam, hPrecision, _⟩ :=
    exists_shifted_frame c Uhat hU Lhat hL z zhat hz F
  have hQuadratics : saddleQuadratics zhat = saddleQuadratics z := by
    funext x
    simp only [saddleQuadratics, hz, hAxis, hLam, hPrecision]
  have hDeriv (x : Point d) : fderiv ℝ Uhat.U x = fderiv ℝ U.U x := by
    rw [hU]
    exact fderiv_sub_const c
  let Nhat : SaddleBox zhat := {
    r := N.r
    radius_pos := N.radius_pos
    p := N.p
    smooth := N.smooth
    monotone := N.monotone
    bounds := N.bounds
    step := by
      intro s hs
      rw [hLam] at hs
      exact N.step s hs
    taylor := by
      intro x hx hy
      rw [hQuadratics] at hx hy ⊢
      rw [hU, hL]
      have hResidual : U.U x - c - (L.H - c - (saddleQuadratics z x).1 +
          (saddleQuadratics z x).2) =
          U.U x - (L.H - (saddleQuadratics z x).1 + (saddleQuadratics z x).2) := by
        ring
      rw [hResidual]
      exact N.taylor x hx hy
    derivative := by
      intro x hx hy hj
      rw [hQuadratics] at hx hy hj
      simpa only [hz, hAxis, hLam, hDeriv] using N.derivative x hx hy hj }
  have hDomain : Nhat.domain = N.domain := by
    simp only [SaddleBox.domain, Nhat, hQuadratics]
  refine ⟨Nhat, rfl, rfl, hDomain, hQuadratics, ?_, ?_, ?_, ?_⟩
  · funext x
    simp only [LocalSaddle.lifting, Nhat, hz, hAxis]
  · simp only [LocalSaddle.collar, hDomain, hQuadratics, Nhat]
  · simp only [LocalSaddle.innerCollar, hDomain, hQuadratics, Nhat]
  · intro χ
    simp only [LocalSaddle.IsBoxCutoff, hDomain, hQuadratics, Nhat]

/-- A constant shift preserves the strict sublevel and its clusters, as well as targets
and exteriors for minimum balls with matching centres and radii. -/
theorem shifted_clusters_targets {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c) :
    {x | Uhat.U x < Lhat.H} = {x | U.U x < L.H} ∧
      (∀ v : Set (Point d), IsCluster Lhat v ↔ IsCluster L v) ∧
      ∀ (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima),
        (∀ m, (em m).val = m.val) → (∀ m, Ahat.radius (em m) = A.radius m) →
        ∀ D : Finset (Set (Point d)),
          targetSet Ahat D = targetSet A D ∧ exteriorSet Ahat D = exteriorSet A D := by
  have hSublevel : {x | Uhat.U x < Lhat.H} = {x | U.U x < L.H} := by
    ext x
    simp only [Set.mem_ofPred_eq, hU, hL, sub_lt_sub_iff_right]
  refine ⟨hSublevel, ?_, ?_⟩
  · intro v
    change (∃ x ∈ {y | Uhat.U y < Lhat.H},
        v = connectedComponentIn {y | Uhat.U y < Lhat.H} x) ↔
      (∃ x ∈ {y | U.U y < L.H}, v = connectedComponentIn {y | U.U y < L.H} x)
    rw [hSublevel]
  · intro A Ahat em hm hr D
    have hBalls (v : Set (Point d)) : Ahat.clusterBalls v = A.clusterBalls v := by
      change (⋃ m : ↥Ahat.minima, ⋃ _ : m.val ∈ v, Ahat.ball m) =
        ⋃ m : ↥A.minima, ⋃ _ : m.val ∈ v, A.ball m
      symm
      apply Set.iUnion_congr_of_surjective em em.surjective
      intro m
      simp only [MinimumBalls.ball, hm m, hr m]
    have hUnion : (⋃ v ∈ D, Ahat.clusterBalls v) = ⋃ v ∈ D, A.clusterBalls v :=
      Set.iUnion_congr fun v => Set.iUnion_congr fun _ => hBalls v
    obtain ⟨hTarget, hExterior, _⟩ := Interfaces.targetSet_eq_clusterBalls A D
    obtain ⟨hTargetHat, hExteriorHat, _⟩ := Interfaces.targetSet_eq_clusterBalls Ahat D
    rw [hTarget, hTargetHat, hExterior, hExteriorHat, hUnion]
    exact ⟨rfl, rfl⟩

/-- Shifting the potential and the common height preserves the supplied minimum balls. -/
theorem exists_shifted_minimum_balls {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c) (A : MinimumBalls L) :
    ∃ (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima),
      Ahat.minima = A.minima ∧ (∀ m, (em m).val = m.val) ∧
      (∀ m, Ahat.radius (em m) = A.radius m) ∧ (∀ m, Ahat.ball (em m) = A.ball m) ∧
      ∀ v : Set (Point d), Ahat.clusterBalls v = A.clusterBalls v := by
  have hSublevel := (shifted_clusters_targets c Uhat hU Lhat hL).1
  have hSuperlevel : {x | Lhat.H < Uhat.U x} = {x | L.H < U.U x} := by
    ext x
    simp only [Set.mem_ofPred_eq, hU, hL, sub_lt_sub_iff_right]
  obtain ⟨V, hV, _, hGrad, _, _, _⟩ := exists_shifted_potential U c
  have hField : (fun y => -gradient Uhat.U y) = (fun y => -gradient U.U y) := by
    rw [hU.trans hV.symm]
    exact funext fun y => congrArg Neg.neg (hGrad y)
  let Ahat : MinimumBalls Lhat := {
    minima := A.minima
    mem_minima := by
      intro x
      rw [A.mem_minima x]
      simp only [IsLocalMin, IsMinFilter, hU, sub_le_sub_iff_right]
    radius := A.radius
    radius_pos := A.radius_pos
    disjoint := A.disjoint
    below := by
      intro m hm
      rw [hSublevel]
      apply A.below m
      simpa only [hU, hL, sub_lt_sub_iff_right] using hm
    above := by
      intro m hm
      rw [hSuperlevel]
      apply A.above m
      simpa only [hU, hL, sub_lt_sub_iff_right] using hm
    invariant := by
      intro m x hx t ht
      rw [hField]
      exact A.invariant m x hx t ht
    attracts := by
      intro m x hx
      rw [hField]
      exact A.attracts m x hx }
  exact ⟨Ahat, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Transport the neighborhood family at arbitrary compatible source and target depths. -/
theorem exists_shifted_neighborhoods_at_depth {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (ez : HeightSaddle L ≃ HeightSaddle Lhat) (hz : ∀ z, (ez z).val = z.val)
    (b bhat : ℝ) (hb : bhat = b - c) (N : SaddleNeighborhoods A b) :
    ∃ Nhat : SaddleNeighborhoods Ahat bhat, Nhat.s = N.s - c ∧
      ∀ z, (Nhat.box (ez z)).r = (N.box z).r ∧ (Nhat.box (ez z)).p = (N.box z).p ∧
        (Nhat.box (ez z)).domain = (N.box z).domain := by
  obtain ⟨hSublevel, hClusters, _⟩ := shifted_clusters_targets c Uhat hU Lhat hL
  have hBelow (x : Point d) : Uhat.U x < Lhat.H ↔ U.U x < L.H :=
    Set.ext_iff.mp hSublevel x
  have hSlice : {x | Uhat.U x < N.s - c} = {x | U.U x < N.s} := by
    ext x
    simp only [Set.mem_ofPred_eq, hU, sub_lt_sub_iff_right]
  have hAbove : {x | N.s - c < Uhat.U x} = {x | N.s < U.U x} := by
    ext x
    simp only [Set.mem_ofPred_eq, hU, sub_lt_sub_iff_right]
  have hDeriv (x : Point d) : fderiv ℝ Uhat.U x = fderiv ℝ U.U x := by
    rw [hU]
    exact fderiv_sub_const c
  have hBall (m : ↥A.minima) :
      Metric.closedBall (em m).val (Ahat.radius (em m)) =
        Metric.closedBall m.val (A.radius m) := by
    rw [hm m, hr m]
  have hBoxes (zhat : HeightSaddle Lhat) :
      ∃ B : SaddleBox zhat, B.r = (N.box (ez.symm zhat)).r ∧
        B.p = (N.box (ez.symm zhat)).p ∧ B.domain = (N.box (ez.symm zhat)).domain := by
    have hPoint : zhat.val = (ez.symm zhat).val := by
      simpa only [Equiv.apply_symm_apply] using hz (ez.symm zhat)
    obtain ⟨B, hRadius, hProfile, hDomain, _⟩ :=
      exists_shifted_box c Uhat hU Lhat hL (ez.symm zhat) zhat hPoint (N.box (ez.symm zhat))
    exact ⟨B, hRadius, hProfile, hDomain⟩
  choose box hBox using hBoxes
  have hDomain (zhat : HeightSaddle Lhat) :
      (box zhat).domain = (N.box (ez.symm zhat)).domain :=
    (hBox zhat).2.2
  let Nhat : SaddleNeighborhoods Ahat bhat := {
    s := N.s - c
    above_h := hb.symm ▸ sub_lt_sub_right N.above_h c
    below_H := hL.symm ▸ sub_lt_sub_right N.below_H c
    above_critical := by
      intro x hx hheight
      rw [hDeriv x] at hx
      rw [hU, sub_lt_sub_iff_right]
      exact N.above_critical x hx ((hBelow x).mp hheight)
    connected_below := by
      intro v hv
      rw [hSlice]
      exact N.connected_below v ((hClusters v).mp hv)
    above_balls := by
      intro mhat hheight
      obtain ⟨m, rfl⟩ := em.surjective mhat
      rw [hBall m, hSlice]
      exact N.above_balls m (by simpa only [hm m] using (hBelow _).mp hheight)
    box := box
    above_level := by
      intro z
      rw [hDomain z, hAbove]
      exact N.above_level (ez.symm z)
    disjoint := by
      intro z w hzw
      rw [hDomain z, hDomain w]
      exact N.disjoint (ez.symm.injective.ne hzw)
    avoids_balls := by
      intro z mhat
      obtain ⟨m, rfl⟩ := em.surjective mhat
      rw [hDomain z, hBall m]
      exact N.avoids_balls (ez.symm z) m }
  refine ⟨Nhat, rfl, fun z => ?_⟩
  have h := hBox (ez z)
  rw [ez.symm_apply_apply z] at h
  exact h

/-- Shifting by the depth preserves the supplied saddle neighborhoods at depth zero,
with the same physical boxes and the connecting level shifted by the same constant. -/
theorem exists_shifted_neighborhoods {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (ez : HeightSaddle L ≃ HeightSaddle Lhat) (hz : ∀ z, (ez z).val = z.val)
    (N : SaddleNeighborhoods A c) :
    ∃ Nhat : SaddleNeighborhoods Ahat 0, Nhat.s = N.s - c ∧
      ∀ z, (Nhat.box (ez z)).r = (N.box z).r ∧ (Nhat.box (ez z)).p = (N.box z).p ∧
        (Nhat.box (ez z)).domain = (N.box z).domain := by
  exact exists_shifted_neighborhoods_at_depth c Uhat hU Lhat hL A Ahat em hm hr ez hz
    c 0 (sub_self c).symm N

open Classical in
/-- Shifting the potential transports the retained saddle graph with its original labels,
incidence and orientations. -/
theorem exists_shifted_graph {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (ez : HeightSaddle L ≃ HeightSaddle Lhat) (hz : ∀ z, (ez z).val = z.val)
    (G : ClusterGraph L) :
    ∃ Ghat : ClusterGraph Lhat, Ghat.V = G.V ∧ Ghat.E = G.E.image ez ∧
      (∀ z, Ghat.tail (ez z) = G.tail z) ∧ (∀ z, Ghat.head (ez z) = G.head z) ∧
      ∀ z, Ghat.orientation (ez z) = G.orientation z := by
  classical
  have hClusters := (shifted_clusters_targets c Uhat hU Lhat hL).2.1
  obtain ⟨V, hV, _, _, _, hH, _⟩ := exists_shifted_potential U c
  have hHessian (x : Point d) :=
    (hessianMatrix_eq_of_potential_eq (hU.trans hV.symm) x).trans (hH x)
  have hProj (z : HeightSaddle L) : (ez z).proj = z.proj := by
    simp only [HeightSaddle.proj, hz, hHessian]
  have hAxis (z : HeightSaddle L) : (ez z).axis = z.axis := by
    simp only [HeightSaddle.axis, hProj]
  let Ghat : ClusterGraph Lhat := {
    V := G.V
    vertices_nonempty := G.vertices_nonempty
    E := G.E.image ez
    orientation := fun z => G.orientation (ez.symm z)
    tail := fun z => G.tail (ez.symm z)
    head := fun z => G.head (ez.symm z)
    vertex_cluster := fun v hv => (hClusters v).mpr (G.vertex_cluster v hv)
    tail_cluster := fun z => (hClusters _).mpr (G.tail_cluster (ez.symm z))
    head_cluster := fun z => (hClusters _).mpr (G.head_cluster (ez.symm z))
    sides := by
      intro z
      obtain ⟨w, rfl⟩ := ez.surjective z
      simpa only [Equiv.symm_apply_apply, hz, hAxis] using G.sides w
    endpoints_mem := by
      intro z hzE
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzE
      simpa only [Equiv.symm_apply_apply] using G.endpoints_mem w hw
    complete := by
      intro z hne hmem
      exact Finset.mem_image.mpr
        ⟨ez.symm z, G.complete (ez.symm z) hne hmem, ez.apply_symm_apply z⟩
    connected := by
      intro v hv w hw
      apply Relation.ReflTransGen.mono ?_ v w (G.connected v hv w hw)
      intro a b hab
      obtain ⟨z, hzE, hends⟩ := hab
      refine ⟨ez z, Finset.mem_image.mpr ⟨z, hzE, rfl⟩, ?_⟩
      simpa only [Equiv.symm_apply_apply] using hends }
  exact ⟨Ghat, rfl, rfl, fun z => by simp only [Ghat, Equiv.symm_apply_apply],
    fun z => by simp only [Ghat, Equiv.symm_apply_apply],
    fun z => by simp only [Ghat, Equiv.symm_apply_apply]⟩

/-- Shifting the potential transports the supplied start, preserving its physical data
and absorbing set while shifting its minimum height by the same constant. -/
theorem exists_shifted_start {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (c : ℝ) (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (G : ClusterGraph L) (Ghat : ClusterGraph Lhat) (hV : Ghat.V = G.V)
    (P : ClusterStart G A) :
    ∃ P_hat : ClusterStart Ghat Ahat, P_hat.h = P.h - c ∧ P_hat.D = P.D ∧
      P_hat.u.val.val = P.u.val.val ∧ P_hat.m = em P.m ∧
      absorbingSet P_hat = absorbingSet P := by
  let uhat : {v : ↥Ghat.V // v.val ∉ P.D} :=
    ⟨⟨P.u.val.val, by rw [hV]; exact P.u.val.property⟩, P.u.property⟩
  let P_hat : ClusterStart Ghat Ahat := {
    h := P.h - c
    h_lt_H := hL.symm ▸ sub_lt_sub_right P.h_lt_H c
    D := P.D
    targets_subset := by rw [hV]; exact P.targets_subset
    targets_nonempty := P.targets_nonempty
    u := uhat
    m := em P.m
    m_mem := by
      change (em P.m).val ∈ P.u.val.val
      rw [hm]
      exact P.m_mem
    m_height := by simp only [hU, hm, P.m_height]
    nontarget_depth := by
      intro ahat ha
      obtain ⟨a, rfl⟩ := em.surjective ahat
      rw [hU, hm, sub_le_sub_iff_right]
      apply P.nontarget_depth a
      simpa only [hm] using ha
    depth_in_component := by
      intro ahat ha hheight
      obtain ⟨a, rfl⟩ := em.surjective ahat
      rw [hU, hm, sub_left_inj] at hheight
      rw [hV, hm]
      apply P.depth_in_component a
      · simpa only [hm] using ha
      · exact hheight }
  refine ⟨P_hat, rfl, rfl, rfl, rfl, ?_⟩
  change targetSet Ahat P.D = targetSet A P.D
  exact ((shifted_clusters_targets c Uhat hU Lhat hL).2.2 A Ahat em hm hr P.D).1

end EyringKramer.Multiwell.Spectral.Normalization
