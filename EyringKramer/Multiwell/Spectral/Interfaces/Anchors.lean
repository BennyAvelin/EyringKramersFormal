/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
import EyringKramer.Multiwell.Comparison.ReferenceMeanBounds
import EyringKramer.Multiwell.Spectral.Interfaces.Targets

/-! # The common anchor vector

The Lebesgue-average vector is shared by localization and continuum comparison.
Linearity requires integrability on the supplied reference cubes.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Spectral

/-- Supplied anchor cubes satisfy the geometric bounds and have zero mean on target vertices. -/
theorem anchor_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}
    (G : ClusterGraph L) (_N : SaddleNeighborhoods A 0)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (_href : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val)
    (ηa : ℝ) (_hηa : 0 < ηa)
    (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (D : Finset (Set (Point d))) (_hDV : D ⊆ G.V) (ε : Noise)
    (f : Point d → ℝ) (g : Point d → Point d)
    (_hf : MemWeightedH1ZeroOn U.U ε (targetSet A D) f g) :
    (∀ v, (Q v).cube.center = (ref v).val.val ∧
      closure (Q v).cube.set ⊆ A.ball (ref v).val ∧
      sSup (U.U '' (Q v).cube.set) < U.U (ref v).val.val + ηa / 8) ∧
    ∀ v : ↥G.V, v.val ∈ D →
      EyringKramer.Multiwell.Comparison.referenceMean (Q v).cube.set f = 0 := by
  refine ⟨fun v => ⟨(Q v).center, (Q v).inside_ball, (Q v).height⟩, ?_⟩
  intro v hv
  have hCubeTarget : (Q v).cube.set ⊆ targetSet A D := by
    rw [(Interfaces.targetSet_eq_clusterBalls A D).1]
    intro x hx
    have hBall : x ∈ A.ball (ref v).val := (Q v).inside_ball (subset_closure hx)
    have hCluster : x ∈ A.clusterBalls v.val :=
      MinimumBalls.mem_clusterBalls.mpr ⟨(ref v).val, (ref v).property, hBall⟩
    exact mem_iUnion.mpr ⟨v.val, mem_iUnion.mpr ⟨hv, hCluster⟩⟩
  exact EyringKramer.Multiwell.Comparison.reference_mean_eq_of_ae_const (Q v) f 0
    (_hf.2.mono fun _ hx hxCube => hx (hCubeTarget hxCube))

/-- The vector of Lebesgue means over the reference cubes of the free vertices. -/
def anchorVector
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}
    (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa : ℝ) (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (f : Point d → ℝ) : FreeVector G D :=
  WithLp.toLp 2 (fun v => EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f)

/-- The anchor vector depends only on the volume-a.e. representative. -/
theorem anchorVector_congr_ae
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}
    (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa : ℝ) (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (f g : Point d → ℝ) (hfg : f =ᵐ[volume] g) :
    anchorVector G D ref ηa Q f = anchorVector G D ref ηa Q g := by
  ext v
  change EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f =
    EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set g
  unfold EyringKramer.Multiwell.Comparison.referenceMean
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae hfg)

/-- Linearity on functions integrable on the actual reference cubes. -/
theorem anchorVector_add_smul
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}
    (G : ClusterGraph L) (D : Finset (Set (Point d)))
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (ηa : ℝ) (Q : ∀ v, EyringKramer.Multiwell.Comparison.ReferenceCube (ref v).val ηa)
    (f g : Point d → ℝ)
    (hf : ∀ v : ↥G.V, IntegrableOn f (Q v).cube.set volume)
    (hg : ∀ v : ↥G.V, IntegrableOn g (Q v).cube.set volume) (a b : ℝ) :
    anchorVector G D ref ηa Q (fun x => a * f x + b * g x) =
      a • anchorVector G D ref ηa Q f + b • anchorVector G D ref ηa Q g := by
  ext v
  change EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set
      (fun x => a * f x + b * g x) =
    a * EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set f +
      b * EyringKramer.Multiwell.Comparison.referenceMean (Q v.val).cube.set g
  unfold EyringKramer.Multiwell.Comparison.referenceMean
  rw [integral_add ((hf v.val).const_mul a) ((hg v.val).const_mul b),
    integral_const_mul, integral_const_mul]
  ring

end EyringKramer.Multiwell.Spectral

end
