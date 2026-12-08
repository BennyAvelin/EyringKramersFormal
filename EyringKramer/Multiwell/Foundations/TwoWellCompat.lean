/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Multiwell.Foundations.WeightedSobolev

/-!
# Compatibility with the two-well Gibbs and Sobolev definitions

The function-level definitions specialize to the two-well formulas on the underlying
potential. The two-well zero condition here is on the interior of its target.
-/

public section

open Set

namespace EyringKramer.Multiwell

variable {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)

theorem twoWell_gibbsDensity_eq : EyringKramer.gibbsDensity V ε = gibbsDensity V.U ε :=
  rfl

theorem twoWell_gibbs_eq : EyringKramer.gibbs V ε = gibbs V.U ε :=
  rfl

theorem twoWell_ekGenerator_eq : EyringKramer.ekGenerator V ε = gibbsGenerator V.U ε :=
  rfl

theorem twoWell_energyForm_eq : EyringKramer.energyForm V ε = gibbsEnergy V.U ε :=
  rfl

theorem twoWell_memWeightedH1_eq : EyringKramer.MemWeightedH1 V ε = MemWeightedH1 V.U ε :=
  rfl

theorem twoWell_memVB_iff {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    EyringKramer.MemVB Tm ε u g ↔ MemWeightedH1ZeroOn V.U ε (interior Tm.B) u g :=
  Iff.rfl

theorem twoWell_h1Jet_eq : EyringKramer.H1Jet V ε = H1Jet V.U ε :=
  rfl

theorem twoWell_jetValue_eq (J : EyringKramer.H1Jet V ε) :
    EyringKramer.jetValue J = jetValue J :=
  rfl

theorem twoWell_jetGradient_eq (J : EyringKramer.H1Jet V ε) :
    EyringKramer.jetGradient J = jetGradient J :=
  rfl

theorem twoWell_weightedH1_eq :
    EyringKramer.weightedH1 V ε = weightedH1 V.isEKPotential.smooth.continuous.measurable ε :=
  Submodule.ext fun _ => Iff.rfl

end EyringKramer.Multiwell

end
