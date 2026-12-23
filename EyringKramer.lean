/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# Eyring–Kramers law

The Eyring–Kramers library proves small-noise expansions for capacity and mean hitting time
in two-well potentials, treats multiwell landscapes with tied saddle heights, and compares
slow Dirichlet min–max values to a grounded network pencil. It uses a hierarchy of merger
pencils to compare and expand the min–max values for Morse potentials and describe the
effect of pinning deeper minima.

Import frozen definitions and theorems individually from `EyringKramer/Frozen/`.
-/
