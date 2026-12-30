/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.Step.Comap
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

@[expose] public section
open CatLib

/-!
# The restriction of a class out of the trivial module

A map of bialgebras restricts a class of `Ext(k, W)` to a class of `Ext(k, R W)`.

* `HopfCohomology.restrictClass`: the restricted class.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace CatLib.HopfCohomology

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- A class from the trivial module, restricted along a map of bialgebras. -/
def restrictClass (j : K →ₐc[k] H) {W : ModuleCat.{u} H} {n : ℕ}
    (x : Ext.{u} (HopfCohomology.trivial k H) W n) :
    Ext.{u} (HopfCohomology.trivial k K)
      ((ModuleCat.restrictScalars (ringHomOf j)).obj W) n :=
  (Ext.mk₀ (comapTrivialIso j).inv).comp
    (x.mapExactFunctor (ModuleCat.restrictScalars (ringHomOf j))) (zero_add n)

/-- The restriction of a composite. -/
theorem restrictClass_comp (j : K →ₐc[k] H) {W V : ModuleCat.{u} H} {n e m : ℕ}
    (x : Ext.{u} (HopfCohomology.trivial k H) W n) (φ : Ext.{u} W V e) (h : n + e = m) :
    restrictClass j (x.comp φ h) = (restrictClass j x).comp
      (φ.mapExactFunctor (ModuleCat.restrictScalars (ringHomOf j))) h := by
  rw [restrictClass, restrictClass, Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ (zero_add n) h (by omega)]

end CatLib.HopfCohomology

end
