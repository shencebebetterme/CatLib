/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:20:38 +08:00
-/
import CatLib.TensorCategory.Module.MoritaCompositionWitness
import CatLib.TensorCategory.Module.RegularDual

open CatLib CategoryTheory

universe u
variable (k : Type*) [Field k] {C D L : Type u}
    [Category.{u} C] [Category.{u} D] [Category.{u} L]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k L]

example : AreCategoricallyMoritaEquivalent.{u,u} k C C :=
  areCategoricallyMoritaEquivalent_refl k C

example (h : AreCategoricallyMoritaEquivalent.{u,u} k C D) :
    AreCategoricallyMoritaEquivalent.{u,u} k D C :=
  h.symm_of_finiteTensor

example (h : AreCategoricallyMoritaEquivalent.{u,u} k C D)
    (g : AreCategoricallyMoritaEquivalent.{u,u} k D L) :
    AreCategoricallyMoritaEquivalent.{u,u} k C L :=
  h.trans_of_finiteTensor g

#print axioms MoritaDualEquivalence.endEquivalence_linear
#print axioms MoritaDualEquivalence.ofEndComparison
#print axioms MoritaDualEquivalence.transOfFaithful
#print axioms AreCategoricallyMoritaEquivalent.trans_of_finiteTensor
