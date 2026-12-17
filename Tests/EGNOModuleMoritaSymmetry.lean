/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:18:29 +08:00
-/
import CatLib.TensorCategory.Module.MoritaSymmetry

open CategoryTheory CatLib

#check MoritaDualEquivalence.symmOfFaithful
#check AreCategoricallyMoritaEquivalent.symm_of_finiteTensor
#print axioms MoritaDualEquivalence.symmOfFaithful
#print axioms AreCategoricallyMoritaEquivalent.symm_of_finiteTensor

universe u
example {k : Type*} [Field k] {C D : Type u} [Category.{u} C] [Category.{u} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{u,u} k C D) :
    AreCategoricallyMoritaEquivalent.{u,u} k D C :=
  h.symm_of_finiteTensor
