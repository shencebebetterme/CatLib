/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:51:24 +08:00
-/
import CatLib.TensorCategory.Module.OrbitEnd

open CategoryTheory MonoidalCategory CatLib
open scoped Classical

#check ModuleFunctor.scalar_of_orbit
#check ModuleFunctor.orbitScalars
#check ModuleFunctor.idEndEquivOfSplit
#check ModuleFunctor.idEndEquiv
#check ModuleFunctor.idEndEquiv_app
#check DualModuleCategory.unitEndEquiv
#check DualModuleCategory.unitEndEquiv_app
#check DualModuleCategory.unitEndEquiv_symm_app

#print axioms IsInternalModuleDirectSum.scalarEnd
#print axioms ModuleFunctor.scalar_presentation_of_orbit
#print axioms ModuleFunctor.scalar_of_orbit
#print axioms ModuleFunctor.orbitScalars
#print axioms ModuleFunctor.idEndEquivOfSplit
#print axioms ModuleFunctor.idEndEquiv
#print axioms ModuleFunctor.idEndEquiv_app
#print axioms ModuleFunctor.idEndEquiv_symm_app
#print axioms DualModuleCategory.unitEndForget
#print axioms DualModuleCategory.unitEndEquiv
#print axioms DualModuleCategory.unitEndEquiv_app
#print axioms DualModuleCategory.unitEndEquiv_symm_app

variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

example (i j : ActionOrbit k h) {X : M} (hx : actionComponent k h j X) :
    ((DualModuleCategory.unitEndEquiv k h).symm
      (fun o => if o = i then 1 else 0)).asHom.unmop.hom.hom.app X =
        if j = i then 𝟙 X else 0 := by
  rw [DualModuleCategory.unitEndEquiv_symm_app k h _ j hx]
  split <;> simp <;> rfl
