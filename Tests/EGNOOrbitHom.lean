/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:50:11 +08:00
-/
import CatLib.TensorCategory.Module.OrbitHomFiber

/-! Reconstruction from the module category of vector spaces for EGNO 7.12.24. -/

open CategoryTheory MonoidalCategory CatLib
open scoped MonoidalLeftAction

universe u w
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type*} [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [Simple (𝟙_ C)]
  {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

example (E : M ≌ FGModuleCat.{u} k) [E.functor.Linear k] :
    ∃ P : FiniteFiberFunctor k C, ∃ e : ModuleEquivalence C M P.Vec, e.toFunctor.Linear k :=
  OrbitHom.exists_fiber k C E

example (m : M) [Simple m] [(OrbitHom.hom k m).IsEquivalence] (X : C) :
    ((OrbitHom.fiber k C m).F.obj X) = FGModuleCat.of k (m ⟶ X ⊙ₗ m) := rfl

#print axioms OrbitHom.hom_isEquivalence
#print axioms OrbitHom.comparison_isIso
#print axioms OrbitHom.monoidal
#print axioms OrbitHom.leftLinear
#print axioms OrbitHom.exists_fiber
