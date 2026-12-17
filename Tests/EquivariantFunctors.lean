/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:38:54 +08:00
-/
import CatLib.TensorCategory.Equivariantization.MonoidalFunctor
import CatLib.TensorCategory.Deequivariantization.RecoveryAction

/-! # Equivariantization of functors, transformations and equivalences -/

open CategoryTheory CatLib CatLib.EquivariantObject CatLib.CategoricalGroupAction
open scoped CatLib.CentralMonObj
noncomputable section

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
  [CategoricalGroupAction G C] [CategoricalGroupAction G D]

example (F H : ModuleFunctor (Discrete G) C D) (p : F ⟶ H) :
    mapFunctor F ⟶ mapFunctor H := mapTransformation p

example (F : ModuleEquivalence (Discrete G) C D) :
    EquivariantObject G C ≌ EquivariantObject G D := mapEquivalence F

section
variable [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalGroupAction G C] [MonoidalGroupAction G D]

example (F : ModuleFunctor (Discrete G) C D) [F.toFunctor.Monoidal]
    (h : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal) :
    (mapFunctor F).Monoidal := mapFunctorMonoidal F h
end

variable [Finite G] [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C]
    [RigidCategory C] [MonoidalPreadditive C]

example :
    letI := regularModuleAction G C
    letI := regularModuleMonoidalAction G C
    (mapEquivalence (recoveryEquivariant G C)).functor.Monoidal := by
  letI := regularModuleAction G C
  letI := regularModuleMonoidalAction G C
  letI : (recoveryEquivariant G C).toFunctor.Monoidal := recoveryMonoidal G C
  exact mapFunctorMonoidal (recoveryEquivariant G C).toModuleFunctor
    (recovery_equivariant_monoidal G C)

#print axioms CatLib.EquivariantObject.lineator_mul
#print axioms CatLib.EquivariantObject.mapFunctor
#print axioms CatLib.EquivariantObject.onFunctors
#print axioms CatLib.EquivariantObject.mapIdIso
#print axioms CatLib.EquivariantObject.mapCompIso
#print axioms CatLib.EquivariantObject.mapEquivalence
#print axioms CatLib.EquivariantObject.mapFunctorMonoidal
#print axioms CatLib.EquivariantObject.mapTransformation_monoidal
