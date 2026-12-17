/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:13:41 +08:00
-/
import CatLib.FusionCategory.Finiteness.ModuleActionModels

/-! # Comparing two actions of a fusion category on different categories -/

open CategoryTheory MonoidalCategory CatLib
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory

universe u
variable (k : Type u) [Field k] [IsAlgClosed k]
  {C M N : Type*} [Category* C] [FusionCategory k C] [Category.{u} M] [Category.{u} N]
  [Abelian M] [Abelian N] [Linear k M] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M k] [LinearModuleCategory C N k]
  {I : Type u} [Finite I] (s : I ≃ SimpleClass M) (t : I ≃ SimpleClass N)
  (ss : ∀ m : M, IsFiniteSemisimple m) (st : ∀ n : N, IsFiniteSemisimple n)

example (h : ∀ (i : SimpleClass C) (a b : I),
    Module.finrank k ((s b).rep ⟶ i.rep ⊙ₗ (s a).rep) =
    Module.finrank k ((t b).rep ⟶ i.rep ⊙ₗ (t a).rep)) :
    Nonempty (LinearAction.model k C s ss ≅ LinearAction.model k C t st) :=
  ⟨LinearAction.modelIso k s ss t st h⟩

example (e : LinearAction.model k C s ss ≅ LinearAction.model k C t st) [e.hom.IsMonoidal] :
    Nonempty (ModuleEquivalence C M N) :=
  ⟨LinearAction.moduleEquivalenceOfModelIso k s ss t st e⟩

example (P : Type*) [Category* P] [Abelian P] [Linear k P] :
    MonoidalLinear k (LinearAction.endofunctors k P).FullSubcategory := inferInstance

#print axioms LinearAction.conjugateTensor
#print axioms LinearAction.comparisonLax
#print axioms LinearAction.moduleEquivalenceOfIso
#print axioms LinearAction.isoOfTable
#print axioms LinearAction.table_model
#print axioms LinearAction.modelIso
#print axioms LinearAction.moduleEquivalenceOfModelIso
