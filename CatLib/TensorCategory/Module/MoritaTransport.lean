/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:15:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.CategoryTheory.Monoidal.ReverseFunctorLinear

/-! # Transport of categorical Morita comparisons

A linear equivalence of module categories conjugates their duals as tensor
categories. This changes the module witness in a Morita comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear k M] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  (T : ModuleEquivalence C M N) [T.toFunctor.Linear k]

/-- The dual tensor equivalence sends `F` to `T F T⁻¹`, using the same
composition tensor and the same actions on both module categories. -/
def ModuleEquivalence.dualEquivalence : DualModuleCategory C M k ≌ DualModuleCategory C N k :=
  reversedEquivalence (ModuleFunctor.congrExact T T k)

instance : (T.dualEquivalence k).functor.Monoidal :=
  inferInstanceAs (reversedEquivalence (ModuleFunctor.congrExact T T k)).functor.Monoidal

variable [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft N X).Additive]

instance : (T.dualEquivalence k).functor.Additive :=
  inferInstanceAs (reversedEquivalence (ModuleFunctor.congrExact T T k)).functor.Additive

variable [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, (actionLeft N X).Linear k]

instance : (T.dualEquivalence k).functor.Linear k :=
  inferInstanceAs ((reversedEquivalence (ModuleFunctor.congrExact T T k)).functor.Linear k)

variable {k} {D : Type*} [Category* D] [MonoidalCategory D] [Abelian D] [Linear k D]
  [Abelian C] [Linear k C]

/-- Replace `M` by an equivalent module category `N` in a Morita comparison
`D^rev ≃ Fun_C(M,M)`. -/
def MoritaDualEquivalence.transport (e : MoritaDualEquivalence (C := C) (D := D) k M) :
    MoritaDualEquivalence (C := C) (D := D) k N where
  equiv := e.equiv.trans (T.dualEquivalence k)
  monoidal := inferInstanceAs (e.equiv.functor ⋙ (T.dualEquivalence k).functor).Monoidal
  linear r f g n := by
    let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    change T.toFunctor.map _ = r • T.toFunctor.map _ + T.toFunctor.map _
    erw [e.linear r f g (T.inverse.toFunctor.obj n), T.toFunctor.map_add, T.toFunctor.map_smul]
    rfl

end CatLib
