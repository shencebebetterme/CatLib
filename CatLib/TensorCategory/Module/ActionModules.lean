/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:27:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.TensorCategory.Module.Opposite
public import CatLib.TensorCategory.Module.RegularActionLinear

/-! # Algebra modules as algebras of the action monad

The action presentation used by balanced functors and the bundled module
presentation used in the suspension have the same carriers and actions.
No adjoints or finiteness assumptions are needed for this comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [MonoidalLeftAction C M] (A : C) [MonObj A]

/-- View an algebra module as an algebra over the action monad. -/
def fromMod : Mod M A ⥤ LeftActionModules M A where
  obj X := ofAction X.X
  map f := { f := f.hom, h := f.isModHom.smul_hom.symm }

/-- Bundle the structure arrow of a monad algebra as a left action. -/
def toMod : LeftActionModules M A ⥤ Mod M A where
  obj X := letI := action X; ⟨X.A⟩
  map f := Mod.Hom.mk' f.f f.h.symm

/-- The two presentations of left modules agree on underlying objects and maps. -/
def modEquivalence : Mod M A ≌ LeftActionModules M A where
  functor := fromMod M A
  inverse := toMod M A
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp (𝟙 _)

instance : (fromMod M A).IsEquivalence := (modEquivalence M A).isEquivalence_functor
instance : (toMod M A).IsEquivalence := (modEquivalence M A).isEquivalence_inverse

variable [Abelian C] [MonoidalPreadditive C]

instance : (fromMod C A).Additive where
  map_add := Monad.Algebra.Hom.ext rfl

instance : (toMod C A).Additive where
  map_add := Mod.hom_ext _ _ rfl

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

instance : (fromMod C A).Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

instance : (toMod C A).Linear k where
  map_smul _ _ := Mod.hom_ext _ _ rfl

end CatLib.LeftActionModules
