/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:32:42 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Pi
public import CatLib.TensorCategory.Module.Pi
public import CatLib.TensorCategory.Unitary.ModuleFunctor

/-! # Products of dagger actions and unitary module functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C I : Type*} [Category* C] [MonoidalCategory C]
    {M N : I → Type*} [∀ i, Category (M i)] [∀ i, Category (N i)]
    [∀ i, MonoidalLeftAction C (M i)] [∀ i, MonoidalLeftAction C (N i)]
    [∀ i, DaggerCategory (M i)] [∀ i, DaggerCategory (N i)]

namespace Unitary.Modules

instance DaggerAction.pi [DaggerCategory C] [∀ i, DaggerAction C (M i)] : DaggerAction C (∀ i, M i) where
  acting f m := funext fun i => DaggerAction.acting f (m i)
  acted X {_ _} f := funext fun i => DaggerAction.acted X (f i)
  assoc X Y m := funext fun i => DaggerAction.assoc X Y (m i)
  unit m := funext fun i => DaggerAction.unit (C := C) (m i)


theorem unitary_pi {F : ∀ i, ModuleFunctor C (M i) (N i)}
    (h : ∀ i, unitaryFunctor C (M i) (N i) (F i)) :
    unitaryFunctor C (∀ i, M i) (∀ i, N i) (ModuleFunctor.pi F) :=
  ⟨PreservesDagger.pi (F := fun i => (F i).toFunctor) (fun i => (h i).1),
    fun X m => funext fun i => (h i).2 X (m i)⟩

theorem unitary_piCongr {E : ∀ i, ModuleEquivalence C (M i) (N i)}
    (h : ∀ i, unitaryFunctor C (M i) (N i) (E i).toModuleFunctor) :
    unitaryFunctor C (∀ i, M i) (∀ i, N i) (ModuleEquivalence.piCongr E).toModuleFunctor :=
  unitary_pi (F := fun i => (E i).toModuleFunctor) h

end Unitary.Modules
end CatLib
