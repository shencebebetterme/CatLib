/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:53:42 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.ModuleEndofunctor
public import CatLib.TensorCategory.Unitary.ModulePolar
public import CatLib.FusionCategory.Unitarity.Lifting.ActionEquivalence
public import CatLib.TensorCategory.Module.Conjugation

/-! # Unitary models of the functor categories between module categories

Every strong module functor is isomorphic by a module transformation to
one with dagger-compatible maps and unitary lineators. The comparison is
an equivalence of categories and respects composition of endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCategory
set_option backward.isDefEq.respectTransparency false
variable (C M N : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsUnitaryFusion C]
  [Category* M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [DaggerLinear M] [IsUnitaryModuleCategory C M]
  [Category* N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [DaggerLinear N] [IsUnitaryModuleCategory C N]

variable {C M N} in
/-- Unitarization of any strong module functor, including its equivariant
comparison. No prior additivity or faithfulness is required. -/
theorem replace_functor (F : ModuleFunctor C M N) :
    ∃ G : ModuleFunctor C M N, Nonempty (F ≅ G) ∧ G.toFunctor.Additive ∧
      G.toFunctor.Linear ℂ ∧ unitaryFunctor C M N G := by
  obtain ⟨G,L,i,a,l,p,u,h⟩ := exists_iso_unitary_leftLinear (C := C) F.toFunctor
  let H : ModuleFunctor C M N := {toFunctor := G, linear := L}
  exact ⟨H,⟨ModuleFunctor.isoMk i h (IsModuleNatTrans.inv i h)⟩,a,l,p,u⟩

instance inclusion_isEquivalence : (unitaryFunctor C M N).ι.IsEquivalence where
  essSurj := ⟨fun F => by
    obtain ⟨G,⟨i⟩,_,_,h⟩ := replace_functor F
    exact ⟨⟨G,h⟩,⟨i.symm⟩⟩⟩

/-- Forgetting unitarity is an equivalence onto the entire module functor category. -/
def functorEquivalence :
    (unitaryFunctor C M N).FullSubcategory ≌ ModuleFunctor C M N :=
  (unitaryFunctor C M N).ι.asEquivalence

instance : (functorEquivalence C M M).functor.Monoidal :=
  inferInstanceAs (unitaryFunctor C M M).ι.Monoidal

instance [∀ X : C, (actionLeft N X).Additive] :
    (functorEquivalence C M N).functor.Additive :=
  inferInstanceAs (unitaryFunctor C M N).ι.Additive

instance [∀ X : C, (actionLeft N X).Additive] [∀ X : C, (actionLeft N X).Linear ℂ] :
    (functorEquivalence C M N).functor.Linear ℂ :=
  inferInstanceAs ((unitaryFunctor C M N).ι.Linear ℂ)

section Transport
variable {C M N} {P Q : Type*} [Category* P] [Category* Q]
  [MonoidalLeftAction C P] [MonoidalLeftAction C Q]
  (S : ModuleEquivalence C M P) (T : ModuleEquivalence C N Q)

/-- All functors between categories given by unitary presentations can be
computed on these presentations using only unitary module functors. -/
def comparison :
    (unitaryFunctor C M N).FullSubcategory ≌ ModuleFunctor C P Q :=
  (functorEquivalence C M N).trans (ModuleFunctor.congr S T)

instance : (comparison S S).functor.Monoidal :=
  inferInstanceAs ((functorEquivalence C M M).functor ⋙
    (ModuleFunctor.congr S S).functor).Monoidal

end Transport

end CatLib.Unitary.Modules
