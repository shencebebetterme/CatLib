/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:47:40 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.SemisimpleCat
public import CatLib.TensorCategory.RightModuleMop
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Lifting linear module equivalences to the bicategory of finite semisimple modules -/

@[expose] public section
noncomputable section

namespace CategoryTheory.SemisimpleModuleCat

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

universe w v u
variable {k : Type w} [Field k] {A : Type*}
    [Category* A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] {N M : SemisimpleModuleCat.{v, u} k A} (e : N.carrier ≌ M.carrier)
    [e.functor.RightLinear A] [e.functor.Additive] [e.functor.Linear k]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
open MonoidalOpposite CatLib

/-- Forget the action constraints on 1- and 2-morphisms. -/
def forgetAction (N M : SemisimpleModuleCat.{v, u} k A) :
    (N ⟶ M) ⥤ (N.carrier ⥤ M.carrier) :=
  (LeftModuleFunctor.objects k Aᴹᵒᵖ N.carrier M.carrier).ι ⋙ ModuleFunctor.forget

/-- A bicategorical equivalence induces an equivalence of the underlying categories. -/
def underlyingEquivalence (a : Bicategory.Equivalence N M) : N.carrier ≌ M.carrier :=
  CategoryTheory.Equivalence.mk a.hom.functor a.inv.functor
    ((forgetAction N N).mapIso a.unit) ((forgetAction M M).mapIso a.counit)

/-- Keep the module structure over the reversed tensor category. -/
def asRightEquivalence (a : Bicategory.Equivalence N M) :
    ModuleEquivalence Aᴹᵒᵖ N.carrier M.carrier where
  toModuleFunctor := a.hom.obj
  isEquivalence := (underlyingEquivalence a).isEquivalence_functor

/-- The underlying functor of the lifted equivalence is the given module functor. -/
def ofEquivalence : Bicategory.Equivalence N M := by
  letI := CatLib.TensorCategory.inverseRightLinear (A := A) e
  have : e.inverse.Additive := inferInstance
  have : e.inverse.Linear k := inferInstance
  let f : N ⟶ M := ofLinear e.functor
  let g : M ⟶ N := ofLinear e.inverse
  let i : g ≫ f ≅ 𝟙 M :=
    RightModuleFunctor.isoMk e.counitIso fun m x => by
      change e.counit.app m ⊵ᵣ x ≫ 𝟙 _ =
        (μᵣ e.functor (e.inverse.obj m) x ≫ e.functor.map (μᵣ e.inverse m x)) ≫
          e.counit.app (m ⊙ᵣ x)
      rw [Category.comp_id, Category.assoc]
      exact CatLib.TensorCategory.counit_isRightLinear e m x
  let j : 𝟙 N ≅ f ≫ g :=
    RightModuleFunctor.isoMk e.unitIso fun y x => by
      exact (CatLib.TensorCategory.unit_isRightLinear e y x).trans (Category.id_comp _).symm
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (a := N) (b := M) (f := f) (g := g) j i

@[simp] theorem underlying_ofEquivalence :
    (underlyingEquivalence (ofEquivalence e)).functor = e.functor := rfl

include e in
/-- An equivalence of finite semisimple module categories by a linear module functor is an
equivalence in the bicategory of module categories. -/
theorem nonempty_equivalence : Nonempty (Bicategory.Equivalence N M) :=
  ⟨ofEquivalence e⟩

end CategoryTheory.SemisimpleModuleCat
