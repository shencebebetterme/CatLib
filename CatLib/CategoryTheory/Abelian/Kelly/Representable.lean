/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:11:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Duality
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Yoneda


/-! # Representables in the category of linear left exact presheaves
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {C D : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- Module-valued left exact linear presheaves. -/
abbrev Lex (C : Type u) [SmallCategory C] [Preadditive C] [Linear k C] :=
  Presheaf k C (ModuleCat.{u} k)

theorem representable_limits (X : C) : PreservesLimits ((linearYoneda k C).obj X) := by
  have : PreservesLimits ((linearYoneda k C).obj X ⋙ forget _) :=
    inferInstanceAs (PreservesLimits (CategoryTheory.yoneda.obj X))
  have : ReflectsLimits (forget (ModuleCat.{u} k)) := reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves _ (forget _)

def rep (X : C) : Lex k C :=
  ⟨(linearYoneda k C).obj X, have := representable_limits k X
                            ⟨inferInstance,inferInstance⟩⟩

variable {k} {H : Lex k C} {X : C}

/-- A transformation out of a representable is determined by a single element. -/
theorem rep_ext {α β : rep k X ⟶ H}
    (h : α.hom.app (op X) (𝟙 X) = β.hom.app (op X) (𝟙 X)) : α = β := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  refine funext fun Y => ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  have E (γ : rep k X ⟶ H) (f : Y.unop ⟶ X) :
      γ.hom.app Y f = H.obj.map f.op (γ.hom.app (op X) (𝟙 X)) := by
    have e := congrArg (fun t => ModuleCat.Hom.hom t (𝟙 X)) (γ.hom.naturality f.op)
    change γ.hom.app Y (f ≫ 𝟙 X) = _ at e
    rw [comp_id] at e
    exact e
  exact (E α f).trans (by rw [h]; exact (E β f).symm)

variable [HasFiniteColimits C]

theorem lex_additive (H : Lex k C) : H.obj.Additive := by
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : PreservesFiniteLimits H.obj := H.property.1
  exact Functor.additive_of_preserves_binary_products _

theorem rex_additive (F : Rex k C D) : F.obj.Additive := by
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : PreservesFiniteColimits F.obj := F.property.1
  have : F.obj.Linear k := F.property.2
  have : F.obj.PreservesZeroMorphisms := ⟨fun {X Y} => by
    simpa using F.obj.map_smul (0 : k) (0 : X ⟶ Y)⟩
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F.obj
  exact Functor.additive_of_preservesBinaryBiproducts F.obj

/-- A section gives a transformation by pullback. -/
def sectionMap (x : H.obj.obj (op X)) : rep k X ⟶ H :=
  have := lex_additive H
  have : H.obj.Linear k := H.property.2
  ObjectProperty.homMk {
    app Y := ModuleCat.homEquiv.symm {
      toFun f := H.obj.map f.op x
      map_add' f g := by
        change H.obj.map (f.op + g.op) x = _
        rw [H.obj.map_add]
        rfl
      map_smul' a f := by
        change H.obj.map (a • f.op) x = _
        rw [H.obj.map_smul]
        rfl }
    naturality Y Z g := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun f => ?_
      change H.obj.map (f.op ≫ g) x = _
      rw [H.obj.map_comp]
      rfl }

theorem sectionMap_id (x : H.obj.obj (op X)) :
    (sectionMap (H := H) x).hom.app (op X) (𝟙 X) = x := by
  change H.obj.map (𝟙 (op X)) x = x
  rw [H.obj.map_id]
  rfl

end CatLib.Kelly
