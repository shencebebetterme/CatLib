/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Equivalence

/-! # Families of canonically isomorphic objects (BK §1.1) -/

@[expose] public section
namespace CatLib

open CategoryTheory

universe w v u

/-- A family `obj` in `C` with a chosen member `base`. The arrow `change i j` compares
two members, and passing through any third member gives the same comparison. -/
structure CoherentFamily (C : Type u) [Category.{v} C] where
  Index : Type w
  base : Index
  obj : Index → C
  change (i j : Index) : obj i ≅ obj j
  change_self (i : Index) : change i i = Iso.refl _
  change_comp (i j k : Index) : change i j ≪≫ change j k = change i k

namespace CoherentFamily

variable {C : Type u} [Category.{v} C]

/-- The member of `X` used to evaluate compatible families of morphisms. -/
abbrev representative (X : CoherentFamily.{w} C) : C := X.obj X.base

/-- The category of coherent families. Its morphisms are recorded by their components at
the base indices. The equivalence `componentsEquiv` recovers the book's entire array. -/
abbrev Cover (C : Type u) [Category.{v} C] :=
  InducedCategory C (representative : CoherentFamily.{u} C → C)

/-- A morphism from `X` to `Y` in the book assigns an arrow to every pair of indices.
Changing the source and target indices transports that arrow by the specified comparisons. -/
@[ext] structure Components (X Y : CoherentFamily.{w} C) where
  app (i : X.Index) (j : Y.Index) : X.obj i ⟶ Y.obj j
  compatible (i i' : X.Index) (j j' : Y.Index) :
    (X.change i' i).hom ≫ app i j ≫ (Y.change j j').hom = app i' j'

/-- Compatible arrays for `X,Y` are determined freely by their base component. -/
def componentsEquiv (X Y : CoherentFamily.{w} C) :
    Components X Y ≃ (X.representative ⟶ Y.representative) where
  toFun a := a.app X.base Y.base
  invFun f := {
    app := fun i j => (X.change i X.base).hom ≫ f ≫ (Y.change Y.base j).hom
    compatible := by
      intro i i' j j'
      have hX := congrArg Iso.hom (X.change_comp i' i X.base)
      have hY := congrArg Iso.hom (Y.change_comp Y.base j j')
      simp only [Iso.trans_hom] at hX hY
      simp only [Category.assoc]
      rw [← Category.assoc, hX, hY] }
  left_inv a := by
    apply Components.ext
    funext i j
    exact a.compatible X.base i Y.base j
  right_inv f := by
    simp [X.change_self, Y.change_self]

/-- Every `X : C` is represented by the constant one-member family. -/
def singleton (X : C) : CoherentFamily.{w} C where
  Index := PUnit
  base := PUnit.unit
  obj _ := X
  change _ _ := Iso.refl X
  change_self _ := rfl
  change_comp _ _ _ := by simp

/-- BK Lemma 1.1.12. Evaluating a nonempty coherent family at its base gives an
equivalence with `C`. The singleton family witnesses essential surjectivity. -/
noncomputable def coverEquivalence (C : Type u) [Category.{v} C] : Cover C ≌ C := by
  let F := inducedFunctor (representative : CoherentFamily.{u} C → C)
  haveI : F.EssSurj := ⟨fun X => ⟨singleton X, ⟨Iso.refl X⟩⟩⟩
  haveI : F.IsEquivalence := {}
  exact F.asEquivalence

end CoherentFamily
end CatLib
