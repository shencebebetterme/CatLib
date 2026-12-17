/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:51:18 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Extension
public import CatLib.TwoCategory.Modules.Presentation

/-! # Restriction as a pseudofunctor and detection of equivalence

A monoidal change of acting category preserves the underlying
transformations. If its objects label all simples of a split acting
category, two modules are equivalent precisely when the corresponding
weak actions are equivalent. This uses equivalence of hom categories
and does not assume that all weak actions extend.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v t w

section
variable {B D : Type*} [Bicategory B] [Bicategory D] (F : Pseudofunctor B D)
    (ff : ∀ X Y, (F.mapFunctor X Y).IsEquivalence)

include ff in
/-- A pseudofunctor locally an equivalence detects equivalence of objects.
Lift the two legs through the hom functors, then pull back the two
comparison isomorphisms by full faithfulness and adjust the counit. -/
theorem equivalent_iff_of_local_equivalence (X Y : B) :
    Nonempty (Bicategory.Equivalence X Y) ↔
      Nonempty (Bicategory.Equivalence (F.obj X) (F.obj Y)) := by
  let _ := ff
  constructor
  · exact Nonempty.map (mapEquivalence F)
  rintro ⟨d⟩
  let f := (F.mapFunctor X Y).objPreimage d.hom
  let g := (F.mapFunctor Y X).objPreimage d.inv
  let i : F.map f ≅ d.hom := (F.mapFunctor X Y).objObjPreimageIso d.hom
  let j : F.map g ≅ d.inv := (F.mapFunctor Y X).objObjPreimageIso d.inv
  have pull {Z : B} {a b : Z ⟶ Z} (s : F.map a ≅ F.map b) : Nonempty (a ≅ b) :=
    ⟨(F.mapFunctor Z Z).preimageIso s⟩
  obtain ⟨u⟩ := pull (a := 𝟙 X) (b := f ≫ g)
    (F.mapId X ≪≫ d.unit ≪≫ (i.symm ▷ᵢ d.inv) ≪≫ (F.map f ◁ᵢ j.symm) ≪≫
      (F.mapComp f g).symm)
  obtain ⟨c⟩ := pull (a := g ≫ f) (b := 𝟙 Y)
    (F.mapComp g f ≪≫ (j ▷ᵢ F.map f) ≪≫ (d.inv ◁ᵢ i) ≪≫ d.counit ≪≫ (F.mapId Y).symm)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c⟩

end

namespace Pointed.WeakAction
variable {k : Type u} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {C : Type w} [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    (e : A ⥤ C) [e.Monoidal]
    {M N P : ModCat.{u,u+1} k C}

/-- The identity comparison is the identity on every object. -/
def restrictId (M : ModCat.{u,u+1} k C) :
    (restriction e M M).obj (𝟙 M) ≅ 𝟙 (restrict e M) := by
  let a : ((restriction e M M).obj (𝟙 M)).obj.toFunctor ≅
      (𝟙 (restrict e M) : restrict e M ⟶ restrict e M).obj.toFunctor := Iso.refl _
  have h : IsModuleNatTrans A a.hom := by
    intro x m
    change 𝟙 _ ≫ 𝟙 _ = x ⊴ₗ 𝟙 m ≫ 𝟙 _
    rw [MonoidalLeftAction.actionHomRight_id]
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk a h (IsModuleNatTrans.inv a h))

/-- Restriction commutes with composition of intertwiners. -/
def restrictComp (F : M ⟶ N) (G : N ⟶ P) :
    (restriction e M P).obj (F ≫ G) ≅
      (restriction e M N).obj F ≫ (restriction e N P).obj G := by
  let a : ((restriction e M P).obj (F ≫ G)).obj.toFunctor ≅
      ((restriction e M N).obj F ≫ (restriction e N P).obj G).obj.toFunctor := Iso.refl _
  have h : IsModuleNatTrans A a.hom := by
    intro x m
    change _ ≫ 𝟙 _ = x ⊴ₗ 𝟙 (((restriction e M P).obj (F ≫ G)).obj.toFunctor.obj m) ≫ _
    rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp]
    rfl
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk a h (IsModuleNatTrans.inv a h))

/-- Restriction as a coherent operation on the three levels of cells. -/
def comparison : Pseudofunctor (ModCat.{u,u+1} k C) (WeakAction k A) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (restrict e) (restriction e)
  mapId := restrictId e
  mapComp := restrictComp e
  map₂_whisker_left F _ _ η := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact show Functor.whiskerLeft F.obj.toFunctor η.hom.hom =
      𝟙 _ ≫ Functor.whiskerLeft F.obj.toFunctor η.hom.hom ≫ 𝟙 _ by simp
  map₂_whisker_right η G := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact show Functor.whiskerRight η.hom.hom G.obj.toFunctor =
      𝟙 _ ≫ Functor.whiskerRight η.hom.hom G.obj.toFunctor ≫ 𝟙 _ by simp
  map₂_associator F G H := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change 𝟙 _ = 𝟙 _ ≫ H.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor F := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change 𝟙 _ = 𝟙 _ ≫ F.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  map₂_right_unitor F := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

end Pointed.WeakAction
end CatLib.TwoCategory
