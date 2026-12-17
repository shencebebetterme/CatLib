/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:24:53 +08:00
-/
module

public import CatLib.TwoCategory.Strong
public import CatLib.TwoCategory.TwoVect.Rank
public import CatLib.FusionCategory.Equivalence

/-! # Changing hom universes in 2Vect

The comparison out of a bicategory has values in categories of 1-cells.
Their Hom spaces can be larger than the field. Shrinking just the Hom
spaces defines a pseudofunctor, locally an equivalence, without changing
the simple classes. The object universe is fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.Resize
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v t

variable {k : Type u} [Field k] (X Y : TwoVect.{v,t} k)

local instance small : LocallySmall.{u} X.carrier :=
  ⟨fun x y => ⟨_, ⟨(Module.finBasis k (x ⟶ y)).equivFun.toEquiv⟩⟩⟩

local instance linear :
    @Linear k _ (ShrinkHoms X.carrier) (inferInstanceAs (Category.{u} (ShrinkHoms X.carrier))) _ :=
  linearOfFullyFaithful k (ShrinkHoms.inverse _) (ShrinkHoms.equivalence.{u} X.carrier).fullyFaithfulInverse

local instance invLinear : (ShrinkHoms.inverse.{u} X.carrier).Linear k :=
  linearFunctor_ofFullyFaithful k (ShrinkHoms.inverse.{u} X.carrier) (ShrinkHoms.equivalence.{u} X.carrier).fullyFaithfulInverse

local instance fwdLinear : (ShrinkHoms.functor.{u} X.carrier).Linear k := by
  let e := ShrinkHoms.equivalence.{u} X.carrier
  let : e.symm.functor.Linear k := invLinear X
  exact Equivalence.inverseLinear (R := k) e.symm

/-- Same objects, equivalent small Hom spaces. -/
def obj : TwoVect.{u,t} k := by
  let e := (ShrinkHoms.equivalence.{u} X.carrier).symm
  letI : e.functor.Additive := inferInstanceAs (ShrinkHoms.inverse.{u} X.carrier).Additive
  letI : e.functor.Linear k := invLinear X
  letI := FiniteAbelianCategory.ofLinearEquivalence k e
  exact of k (ShrinkHoms X.carrier) (isFiniteSemisimple_of_equivalence e X.semisimple)

def equiv : X.carrier ≌ (obj X).carrier := ShrinkHoms.equivalence.{u} X.carrier

instance : (equiv X).functor.Linear k := fwdLinear X
instance : (equiv X).inverse.Linear k := invLinear X
instance : (equiv X).functor.Additive := CategoryTheory.Functor.additive_of_preserves_binary_products _
instance : (equiv X).inverse.Additive := CategoryTheory.Functor.additive_of_preserves_binary_products _

theorem rank_obj : rank (obj X) = rank X :=
  Nat.card_congr (SimpleClass.equivOfEquivalence (equiv X).symm)

def functors : (X.carrier ⥤ Y.carrier) ≌ ((obj X).carrier ⥤ (obj Y).carrier) :=
  (equiv X).congrLeft.trans (equiv Y).congrRight

/-- Precompose and postcompose with the change of hom universe. -/
def onHom : (X ⟶ Y) ⥤ (obj X ⟶ obj Y) where
  obj F := homOf (((equiv X).inverse ⋙ F.obj) ⋙ (equiv Y).functor)
  map η := ObjectProperty.homMk ((functors X Y).functor.map η.hom)
  map_id F := ObjectProperty.hom_ext _ ((functors X Y).functor.map_id F.obj)
  map_comp f g := ObjectProperty.hom_ext _ ((functors X Y).functor.map_comp f.hom g.hom)

instance : (onHom X Y).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} e => ObjectProperty.hom_ext _
    ((functors X Y).functor.map_injective (congrArg (fun f => f.hom) e))⟩
  full := by
    constructor
    intro F H f
    obtain ⟨g,h⟩ := (functors X Y).functor.map_surjective (X := F.obj) (Y := H.obj) f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ h⟩
  essSurj := by
    constructor
    intro F
    exact ⟨homOf ((equiv X).functor ⋙ (F.obj ⋙ (equiv Y).inverse)),
      ⟨ObjectProperty.isoMk _ ((functors X Y).counitIso.app F.obj)⟩⟩

variable {X Y} {Z : TwoVect.{v,t} k}

@[simp] theorem cancel_map {x y : X} (f : x ⟶ y) :
    (equiv X).inverse.map ((equiv X).functor.map f) = f :=
  (equivShrink _).symm_apply_apply _

def compositor (F : X ⟶ Y) (H : Y ⟶ Z) :
    (onHom X Z).obj (F ≫ H) ≅ (onHom X Y).obj F ≫ (onHom Y Z).obj H :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun x => Iso.refl _) (by
    intro x y f
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (equiv Z).functor.map (H.obj.map (F.obj.map ((equiv X).inverse.map f))) =
      (equiv Z).functor.map (H.obj.map ((equiv Y).inverse.map
        ((equiv Y).functor.map (F.obj.map ((equiv X).inverse.map f)))))
    rw [cancel_map]))

/-- Shrink the Hom spaces, retaining all finite-dimensional linear maps. -/
def pseudofunctor (k : Type u) [Field k] :
    Pseudofunctor (TwoVect.{v,t} k) (TwoVect.{u,t} k) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors obj onHom
  mapId X := ObjectProperty.isoMk _ (equiv X).counitIso
  mapComp := compositor
  map₂_whisker_left := by
    intros
    apply cell_ext
    intro x
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    rfl
  map₂_whisker_right {X Y Z} {F H} η K := by
    apply cell_ext
    intro x
    change (equiv Z).functor.map (K.obj.map (η.hom.app ((equiv X).inverse.obj x.rep))) =
      𝟙 _ ≫ (equiv Z).functor.map (K.obj.map ((equiv Y).inverse.map
        ((equiv Y).functor.map (η.hom.app ((equiv X).inverse.obj x.rep))))) ≫ 𝟙 _
    rw [cancel_map, Category.comp_id, Category.id_comp]
  map₂_associator {X Y Z W} F H K := by
    apply cell_ext
    intro x
    change (equiv W).functor.map (𝟙 _) =
      𝟙 _ ≫ (equiv W).functor.map (K.obj.map ((equiv Z).inverse.map (𝟙 _))) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor {X Y} F := by
    apply cell_ext
    intro x
    change (equiv Y).functor.map (𝟙 _) =
      𝟙 _ ≫ (equiv Y).functor.map (F.obj.map ((equiv X).inverse.map (𝟙 _))) ≫ 𝟙 _
    simp
  map₂_right_unitor {X Y} F := by
    apply cell_ext
    intro x
    change (equiv Y).functor.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

end CatLib.TwoCategory.TwoVect.Resize
