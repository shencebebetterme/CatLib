/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:42:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitMorphism
public import Mathlib.CategoryTheory.Category.Cat

/-! # The categories of units are isomorphic over the underlying category

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Propositions 1.7 and 2.19. Each hom set has exactly one element. Thus these
categories are contractible whenever a unit exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {A : TensorReassociation C} {I J K : C}

theorem LR.Compatible.id (U : A.LR I) : U.Compatible U (𝟙 I) where
  left X := by unfold TensorReassociation.right; rw [A.map_id, Category.id_comp]
  right X := by unfold TensorReassociation.left; rw [A.map_id, Category.id_comp]

theorem LR.Compatible.comp {U : A.LR I} {V : A.LR J} {W : A.LR K} {f : I ⟶ J}
    {g : J ⟶ K} (hf : U.Compatible V f) (hg : V.Compatible W g) : U.Compatible W (f ≫ g) where
  left X := by rw [A.right_comp, Category.assoc, hg.left, hf.left]
  right X := by rw [A.left_comp, Category.assoc, hg.right, hf.right]

variable (A)

/-- A unit described by a choice of its two constraints. -/
structure LRUnit where
  carrier : C
  unit : A.LR carrier

/-- A unit described by a cancellable idempotent. -/
structure SaavedraUnit where
  carrier : C
  unit : A.Saavedra carrier

variable {A}

instance : Category A.LRUnit where
  Hom U V := { f : U.carrier ⟶ V.carrier // U.unit.Compatible V.unit f }
  id U := ⟨_, .id U.unit⟩
  comp f g := ⟨_, f.property.comp g.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The faithful forgetful functor preserves the maps literally. -/
def LRUnit.forget (A : TensorReassociation C) : A.LRUnit ⥤ C where
  obj U := U.carrier
  map f := f.val

instance : (LRUnit.forget A).Faithful where
  map_injective h := Subtype.ext h

variable [A.Coherent]

/-- Kock 1.7. There is exactly one arrow between any two LR units. -/
instance LRUnit.uniqueHom (U V : A.LRUnit) : Unique (U ⟶ V) where
  default := ⟨_, (U.unit.compatible_iff_eq_comparison V.unit _).2 rfl⟩
  uniq f := Subtype.ext ((U.unit.compatible_iff_eq_comparison V.unit _).1 f.property)

theorem Saavedra.compatible_iff_lr (S : A.Saavedra I) (T : A.Saavedra J) (f : I ⟶ J) :
    S.Compatible T f ↔ S.toLR.Compatible T.toLR f := by
  rw [LR.compatible_iff_saavedra, S.toLR_toSaavedra, T.toLR_toSaavedra]

instance : Category A.SaavedraUnit where
  Hom S T := { f : S.carrier ⟶ T.carrier // S.unit.Compatible T.unit f }
  id S := ⟨𝟙 _, (S.unit.compatible_iff_lr _ _).2 (.id _)⟩
  comp {S T R} f g := ⟨f.val ≫ g.val, (S.unit.compatible_iff_lr _ _).2
    (((S.unit.compatible_iff_lr T.unit _).1 f.property).comp
      ((T.unit.compatible_iff_lr R.unit _).1 g.property))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Kock 2.19. There is exactly one arrow between any two Saavedra units. -/
instance SaavedraUnit.uniqueHom (S T : A.SaavedraUnit) : Unique (S ⟶ T) where
  default := ⟨_, (S.unit.compatible_iff_lr T.unit _).2
    ((S.unit.toLR.compatible_iff_eq_comparison T.unit.toLR _).2 rfl)⟩
  uniq f := Subtype.ext ((S.unit.toLR.compatible_iff_eq_comparison T.unit.toLR _).1
    ((S.unit.compatible_iff_lr T.unit _).1 f.property))

instance LRUnit.isIso {U V : A.LRUnit} (f : U ⟶ V) : IsIso f :=
  ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

instance SaavedraUnit.isIso {S T : A.SaavedraUnit} (f : S ⟶ T) : IsIso f :=
  ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

variable (A)

/-- Forget the multiplication and the cancellation data. -/
def SaavedraUnit.forget : A.SaavedraUnit ⥤ C where
  obj S := S.carrier
  map f := f.val

instance : (SaavedraUnit.forget A).Faithful where
  map_injective h := Subtype.ext h

/-- Evaluate a constraint at the unit, preserving the underlying map. -/
def lrToSaavedra : A.LRUnit ⥤ A.SaavedraUnit where
  obj U := ⟨U.carrier, U.unit.toSaavedra⟩
  map {U V} f := ⟨f.val, (U.unit.compatible_iff_saavedra V.unit _).1 f.property⟩

/-- Recover both constraints, preserving the underlying map. -/
def saavedraToLR : A.SaavedraUnit ⥤ A.LRUnit where
  obj S := ⟨S.carrier, S.unit.toLR⟩
  map {S T} f := ⟨f.val, (S.unit.compatible_iff_lr T.unit _).1 f.property⟩

/-- Kock 2.19. The comparison is an isomorphism of categories. -/
def unitCategoryIso : Cat.of A.LRUnit ≅ Cat.of A.SaavedraUnit where
  hom := A.lrToSaavedra.toCatHom
  inv := A.saavedraToLR.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change A.lrToSaavedra ⋙ A.saavedraToLR = 𝟭 A.LRUnit
    apply Functor.ext _ (fun _ _ _ => Subsingleton.elim _ _)
    intro U
    exact congrArg (LRUnit.mk U.carrier) U.unit.toSaavedra_toLR
  inv_hom_id := by
    apply Cat.Hom.ext
    change A.saavedraToLR ⋙ A.lrToSaavedra = 𝟭 A.SaavedraUnit
    apply Functor.ext _ (fun _ _ _ => Subsingleton.elim _ _)
    intro S
    exact congrArg (SaavedraUnit.mk S.carrier) S.unit.toLR_toSaavedra

@[simp] theorem lrToSaavedra_forget :
    A.lrToSaavedra ⋙ SaavedraUnit.forget A = LRUnit.forget A := rfl

@[simp] theorem saavedraToLR_forget :
    A.saavedraToLR ⋙ LRUnit.forget A = SaavedraUnit.forget A := rfl

end CatLib.TensorReassociation
