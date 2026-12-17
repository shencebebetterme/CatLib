/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:12:33 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Associator

/-! # Coherence of the tensor product on ind-objects

The pentagon and triangle reduce to the original ones upon precomposition
by points in each variable. For the fourth factor, move the outer tensor
functor across its adjunction before testing on triples.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)
variable [HasFiniteColimits C] [MonoidalCategory C]
    {A A' B B' D : C} {X X' Y Y' Z : Ind C}

variable [LeftRigidCategory C] [BraidedCategory C] {W V : Ind C}

theorem four_ext {f g : product (product (product W X) Y) Z ⟶ V}
    (h : ∀ (A B D E : C) (a : (J).obj A ⟶ W) (b : (J).obj B ⟶ X)
      (c : (J).obj D ⟶ Y) (d : (J).obj E ⟶ Z),
      pair (pair (pair a b) c) d ≫ f = pair (pair (pair a b) c) d ≫ g) : f = g := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorR Z)
  apply (adj.homEquiv _ _).injective
  apply tripleLeft_ext
  intro A B D a b c
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  apply congrArg
  apply repLeft_ext
  intro E d
  rw [pair_tensorR_assoc, pair_tensorR_assoc, h]

theorem pentagon_product (W X Y Z : Ind C) :
    push (assoc W X Y) (𝟙 Z) ≫ assoc W (product X Y) Z ≫ push (𝟙 W) (assoc X Y Z) =
      assoc (product W X) Y Z ≫ assoc W X (product Y Z) := by
  apply four_ext
  intro A B D E a b c d
  rw [pair_push_assoc, pair_assoc, Category.comp_id, ← pair_pre_left_assoc, pair_assoc_assoc,
    pair_push, Category.comp_id, pair_assoc, ← pair_pre_right, pair_assoc_assoc, pair_assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, MonoidalCategory.pentagon]

theorem triangle_product (X Y : Ind C) :
    assoc X (unit C) Y ≫ push (𝟙 X) (leftUnit Y) = push (rightUnit X) (𝟙 Y) := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorR Y)
  apply (adj.homEquiv _ _).injective
  apply repRight_ext
  intro A x
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  apply congrArg
  apply repLeft_ext
  intro B y
  rw [pair_tensorR_assoc, pair_tensorR_assoc, pair_assoc_assoc, pair_push, pair_push,
    Category.comp_id, Category.comp_id, pair_leftUnit, pair_rightUnit,
    ← pair_pre_left, ← pair_pre_right, ← Functor.map_comp_assoc, MonoidalCategory.triangle]

theorem assoc_natural {Z' : Ind C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    push (push f g) h ≫ assoc X' Y' Z' = assoc X Y Z ≫ push f (push g h) := by
  apply tripleLeft_ext
  intros
  rw [pair_push_assoc, pair_push, pair_assoc, pair_assoc_assoc, pair_push, pair_push]

omit [LeftRigidCategory C] [BraidedCategory C] in
theorem leftUnit_natural (f : X ⟶ Y) :
    push (𝟙 (unit C)) f ≫ leftUnit Y = leftUnit X ≫ f := by
  apply repLeft_ext
  intros
  rw [pair_push_assoc, Category.comp_id, pair_leftUnit, pair_leftUnit_assoc]

omit [LeftRigidCategory C] [BraidedCategory C] in
theorem rightUnit_natural (f : X ⟶ Y) :
    push f (𝟙 (unit C)) ≫ rightUnit Y = rightUnit X ≫ f := by
  apply repRight_ext
  intros
  rw [pair_push_assoc, Category.comp_id, pair_rightUnit, pair_rightUnit_assoc]

@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (Ind C) where
  tensorObj := product
  whiskerLeft X _ _ f := push (𝟙 X) f
  whiskerRight f Y := push f (𝟙 Y)
  tensorHom := push
  tensorUnit := unit C
  associator := assocIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

attribute [local instance] monoidalStruct in
/-- The tensor product on the ind-completion. -/
scoped instance monoidal : MonoidalCategory (Ind C) :=
  MonoidalCategory.ofTensorHom push_id (by intros; rfl) (by intros; rfl)
    push_comp assoc_natural leftUnit_natural rightUnit_natural pentagon_product triangle_product

/-- Closure requires only duals of the objects of C. -/
scoped instance closed : MonoidalClosed (Ind C) where
  closed X :=
    { rightAdj := (tensorL X).rightAdjoint
      adj := Adjunction.ofIsLeftAdjoint (tensorL X) }

end CatLib.IndTensor
