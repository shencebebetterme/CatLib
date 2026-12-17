/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:13:23 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Monoidal

/-! # Braiding, symmetry and the tensor structure on the Yoneda inclusion -/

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

open BraidedCategory
variable [LeftRigidCategory C]
section
variable [BraidedCategory C]

theorem hexagon_product (X Y Z : Ind C) :
    assoc X Y Z ≫ swap X (product Y Z) ≫ assoc Y Z X =
      push (swap X Y) (𝟙 Z) ≫ assoc Y X Z ≫ push (𝟙 Y) (swap X Z) := by
  apply tripleLeft_ext
  intro A B D a b d
  rw [pair_assoc_assoc, pair_swap_assoc, pair_assoc, pair_push_assoc, pair_swap,
    Category.comp_id, ← pair_pre_left_assoc, pair_assoc_assoc, pair_push, Category.comp_id,
    pair_swap, ← pair_pre_right, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hexagon_forward,
    Category.assoc]

theorem hexagon_reverse_product (X Y Z : Ind C) :
    assocInv X Y Z ≫ swap (product X Y) Z ≫ assocInv Z X Y =
      push (𝟙 X) (swap Y Z) ≫ assocInv X Z Y ≫ push (swap X Z) (𝟙 Y) := by
  apply tripleRight_ext
  intro A B D a b d
  rw [pair_assocInv_assoc, pair_swap_assoc, pair_assocInv, pair_push_assoc, pair_swap,
    Category.comp_id, ← pair_pre_right_assoc, pair_assocInv_assoc, pair_push, Category.comp_id,
    pair_swap, ← pair_pre_left, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hexagon_reverse,
    Category.assoc]

/-- Both hexagon identities extend from the original category. -/
scoped instance braided : BraidedCategory (Ind C) where
  braiding := swapIso
  braiding_naturality_left f Z := swap_natural f (𝟙 Z)
  braiding_naturality_right X _ _ f := swap_natural (𝟙 X) f
  hexagon_forward := hexagon_product
  hexagon_reverse := hexagon_reverse_product

end

scoped instance symmetric [SymmetricCategory C] : SymmetricCategory (Ind C) where
  symmetry := swap_swap

variable [BraidedCategory C]

/-- Pairs of isomorphisms identify the product with a representable. -/
theorem isIso_pair (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) [IsIso x] [IsIso y] :
    IsIso (pair x y) := by
  have eq : pair (𝟙 ((J).obj A)) (𝟙 ((J).obj B)) ≫ (x ⊗ₘ y) = pair x y := by
    change _ ≫ push _ _ = _
    rw [pair_push, Category.id_comp, Category.id_comp]
  rw [← eq]
  infer_instance

def comparison (A B : C) : (J).obj A ⊗ (J).obj B ≅ (J).obj (A ⊗ B) :=
  (asIso (pair (𝟙 _) (𝟙 _))).symm

@[reassoc] theorem pair_comparison (A B : C) :
    pair (𝟙 _) (𝟙 _) ≫ (comparison A B).hom = 𝟙 _ :=
  (comparison A B).inv_hom_id

/-- The inclusion of the original category is strong monoidal. -/
scoped instance yonedaMonoidal : (J).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := comparison
  μIso_hom_natural_left := by
    intro A A' a B
    apply (cancel_epi (comparison A B).inv).mp
    change pair _ _ ≫ push _ _ ≫ _ = pair _ _ ≫ _ ≫ _
    rw [pair_push_assoc, Category.id_comp, Category.comp_id, ← Category.comp_id ((J).map a),
      ← pair_pre_left_assoc, pair_comparison, pair_comparison_assoc,
      Category.comp_id]
  μIso_hom_natural_right := by
    intro B B' A b
    apply (cancel_epi (comparison A B).inv).mp
    change pair _ _ ≫ push _ _ ≫ _ = pair _ _ ≫ _ ≫ _
    rw [pair_push_assoc, Category.comp_id, Category.id_comp, ← Category.comp_id ((J).map b),
      ← pair_pre_right_assoc, pair_comparison, pair_comparison_assoc,
      Category.comp_id]
  associativity := by
    intro A B D
    let p := pair (comparison A B).inv (𝟙 ((J).obj D))
    have : IsIso p := isIso_pair _ _
    apply (cancel_epi p).mp
    change pair (pair _ _) _ ≫ push _ _ ≫ _ ≫ _ =
      pair (pair _ _) _ ≫ assoc _ _ _ ≫ push _ _ ≫ _
    rw [pair_push_assoc, pair_comparison, Category.id_comp, pair_comparison_assoc, pair_assoc_assoc, pair_push_assoc, Category.comp_id,
      pair_comparison, pair_comparison, Category.comp_id]
  left_unitality := by
    intro A
    apply (cancel_epi (comparison (𝟙_ C) A).inv).mp
    change pair _ _ ≫ leftUnit _ = pair _ _ ≫ push (𝟙 _) (𝟙 _) ≫ _ ≫ _
    rw [pair_leftUnit, Category.comp_id, push_id, Category.id_comp, pair_comparison_assoc]
  right_unitality := by
    intro A
    apply (cancel_epi (comparison A (𝟙_ C)).inv).mp
    change pair _ _ ≫ rightUnit _ = pair _ _ ≫ push (𝟙 _) (𝟙 _) ≫ _ ≫ _
    rw [pair_rightUnit, Category.comp_id, push_id, Category.id_comp, pair_comparison_assoc]
}

scoped instance yonedaBraided : (J).Braided where
  braided A B := by
    apply (cancel_epi (comparison A B).inv).mp
    change pair _ _ ≫ (comparison A B).hom ≫ _ = pair _ _ ≫ swap _ _ ≫ (comparison B A).hom
    rw [pair_comparison_assoc, pair_swap_assoc, pair_comparison, Category.comp_id]

end CatLib.IndTensor
