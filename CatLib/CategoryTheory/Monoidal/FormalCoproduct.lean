/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:50:38 +08:00
-/
module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # The tensor product of formal coproducts

Multiply the index sets and tensor the entries. This extends a monoidal
or braided structure through the fully faithful inclusion without any
colimit assumptions on the original category.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Limits.FormalCoproduct
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

universe w
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z W : FormalCoproduct.{w} C}

/-- Distribute tensor products over the formal coproducts. -/
def tensor (X Y : FormalCoproduct.{w} C) : FormalCoproduct.{w} C :=
  ⟨X.I × Y.I, fun i => X.obj i.1 ⊗ Y.obj i.2⟩

def tensorMap (f : X ⟶ Y) (g : Z ⟶ W) : tensor X Z ⟶ tensor Y W :=
  ⟨fun i => (f.f i.1, g.f i.2), fun i => f.φ i.1 ⊗ₘ g.φ i.2⟩

instance monoidalStruct : MonoidalCategoryStruct (FormalCoproduct.{w} C) where
  tensorObj := tensor
  tensorUnit := ⟨PUnit, fun _ => 𝟙_ C⟩
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f X := tensorMap f (𝟙 X)
  associator X Y Z := isoOfComponents (Equiv.prodAssoc X.I Y.I Z.I)
    (fun i => α_ (X.obj i.1.1) (Y.obj i.1.2) (Z.obj i.2))
  leftUnitor X := isoOfComponents (Equiv.punitProd X.I) (fun i => λ_ (X.obj i.2))
  rightUnitor X := isoOfComponents (Equiv.prodPUnit X.I) (fun i => ρ_ (X.obj i.1))

instance monoidal : MonoidalCategory (FormalCoproduct.{w} C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      intro X Y
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      exact id_tensorHom_id _ _)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intros
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      exact tensorHom_comp_tensorHom _ _ _ _)
    (associator_naturality := by
      intros
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      exact associator_naturality _ _ _)
    (leftUnitor_naturality := by
      intro X Y f
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      change (𝟙 (𝟙_ C) ⊗ₘ f.φ i.2) ≫ (λ_ _).hom = (λ_ _).hom ≫ _
      rw [id_tensorHom, leftUnitor_naturality]
      rfl)
    (rightUnitor_naturality := by
      intro X Y f
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      change (f.φ i.1 ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ _
      rw [tensorHom_id, rightUnitor_naturality]
      rfl)
    (pentagon := by
      intro W X Y Z
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      change ((α_ _ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (α_ _ _ _).hom) =
        (α_ _ _ _).hom ≫ (α_ _ _ _).hom
      rw [id_tensorHom, tensorHom_id, pentagon])
    (triangle := by
      intro X Y
      refine hom_ext (by rfl) ?_
      intro i
      rw [eqToHom_refl, Category.comp_id]
      change (α_ _ (𝟙_ C) _).hom ≫ (𝟙 _ ⊗ₘ (λ_ _).hom) = (ρ_ _).hom ⊗ₘ 𝟙 _
      rw [id_tensorHom, tensorHom_id, triangle])

section Braided
variable [BraidedCategory C]

/-- The block crossing transposes the two index sets. -/
def exchange (X Y : FormalCoproduct.{w} C) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfComponents (Equiv.prodComm X.I Y.I) (fun i => β_ (X.obj i.1) (Y.obj i.2))

instance braided : BraidedCategory (FormalCoproduct.{w} C) where
  braiding := exchange
  braiding_naturality_left f Z := by
    rw [← tensorHom_id, ← id_tensorHom]
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    exact braiding_naturality _ _
  braiding_naturality_right X _ _ f := by
    rw [← tensorHom_id, ← id_tensorHom]
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    exact braiding_naturality _ _
  hexagon_forward X Y Z := by
    rw [← tensorHom_id, ← id_tensorHom]
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (α_ _ _ _).hom ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom =
      ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (β_ _ _).hom)
    rw [tensorHom_id, id_tensorHom, hexagon_forward]
  hexagon_reverse X Y Z := by
    rw [← tensorHom_id, ← id_tensorHom]
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (𝟙 _ ≫ (α_ _ _ _).inv) ≫ (β_ _ _).hom ≫ (𝟙 _ ≫ (α_ _ _ _).inv) =
      (𝟙 _ ⊗ₘ (β_ _ _).hom) ≫ (𝟙 _ ≫ (α_ _ _ _).inv) ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _)
    rw [tensorHom_id, id_tensorHom]
    simp only [Category.id_comp, hexagon_reverse]

end Braided

instance symmetric [SymmetricCategory C] : SymmetricCategory (FormalCoproduct.{w} C) where
  symmetry X Y := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    exact SymmetricCategory.symmetry _ _

end CategoryTheory.Limits.FormalCoproduct
