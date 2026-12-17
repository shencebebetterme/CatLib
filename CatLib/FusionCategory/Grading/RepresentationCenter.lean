/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:49:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RepresentationCrossing

/-! # Central objects associated to representations of the grading group -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    (V : FDRep k G)
local notation "P" => FiniteCopower.obj k V (𝟙_ C)
local notation "ι" => FiniteCopower.ι k V (𝟙_ C)

private def successive (X Y : C) : P ⊗ (X ⊗ Y) ⟶ (X ⊗ Y) ⊗ P :=
  (α_ P X Y).inv ≫ (γ.representationExchange V).hom.app X ▷ Y ≫ (α_ X P Y).hom ≫ X ◁ (γ.representationExchange V).hom.app Y ≫ (α_ X Y P).inv

private theorem successive_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    P ◁ (f ⊗ₘ g) ≫ γ.successive V X' Y' = γ.successive V X Y ≫ (f ⊗ₘ g) ▷ P := by
  have first : ((P ◁ f) ⊗ₘ g) ≫ (γ.representationExchange V).hom.app X' ▷ Y' = (γ.representationExchange V).hom.app X ▷ Y ≫ (f ▷ P ⊗ₘ g) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, representationExchange_natural]
  have second : (f ⊗ₘ P ◁ g) ≫ X' ◁ (γ.representationExchange V).hom.app Y' = X ◁ (γ.representationExchange V).hom.app Y ≫ (f ⊗ₘ g ▷ P) := by
    rw [← id_tensorHom X' ((γ.representationExchange V).hom.app Y'),
      ← id_tensorHom X ((γ.representationExchange V).hom.app Y),
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, representationExchange_natural]
  have t := associator_inv_naturality (𝟙 P) f g
  have m := associator_naturality f (𝟙 P) g
  have u := associator_inv_naturality f g (𝟙 P)
  simp only [id_tensorHom, tensorHom_id] at t m u
  dsimp only [successive]
  rw [← Category.assoc, t, Category.assoc, ← Category.assoc ((P ◁ f) ⊗ₘ g),
    first, Category.assoc, ← Category.assoc (f ▷ P ⊗ₘ g), m, Category.assoc,
    ← Category.assoc (f ⊗ₘ P ◁ g), second, Category.assoc, u]
  simp only [Category.assoc]

private theorem successive_homogeneous {X Y : C} {g h : G}
    (hx : γ.component k C g X) (hy : γ.component k C h Y) :
    (γ.representationExchange V).hom.app (X ⊗ Y) = γ.successive V X Y := by
  dsimp only [successive]
  rw [representationExchange_homogeneous γ V (γ.tensor_support hx hy),
    representationExchange_homogeneous γ V hx, representationExchange_homogeneous γ V hy]
  apply FiniteCopower.hom_ext_right k V (𝟙_ C) (X ⊗ Y)
  intro v
  erw [column_degreeCrossing, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    column_degreeCrossing, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, column_degreeCrossing]
  rw [mul_inv_rev, map_mul]
  monoidal

/-- The half-braiding attached to a group representation on the copower
of the unit. It uses the representation law in its hexagon. -/
def representationHalf : HalfBraiding P where
  β := (γ.representationExchange V).app
  naturality f := γ.representationExchange_natural V f
  monoidal X Y := by
    change (γ.representationExchange V).hom.app (X ⊗ Y) = γ.successive V X Y
    apply Semisimple.map_ext_simple (tensorRight Y ⋙ tensorLeft P) (IsMultifusionCategory.semisimple (k := k) X)
    intro i f
    apply Semisimple.map_ext_simple (tensorLeft i.rep ⋙ tensorLeft P) (IsMultifusionCategory.semisimple (k := k) Y)
    intro j g
    change P ◁ (i.rep ◁ g) ≫ P ◁ (f ▷ Y) ≫ _ = P ◁ (i.rep ◁ g) ≫ P ◁ (f ▷ Y) ≫ _
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← tensorHom_def',
      representationExchange_natural, successive_natural,
      γ.successive_homogeneous V ((γ.component_simple_rep _ i).mpr rfl)
        ((γ.component_simple_rep _ j).mpr rfl)]

/-- The central object whose underlying object is the unit copower by `V`. -/
def representationObject : Center C := ⟨P, γ.representationHalf V⟩

end CatLib.FusionGrading
