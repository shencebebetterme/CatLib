/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:52:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildTensorComplex
public import CatLib.FusionCategory.Deformation.ThirdCohomology

/-! # Tensor cochains in the coordinates of the associator

The tensor complex includes the tensor unit as its empty product. Removing that
final unit identifies degrees two and three with the tensorator and associator
cochains used to deform the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalOpposite DavydovYetter Words Opposite
open scoped CategoryTheory.Prod
attribute [local instance] tupleCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]

/-- Removing the empty tensor from the two-variable tensor functor. -/
def trimTwo (X Y : C) : X ⊗ (Y ⊗ 𝟙_ C) ≅ X ⊗ Y := whiskerLeftIso X (ρ_ Y)

@[reassoc]
theorem trimTwo_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ (g ▷ (𝟙_ C))) ≫ (trimTwo k X' Y').hom = (trimTwo k X Y).hom ≫ (f ⊗ₘ g) := by
  change _ ≫ X' ◁ (ρ_ Y').hom = X ◁ (ρ_ Y).hom ≫ _
  simp only [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id,Category.id_comp,rightUnitor_naturality]

/-- Write a tensor cochain of degree two in tensorator coordinates. -/
def unpackTwo (t : tensorTerm k C 2) : TwoCochain (𝟭 C) := by
  let a (X Y : C) := (trimTwo k X Y).inv ≫ t.app (X,Y,PUnit.unit) ≫ (trimTwo k X Y).hom
  have h {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
      (f ⊗ₘ g) ≫ a X' Y' = a X Y ≫ (f ⊗ₘ g) := by
    have e := t.naturality (X := (X,Y,PUnit.unit)) (Y := (X',Y',PUnit.unit)) ⟨f,g,PUnit.unit⟩
    change (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C))) ≫ _ = _ ≫ (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C))) at e
    simp only [tensorHom_id] at e
    apply (cancel_epi (trimTwo k X Y).hom).mp
    dsimp only [a]
    rw [← Category.assoc,← trimTwo_natural,Category.assoc,Iso.hom_inv_id_assoc]
    simpa only [Category.assoc,Iso.hom_inv_id_assoc,trimTwo_natural] using e =≫ (trimTwo k X' Y').hom
  exact {
    app X := {app := a X, naturality := fun {Y Y'} g => by simpa using h (𝟙 X) g}
    naturality := fun {X X'} f => by ext Y; simpa using h f (𝟙 Y) }

/-- Rebracket the three-variable tensor functor and remove the final unit. -/
def trimThree (X Y Z : C) : X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C)) ≅ X ⊗ (Y ⊗ Z) :=
  whiskerLeftIso X (trimTwo k Y Z)

@[reassoc]
theorem trimThree_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ (h ▷ (𝟙_ C)))) ≫ (trimThree k X' Y' Z').hom =
      (trimThree k X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  change _ ≫ X' ◁ (trimTwo k Y' Z').hom = X ◁ (trimTwo k Y Z).hom ≫ _
  simp only [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id,Category.id_comp,trimTwo_natural]

/-- Write the first-order variation of an associator as an endomorphism of the
three-variable tensor product. -/
def packThree (c : AssociatorCochain C) : tensorTerm k C 3 where
  app w := (trimThree k w.1 w.2.1 w.2.2.1).hom ≫ (α_ _ _ _).inv ≫
    c.atTriple w.1 w.2.1 w.2.2.1 ≫ (trimThree k w.1 w.2.1 w.2.2.1).inv
  naturality := by
    intro w w' f
    change (f.1 ⊗ₘ (f.2.1 ⊗ₘ (f.2.2.1 ⊗ₘ 𝟙 (𝟙_ C)))) ≫ _ = _ ≫ (f.1 ⊗ₘ (f.2.1 ⊗ₘ (f.2.2.1 ⊗ₘ 𝟙 (𝟙_ C))))
    simp only [tensorHom_id]
    apply (cancel_mono (trimThree k w'.1 w'.2.1 w'.2.2.1).hom).mp
    simp only [trimThree_natural_assoc k, trimThree_natural k, Category.assoc, Iso.inv_hom_id,
      Category.comp_id,Iso.inv_hom_id_assoc,associator_inv_naturality_assoc,c.natural]

end CatLib.InternalHochschild
