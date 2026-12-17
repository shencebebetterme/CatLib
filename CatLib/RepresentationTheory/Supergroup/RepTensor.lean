/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:18:19 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.RepProducts
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Symmetric monoidal structure of the representation category

The forgetful functor is strict monoidal. Faithfulness reduces the
coherence equations to the corresponding equations before the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup.Rep
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {G : CommMon C ⥤ GrpCat.{v}}

@[instance_reducible] def tensorStruct : MonoidalCategoryStruct (Rep G) where
  tensorObj := tensorObj
  tensorUnit := trivial G
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

attribute [local instance] tensorStruct

/-- The forgetful functor preserves all constraints by construction. -/
def inducingData : Monoidal.InducingFunctorData (forget G) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X {Y Z} f := by
    change (𝟙 X.V ⊗ₘ f.hom) = 𝟙 _ ≫ (X.V ◁ f.hom) ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change (f.hom ⊗ₘ 𝟙 Y.V) = 𝟙 _ ≫ (f.hom ▷ Y.V) ≫ 𝟙 _
    simp
  tensorHom_eq f p := by
    change (f.hom ⊗ₘ p.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ p.hom) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    change (α_ X.V Y.V Z.V).hom = _
    simp [forget]
    change _ = 𝟙 _ ≫ (𝟙 (X.V ⊗ Y.V) ▷ Z.V) ≫ (α_ X.V Y.V Z.V).hom
    simp
  leftUnitor_eq X := by
    change (λ_ X.V).hom = _
    simp [forget]
    change _ = 𝟙 _ ≫ (𝟙 (𝟙_ C) ▷ X.V) ≫ (λ_ X.V).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.V).hom = _
    simp [forget]
    change _ = 𝟙 _ ≫ (X.V ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ X.V).hom
    simp

instance : MonoidalCategory (Rep G) := Monoidal.induced _ inducingData
instance : (forget G).Monoidal := (Monoidal.fromInducedCoreMonoidal _ inducingData).toMonoidal

/-- Braiding with the original Koszul signs when C = sVec. -/
def crossing (X Y : Rep G) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (β_ X.V Y.V) (fun A g => product_braiding (X.act A g) (Y.act A g))

instance : BraidedCategory (Rep G) :=
  BraidedCategory.ofFaithful (forget G) crossing fun X Y => by
    change 𝟙 _ ≫ (β_ X.V Y.V).hom = (β_ X.V Y.V).hom ≫ 𝟙 _
    simp

instance : (forget G).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.V Y.V).hom = (β_ X.V Y.V).hom ≫ 𝟙 _
    simp

instance : SymmetricCategory (Rep G) := SymmetricCategory.ofFaithful (forget G)

end CatLib.Supergroup.Rep
