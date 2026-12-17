/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:53:58 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Lifting chosen tensor representatives

For a fully faithful functor `F : D ⥤ C`, representatives of `FX ⊗ FY`
and `𝟙_C` in `D` pull back the entire monoidal structure. The comparison
isomorphisms are exactly the ones chosen for the representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] (F : D ⥤ C)

/-- Chosen lifts of binary and nullary tensors along `F`. -/
structure TensorRepresentatives where
  tensor (X Y : D) : D
  unit : D
  tensorIso (X Y : D) : F.obj X ⊗ F.obj Y ≅ F.obj (tensor X Y)
  unitIso : 𝟙_ C ≅ F.obj unit

namespace TensorRepresentatives
variable {F} (t : TensorRepresentatives F) [F.Full] [F.Faithful]

/-- Whiskerings, associators and unitors lift uniquely from the target. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct D where
  tensorObj := t.tensor
  tensorUnit := t.unit
  whiskerLeft X _ _ f := F.preimage ((t.tensorIso _ _).inv ≫ F.obj X ◁ F.map f ≫ (t.tensorIso _ _).hom)
  whiskerRight f Y := F.preimage ((t.tensorIso _ _).inv ≫ F.map f ▷ F.obj Y ≫ (t.tensorIso _ _).hom)
  tensorHom f g := F.preimage ((t.tensorIso _ _).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (t.tensorIso _ _).hom)
  associator X Y Z := F.preimageIso (((t.tensorIso _ _).symm ≪≫ ((t.tensorIso _ _).symm ⊗ᵢ .refl _)) ≪≫
    α_ (F.obj X) (F.obj Y) (F.obj Z) ≪≫ ((.refl _ ⊗ᵢ t.tensorIso _ _) ≪≫ t.tensorIso _ _))
  leftUnitor X := F.preimageIso (((t.tensorIso _ _).symm ≪≫ (t.unitIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ (F.obj X))
  rightUnitor X := F.preimageIso (((t.tensorIso _ _).symm ≪≫ (.refl _ ⊗ᵢ t.unitIso.symm)) ≪≫ ρ_ (F.obj X))

/-- The inducing constraints are the chosen `FX ⊗ FY ≅ F(X ⊗ Y)` and `𝟙 ≅ F(𝟙)`. -/
def inducing : letI := t.monoidalStruct; Monoidal.InducingFunctorData F := by
  letI := t.monoidalStruct
  exact {
    μIso := t.tensorIso
    εIso := t.unitIso
    whiskerLeft_eq := fun _ {_ _} _ => F.map_preimage _
    whiskerRight_eq := fun {_ _} _ _ => F.map_preimage _
    tensorHom_eq := fun {_ _ _ _} _ _ => F.map_preimage _
    associator_eq := fun X Y Z => F.map_preimage _
    leftUnitor_eq := fun X => F.map_preimage _
    rightUnitor_eq := fun X => F.map_preimage _ }

/-- The coherent monoidal structure with the specified representatives. -/
@[instance_reducible] def monoidal : MonoidalCategory D :=
  letI := t.monoidalStruct
  Monoidal.induced F t.inducing

/-- The inclusion is strong monoidal, with the specified tensorator. -/
@[instance_reducible] def functorMonoidal : letI := t.monoidal; F.Monoidal :=
  letI := t.monoidalStruct
  Monoidal.fromInducedMonoidal F t.inducing

end TensorRepresentatives
end CatLib
