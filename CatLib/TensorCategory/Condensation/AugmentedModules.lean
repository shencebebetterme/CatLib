/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:28:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.AugmentationAdjunction
public import CatLib.TensorCategory.Module.AugmentedImage
public import CatLib.TensorCategory.Condensation.Extensions
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Restriction of scalars along a character of a commutative algebra

The restricted action on X is X ⊗ A → X ⊗ 𝟙 → X. The relative tensor
of two such objects is their ordinary tensor product. The lax unit is the
character itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {D : Type*} [Category* D] [MonoidalCategory D] (A : Mon D) (χ : A ⟶ Mon.trivial D)

/-- Tensoring with the character gives an augmentation of the right-module monad. -/
def scalarAction : FunctorMonadAction (rightModuleMonad A.X) (𝟭 D) :=
  augmentedMonadAction (𝟭 D) A (Functor.mapMonIdIso.hom.app A ≫ χ)

/-- Restriction of scalars along the character. -/
abbrev restrictCharacter := (scalarAction A χ).restrict

@[simp] theorem scalarAction_app (X : D) :
    (scalarAction A χ).act.app X = X ◁ χ.hom ≫ (ρ_ X).hom := by
  change 𝟙 _ ≫ X ◁ (𝟙 _ ≫ χ.hom) ≫ (ρ_ X).hom = _
  simp

@[simp] theorem restrictCharacter_action (X : D) :
    ((restrictCharacter A χ).obj X).a = X ◁ χ.hom ≫ (ρ_ X).hom := scalarAction_app A χ X

variable [BraidedCategory D]
local notation "S" => restrictCharacter A χ
local notation "U" => Monad.forget (rightModuleMonad A.X)

/-- The induced left action of A is also evaluation at the character. -/
theorem restrictCharacter_left (Y : D) :
    (RightModules.action ((S).obj Y)).braidedLeftAction = χ.hom ▷ Y ≫ (λ_ Y).hom := by
  change (β_ A.X Y).hom ≫ ((S).obj Y).a = _
  rw [restrictCharacter_action, ← braiding_naturality_left_assoc]
  change χ.hom ▷ Y ≫ (β_ (𝟙_ D) Y).hom ≫ (ρ_ Y).hom = _
  simp

private theorem restrictCharacter_balance (X Y : D) :
    ((S).obj X).a ▷ Y = (α_ X A.X Y).hom ≫ X ◁ (RightModules.action ((S).obj Y)).braidedLeftAction := by
  rw [restrictCharacter_action, restrictCharacter_left, comp_whiskerRight, whiskerLeft_comp,
    ← associator_naturality_middle_assoc]
  erw [MonoidalCategory.triangle]

variable [IsCommMonObj A.X] [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The identity of X ⊗ Y descends through the relative tensor product. -/
def restrictTensorMap (X Y : D) : ((S).obj X ⊗ (S).obj Y).A ⟶ X ⊗ Y :=
  tensorDesc ((S).obj X) ((S).obj Y) (𝟙 (X ⊗ Y)) (by
    change ((S).obj X).a ▷ Y ≫ 𝟙 (X ⊗ Y) =
      (α_ X A.X Y).hom ≫ X ◁ (RightModules.action ((S).obj Y)).braidedLeftAction ≫ 𝟙 (X ⊗ Y)
    erw [Category.comp_id, Category.comp_id]
    exact restrictCharacter_balance A χ X Y)

@[reassoc, simp] theorem quotient_restrictTensorMap (X Y : D) :
    tensorQuotient ((S).obj X) ((S).obj Y) ≫ restrictTensorMap A χ X Y = 𝟙 _ :=
  tensorQuotient_desc ..

/-- The lax tensorator of restriction to A along a character. -/
def restrictTensorator (X Y : D) : (S).obj X ⊗ (S).obj Y ⟶ (S).obj (X ⊗ Y) := by
  refine ⟨restrictTensorMap A χ X Y, ?_⟩
  let q := tensorQuotient ((S).obj X) ((S).obj Y)
  apply (cancel_epi (q ▷ A.X)).mp
  change q ▷ A.X ≫ restrictTensorMap A χ X Y ▷ A.X ≫ ((S).obj (X ⊗ Y)).a =
    q ▷ A.X ≫ _ ≫ restrictTensorMap A χ X Y
  dsimp only [q]
  rw [← comp_whiskerRight_assoc, quotient_restrictTensorMap, id_whiskerRight, Category.id_comp,
    tensorQuotient_action_assoc, quotient_restrictTensorMap, Category.comp_id,
    restrictCharacter_action, restrictCharacter_action, whiskerLeft_comp]
  erw [← associator_naturality_right_assoc]
  monoidal

/-- The lax unit is the character, from the regular module A to the restricted tensor unit. -/
def restrictTensorUnit : 𝟙_ (RightModules A.X) ⟶ (S).obj (𝟙_ D) := by
  refine ⟨χ.hom, ?_⟩
  change χ.hom ▷ A.X ≫ ((S).obj (𝟙_ D)).a = μ[A.X] ≫ χ.hom
  rw [restrictCharacter_action, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]
  change _ = χ.hom ▷ A.X ≫ (𝟙_ D) ◁ χ.hom ≫ (λ_ (𝟙_ D)).hom
  monoidal

/-- Restriction along a character is lax monoidal. -/
instance restrictCharacterLax : (S).LaxMonoidal := by
  letI : ((S) ⋙ U).LaxMonoidal := inferInstanceAs (𝟭 D).LaxMonoidal
  letI (M N : RightModules A.X) : Epi (Functor.LaxMonoidal.μ U M N) := by
    rw [forget_tensorator]; infer_instance
  letI (M N P : RightModules A.X) : Epi (Functor.LaxMonoidal.μ U M N ▷ (U).obj P) := by
    rw [forget_tensorator]; infer_instance
  apply laxMonoidalOfComposite (S) U (restrictTensorUnit A χ) (restrictTensorator A χ)
  · change (η[A.X] ≫ (𝟙 _ ≫ 𝟙 _)) ≫ χ.hom = 𝟙 _
    simp only [Category.comp_id]
    exact IsMonHom.one_hom χ.hom
  · intro X Y
    rw [forget_tensorator]
    exact quotient_restrictTensorMap A χ X Y

end CatLib.RightModules

