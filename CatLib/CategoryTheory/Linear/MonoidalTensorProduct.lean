/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:27:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TensorProduct
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Componentwise tensor product of linear monoidal categories

Before adjoining finite sums in the Deligne construction, tensor products
of pairs and all coherence isomorphisms are computed componentwise.
Tensoring morphisms extends the componentwise operation by bilinearity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace CatLib
variable (R : Type*) [CommRing R]

/-- The tensor product on morphisms as a bilinear map of Hom modules. -/
def tensorHomLinear₂ {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] (A B X Y : C) :
    (A ⟶ B) →ₗ[R] (X ⟶ Y) →ₗ[R] (A ⊗ X ⟶ B ⊗ Y) :=
  LinearMap.mk₂ R (fun f g => f ⊗ₘ g) (by intros; simp [tensorHom_def, Preadditive.add_comp])
    (by intros; simp [tensorHom_def, Linear.smul_comp])
    (by intros; simp [tensorHom_def, Preadditive.comp_add])
    (by intros; simp [tensorHom_def, Linear.comp_smul])

namespace LinearTensorProduct
variable {R} {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear R C] [Linear R D]
local notation "L" => LinearTensorProduct R C D

/-- A pair of morphisms viewed as a single pure tensor of morphisms. -/
def pure {X Y : L} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) : X ⟶ Y := f ⊗ₜ[R] g

@[simp] theorem pure_comp {X Y Z : L} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right)
    (a : Y.left ⟶ Z.left) (b : Y.right ⟶ Z.right) :
    pure f g ≫ pure a b = pure (X := X) (Y := Z) (f ≫ a) (g ≫ b) := rfl

theorem id_eq_pure (X : L) : 𝟙 X = pure (𝟙 X.left) (𝟙 X.right) := rfl

/-- Induction on morphisms of the linear tensor product. -/
@[elab_as_elim] theorem hom_induction {X Y : L} {P : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (tmul : ∀ a b, P (pure a b)) (add : ∀ g h, P g → P h → P (g + h)) : P f :=
  TensorProduct.inductionOn f tmul add

/-- A pair of isomorphisms induces an isomorphism in the linear tensor product. -/
def pureIso {X Y : L} (e : X.left ≅ Y.left) (d : X.right ≅ Y.right) : X ≅ Y where
  hom := pure e.hom d.hom
  inv := pure e.inv d.inv
  hom_inv_id := by rw [pure_comp, Iso.hom_inv_id, Iso.hom_inv_id, id_eq_pure]
  inv_hom_id := by rw [pure_comp, Iso.inv_hom_id, Iso.inv_hom_id, id_eq_pure]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [MonoidalLinear R C] [MonoidalLinear R D]

/-- Tensor two pairs of objects componentwise. -/
def tensorObj (A B : L) : L := ⟨A.left ⊗ B.left, A.right ⊗ B.right⟩

/-- Tensor two arbitrary morphisms of pairs by extending the operation on pure tensors. -/
def tensorMaps (A B X Y : L) : (A ⟶ B) →ₗ[R] (X ⟶ Y) →ₗ[R] (tensorObj A X ⟶ tensorObj B Y) :=
  TensorProduct.map₂ (tensorHomLinear₂ R A.left B.left X.left Y.left)
    (tensorHomLinear₂ R A.right B.right X.right Y.right)

instance : MonoidalCategoryStruct L where
  tensorObj := tensorObj
  tensorHom f g := tensorMaps _ _ _ _ f g
  whiskerLeft X _ _ g := tensorMaps _ _ _ _ (𝟙 X) g
  whiskerRight f Y := tensorMaps _ _ _ _ f (𝟙 Y)
  tensorUnit := ⟨𝟙_ C, 𝟙_ D⟩
  associator X Y Z := pureIso (α_ X.left Y.left Z.left) (α_ X.right Y.right Z.right)
  leftUnitor X := pureIso (λ_ X.left) (λ_ X.right)
  rightUnitor X := pureIso (ρ_ X.left) (ρ_ X.right)

@[simp] theorem pure_tensor {X Y A B : L} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right)
    (a : A.left ⟶ B.left) (b : A.right ⟶ B.right) :
    pure f g ⊗ₘ pure a b = pure (X := X ⊗ A) (Y := Y ⊗ B) (f ⊗ₘ a) (g ⊗ₘ b) := rfl

private theorem tensor_add {X Y A B : L} (f : X ⟶ Y) (g h : A ⟶ B) :
    f ⊗ₘ (g+h) = (f ⊗ₘ g) + (f ⊗ₘ h) := (tensorMaps _ _ _ _ f).map_add g h
private theorem add_tensor {X Y A B : L} (f g : X ⟶ Y) (h : A ⟶ B) :
    (f+g) ⊗ₘ h = (f ⊗ₘ h) + (g ⊗ₘ h) := LinearMap.congr_fun ((tensorMaps _ _ _ _).map_add f g) h
private theorem tensor_zero {X Y A B : L} (f : X ⟶ Y) : f ⊗ₘ (0 : A ⟶ B) = 0 :=
  (tensorMaps _ _ _ _ f).map_zero
private theorem zero_tensor {X Y A B : L} (g : A ⟶ B) : (0 : X ⟶ Y) ⊗ₘ g = 0 :=
  LinearMap.congr_fun (tensorMaps _ _ _ _).map_zero g
private theorem assoc_hom (X Y Z : L) : (α_ X Y Z).hom =
    pure (α_ X.left Y.left Z.left).hom (α_ X.right Y.right Z.right).hom := rfl
private theorem left_hom (X : L) : (λ_ X).hom = pure (λ_ X.left).hom (λ_ X.right).hom := rfl
private theorem right_hom (X : L) : (ρ_ X).hom = pure (ρ_ X.left).hom (ρ_ X.right).hom := rfl

attribute [local simp] tensor_add add_tensor tensor_zero zero_tensor assoc_hom left_hom right_hom
  Preadditive.add_comp Preadditive.comp_add

instance : MonoidalCategory L := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun X Y => by simp [id_eq_pure]; rfl)
  (id_tensorHom := by intros; rfl) (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := fun a b c d => by
    induction a using hom_induction with
    | tmul f g =>
      induction b using hom_induction with
      | tmul h i =>
        induction c using hom_induction with
        | tmul j l =>
          induction d using hom_induction with
          | tmul u v =>
            change (((f ⊗ₘ h) ≫ (j ⊗ₘ u)) ⊗ₜ[R] ((g ⊗ₘ i) ≫ (l ⊗ₘ v))) = _
            simp only [tensorHom_comp_tensorHom]
            rfl
          | add _ _ h₁ h₂ => simp only [tensor_add, Preadditive.comp_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp only [add_tensor, Preadditive.comp_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [tensor_add, Preadditive.add_comp, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [add_tensor, Preadditive.add_comp, h₁, h₂])
  (associator_naturality := fun a b c => by
    induction a using hom_induction with
    | tmul f g =>
      induction b using hom_induction with
      | tmul h i =>
        induction c using hom_induction with
        | tmul u v =>
          change ((((f ⊗ₘ h) ⊗ₘ u) ≫ (α_ _ _ _).hom) ⊗ₜ[R] (((g ⊗ₘ i) ⊗ₘ v) ≫ (α_ _ _ _).hom)) = _
          simp only [associator_naturality]
          rfl
        | add _ _ h₁ h₂ => simp only [tensor_add, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [tensor_add, add_tensor, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [add_tensor, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂])
  (leftUnitor_naturality := fun f => by
    induction f using hom_induction with
    | tmul a b =>
      change (((𝟙 (𝟙_ C) ⊗ₘ a) ≫ (λ_ _).hom) ⊗ₜ[R] ((𝟙 (𝟙_ D) ⊗ₘ b) ≫ (λ_ _).hom)) = _
      simp only [id_tensorHom, leftUnitor_naturality]
      rfl
    | add _ _ h₁ h₂ => simp only [tensor_add, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂])
  (rightUnitor_naturality := fun f => by
    induction f using hom_induction with
    | tmul a b =>
      change (((a ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom) ⊗ₜ[R] ((b ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ _).hom)) = _
      simp only [tensorHom_id, rightUnitor_naturality]
      rfl
    | add _ _ h₁ h₂ => simp only [add_tensor, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂])
  (pentagon := fun W X Y Z => by
    change (((α_ W.left X.left Y.left).hom ⊗ₘ 𝟙 Z.left) ≫ (α_ _ _ _).hom ≫
      (𝟙 W.left ⊗ₘ (α_ X.left Y.left Z.left).hom)) ⊗ₜ[R]
      (((α_ W.right X.right Y.right).hom ⊗ₘ 𝟙 Z.right) ≫ (α_ _ _ _).hom ≫
      (𝟙 W.right ⊗ₘ (α_ X.right Y.right Z.right).hom)) = _
    simp only [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon]
    rfl)
  (triangle := fun X Y => by
    change ((α_ X.left (𝟙_ C) Y.left).hom ≫ (𝟙 X.left ⊗ₘ (λ_ Y.left).hom)) ⊗ₜ[R]
      ((α_ X.right (𝟙_ D) Y.right).hom ≫ (𝟙 X.right ⊗ₘ (λ_ Y.right).hom)) = _
    change _ = ((ρ_ X.left).hom ⊗ₘ 𝟙 Y.left) ⊗ₜ[R] ((ρ_ X.right).hom ⊗ₘ 𝟙 Y.right)
    simp only [id_tensorHom, tensorHom_id, MonoidalCategory.triangle])

instance : MonoidalPreadditive L where
  whiskerLeft_zero := tensor_zero _
  zero_whiskerRight := zero_tensor _
  whiskerLeft_add f g := tensor_add _ f g
  add_whiskerRight f g := add_tensor f g _

instance : MonoidalLinear R L where
  whiskerLeft_smul X _ _ r f := (tensorMaps _ _ _ _ (𝟙 X)).map_smul r f
  smul_whiskerRight r _ _ f X := LinearMap.congr_fun ((tensorMaps _ _ _ _).map_smul r f) (𝟙 X)

/-- The exterior product of pairs preserves tensor and unit with identity structure maps. -/
instance : (exterior R C D).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => Iso.refl _
  μIso_hom_natural_left := fun f Y => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    change ((f.1 ⊗ₘ 𝟙 Y.1) ⊗ₜ[R] (f.2 ⊗ₘ 𝟙 Y.2)) = (f.1 ▷ Y.1) ⊗ₜ[R] (f.2 ▷ Y.2)
    simp
  μIso_hom_natural_right := fun X f => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    change ((𝟙 X.1 ⊗ₘ f.1) ⊗ₜ[R] (𝟙 X.2 ⊗ₘ f.2)) = (X.1 ◁ f.1) ⊗ₜ[R] (X.2 ◁ f.2)
    simp
  associativity := fun _ _ _ => by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  left_unitality := fun _ => by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality := fun _ => by
    simp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl }

/-- Form a dual pair componentwise. Both triangle identities are the pure tensors
of the corresponding triangle identities in the factors. -/
@[instance_reducible] def pairDuality (X Y : L) [ExactPairing X.left Y.left] [ExactPairing X.right Y.right] :
    ExactPairing X Y where
  coevaluation' := pure (η_ X.left Y.left) (η_ X.right Y.right)
  evaluation' := pure (ε_ X.left Y.left) (ε_ X.right Y.right)
  coevaluation_evaluation' := by
    change (((𝟙 Y.left ⊗ₘ η_ X.left Y.left) ≫ (α_ _ _ _).inv ≫ (ε_ X.left Y.left ⊗ₘ 𝟙 Y.left)) ⊗ₜ[R]
      ((𝟙 Y.right ⊗ₘ η_ X.right Y.right) ≫ (α_ _ _ _).inv ≫ (ε_ X.right Y.right ⊗ₘ 𝟙 Y.right))) = _
    simp only [id_tensorHom, tensorHom_id, ExactPairing.coevaluation_evaluation]
    rfl
  evaluation_coevaluation' := by
    change (((η_ X.left Y.left ⊗ₘ 𝟙 X.left) ≫ (α_ _ _ _).hom ≫ (𝟙 X.left ⊗ₘ ε_ X.left Y.left)) ⊗ₜ[R]
      ((η_ X.right Y.right ⊗ₘ 𝟙 X.right) ≫ (α_ _ _ _).hom ≫ (𝟙 X.right ⊗ₘ ε_ X.right Y.right))) = _
    simp only [id_tensorHom, tensorHom_id, ExactPairing.evaluation_coevaluation]
    rfl

instance [RigidCategory C] [RigidCategory D] : RigidCategory L where
  rightDual X := { rightDual := ⟨X.leftᘁ, X.rightᘁ⟩, exact := pairDuality _ _ }
  leftDual X := { leftDual := ⟨ᘁX.left, ᘁX.right⟩, exact := pairDuality _ _ }

end LinearTensorProduct
end CatLib
