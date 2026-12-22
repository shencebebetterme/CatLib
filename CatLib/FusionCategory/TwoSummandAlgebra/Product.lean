/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:25:04 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Separability

/-! # Constructing algebras on the sum of the unit and another object -/

@[expose] public section
noncomputable section
namespace CatLib.TwoSummandAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
attribute [local instance] Abelian.hasFiniteBiproducts
variable {J : C} (m : J ⊗ J ⟶ (𝟙_ C) ⊞ J)

local notation "U" => 𝟙_ C
local notation "A" => (U) ⊞ J
local notation "i" => (biprod.inl : (U) ⟶ (A))
local notation "j" => (biprod.inr : J ⟶ (A))
local notation "r" => (biprod.fst : (A) ⟶ (U))
local notation "s" => (biprod.snd : (A) ⟶ J)

theorem ext_map (F : C ⥤ C) [F.Additive] {Y : C} {f g : F.obj (A) ⟶ Y}
    (h₀ : F.map i ≫ f = F.map i ≫ g) (h₁ : F.map j ≫ f = F.map j ≫ g) : f = g := by
  have h := congrArg F.map (show r ≫ i + s ≫ j = 𝟙 (A) from biprod.total)
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₀, h₁]

theorem ext_two (F : C ⥤ C) [F.Additive] {Y : C} {f g : F.obj ((A) ⊗ (A)) ⟶ Y}
    (h₀₀ : F.map (i ⊗ₘ i) ≫ f = F.map (i ⊗ₘ i) ≫ g)
    (h₀₁ : F.map (i ⊗ₘ j) ≫ f = F.map (i ⊗ₘ j) ≫ g)
    (h₁₀ : F.map (j ⊗ₘ i) ≫ f = F.map (j ⊗ₘ i) ≫ g)
    (h₁₁ : F.map (j ⊗ₘ j) ≫ f = F.map (j ⊗ₘ j) ≫ g) : f = g := by
  apply ext_map (tensorRight (A) ⋙ F)
  · apply ext_map (tensorLeft (U) ⋙ F)
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₀₀
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₀₁
  · apply ext_map (tensorLeft J ⋙ F)
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₁₀
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₁₁

/-- Multiplication is determined by the unitors and the chosen square of `J`. -/
def product : (A) ⊗ (A) ⟶ (A) :=
  ((r ⊗ₘ r) ≫ (λ_ (U)).hom ≫ i) + ((r ⊗ₘ s) ≫ (λ_ J).hom ≫ j) +
  ((s ⊗ₘ r) ≫ (ρ_ J).hom ≫ j) + ((s ⊗ₘ s) ≫ m)

theorem product_00 : (i ⊗ₘ i) ≫ product m = (λ_ (U)).hom ≫ i := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

theorem product_01 : (i ⊗ₘ j) ≫ product m = (λ_ J).hom ≫ j := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

theorem product_10 : (j ⊗ₘ i) ≫ product m = (ρ_ J).hom ≫ j := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

theorem product_11 : (j ⊗ₘ j) ≫ product m = m := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

private theorem left_map (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (tensorLeft X).map f = X ◁ f := rfl

private theorem right_map (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (tensorRight X).map f = f ▷ X := rfl

theorem one_product : i ▷ (A) ≫ product m = (λ_ (A)).hom := by
  apply ext_map (tensorLeft (U))
  · simpa only [left_map, tensorHom_def', Category.assoc, leftUnitor_naturality] using! product_00 m
  · simpa only [left_map, tensorHom_def', Category.assoc, leftUnitor_naturality] using! product_01 m

theorem product_one : (A) ◁ i ≫ product m = (ρ_ (A)).hom := by
  apply ext_map (tensorRight (U))
  · simpa only [right_map, MonoidalCategory.tensorHom_def, Category.assoc, rightUnitor_naturality, unitors_equal] using! product_00 m
  · simpa only [right_map, MonoidalCategory.tensorHom_def, Category.assoc, rightUnitor_naturality] using! product_10 m

theorem product_unit {Y : C} (f : Y ⟶ (A)) :
    (f ⊗ₘ i) ≫ product m = (ρ_ Y).hom ≫ f := by
  rw [MonoidalCategory.tensorHom_def,Category.assoc,product_one,rightUnitor_naturality]

theorem unit_product {Y : C} (f : Y ⟶ (A)) :
    (i ⊗ₘ f) ≫ product m = (λ_ Y).hom ≫ f := by
  rw [MonoidalCategory.tensorHom_def',Category.assoc,one_product,leftUnitor_naturality]

theorem product_assoc
    (h : (m ⊗ₘ j) ≫ product m = (α_ J J J).hom ≫ (j ⊗ₘ m) ≫ product m) :
    product m ▷ (A) ≫ product m = (α_ (A) (A) (A)).hom ≫ (A) ◁ product m ≫ product m := by
  apply ext_map (tensorLeft ((A) ⊗ (A)))
  all_goals apply ext_two (tensorRight _)
  all_goals
    simp only [right_map, left_map, ← MonoidalCategory.tensorHom_def_assoc]
    rw [tensorHom_comp_whiskerRight_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc]
    simp only [product_00, product_01, product_10, product_11,
      ← whiskerRight_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom_assoc]
  all_goals try simp only [product_unit,unit_product]
  all_goals first | exact h | monoidal

variable (q : J ⊗ J ⟶ 𝟙_ C) (p : J ⊗ J ⟶ J)

def square : J ⊗ J ⟶ (A) := q ≫ i + p ≫ j

theorem assoc
    (scalar : p ▷ J ≫ q = (α_ J J J).hom ≫ J ◁ p ≫ q)
    (vector : q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p =
      (α_ J J J).hom ≫ (J ◁ q ≫ (ρ_ J).hom + J ◁ p ≫ p)) :
    (square q p ⊗ₘ j) ≫ product (square q p) =
      (α_ J J J).hom ≫ (j ⊗ₘ square q p) ≫ product (square q p) := by
  have l : (square q p ⊗ₘ j) ≫ product (square q p) =
      q ▷ J ≫ (λ_ J).hom ≫ j + p ▷ J ≫ square q p := by
    rw [square,MonoidalPreadditive.add_tensor,Preadditive.add_comp,
      ← whiskerRight_comp_tensorHom_assoc,← whiskerRight_comp_tensorHom_assoc,
      product_01,product_11]
  have r' : (j ⊗ₘ square q p) ≫ product (square q p) =
      J ◁ q ≫ (ρ_ J).hom ≫ j + J ◁ p ≫ square q p := by
    rw [square,MonoidalPreadditive.tensor_add,Preadditive.add_comp,
      ← whiskerLeft_comp_tensorHom_assoc,← whiskerLeft_comp_tensorHom_assoc,
      product_10,product_11]
  rw [l,r']
  apply biprod.hom_ext
  · simpa [square,Preadditive.add_comp,Preadditive.comp_add] using scalar
  · simpa [square,Preadditive.add_comp,Preadditive.comp_add] using vector

@[instance_reducible] def algebra
    (scalar : p ▷ J ≫ q = (α_ J J J).hom ≫ J ◁ p ≫ q)
    (vector : q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p =
      (α_ J J J).hom ≫ (J ◁ q ≫ (ρ_ J).hom + J ◁ p ≫ p)) : MonObj (A) where
  one := i
  mul := product (square q p)
  one_mul := one_product _
  mul_one := product_one _
  mul_assoc := product_assoc _ (assoc q p scalar vector)

end CatLib.TwoSummandAlgebra
