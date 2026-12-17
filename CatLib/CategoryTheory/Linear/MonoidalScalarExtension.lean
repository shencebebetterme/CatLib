/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:19:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ScalarExtension

/-! # Tensoring over a commutative extension algebra

The canonical inclusion is strict monoidal and braided. Tensoring in
either variable commutes with the action of the extension algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linear

variable {K L C : Type*} [Field K] [CommRing L] [Algebra K L]
  [Category* C] [Preadditive C] [Linear K C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear K C]
local notation "D" => ScalarExtension K L C

theorem monoidalLinear : MonoidalLinear L D where
  whiskerLeft_smul X _ _ r f := by
    induction f using hom_induction with
    | add _ _ h i => rw [smul_add,MonoidalPreadditive.whiskerLeft_add,MonoidalPreadditive.whiskerLeft_add,smul_add,h,i]
    | tmul a b =>
      change ((1 * (r * a)) : L) ⊗ₜ[K] (𝟙 X.right ⊗ₘ b) =
        (r * (1 * a)) ⊗ₜ[K] (𝟙 X.right ⊗ₘ b)
      rw [one_mul,one_mul]
  smul_whiskerRight r _ _ f X := by
    induction f using hom_induction with
    | add _ _ h i => rw [smul_add,MonoidalPreadditive.add_whiskerRight,MonoidalPreadditive.add_whiskerRight,smul_add,h,i]
    | tmul a b =>
      change ((r * a) * 1 : L) ⊗ₜ[K] (b ⊗ₘ 𝟙 X.right) =
        (r * (a * 1)) ⊗ₜ[K] (b ⊗ₘ 𝟙 X.right)
      rw [mul_assoc]

variable (K L C)

instance : (of K L C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => Iso.refl _
  μIso_hom_natural_left := fun f Y => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    change (1 * 1 : L) ⊗ₜ[K] (f ⊗ₘ 𝟙 Y) = (1 : L) ⊗ₜ[K] (f ▷ Y)
    simp
  μIso_hom_natural_right := fun X f => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    change (1 * 1 : L) ⊗ₜ[K] (𝟙 X ⊗ₘ f) = (1 : L) ⊗ₜ[K] (X ◁ f)
    simp
  associativity := fun _ _ _ => by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    rfl
  left_unitality := fun _ => by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality := fun _ => by
    simp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl }

instance [BraidedCategory C] : (of K L C).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ ((of K L C).obj X) ((of K L C).obj Y)).hom =
      (β_ _ _).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end CatLib.ScalarExtension
