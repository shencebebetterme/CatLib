/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:40:07 +08:00
-/
module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Monoidal quotients

A congruence stable under tensoring on either side gives a monoidal structure
on Mathlib's quotient category. Its quotient functor has identity tensorator and
unit map. This applies in particular to the negligible ideal of Barrett–Westbury,
*Spherical categories*, Theorem 2.9.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open CategoryTheory.Quotient
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (r : HomRel C)

/-- Descent condition for tensor products. If `f ∼ g`, then
`X ◁ f ∼ X ◁ g` and `f ▷ X ∼ g ▷ X`. -/
class TensorStable : Prop where
  left : ∀ (X : C) {Y Z : C} {f g : Y ⟶ Z}, r f g → r (X ◁ f) (X ◁ g)
  right : ∀ {Y Z : C} {f g : Y ⟶ Z} (X : C), r f g → r (f ▷ X) (g ▷ X)

namespace TensorStable
variable [Congruence r] [TensorStable r]
local notation "Q" => CategoryTheory.Quotient r
local notation "F" => CategoryTheory.Quotient.functor r

instance quotientStruct : MonoidalCategoryStruct Q where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  tensorUnit := ⟨𝟙_ C⟩
  whiskerLeft X {_ _} f := Quot.liftOn f (fun a => (F).map (X.as ◁ a)) (by
    intro a b h
    rw [HomRel.compClosure_iff_self] at h
    exact (functor_map_eq_iff _ _ _).mpr (left _ h))
  whiskerRight {_ _} f Y := Quot.liftOn f (fun a => (F).map (a ▷ Y.as)) (by
    intro a b h
    rw [HomRel.compClosure_iff_self] at h
    exact (functor_map_eq_iff _ _ _).mpr (right _ h))
  tensorHom f g := Quot.liftOn₂ f g (fun a b => (F).map (a ⊗ₘ b))
    (by
      intro a b c h
      rw [HomRel.compClosure_iff_self] at h
      apply (functor_map_eq_iff _ _ _).mpr
      rw [tensorHom_def, tensorHom_def]
      exact HomRel.comp_left _ (left _ h))
    (by
      intro a b c h
      rw [HomRel.compClosure_iff_self] at h
      apply (functor_map_eq_iff _ _ _).mpr
      rw [tensorHom_def, tensorHom_def]
      exact HomRel.comp_right _ (right _ h))
  associator X Y Z := (F).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (F).mapIso (λ_ X.as)
  rightUnitor X := (F).mapIso (ρ_ X.as)

/-- On representatives the product is `[f] ⊗ₘ [g] = [f ⊗ₘ g]`. -/
theorem tensor_map {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) :
    (F).map f ⊗ₘ (F).map g = (F).map (f ⊗ₘ g) := rfl

instance quotientMonoidal : MonoidalCategory Q where
  tensorHom_def := by
    rintro _ _ _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (F).map (tensorHom_def f g)
  id_tensorHom_id X Y :=
    (tensor_map r (𝟙 X.as) (𝟙 Y.as)).trans (congrArg (F).map (id_tensorHom_id _ _))
  whiskerLeft_id X Y := congrArg (F).map (whiskerLeft_id X.as Y.as)
  id_whiskerRight X Y := congrArg (F).map (id_whiskerRight X.as Y.as)
  tensorHom_comp_tensorHom := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨i⟩
    exact congrArg (F).map (tensorHom_comp_tensorHom f g h i)
  associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact congrArg (F).map (associator_naturality f g h)
  leftUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (F).map (leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (F).map (rightUnitor_naturality f)
  pentagon W X Y Z := congrArg (F).map (pentagon W.as X.as Y.as Z.as)
  triangle X Y := congrArg (F).map (triangle X.as Y.as)

instance projectMonoidal : (F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
  μIso_hom_natural_right := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
  associativity := by intros; simp; rfl
  left_unitality := by intros; simp; rfl
  right_unitality := by intros; simp; rfl }

end TensorStable
end CatLib
