/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:09:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterSection

/-! # The canonical inclusion into the opposite section

The chosen inverse puts the opposite half-braiding on the same object and
acts as the identity on underlying arrows, including both tensor constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]
    {b : ∀ W : P.FullSubcategory, HalfBraiding W.obj} (h : IsCentralInclusion b)
local notation "D" => ObjectProperty.FullSubcategory (oppositeSection b)
local notation "U" => sectionForget b

def oppositeSectionIso {X Y : D} (e : X.obj.1 ≅ Y.obj.1) : X ≅ Y where
  hom := sectionMap b e.hom
  inv := sectionMap b e.inv
  hom_inv_id := (U).map_injective e.hom_inv_id
  inv_hom_id := (U).map_injective e.inv_hom_id

/-- The tensor inverse which leaves underlying objects and maps unchanged. -/
def IsCentralInclusion.insert : C ⥤ D where
  obj := h.object
  map f := sectionMap b f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : h.insert.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := oppositeSectionIso (Iso.refl _)
  μIso := fun _ _ => oppositeSectionIso (Iso.refl _)
  μIso_hom_natural_left := by
    intro X Y f Z
    apply (U).map_injective
    change f ▷ Z ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ Z
    simp
  μIso_hom_natural_right := by
    intro X Y Z f
    apply (U).map_injective
    change Z ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ Z ◁ f
    simp
  associativity := by
    intro X Y Z
    apply (U).map_injective
    change 𝟙 _ ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := by
    intro X
    apply (U).map_injective
    change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
    simp
  right_unitality := by
    intro X
    apply (U).map_injective
    change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
    simp }

instance : h.insert.IsEquivalence where
  full := ⟨fun f => ⟨(U).map f,(U).map_injective rfl⟩⟩
  faithful := ⟨fun w => congrArg (U).map w⟩
  essSurj := ⟨fun X => ⟨X.obj.1,⟨oppositeSectionIso (Iso.refl _)⟩⟩⟩

instance [Preadditive C] [MonoidalPreadditive C] : h.insert.Additive :=
  ⟨(U).map_injective rfl⟩

instance {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] : h.insert.Linear k :=
  ⟨fun _ _ => (U).map_injective rfl⟩

end CatLib.RelativeCenter
