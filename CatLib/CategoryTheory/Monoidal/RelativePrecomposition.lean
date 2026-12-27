/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePairPresentation

/-! # Restriction of relative half-braidings along a monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
  (J : D ⥤ C) [J.Monoidal] (F : C ⥤ P) [F.Monoidal]

/-- Restrict the test objects without changing the ambient category. -/
def precompose : RelativeCenter F ⥤ RelativeCenter (J ⋙ F) where
  obj A := ⟨A.1, A.2.precompose J⟩
  map f := ⟨f.f, fun X => f.comm (J.obj X)⟩

instance : (precompose J F).Faithful where
  map_injective {A B} {_x _y} h := Hom.ext
    (congrArg (fun f : (precompose J F).obj A ⟶ (precompose J F).obj B => f.f) h)

instance : (precompose J F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := fun f Y => by
    apply Hom.ext
    change f.f ▷ Y.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ Y.1
    simp
  μIso_hom_natural_right := fun X f => by
    apply Hom.ext
    change X.1 ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ X.1 ◁ f.f
    simp
  associativity := fun X Y Z => by
    apply Hom.ext
    change 𝟙 _ ▷ Z.1 ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom = (α_ X.1 Y.1 Z.1).hom ≫ X.1 ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := fun X => by
    apply Hom.ext
    change (λ_ X.1).hom = 𝟙 _ ▷ X.1 ≫ 𝟙 _ ≫ (λ_ X.1).hom
    simp
  right_unitality := fun X => by
    apply Hom.ext
    change (ρ_ X.1).hom = X.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.1).hom
    simp }

end CatLib.RelativeCenter
