/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:38:56 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FunctorCochains

/-! # The tensor defect of a natural transformation

For strong monoidal functors `F` and `G`, the difference between the two
sides of the monoidality square satisfies a three-variable identity.
The identity is exact, before any infinitesimal approximation.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

set_option backward.isDefEq.respectTransparency false

section
variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] {W X Y Z : D}

/-- Additivity of the tensor product on the left gives `(f - g) ⊗ h = f ⊗ h - g ⊗ h`. -/
theorem sub_tensorHom (f g : W ⟶ X) (h : Y ⟶ Z) :
    (f - g) ⊗ₘ h = (f ⊗ₘ h) - (g ⊗ₘ h) := by
  have hw : (f - g) ▷ Y = f ▷ Y - g ▷ Y := (tensorRight Y).map_sub
  simp only [tensorHom_def, hw, Preadditive.sub_comp]

/-- Additivity of the tensor product on the right. -/
theorem tensorHom_sub (f : W ⟶ X) (g h : Y ⟶ Z) :
    f ⊗ₘ (g - h) = (f ⊗ₘ g) - (f ⊗ₘ h) := by
  have hw : X ◁ (g - h) = X ◁ g - X ◁ h := (tensorLeft X).map_sub
  simp only [tensorHom_def, hw, Preadditive.comp_sub]

end

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- The failure of `a` to commute with the two tensorators, natural in both inputs. -/
def tensorDefect (a : F ⟶ G) : curriedTensorPre F ⟶ curriedTensorPost G :=
  let p : curriedTensorPre F ⟶ curriedTensorPre G := curriedTensorPreFunctor.map a
  let q : curriedTensorPost F ⟶ curriedTensorPost G := curriedTensorPostFunctor.map a
  (Functor.curriedTensorPreIsoPost F).hom ≫ q - p ≫ (Functor.curriedTensorPreIsoPost G).hom

theorem tensorDefect_app (a : F ⟶ G) (X Y : C) :
    ((tensorDefect a).app X).app Y =
      μ F X Y ≫ a.app (X ⊗ Y) - (a.app X ⊗ₘ a.app Y) ≫ μ G X Y := rfl

variable [MonoidalPreadditive D]

/-- Expand the two associative composites with one occurrence of the defect.
The interior terms cancel by naturality of `a` and associativity of `μ`. -/
theorem tensorDefect_identity (a : F ⟶ G) (X Y Z : C) :
    let r : ∀ X Y : C, F.obj X ⊗ F.obj Y ⟶ G.obj (X ⊗ Y) := fun X Y => ((tensorDefect a).app X).app Y
    μ F X Y ▷ F.obj Z ≫ r (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom +
      (r X Y ⊗ₘ a.app Z) ≫ μ G (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫ r X (Y ⊗ Z) +
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (a.app X ⊗ₘ r Y Z) ≫ μ G X (Y ⊗ Z) := by
  dsimp only
  simp only [tensorDefect_app, sub_tensorHom, tensorHom_sub, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.assoc, whiskerRight_comp_tensorHom_assoc,
    whiskerLeft_comp_tensorHom_assoc]
  rw [← a.naturality (α_ X Y Z).hom,
    ← tensorHom_comp_whiskerRight (a.app X ⊗ₘ a.app Y) (μ G X Y) (a.app Z),
    ← tensorHom_comp_whiskerLeft (a.app X) (a.app Y ⊗ₘ a.app Z) (μ G Y Z)]
  simp only [Category.assoc, associativity, associativity_assoc, associator_naturality_assoc]
  abel

end CatLib.DavydovYetter
