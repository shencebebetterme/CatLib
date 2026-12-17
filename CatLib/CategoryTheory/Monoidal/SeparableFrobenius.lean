/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:02:06 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Separable Frobenius monoidal functors

For the forgetful functor on bimodules over a separable Frobenius algebra,
the tensorator is a balanced quotient and the cotensorator splits it. The
mixed associativity identities describe that splitting on three factors.
See McCurdy, *Graphical Methods for Tannaka Duality*, §3.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Compatibility of the given lax and oplax structures. This asks only
that splitting and then multiplying gives the identity on the target. -/
class IsSeparableFrobenius (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] : Prop where
  separable (X Y : C) : δ F X Y ≫ μ F X Y = 𝟙 _
  frobenius (X Y Z : C) :
    δ F X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z =
      μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z)
  frobenius_inv (X Y Z : C) :
    F.obj X ◁ δ F Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z =
      μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z

namespace IsSeparableFrobenius
attribute [reassoc] separable frobenius frobenius_inv

/-- A strong monoidal functor is separable Frobenius. -/
instance ofMonoidal (F : C ⥤ D) [F.Monoidal] : IsSeparableFrobenius F where
  separable _ _ := by simp
  frobenius X Y Z := by
    apply (cancel_mono (μ F X (Y ⊗ Z))).mp
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    rw [← Functor.LaxMonoidal.associativity, ← MonoidalCategory.comp_whiskerRight_assoc]
    simp
  frobenius_inv X Y Z := by
    apply (cancel_mono (μ F (X ⊗ Y) Z)).mp
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    rw [← Functor.LaxMonoidal.associativity_inv, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp

end IsSeparableFrobenius
end CatLib
