/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Yoneda

/-! # Weak duals as corepresenting objects -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two-point functor for a fixed `V` sends `X` to the blocks
`Hom(𝟙, V ⊗ X)`. Its corepresenting objects are the weak duals of §5.3. -/
def weakDualFunctor (V : C) : C ⥤ Type v :=
  tensorLeft V ⋙ coyoneda.obj (Opposite.op (𝟙_ C))

/-- For a chosen right dual of `V`, the rigid adjunction corepresents the weak-dual
functor by `Vᘁ`. This is the objectwise direction from rigidity to weak rigidity. -/
def rigidWeakDual (V : C) [HasRightDual V] : (weakDualFunctor V).CorepresentableBy (Vᘁ) where
  homEquiv := (ρ_ (Vᘁ)).homFromEquiv.symm.trans (tensorLeftHomEquiv _ V _ _)
  homEquiv_comp g f := by
    change tensorLeftHomEquiv _ V _ _ ((ρ_ (Vᘁ)).hom ≫ (f ≫ g)) = _
    rw [← Category.assoc, tensorLeftHomEquiv_naturality]
    rfl

/-- The coevaluation associated to a weak dual `D` of `V` is the image of the identity
on `D` under the corepresentation `h`. It is defined even without an evaluation. -/
def weakCoevaluation {V D : C} (h : (weakDualFunctor V).CorepresentableBy D) : 𝟙_ C ⟶ V ⊗ D :=
  h.homEquiv (𝟙 D)

/-- A weak rigidity structure on `C` (Definition 5.3.4). The equivalence `dual`
chooses weak duals contravariantly; the last equation identifies its action on
morphisms with precomposition under the chosen corepresentations. -/
structure WeakRigidity (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  dual : Cᵒᵖ ≌ C
  represents (V : C) : (weakDualFunctor V).CorepresentableBy (dual.functor.obj (.op V))
  natural {V W X : C} (f : V ⟶ W) (g : dual.functor.obj (.op V) ⟶ X) :
    (represents W).homEquiv (dual.functor.map f.op ≫ g) =
      (represents V).homEquiv g ≫ (f ▷ X)

end CatLib
