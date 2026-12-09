module

public import CatLib.CategoryTheory.SeparableMonad
public import CatLib.TensorCategory.Module.InternalRightModules
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Free retracts over a separable internal algebra

Tensoring the bimodule section of multiplication on the left gives a
separation of the right-module monad. In particular every internal right
module over a separable algebra is a retract of a free right module.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
set_option backward.isDefEq.respectTransparency false

/-- Tensor a bimodule section of the multiplication to split the monad. -/
def rightModuleSeparation (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (split : s ≫ μ[A] = 𝟙 A) : MonadSeparation (rightModuleMonad A) where
  sectionMap := {
    app X := X ◁ s ≫ (α_ X A A).inv
    naturality {X Y} f := by
      change f ▷ A ≫ Y ◁ s ≫ (α_ Y A A).inv = (X ◁ s ≫ (α_ X A A).inv) ≫ (f ▷ A) ▷ A
      rw [← whisker_exchange_assoc]
      simp }
  section_mul X := by
    change (X ◁ s ≫ (α_ X A A).inv) ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 _
    simp [← whiskerLeft_comp, split]
  left_linear X := by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ X ◁ s ≫ (α_ X A A).inv =
      (X ◁ s ≫ (α_ X A A).inv) ▷ A ≫ (α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ μ[A]
    rw [Category.assoc, ← whiskerLeft_comp_assoc, hs.2]
    monoidal
  right_linear X := by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ X ◁ s ≫ (α_ X A A).inv =
      ((X ⊗ A) ◁ s ≫ (α_ (X ⊗ A) A A).inv) ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A
    rw [Category.assoc, ← whiskerLeft_comp_assoc, hs.1]
    monoidal

/-- The action of a module over a separable algebra has a right-linear section. -/
theorem RightModules.nonempty_freeRetract (sep : IsSeparableAlgebraObject A) (R : RightModules A) :
    Nonempty (Retract R ((rightModuleMonad A).free.obj R.A)) := by
  obtain ⟨s, hs, split⟩ := sep
  exact ⟨(rightModuleSeparation s hs split).freeRetract R⟩

end CatLib
