/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:18:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalRightModules

/-! # The regular right module and its action on free modules -/

@[expose] public section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The regular right module `A_A` has action `μ : A ⊗ A → A`. -/
def regular (A : C) [MonObj A] : RightModules A :=
  ofAction { act := μ[A], unit := MonObj.mul_one A,
             assoc := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc] }

/-- The action is a module map `UM ⊙ A_A → M`, the counit of free induction. -/
def actionMap (M : RightModules A) : M.A ⊙ₗ regular A ⟶ M where
  f := M.a
  h := M.assoc.symm

@[reassoc] theorem actionMap_natural {M N : RightModules A} (f : M ⟶ N) :
    f.f ⊵ₗ regular A ≫ actionMap N = actionMap M ≫ f := by
  apply Monad.Algebra.Hom.ext
  change (f.f ⊗ₘ 𝟙 A) ≫ N.a = M.a ≫ f.f
  simpa only [tensorHom_id] using (show f.f ▷ A ≫ N.a = _ from f.h)

theorem actionMap_tensor (X : C) (M : RightModules A) :
    actionMap (X ⊙ₗ M) = (αₗ X M.A (regular A)).hom ≫ X ⊴ₗ actionMap M := by
  apply Monad.Algebra.Hom.ext
  change (α_ X M.A A).hom ≫ X ◁ M.a = (α_ X M.A A).hom ≫ (𝟙 X ⊗ₘ M.a)
  rw [id_tensorHom]

end CatLib.RightModules
