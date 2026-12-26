/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraObjects
public import CatLib.TensorCategory.Module.Basic
public import Mathlib.CategoryTheory.Monad.EquivMon
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The category of internal right modules (§7.8) -/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory MonoidalCategory MonObj
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A]

/-- Right tensoring defines the monad T(X) = X ⊗ A, with multiplication induced by μ[A]. -/
def rightModuleMonad : Monad C :=
  Monad.ofMon (((tensoringRight C).mapMon).obj ⟨A⟩)

/-- The category C_A of right modules is the category of algebras for T = (− ⊗ A). -/
abbrev RightModules := (rightModuleMonad A).Algebra

namespace RightModules

variable {A}

/-- Bundle a right action as an object of the right module category. -/
def ofAction {X : C} (r : RightModuleObject A X) : RightModules A where
  A := X
  a := r.act
  unit := by
    change ((ρ_ X).inv ≫ X ◁ η[A]) ≫ r.act = 𝟙 X
    rw [Category.assoc, r.unit, Iso.inv_hom_id]
  assoc := by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ r.act = r.act ▷ A ≫ r.act
    rw [Category.assoc, r.assoc, Iso.hom_inv_id_assoc]

/-- The underlying right action of a bundled internal module. -/
def action (M : RightModules A) : RightModuleObject A M.A where
  act := M.a
  unit := by
    apply (cancel_epi (ρ_ M.A).inv).1
    rw [Iso.inv_hom_id, ← Category.assoc]
    exact M.unit
  assoc := by
    apply (cancel_epi (α_ M.A A A).hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc]
    exact M.assoc

variable (A)

/-- EGNO 7.8.12. The free functor X ↦ X ⊗ A is left adjoint to U : C_A ⥤ C. -/
def freeAdjunction : (rightModuleMonad A).free ⊣ (rightModuleMonad A).forget :=
  (rightModuleMonad A).adj

@[simp] theorem free_obj (X : C) : ((rightModuleMonad A).free.obj X).A = X ⊗ A := rfl

/-- On the free right module the action multiplies the two copies of the algebra. -/
theorem free_action (X : C) : ((rightModuleMonad A).free.obj X).a =
    (α_ X A A).hom ≫ X ◁ μ[A] := rfl

/-- The morphisms of right modules are exactly the arrows commuting with the right action. -/
theorem hom_comm {M N : RightModules A} (f : M ⟶ N) : f.f ▷ A ≫ N.a = M.a ≫ f.f := f.h

/-- Tensoring on the left acts on the underlying object. The associator
puts the algebra next to the existing right action. -/
def tensorModule (X : C) (M : RightModules A) : RightModules A :=
  ofAction (X := X ⊗ M.A) {
    act := (α_ X M.A A).hom ≫ X ◁ M.action.act
    unit := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp, (action M).unit]
      monoidal
    assoc := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp, (action M).assoc]
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp]
      monoidal }

@[simp] theorem tensorModule_obj (X : C) (M : RightModules A) : (tensorModule A X M).A = X ⊗ M.A := rfl
@[simp] theorem tensorModule_act (X : C) (M : RightModules A) :
    (tensorModule A X M).a = (α_ X M.A A).hom ≫ X ◁ M.a := rfl

/-- Tensor a pair of morphisms, keeping the resulting arrow right-linear. -/
def tensorHom {X Y : C} (f : X ⟶ Y) {M N : RightModules A} (g : M ⟶ N) :
    tensorModule A X M ⟶ tensorModule A Y N where
  f := f ⊗ₘ g.f
  h := by
    change (f ⊗ₘ g.f) ▷ A ≫ (α_ Y N.A A).hom ≫ Y ◁ N.a =
      ((α_ X M.A A).hom ≫ X ◁ M.a) ≫ (f ⊗ₘ g.f)
    rw [← tensorHom_id, associator_naturality_assoc, Category.assoc]
    congr 1
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, tensorHom_id]
    rw [hom_comm A g]

/-- The associator of the ambient category is right-linear. -/
def tensorModuleAssoc (X Y : C) (M : RightModules A) :
    tensorModule A (X ⊗ Y) M ≅ tensorModule A X (tensorModule A Y M) :=
  Monad.Algebra.isoMk (α_ X Y M.A) (by
    change (α_ X Y M.A).hom ▷ A ≫ (α_ X (Y ⊗ M.A) A).hom ≫
      X ◁ ((α_ Y M.A A).hom ≫ Y ◁ M.action.act) =
      ((α_ (X ⊗ Y) M.A A).hom ≫ (X ⊗ Y) ◁ M.action.act) ≫ (α_ X Y M.A).hom
    rw [whiskerLeft_comp, Category.assoc, associator_naturality_right]
    simp [pentagon_assoc])

/-- The left unitor is right-linear. -/
def tensorModuleUnit (M : RightModules A) : tensorModule A (𝟙_ C) M ≅ M :=
  Monad.Algebra.isoMk (λ_ M.A) (by
    change (λ_ M.A).hom ▷ A ≫ M.action.act =
      ((α_ (𝟙_ C) M.A A).hom ≫ (𝟙_ C) ◁ M.action.act) ≫ (λ_ M.A).hom
    simp)

/-- EGNO 7.8.10. In any monoidal C, the action X ⊙ₗ M = X ⊗ M makes C_A
a left C-module category, with associator and unitor inherited from C. -/
instance leftModuleAction : MonoidalLeftAction C (RightModules A) where
  actionObj := tensorModule A
  actionHomLeft f M := tensorHom A f (𝟙 M)
  actionHomRight X _ _ g := tensorHom A (𝟙 X) g
  actionHom f g := tensorHom A f g
  actionAssocIso := tensorModuleAssoc A
  actionUnitIso := tensorModuleUnit A
  actionHom_def f g := by ext; simp [tensorHom, tensorHom_def]
  actionHomRight_id X M := by ext; simp [tensorHom]
  id_actionHomLeft X M := by ext; simp [tensorHom]
  actionHom_comp f f' g g' := by ext; simp [tensorHom]
  actionAssocIso_hom_naturality f g h := by
    apply Monad.Algebra.Hom.ext
    change ((f ⊗ₘ g) ⊗ₘ h.f) ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (f ⊗ₘ g ⊗ₘ h.f)
    simp
  actionUnitIso_hom_naturality f := by
    apply Monad.Algebra.Hom.ext
    change (λ_ _).hom ≫ f.f = (𝟙 _ ⊗ₘ f.f) ≫ (λ_ _).hom
    simp
  whiskerLeft_actionHomLeft X _ _ f M := by
    apply Monad.Algebra.Hom.ext
    simp [tensorHom, tensorModuleAssoc]
  whiskerRight_actionHomLeft X f M := by
    apply Monad.Algebra.Hom.ext
    simp [tensorHom, tensorModuleAssoc]
  associator_actionHom X Y Z M := by
    apply Monad.Algebra.Hom.ext
    simp [tensorHom, tensorModuleAssoc]
  leftUnitor_actionHom X M := by
    apply Monad.Algebra.Hom.ext
    simp [tensorHom, tensorModuleAssoc, tensorModuleUnit]
  rightUnitor_actionHom X M := by
    apply Monad.Algebra.Hom.ext
    simp [tensorHom, tensorModuleAssoc, tensorModuleUnit]

open MonoidalLeftAction

theorem actionHomLeft_f {X Y : C} (f : X ⟶ Y) (M : RightModules A) :
    (f ⊵ₗ M).f = f ▷ M.A :=
  tensorHom_id _ _

theorem actionHomRight_f (X : C) {M N : RightModules A} (g : M ⟶ N) :
    (X ⊴ₗ g).f = X ◁ g.f :=
  id_tensorHom _ _

end RightModules

end CatLib
