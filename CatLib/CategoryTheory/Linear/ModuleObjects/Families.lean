/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:26:27 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.BaseChange
public import CatLib.CategoryTheory.Linear.Copower.Presentation
public import CatLib.CategoryTheory.Linear.Copower.Preservation
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Families of modules with pointwise tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

namespace Families
open MonoidalCategory
open scoped ModuleCat
variable (k : Type u) [CommRing k] (I : Type u)

/-- An indexed family of independent copies of the category of modules. -/
abbrev Objects := Discrete I ⥤ ModuleCat.{u} k

scoped instance preadditive : MonoidalPreadditive (Objects k I) where
  whiskerLeft_zero := by intros; ext i; simp
  zero_whiskerRight := by intros; ext i; simp
  whiskerLeft_add := by intros; ext i; simp
  add_whiskerRight := by intros; ext i; simp

scoped instance linear : MonoidalLinear k (Objects k I) where
  whiskerLeft_smul := by intros; ext i; simp
  smul_whiskerRight := by intros; ext i; simp

theorem biexact (X : Objects k I) :
    PreservesColimits (tensorLeft X) ∧ PreservesColimits (tensorRight X) :=
  ⟨inferInstance, inferInstance⟩

scoped instance action : MonoidalLeftAction (ModuleCat.{u} k) (Objects k I) :=
  (Copower.presented k (Objects k I)).action

scoped instance linearId : (𝟭 (Objects k I)).LeftLinear (ModuleCat.{u} k) :=
  let p := (Copower.presented k (Objects k I)).generators
  Copower.leftLinear p p (𝟭 (Objects k I))

theorem hypotheses :
    Nonempty (Abelian (Objects k I)) ∧
    Nonempty (𝟭 (Objects k I)).Monoidal ∧
    Nonempty ((𝟭 (Objects k I)).LeftLinear (ModuleCat.{u} k)) ∧
    PreservesFiniteColimits (𝟭 (Objects k I)) ∧
    ∀ X : Objects k I, PreservesFiniteColimits (tensorLeft X) ∧
      PreservesFiniteColimits (tensorRight X) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance,
    fun _ => ⟨inferInstance, inferInstance⟩⟩

end Families

end CatLib.ModuleObjects
