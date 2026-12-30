/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:11:43 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Adjoints
public import CatLib.TwoCategory.SimpleObject
public import CatLib.TensorCategory.Module.DualProjectors
public import CatLib.FusionCategory.ModuleProductCriterion

/-! # Simple objects in the bicategory of modules

The identity 1-cell is the unit of the dual category, up to reversing
the tensor product. Its simple summands are indexed by the action orbits,
even when the base field does not split the simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
universe u v w t

variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
    [FiniteMultitensorCategory k C] (M : ModCat.{v,u} k C)

/-- The identity 1-cell is simple if and only if the module category is
nonzero and indecomposable under internal direct sums. -/
theorem ModCat.simple_iff_nonzero_indecomposable :
    SimpleObject M ↔ Nonempty (SimpleClass M) ∧ IsIndecomposableModuleCategory k C M := by
  rw [← DualModuleCategory.simple_unit_iff_indecomposable k M.exactAction]
  let e := mopEquiv (RightExactModuleFunctor C M M k)
  exact ⟨fun _ => simple_obj e.functor (𝟙 M), fun _ => simple_obj e.inverse
    (𝟙_ (DualModuleCategory C M k))⟩

/-- An indecomposable nonzero module category has simple identity. -/
theorem ModCat.simple_of_indecomposable [Nonempty (SimpleClass M)]
    (h : IsIndecomposableModuleCategory k C M) : SimpleObject M :=
  (M.simple_iff_nonzero_indecomposable).mpr ⟨inferInstance, h⟩

/-- A simple object has nonempty simple support with no proper nonempty
subset closed under all translates. These two conditions suffice. -/
theorem ModCat.simple_iff_indecomposable :
    SimpleObject M ↔ Nonempty (SimpleClass M) ∧
      IsIndecomposableSemisimpleAction (C := C) (M := M.carrier) := by
  rw [M.simple_iff_nonzero_indecomposable,
    isIndecomposableModuleCategory_iff_simpleSupport k M.semisimple]

end CatLib.TwoCategory
