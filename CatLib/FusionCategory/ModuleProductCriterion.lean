/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:05:47 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.FusionCategory.ModuleSupport
public import CatLib.TensorCategory.Module.ProductCriterion

/-! # Simple supports and product decompositions of semisimple module categories

For semisimple actions, exactness is automatic. Simple quotients of
translates compute the same orbits as the subquotients in the general
module category criterion. The separate nonvanishing hypothesis in the
ADE classification says exactly that the simple support is inhabited.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped CatLib.ModuleDirectSum
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (ss : ∀ m : M, IsFiniteSemisimple m)

include k ss

/-- Indecomposability under linear module equivalence agrees with the
stable support criterion, including for the zero category. -/
theorem isIndecomposableModuleCategory_iff_simpleSupport :
    IsIndecomposableModuleCategory k C M ↔
      IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  rw [isIndecomposableModuleCategory_iff_reachable k ex]
  constructor
  · intro h
    exact indecomposable_of_simple_quotients ss fun i j => (h i j).exists_translate_epi k ex
  · intro h i j
    obtain ⟨_,f,_⟩ := h.exists_translate_epi ss i j
    exact ActionReachable.of_epi f

/-- The nonzero indecomposable actions are precisely those with inhabited
simple support and no proper nonempty stable subset. The product factors
may be arbitrary categories with actions, in the source universes. -/
theorem nonzero_indecomposable_iff_simpleSupport :
    ((¬ ∀ m : M, IsZero m) ∧
      ∀ (A B : Type u) [Category.{v} A] [Category.{v} B]
        [MonoidalLeftAction C A] [MonoidalLeftAction C B]
        (F : M ⥤ A × B) [F.IsEquivalence] [F.LeftLinear C],
          (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b)) ↔
      Nonempty (SimpleClass M) ∧ IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  rw [← isIndecomposableModuleCategory_iff_products k ex,
    isIndecomposableModuleCategory_iff_simpleSupport k ss]
  apply and_congr_left
  intro _
  rw [not_forall]
  exact ⟨fun ⟨m,h⟩ => (ss m).nonempty_simpleClass h,
    fun ⟨i⟩ => ⟨i.rep, Simple.not_isZero _⟩⟩

end CatLib
