/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:16:38 +08:00
-/
import CatLib.FusionCategory.Finiteness.ModuleCategories

/-! # Finiteness for actual module categories, both bundled and in families -/

open CategoryTheory MonoidalCategory CatLib

universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type*) [Category* C] [FusionCategory k C]

example : Finite (Quotient (SemisimpleModuleModel.moduleSetoid.{v} k C)) :=
  SemisimpleModuleModel.finite_classes k C

example {J : Type*} {M : J → Type v}
    [∀ j, Category.{u} (M j)] [∀ j, Abelian (M j)] [∀ j, Linear k (M j)]
    [∀ j, MonoidalLeftAction C (M j)] [∀ j, LinearModuleCategory C (M j) k]
    (ss : ∀ j (m : M j), IsFiniteSemisimple m)
    (irr : ∀ j, IsIndecomposableSemisimpleAction (C := C) (M := M j)) :
    ∃ s : Finset J, ∀ j, ∃ t ∈ s, ∃ F : ModuleEquivalence C (M t) (M j), F.toFunctor.Linear k := by
  obtain ⟨s, h⟩ := SemisimpleModuleModel.finite_family k C ss irr
  refine ⟨s, fun j => ?_⟩
  obtain ⟨t, ht, ⟨F⟩⟩ := h j
  exact ⟨t, ht, F, ModuleFunctor.linearOfAction k F.toModuleFunctor⟩

#print axioms SemisimpleModuleModel.single_model_of_table
#print axioms SemisimpleModuleModel.finite_family_of_table
#print axioms SemisimpleModuleModel.finite_family
#print axioms SemisimpleModuleModel.finite_classes
