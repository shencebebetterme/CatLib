/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:40:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.Pi

/-! # Projections and tuples of module functors

Both operations are defined coordinatewise on the underlying functors
and lineators. Neither needs finiteness of the indexing set.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C I : Type*} [Category* C] [MonoidalCategory C]
    {M : I → Type*} [∀ i, Category (M i)] [∀ i, MonoidalLeftAction C (M i)]

/-- Evaluation at a coordinate is a strict module functor. -/
def eval (C : Type*) [Category* C] [MonoidalCategory C] (M : I → Type*)
    [∀ i, Category (M i)] [∀ i, MonoidalLeftAction C (M i)] (i : I) :
    ModuleFunctor C (∀ j, M j) (M i) where
  toFunctor := CategoryTheory.Pi.eval M i
  linear := {
    μₗ := fun _ _ => 𝟙 _
    δₗ := fun _ _ => 𝟙 _
    μₗ_naturality_left := by intros; rw [Category.comp_id, Category.id_comp]; rfl
    μₗ_naturality_right := by intros; rw [Category.comp_id, Category.id_comp]; rfl
    μₗ_associativity := by
      intros
      rw [actionHomRight_id, Category.comp_id, Category.comp_id, Category.id_comp]
      rfl
    μₗ_unitality := by intros; rw [Category.id_comp]; rfl
    δₗ_naturality_left := by intros; rw [Category.comp_id, Category.id_comp]; rfl
    δₗ_naturality_right := by intros; rw [Category.comp_id, Category.id_comp]; rfl
    δₗ_associativity := by
      intros
      rw [actionHomRight_id, Category.comp_id, Category.comp_id, Category.id_comp]
      rfl
    δₗ_unitality_inv := by intros; rw [Category.comp_id]; rfl
    μₗ_comp_δₗ := by intros; rw [Category.id_comp]; rfl
    δₗ_comp_μₗ := by intros; rw [Category.id_comp]; rfl }

/-- Assemble a family of module functors with common domain. -/
def pi' {N : Type*} [Category* N] [MonoidalLeftAction C N]
    (F : ∀ i, ModuleFunctor C N (M i)) : ModuleFunctor C N (∀ i, M i) where
  toFunctor := Functor.pi' fun i => (F i).toFunctor
  linear := {
    μₗ := fun X m i => μₗ (F i).toFunctor X m
    δₗ := fun X m i => δₗ (F i).toFunctor X m
    μₗ_naturality_left := fun f m => funext fun i => μₗ_naturality_left (F i).toFunctor f m
    μₗ_naturality_right := fun X {_ _} f => funext fun i =>
      μₗ_naturality_right (F i).toFunctor X f
    μₗ_associativity := fun X Y m => funext fun i => μₗ_associativity (F i).toFunctor X Y m
    μₗ_unitality := fun m => funext fun i => μₗ_unitality (C := C) (F i).toFunctor m
    δₗ_naturality_left := fun f m => funext fun i => δₗ_naturality_left (F i).toFunctor f m
    δₗ_naturality_right := fun X {_ _} f => funext fun i =>
      δₗ_naturality_right (F i).toFunctor X f
    δₗ_associativity := fun X Y m => funext fun i => δₗ_associativity (F i).toFunctor X Y m
    δₗ_unitality_inv := fun m => funext fun i => δₗ_unitality_inv (C := C) (F i).toFunctor m
    μₗ_comp_δₗ := fun X m => funext fun i => μₗ_comp_δₗ (F i).toFunctor X m
    δₗ_comp_μₗ := fun X m => funext fun i => δₗ_comp_μₗ (F i).toFunctor X m }

end CatLib.ModuleFunctor
