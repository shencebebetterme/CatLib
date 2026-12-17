/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:47:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Transport of a module functor structure along a natural isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction

variable (C : Type*) [Category* C] [MonoidalCategory C]
    {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C M]
    [MonoidalLeftAction C N] {F G : M ⥤ N} [F.LeftLinear C] (i : F ≅ G)

/-- Conjugate the lineator by a natural isomorphism of the underlying functors. -/
@[instance_reducible] def transportLinear : G.LeftLinear C := by
  letI : G.LaxLeftLinear C := {
    μₗ X m := X ⊴ₗ i.inv.app m ≫ μₗ F X m ≫ i.hom.app (X ⊙ₗ m)
    μₗ_naturality_left := by
      intro X Y f m
      rw [← action_exchange_assoc, μₗ_naturality_left_assoc, i.hom.naturality,
        Category.assoc, Category.assoc]
    μₗ_naturality_right := by
      intro X m n f
      rw [← actionHomRight_comp_assoc, i.inv.naturality, actionHomRight_comp,
        Category.assoc, μₗ_naturality_right_assoc, i.hom.naturality,
        Category.assoc, Category.assoc]
    μₗ_associativity := by
      intro X Y m
      simp only [Category.assoc, ← i.hom.naturality, μₗ_associativity_assoc,
        tensor_actionHomRight, Iso.inv_hom_id_assoc, actionHomRight_comp]
      rw [← actionHomRight_comp_assoc X (i.hom.app _), i.hom_inv_id_app,
        actionHomRight_id, Category.id_comp]
    μₗ_unitality := by
      intro m
      rw [Category.assoc, Category.assoc, ← i.hom.naturality, ← Category.assoc (μₗ F _ _),
        ← μₗ_unitality, unit_actionHomRight]
      simp }
  letI (X : C) (m : M) : IsIso (μₗ G X m) := by
    change IsIso (X ⊴ₗ i.inv.app m ≫ μₗ F X m ≫ i.hom.app (X ⊙ₗ m))
    infer_instance
  exact ModuleInternalHom.leftLinearOfIsIso G

end CatLib.ModuleFunctor
