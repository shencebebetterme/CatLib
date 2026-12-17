/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:48:41 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CenterComparisonBraided
public import CatLib.TensorCategory.Equivariantization.RepBraided
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic

/-! # Equivariant central objects centralize the canonical representations

On each vector column of a representation copower, the two crossings are the
unit half-braiding and its inverse. Column detection gives centrality for the
entire canonical image of the representation category.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    [Abelian C] [MonoidalPreadditive C] [CategoricalGroupAction G C]

instance [MonoidalGroupAction G C] [RigidCategory C] : (comparison G C).Additive where
  map_add := Center.ext _ _ (Hom.ext rfl)

instance (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C] [TensorGroupAction k G C]
    [RigidCategory C] : (comparison G C).Linear k where
  map_smul _ _ := Center.ext _ _ (Hom.ext rfl)

attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable (k G : Type u) [Field k] [Group G] (C : Type*) [Category* C] [MonoidalCategory C]
    [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- The canonical representation functor and the functor from equivariant central
objects have mutually centralizing images. -/
theorem centralizes_representation (Z : EquivariantObject G (Center C)) (V : FDRep k G) :
    Centralizes ((comparison G C).obj Z) ((RegularRep.functor k G C).obj V) := by
  apply Centralizes.symm
  apply Center.ext
  apply Hom.ext
  change (RegularRep.crossing C V (carrier Z)).hom.hom ≫
    (Z.obj.2.β (FiniteCopower.obj k V (𝟙_ C))).hom = 𝟙 _
  apply FiniteCopower.hom_ext_right k V (𝟙_ C) Z.obj.1
  intro v
  rw [← Category.assoc]
  erw [RegularRep.ι_crossing C V v (carrier Z)]
  simp only [Category.assoc]
  erw [Z.obj.2.naturality (FiniteCopower.ι k V (𝟙_ C) v), halfBraiding_unit Z.obj]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id]

end CatLib.EquivariantObject.CenterAction
