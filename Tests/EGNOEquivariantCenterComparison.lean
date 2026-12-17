/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:49:36 +08:00
-/
import CatLib.TensorCategory.Equivariantization.CenterComparisonRepresentation

open CategoryTheory CatLib CatLib.EquivariantObject
open scoped CatLib.EquivariantObject.CenterAction

noncomputable section
universe u v
variable (k G : Type u) [Field k] [Group G] [Finite G] (C : Type v) [Category.{u} C]
    [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

example : TensorGroupAction k G (Center C) := inferInstance
example : IsBraidedGroupAction G (Center C) := inferInstance
example : (CenterAction.comparison G C).Braided := inferInstance
example : (CenterAction.comparison G C).Full := inferInstance
example : (CenterAction.comparison G C).Faithful := inferInstance
example [RigidCategory C] : (CenterAction.comparison G C).Linear k := inferInstance
attribute [local instance] Abelian.hasFiniteBiproducts
example (Z : EquivariantObject G (Center C)) (V : FDRep k G) :
    Centralizes ((CenterAction.comparison G C).obj Z) ((RegularRep.functor k G C).obj V) :=
  CenterAction.centralizes_representation k G C Z V

#print axioms FusionCenter.mapEquivalenceIso
#print axioms CenterAction.centerAction
#print axioms CenterAction.centerMonoidal
#print axioms CenterAction.centerBraided
#print axioms CenterAction.comparison
#print axioms CenterAction.centralizes_representation
