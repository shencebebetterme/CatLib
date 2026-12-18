/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:50:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Transitivity
public import CatLib.CategoryTheory.Monoidal.Polyad.MonoidalGroup

/-! # Equivariantization of the relative center -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
open Limits
variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Simple (𝟙_ C)]
    [S.DualClosed] [S.Decomposes]
variable (h : S.Faithful)

/-- The lifted action on the Eilenberg–Moore presentation of the
relative center. -/
@[instance_reducible] def groupAction : CategoricalGroupAction G S.neutral :=
  (S.lifted_action h).2.action

@[instance_reducible] def tensorAction :
    letI := S.groupAction h
    MonoidalGroupAction G S.neutral :=
  (S.lifted_action h).2.monoidalAction (S.lifted_action h).1

/-- Theorem 8.1(4). The intermediate equivalence is the inverse of
flattening, so the equivariant structure lives on a neutral algebra. -/
def equivariantization :
    letI := S.groupAction h
    Center C ≌ EquivariantObject G S.neutral :=
  S.centerEquivalence.trans (S.polyad.moduleEquivalence.symm.trans
    (S.lifted_action h).2.equivalence)

@[instance_reducible] def equivariantizationMonoidal :
    letI := S.groupAction h
    letI := S.tensorAction h
    (S.equivariantization h).functor.Monoidal := by
  letI := S.groupAction h
  letI := S.tensorAction h
  letI := ((S.lifted_action h).2.equivariantCore (S.lifted_action h).1).toMonoidal
  letI : S.polyad.flatten.asEquivalence.functor.Monoidal := S.polyad.flattenMonoidal
  letI := S.polyad.flatten.asEquivalence.inverseMonoidal
  exact inferInstanceAs (S.fromCenter ⋙ S.polyad.flatten.asEquivalence.inverse ⋙
    (S.lifted_action h).2.toEquivariant).Monoidal

end CatLib.GradedCentralizer
