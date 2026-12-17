/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:07:16 +08:00
-/
import CatLib.TensorCategory.Equivariantization.CenterCategoricalDimension

open CategoryTheory CatLib CatLib.FusionCenter CatLib.EquivariantObject
attribute [local instance] centerRigid FusionCategory.center fusionCategory_center

variable (k G : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
local notation "E" => EquivariantObject G C

example (p : PivotalStructure C) (q : PivotalStructure E)
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (t : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual (Center E)).obj i.rep) :
    categoricalDimOfIso k t = (Fintype.card G : k)^2 * categoricalDimOfIso k s :=
  centerCategoricalDim_of_pivotal k G p q s t

#print axioms centerCategoricalDim_of_squares
#print axioms centerCategoricalDim_of_pivotal
#print axioms centerCategoricalDim_of_braided

