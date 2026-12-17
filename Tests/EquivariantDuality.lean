/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:05:23 +08:00
-/
import CatLib.TensorCategory.Equivariantization.Rigid

/-! # Duals in `Cᴳ` without finiteness or linearity -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib

variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]

example [RightRigidCategory C] : RightRigidCategory (EquivariantObject G C) := inferInstance
example [LeftRigidCategory C] : LeftRigidCategory (EquivariantObject G C) := inferInstance
example [RigidCategory C] : RigidCategory (EquivariantObject G C) := inferInstance

example [RigidCategory C] (X : EquivariantObject G C) :
    (EquivariantObject.forget G C).map (η_ X (Xᘁ : EquivariantObject G C)) =
      η_ X.obj (X.objᘁ : C) := rfl

example [RigidCategory C] (X : EquivariantObject G C) :
    (EquivariantObject.forget G C).map (ε_ (ᘁX : EquivariantObject G C) X) =
      ε_ (ᘁX.obj : C) X.obj := rfl

#print axioms exists_pairing_right
#print axioms exists_pairing_left
#print axioms EquivariantObject.exactRight
#print axioms EquivariantObject.exactLeft
#print axioms EquivariantObject.rigid
