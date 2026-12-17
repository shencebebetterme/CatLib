/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:57:03 +08:00
-/
import CatLib.TensorCategory.Equivariantization.FPDim

/-! EGNO 4.15.9. No semisimplicity, projective covers or restriction on characteristic. -/

open CategoryTheory CategoryTheory.Limits CatLib CatLib.EquivariantObject
open CatLib.CategoricalGroupAction CatLib.GrothendieckRing

attribute [local instance] Abelian.hasFiniteBiproducts EquivariantObject.isTensorCategory

variable (k G C : Type*) [Field k] [Group G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] [TensorGroupAction k G C]

example : IsTensorCategory k (EquivariantObject G C) :=
  EquivariantObject.isTensorCategory k G C

variable [Finite (SimpleClass C)]

example (g : G) (X : C) :
    let := Fintype.ofFinite (SimpleClass C)
    (compositionPositiveBasis k).fpDim (of ((act C g).obj X)) =
      (compositionPositiveBasis k).fpDim (of X) := by
  let := Fintype.ofFinite (SimpleClass C)
  exact compositionFPDim_act k g X

variable [Finite G]

example : Finite (SimpleClass (EquivariantObject G C)) :=
  finiteSimpleClasses k G C

example (Y : EquivariantObject G C) :
    let := Fintype.ofFinite (SimpleClass C)
    let := finiteSimpleClasses k G C
    let := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y.obj) = (compositionPositiveBasis k).fpDim (of Y) := by
  let := Fintype.ofFinite (SimpleClass C)
  let := finiteSimpleClasses k G C
  let := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
  exact compositionFPDim_forget k Y

example (X : C) :
    let := Fintype.ofFinite (SimpleClass C)
    let := finiteSimpleClasses k G C
    let := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of ((induction G C).obj X)) =
      Nat.card G * (compositionPositiveBasis k).fpDim (of X) := by
  let := Fintype.ofFinite (SimpleClass C)
  let := finiteSimpleClasses k G C
  let := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
  exact compositionFPDim_induction (G := G) k X

#print axioms CatLib.GrothendieckRing.of_isZero
#print axioms CatLib.GrothendieckRing.of_biproduct
#print axioms CatLib.EquivariantObject.locallyFiniteOfAction
#print axioms CatLib.EquivariantObject.simple_quotient_induction
#print axioms CatLib.EquivariantObject.finiteSimpleClasses
#print axioms CatLib.EquivariantObject.isTensorCategory
#print axioms CatLib.EquivariantObject.compositionFPDim_act
#print axioms CatLib.EquivariantObject.compositionFPDim_forget
#print axioms CatLib.EquivariantObject.compositionFPDim_induction
