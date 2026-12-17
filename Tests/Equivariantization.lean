/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:16:43 +08:00
-/
import CatLib.TensorCategory.Equivariantization.Dimension

/-! # Client tests for equivariantization

The adjunctions and finite abelian structure are independent of the characteristic.
The fusion structure needs `|G| ≠ 0` in `k`, while the dimension formulas use
the split fusion theory over an algebraically closed field.
-/

open CatLib CatLib.EquivariantObject CategoryTheory Limits
noncomputable section

variable (k G C : Type*) [Field k] [Group G] [Fintype G] [Category* C]
  [CategoricalGroupAction G C]

section
variable [Abelian C] [Linear k C] [∀ g : G, (CategoricalGroupAction.act C g).Linear k]
  [FiniteAbelianCategory k C]

example : FiniteAbelianCategory k (EquivariantObject G C) := inferInstance
example : induction G C ⊣ forget G C := inductionAdjunction G C
example : forget G C ⊣ induction G C := coinductionAdjunction G C

example (X : C) (Y : EquivariantObject G C) :
    Module.finrank k ((induction G C).obj X ⟶ Y) = Module.finrank k (X ⟶ Y.obj) :=
  induction_hom_finrank k X Y

example (X : C) : Retract X ((induction G C).obj X).obj :=
  ⟨inductionι G X, inductionπ G X, inductionι_π G X⟩
end

section
variable [FusionCategory k C] [TensorGroupAction k G C] [NeZero (Fintype.card G : k)]

example : FusionCategory k (EquivariantObject G C) := inferInstance
example (Y : EquivariantObject G C) : Retract Y ((induction G C).obj Y.obj) := inductionRetract k Y
example (Y : EquivariantObject G C) : Projective Y := FusionCategory.projective k Y

variable [IsAlgClosed k]

example (X : C) : fusionFPDim k ((induction G C).obj X) = Fintype.card G * fusionFPDim k X :=
  fpDim_induction k G X

example : fusionGlobalFPDim (C := EquivariantObject G C) k =
    Fintype.card G * fusionGlobalFPDim (C := C) k := globalFPDim k G C
end

#print axioms CatLib.EquivariantObject.inductionAdjunction
#print axioms CatLib.EquivariantObject.coinductionAdjunction
#print axioms CatLib.EquivariantObject.finiteAbelian
#print axioms CatLib.EquivariantObject.semisimple
#print axioms CatLib.EquivariantObject.finiteTensor
#print axioms CatLib.EquivariantObject.fusion
#print axioms CatLib.EquivariantObject.fpDim_induction
#print axioms CatLib.EquivariantObject.globalFPDim
