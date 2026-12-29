/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:41:12 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.FusionCategory.Grothendieck.Grothendieck
public import CatLib.TensorCategory.HomFinrank

/-! # Tensor multiplicities with an induced factor

Tensor–Hom adjunction and equivariant Frobenius reciprocity compute
each of the three multiplicities in the original category. The two
input formulas use the left and right duals of the other factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCategory.HomFinrank
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Fintype G]
  [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "E" => EquivariantObject G C
local notation "I" => induction G C

theorem multiplicity_induction (X Y : E) (Z : C) :
    fusionMultiplicity k X Y ((I).obj Z) = fusionMultiplicity k X.obj Y.obj Z :=
  induction_hom_finrank k Z (X ⊗ Y)

theorem multiplicity_induction_left (X : C) (Y Z : E) :
    fusionMultiplicity k ((I).obj X) Y Z = fusionMultiplicity k X Y.obj Z.obj := by
  exact (tensorRightLinearEquiv k Z (ᘁY) Y ((I).obj X)).finrank_eq.symm.trans
    ((hom_induction_finrank k (Z ⊗ ᘁY) X).trans
      (tensorRightLinearEquiv k Z.obj (ᘁY.obj) Y.obj X).finrank_eq)

theorem multiplicity_induction_right (X : E) (Y : C) (Z : E) :
    fusionMultiplicity k X ((I).obj Y) Z = fusionMultiplicity k X.obj Y Z.obj := by
  exact (tensorLeftLinearEquiv k Z X (Xᘁ) ((I).obj Y)).finrank_eq.symm.trans
    ((hom_induction_finrank k (Xᘁ ⊗ Z) Y).trans
      (tensorLeftLinearEquiv k Z.obj X.obj (X.objᘁ) Y).finrank_eq)

end CatLib.EquivariantObject
