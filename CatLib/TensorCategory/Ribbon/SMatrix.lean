/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:07:04 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.ScalarTrace
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
public import CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # Symmetry and centralizing entries of the ribbon S-matrix -/

@[expose] public section
open CategoryTheory MonoidalCategory
open CatLib.FusionCenter
namespace CatLib
variable {C : Type*} [Category* C]

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- Closing the identity gives the dimension for the pivot selected by the ribbon. -/
theorem FusionCenter.ribbonTrace_id_eq_pivotalDimension (r : RibbonStructure C) (X : C) :
    ribbonTrace k r X (𝟙 X) = pivotalDimension k r.toBraidingTwist.toPivotal X := by
  change quantumDimension k (𝟙 X ≫ r.toBraidingTwist.toPivotal.iso.hom.app X) = _
  rw [Category.id_comp]
  rfl

/-- Cyclicity of the trace allows the two crossings to be read in either order. -/
theorem RibbonStructure.sMatrix_comm (r : RibbonStructure C) (i j : SimpleClass C) :
    r.sMatrix k i j = r.sMatrix k j i := by
  rw [r.sMatrix_apply k, r.sMatrix_apply k]
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (r.trace_cyclic (β_ i.rep j.rep).hom (β_ j.rep i.rep).hom)

/-- A pair with trivial monodromy contributes the product of its pivotal dimensions. -/
theorem RibbonStructure.sMatrix_of_centralizes (r : RibbonStructure C) (i j : SimpleClass C)
    (h : Centralizes i.rep j.rep) :
    r.sMatrix k i j = pivotalDimension k r.toBraidingTwist.toPivotal i.rep *
      pivotalDimension k r.toBraidingTwist.toPivotal j.rep := by
  rw [← pivotalDimension_tensor, r.sMatrix_apply k]
  change ribbonTrace k r _ (doubleBraiding i.rep j.rep).hom = _
  rw [h, ribbonTrace_id_eq_pivotalDimension]

end CatLib
