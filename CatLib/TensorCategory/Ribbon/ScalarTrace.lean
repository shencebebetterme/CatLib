/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:09:22 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # The scalar trace of a ribbon endomorphism -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C]

/-- The scalar-valued categorical trace uses the canonical identification of
endomorphisms of the tensor unit with the ground field. -/
def ribbonTrace (r : RibbonStructure C) (X : C) : (X ⟶ X) →ₗ[k] k :=
  (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.toLinearMap.comp
    (End.linearEquiv.symm.toLinearMap.comp (r.traceLinear k X))

end CatLib.FusionCenter
