/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:27:34 +08:00
-/
module

public import CatLib.TensorCategory.QuantumTraceLaws

/-! # Double application of the left dual

This is EGNO's double right dual, with tensor comparison
`doubleLeftDualTensor` from the quantum trace laws.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

/-- The covariant composite of two left mates. -/
def doubleLeftDual (C : Type*) [Category* C] [MonoidalCategory C] [LeftRigidCategory C] :
    C ⥤ C where
  obj X := ᘁ(ᘁX : C)
  map f := leftAdjointMate (leftAdjointMate f)
  map_id _ := by simp [leftAdjointMate_id]
  map_comp _ _ := by simp [comp_leftAdjointMate]

end CatLib
