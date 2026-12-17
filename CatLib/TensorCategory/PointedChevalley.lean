/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:51:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.Pointed
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # The Chevalley property for pointed tensor categories (EGNO 4.12.4)

Products of invertible objects are invertible, so products of simples are simple.
The general criterion applies even when extensions do not split.
-/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C]

section
variable [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- A pointed tensor category satisfies the Chevalley property (EGNO 4.12.4).
The ambient abelian category need only be locally finite. -/
theorem IsPointedTensorCategory.hasChevalleyProperty (k : Type*) [Field k] [Linear k C]
    [IsTensorCategory k C] (h : IsPointedTensorCategory (C := C)) :
    HasChevalleyProperty (C := C) := by
  let := RingCategory.simpleUnit (C := C) k
  refine hasChevalleyProperty_of_simple_tensor k fun A B ha hb => ?_
  let := ((h A ha).tensor (h B hb)).simple
  exact IsFiniteSemisimple.of_simple _

end

/-- Bundled version of EGNO 4.12.4 for `PointedTensorCategory k C`. -/
theorem PointedTensorCategory.hasChevalleyProperty (k : Type*) [Field k]
    [c : PointedTensorCategory k C] : HasChevalleyProperty (C := C) :=
  c.pointed.hasChevalleyProperty k

end CatLib
