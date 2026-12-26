/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:56:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # Transport of the intrinsic center square along a tensor equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {A B : Type*}
    [Category* A] [Category* B] [FusionCategory k A] [FusionCategory k B]

-- Preserve the named pivot arguments for existing callers.
set_option linter.unusedVariables false in
/-- A linear tensor category equivalent to a pivotal fusion category satisfies
the intrinsic center square with any choices of simple-object comparisons. -/
theorem center_dimension_square_of_pivotal_equivalence (e : A ≌ B)
    [e.functor.Monoidal] [e.functor.Linear k] (p : PivotalStructure A)
    (s : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep)
    (t : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 :=
  center_dimension_square (C := B) (k := k) s t

end CatLib.FusionCenter
