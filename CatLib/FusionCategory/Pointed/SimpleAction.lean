/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:09 +08:00
-/
module

public import CatLib.FusionCategory.CondensableAction
public import CatLib.FusionCategory.Pointed.BraidedTensorDefect

/-! # Simple permutations detect pointed braided autoequivalences -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]

/-- A simple-preserving braided autoequivalence of a pointed fusion
category is monoidally isomorphic to the identity. -/
theorem faithful_on_pointed_simples (pt : IsPointedTensorCategory (C := C)) :
    FaithfulSMul (BraidedAutEquivClass k C) (SimpleClass C) := by
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro F G h
  apply of_eq_iff.mpr
  let := PointedFusionCategory.ofExisting k C pt
  apply exists_monoidalIso_of_braided_simpleIso k F.equiv.functor G.equiv.functor
  intro i
  exact ⟨(SimpleClass.mapRepIso F.equiv.functor i).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (h i)) ≪≫ SimpleClass.mapRepIso G.equiv.functor i⟩

end CatLib.BraidedAutEquivClass
