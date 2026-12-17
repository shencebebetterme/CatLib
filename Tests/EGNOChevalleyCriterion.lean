/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:40:03 +08:00
-/
import CatLib.TensorCategory.ChevalleyCriterion

/-! EGNO 4.12.7. The criterion and duality require no algebraic closure hypotheses. -/

open CategoryTheory MonoidalCategory CatLib
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

section
variable [MultiringCategory k C]
include k

example [RightRigidCategory C] (X : C) [HasLeftDual X] [Simple X] : Simple (ᘁX : C) :=
  simple_leftDual_of_simple k X

example [LeftRigidCategory C] (X : C) [HasRightDual X] [Simple X] : Simple (Xᘁ : C) :=
  simple_rightDual_of_simple k X

example [RigidCategory C] {X : C} (h : IsFiniteSemisimple X) :
    IsFiniteSemisimple (ᘁX : C) ∧ IsFiniteSemisimple (Xᘁ : C) := h.duals k

end

section
variable [RigidCategory C] [IsTensorCategory k C]
include k

example (test : ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B)) :
    HasChevalleyProperty (C := C) :=
  hasChevalleyProperty_of_simple_tensor k test

example : HasChevalleyProperty (C := C) ↔
    ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B) :=
  hasChevalleyProperty_iff_simple_tensor k

end

#print axioms isZero_iff_of_exactPairing
#print axioms simple_leftDual_of_simple
#print axioms simple_rightDual_of_simple
#print axioms IsFiniteSemisimple.tensor
#print axioms IsFiniteSemisimple.duals
#print axioms hasChevalleyProperty_of_simple_tensor
#print axioms hasChevalleyProperty_iff_simple_tensor
